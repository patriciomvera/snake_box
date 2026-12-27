import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s32508 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114816759) (lf 57349) (lf 57349)) (node (lf 10551960982613777399830) (lf 9371756720948718764056) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11732696719620923932726) (lf 9298077849736501100602) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1810643) (lf 1062937482922655764) (lf 1810643) (lf 1810643))) (node (node (lf 900799099506311300) (lf 3162407) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 128654404575370) (lf 9372080983420424912926) (lf 128654404575370) (lf 128654404575370)) (node (lf 57729259986953) (lf 1004399483859370004) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 1044939577892864062) (lf 1876069) (lf 1876069))) (node (node (lf 44531361898505) (lf 3424599) (lf 44531361898505) (lf 44531361898505)) (node (lf 1089971177462849682) (lf 139654889193596) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8707854107422429315212) (lf 1004407182319927344) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389500973) (lf 8560226103384309628990) (lf 8389500973) (lf 8389500973))) (node (node (lf 954862087049461892) (lf 116557896908816) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543157) (lf 139651667968076) (lf 4362543157) (lf 4362543157)) (node (lf 134704738771141) (lf 6493920523659648335884) (lf 134704738771141) (lf 134704738771141)) (lf 134706483601589))) (node (node (node (lf 2483101701) (lf 3162371) (lf 2483101701) (lf 2483101701)) (node (lf 106113677910161) (lf 8265042148516679974936) (lf 106113677910161) (lf 106113677910161)) (node (lf 1144019871287656606) (lf 1004379691844468744) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6510321741) (lf 9002839851673342902292) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624270987) (lf 3359031) (lf 13624270987) (lf 13624270987)) (node (lf 7315234853) (lf 105565196386356) (lf 7315234853) (lf 7315234853)) (node (lf 128106595131529) (lf 116011631378500) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 7674611236765148987428) (lf 16443547845) (lf 16443547845))) (node (node (lf 97317584773263) (lf 3244397) (lf 97317584773263) (lf 97317584773263)) (node (lf 3557072917) (lf 6863008545114027376684) (lf 3557072917) (lf 3557072917)) (node (lf 8781650092566125265038) (lf 1071979319612260414) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523735147)) (node (node (lf 10671546503) (lf 6715425569931664982032) (lf 10671546503) (lf 10671546503)) (node (lf 8254906427) (lf 7084387492795500675124) (lf 8254906427) (lf 8254906427)) (node (lf 679959) (lf 6789140486433576091660) (lf 679959) (lf 679959)) (lf 16577880247))) (node (node (node (lf 13221798021) (lf 3244301) (lf 13221798021) (lf 13221798021)) (node (lf 1315106070263537668) (lf 116558836432926) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12953526433) (lf 116009215295500) (lf 12953526433) (lf 12953526433)) (node (lf 1826911) (lf 855775199403425830) (lf 1826911) (lf 1826911))) (node (node (lf 112711552868493) (lf 3440961) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 105565599039546) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893197963) (lf 1062972118612672548) (lf 13893197963) (lf 13893197963)) (node (lf 15503777959) (lf 8707718976887310499876) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638256168252850312) (lf 3424633) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1098979476296319124) (lf 105565330604086) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5436448785) (lf 7674485120582419595272) (lf 5436448785) (lf 5436448785)) (lf 7449944113)) (node (node (lf 88520954929289) (lf 6715326495137909162008) (lf 88520954929289) (lf 88520954929289)) (node (lf 855786745484361882) (lf 9371846808334429126708) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023623) (lf 9002803818478277361676) (lf 2023623) (lf 2023623)) (lf 8523833459))) (node (node (node (lf 7305658333200028598407) (lf 3375389) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005875298439) (lf 6715425577628246376478) (lf 127005875298439) (lf 127005875298439)) (node (lf 954875284611965060) (lf 1062972117002059788) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15101206689) (lf 1062946279820984368) (lf 15101206689) (lf 15101206689))) (node (node (lf 87420906365063) (lf 3375437) (lf 87420906365063) (lf 87420906365063)) (node (lf 32439284441139) (lf 116561655005256) (lf 32439284441139) (lf 32439284441139)) (node (lf 100344827939109294114947084) (lf 950363986388828202) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8255299691) (lf 7674674293757002055728) (lf 8255299691) (lf 8255299691))) (node (node (lf 5704458261) (lf 3473791) (lf 5704458261) (lf 5704458261)) (node (lf 100617327796375) (lf 109964048269376) (lf 100617327796375) (lf 100617327796375)) (node (lf 941365585509941392) (lf 7674611221371986198536) (lf 941365585509941392) (lf 941365585509941392)) (lf 16443662515)) (node (node (lf 221203) (lf 6862963498122637312024) (lf 221203) (lf 221203)) (node (lf 8389140525) (lf 7822338321638029361206) (lf 8389140525) (lf 8389140525)) (node (lf 14564368585) (lf 1044923084010487822) (lf 14564368585) (lf 14564368585)) (lf 8389566557)))) (node (node (node (node (lf 155655) (lf 17114718399) (lf 155655) (lf 155655)) (node (lf 88521357615247) (lf 9297978751853001097240) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691405471) (lf 9371873833230728282170) (lf 106115691405471) (lf 106115691405471)) (node (lf 1827019) (lf 6567779561946705330196) (lf 1827019) (lf 1827019))) (node (node (lf 1138699) (lf 3162411) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 1490998) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 1044957719029415956) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 936856485370658884) (lf 7315693637) (lf 7315693637))) (node (node (lf 44533509398541) (lf 3318163) (lf 44533509398541) (lf 44533509398541)) (node (lf 3825639475) (lf 105564659515436) (lf 3825639475) (lf 3825639475)) (node (lf 100948774286038799349235726) (lf 1062965522348212272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639757) (lf 8781695128555888640080) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2080579607) (lf 94567664025616) (lf 2080579607) (lf 2080579607)) (node (lf 106115288719541) (lf 138552693194836) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510330671253) (lf 765699906978791436) (lf 121510330671253) (lf 121510330671253)) (lf 134705544077493))) (node (node (node (lf 2483200005) (lf 3227907) (lf 2483200005) (lf 2483200005)) (node (lf 123705863905425) (lf 9298086838244058185752) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362592305) (lf 1004399483054063624) (lf 4362592305) (lf 4362592305)) (node (lf 8389369941) (lf 792723705108496420) (lf 8389369941) (lf 8389369941))) (node (node (lf 1155085) (lf 3211577) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 123157382692916) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560226109437932765320) (lf 130856850292846) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892455) (lf 6789194542823244169252) (lf 1892455) (lf 1892455))) (node (node (lf 97316510998665) (lf 3375473) (lf 97316510998665) (lf 97316510998665)) (node (lf 101716973740197) (lf 7822320301741961707564) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412365) (lf 1071972723750453328) (lf 53331750412365) (lf 53331750412365)) (lf 140203773485263)) (node (node (lf 1253401) (lf 9371756716550672252944) (lf 1253401) (lf 1253401)) (node (lf 8254873643) (lf 7822257255745224917044) (lf 8254873643) (lf 8254873643)) (node (lf 103367511432038938879508502) (lf 6494019602851450667020) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1144050111280365750))) (node (node (node (lf 2617319431) (lf 3457297) (lf 2617319431) (lf 2617319431)) (node (lf 125906229436549) (lf 94568603549726) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 1004393985764278284) (lf 46734412161093) (lf 46734412161093)) (node (lf 778271) (lf 801734202898137130) (lf 778271) (lf 778271))) (node (node (lf 918828891648401546) (lf 3547567) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362477613) (lf 116560715481146) (lf 4362477613) (lf 4362477613)) (node (lf 42336231399437) (lf 1004396186532397094) (lf 42336231399437) (lf 42336231399437)) (node (lf 860233) (lf 9003074047650059616292) (lf 860233) (lf 860233))) (node (node (lf 3422740499) (lf 3539321) (lf 3422740499) (lf 3422740499)) (node (lf 34638441930803) (lf 116560447045686) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510223377) (lf 765699906710355976) (lf 6510223377) (lf 6510223377)) (lf 7315529777)) (node (node (lf 119307280490633) (lf 1245208) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126002723126591642) (lf 9298086853637220974644) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1777753) (lf 8707745985290935238668) (lf 1777753) (lf 1777753)) (lf 16980599027))) (node (node (node (lf 40133852274697) (lf 3359007) (lf 40133852274697) (lf 40133852274697)) (node (lf 126456052375686) (lf 8264952079822667284510) (lf 126456052375686) (lf 126456052375686)) (node (lf 1630279) (lf 1004392886386851854) (lf 1630279) (lf 1630279)) (node (lf 942181) (lf 855781796473192498) (lf 942181) (lf 942181))) (node (node (lf 113810124955783) (lf 3359055) (lf 113810124955783) (lf 113810124955783)) (node (lf 11289920815357093109778) (lf 113263388508236) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 130305886871693) (lf 950373881993625642) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 8560172052492199690288) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840614172431630340) (lf 83572547584016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 123158187999296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 696403) (lf 7674674271766769500168) (lf 696403) (lf 696403)) (lf 2007157)) (node (node (lf 3959676955) (lf 102264782405656) (lf 3959676955) (lf 3959676955)) (node (lf 1024045) (lf 9371900852629469298742) (lf 1024045) (lf 1024045)) (node (lf 14564270233) (lf 8781415869095107444750) (lf 14564270233) (lf 14564270233)) (lf 16980599021)))) (node (node (node (node (lf 1204357) (lf 17114603713) (lf 1204357) (lf 1204357)) (node (lf 8191075032088930599054) (lf 7600896311467144855576) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200686117023) (lf 9371864829330008408128) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056403) (lf 6494019607249497178132) (lf 2056403) (lf 2056403))) (node (node (lf 2885902347) (lf 3178801) (lf 2885902347) (lf 2885902347)) (node (lf 3020251149) (lf 1671244) (lf 3020251149) (lf 3020251149)) (node (lf 99135754527527676485861384) (lf 116009886548010) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6778560549) (lf 1062977066146562152) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389090457605734408) (lf 3473761) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7852171315) (lf 138550008840236) (lf 7852171315) (lf 7852171315)) (node (lf 131405666967755) (lf 1004403883919212594) (lf 131405666967755) (lf 131405666967755)) (lf 139104127590573)) (node (node (lf 2080563207) (lf 105562780467216) (lf 2080563207) (lf 2080563207)) (node (lf 105565532897460) (lf 139654889193596) (lf 105565532897460) (lf 105565532897460)) (node (lf 8117540287063797563540) (lf 855771899526365196) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1103514964915290292))) (node (node (node (lf 10000343173) (lf 3326211) (lf 10000343173) (lf 10000343173)) (node (lf 1008894837821472912) (lf 9372080980121890029592) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115691389105) (lf 936823495659749384) (lf 106115691389105) (lf 106115691389105)) (node (lf 1024093) (lf 882795697656070180) (lf 1024093) (lf 1024093))) (node (node (lf 5167521805) (lf 3244349) (lf 5167521805) (lf 5167521805)) (node (lf 130303739125901) (lf 105565330604086) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 1004396186398179364) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 8707655926492527198244) (lf 16040927463) (lf 16040927463))) (node (node (lf 114910844559501) (lf 3482023) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702322573477) (lf 109963242962996) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436465225) (lf 1099005867393450088) (lf 5436465225) (lf 5436465225)) (lf 131407344877774)) (node (node (lf 10330573011789929414664) (lf 7600896307069098344464) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94905178124557991190806554) (lf 7379562419573154644020) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023641) (lf 6567833600744187363340) (lf 2023641) (lf 2023641)) (lf 1693418338862825560))) (node (node (node (lf 10134560903) (lf 3277077) (lf 10134560903) (lf 10134560903)) (node (lf 125356406513796) (lf 100066161770526) (lf 125356406513796) (lf 125356406513796)) (node (lf 117111747322053) (lf 1004399483322499084) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826975) (lf 936842191719497770) (lf 1826975) (lf 1826975))) (node (node (lf 17043571204107) (lf 3293509) (lf 17043571204107) (lf 17043571204107)) (node (lf 106114751766673) (lf 109964048269376) (lf 106114751766673) (lf 106114751766673)) (node (lf 59929625501773) (lf 1062972118746890278) (lf 59929625501773) (lf 59929625501773)) (node (lf 128108541542600) (lf 7674638261661448142890) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 105565599039546) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573321) (lf 936836692550746120) (lf 123709085573321) (lf 123709085573321)) (lf 1657385142991847472)) (node (node (lf 6789122479188201341064) (lf 105563317338136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389140539) (lf 7600896327959819272246) (lf 8389140539) (lf 8389140539)) (node (lf 5973385241) (lf 6493920524759159963662) (lf 5973385241) (lf 5973385241)) (lf 17114816747))) (node (node (node (lf 84122371432583) (lf 3490079) (lf 84122371432583) (lf 84122371432583)) (node (lf 1342130966965354539) (lf 9297978755151535980574) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 15503794375) (lf 1004407180038225934) (lf 15503794375) (lf 15503794375)) (node (lf 1594336947366314084) (lf 882806692772347960) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 927828394321764490) (lf 3375445) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 102816485367955) (lf 139651667968076) (lf 102816485367955) (lf 102816485367955)) (node (lf 130306960629957) (lf 1062965521945559082) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 8707908134668730171440) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190661) (lf 1179664) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 113263120072776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728659) (lf 8560226073697495678984) (lf 1728659) (lf 1728659)) (lf 8389566549)) (node (node (lf 12550627475) (lf 113259898847256) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211743) (lf 7527136375461634375738) (lf 35738356211743) (lf 35738356211743)) (node (lf 761883) (lf 747685509006147604) (lf 761883) (lf 761883)) (lf 139104664527069)))) (node (node (node (node (lf 80273610948740) (lf 139654889996480) (lf 80273610948740) (lf 80273610948740)) (node (lf 8191210140077751713934) (lf 7379562404179991855128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551833759) (lf 8265069196502723313736) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056347) (lf 9002812830075578630164) (lf 2056347) (lf 2056347))) (node (node (lf 11476770955) (lf 3162419) (lf 11476770955) (lf 11476770955)) (node (lf 3288702989) (lf 2064508) (lf 3288702989) (lf 3288702989)) (node (lf 114912455614601) (lf 116010826072120) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241445) (lf 1099008062188847212) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697059469) (lf 3162467) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825639445) (lf 7084360466799689891884) (lf 3825639445) (lf 3825639445)) (node (lf 131405532684431) (lf 1004417078461595704) (lf 131405532684431) (lf 131405532684431)) (lf 1067481769849749676)) (node (node (lf 10268893319) (lf 116557896908816) (lf 10268893319) (lf 10268893319)) (node (lf 105565532881048) (lf 7600878312461798129716) (lf 105565532881048) (lf 105565532881048)) (node (lf 729159) (lf 1062937482385784844) (lf 729159) (lf 729159)) (lf 1040503))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 102265185058846) (lf 1351717) (lf 1351717)) (node (lf 12953575601) (lf 1071979315988381704) (lf 12953575601) (lf 12953575601)) (node (lf 14832804045) (lf 1071946882005975076) (lf 14832804045) (lf 14832804045))) (node (node (lf 112709673787531) (lf 3277119) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739076749) (lf 116560447045686) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893214411) (lf 1004407181514620964) (lf 13893214411) (lf 13893214411)) (node (lf 16577847527) (lf 9002812838871671652388) (lf 16577847527) (lf 16577847527))) (node (node (lf 114910844690577) (lf 3309941) (lf 114910844690577) (lf 114910844690577)) (node (lf 134702591025301) (lf 123157382692916) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436465169) (lf 6493884492663606050824) (lf 5436465169) (lf 5436465169)) (lf 7449976937)) (node (node (lf 10330573028832560971784) (lf 86871619387416) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015911211163) (lf 9371810779537410097204) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728663) (lf 7674638245168773726220) (lf 1728663) (lf 1728663)) (lf 1693417238545760312))) (node (node (node (lf 11208351879) (lf 3424537) (lf 11208351879) (lf 11208351879)) (node (lf 161635054829607) (lf 113260301500446) (lf 161635054829607) (lf 161635054829607)) (node (lf 125908377247941) (lf 1004407179904008204) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 1098971778305130538) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 43432789794827) (lf 3424585) (lf 43432789794827) (lf 43432789794827)) (node (lf 105564995944592) (lf 123158187999296) (lf 105564995944592) (lf 105564995944592)) (node (lf 59929625468941) (lf 950357389318963242) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449976939) (lf 9002803834970951778346) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 116560715481146) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912724066449) (lf 7674584199774221926408) (lf 114912724066449) (lf 114912724066449)) (lf 7986896947)) (node (node (lf 7969822190145161576584) (lf 123155503644696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1024059) (lf 7600923349557583544374) (lf 1024059) (lf 1024059)) (node (lf 729161) (lf 792721504877281294) (lf 729161) (lf 729161)) (lf 9372081034555501134010))) (node (node (node (lf 110510650499205) (lf 3227941) (lf 110510650499205) (lf 110510650499205)) (node (lf 102815948431499) (lf 7600959365160463040542) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503777927) (lf 1071979316391034894) (lf 15503777927) (lf 15503777927)) (node (lf 1925351) (lf 1071957877122252856) (lf 1925351) (lf 1925351))) (node (node (lf 9346855575561) (lf 3490133) (lf 9346855575561) (lf 9346855575561)) (node (lf 133603213631667) (lf 138552693194836) (lf 133603213631667) (lf 133603213631667)) (node (lf 8707854109071898132676) (lf 1098994318964588586) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 8707800052675719594040) (lf 1941613) (lf 1941613))) (node (node (lf 810731505810817156) (lf 105562780467216) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825655861) (lf 139651399532616) (lf 3825655861) (lf 3825655861)) (node (lf 102762089264516544363790356) (lf 720654015100207116) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 68727329169461)) (node (node (lf 761869) (lf 6862999526919656341528) (lf 761869) (lf 761869)) (node (lf 69823216705591) (lf 7600959380553625829434) (lf 69823216705591) (lf 69823216705591)) (node (lf 614427) (lf 828750302298963988) (lf 614427) (lf 614427)) (lf 14093884496544902398014))))) (node (node (node (node (node (lf 90117) (lf 17114816751) (lf 90117) (lf 90117)) (node (lf 10551960982613777399822) (lf 6863008534118911098904) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11732696719620923899934) (lf 9371864826031473524794) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1810635) (lf 1071944682177413140) (lf 1810635) (lf 1810635))) (node (node (lf 900803497552822404) (lf 3211559) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1053944578930204810) (lf 1409068) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 57729796874309) (lf 950363984912433172) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 1062953976402378814) (lf 7852597349) (lf 7852597349))) (node (node (lf 44533509398543) (lf 3359067) (lf 44533509398543) (lf 44533509398543)) (node (lf 1089973376486105234) (lf 98967589650476) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 8707854109071898083468) (lf 950367285326413872) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 8707800055974254477374) (lf 7315497005) (lf 7315497005))) (node (node (lf 954862087250813060) (lf 123154966773776) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825639449) (lf 123159127523406) (lf 3825639449) (lf 3825639449)) (node (lf 119311307415701) (lf 8707529812508821061644) (lf 119311307415701) (lf 119311307415701)) (lf 139104664461525))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 123705863954577) (lf 9298059816646293913624) (lf 123705863954577) (lf 123705863954577)) (node (lf 1144019321196298398) (lf 1004384089891045384) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8389402717) (lf 9002866873271107174420) (lf 8389402717) (lf 8389402717))) (node (node (lf 11476885643) (lf 3424567) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 109963242962996) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 122608701145156) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 8560054952304818077732) (lf 16443547813) (lf 16443547813))) (node (node (lf 114909770817679) (lf 3342701) (lf 114909770817679) (lf 114909770817679)) (node (lf 7852171301) (lf 7527091331768779194412) (lf 7852171301) (lf 7852171301)) (node (lf 8781650092016033906830) (lf 1062972120760156228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523735143)) (node (node (lf 12282224791) (lf 6862999522521609830416) (lf 12282224791) (lf 12282224791)) (node (lf 3959840811) (lf 7379535397975390371892) (lf 3959840811) (lf 3959840811)) (node (lf 974919) (lf 8560027917512914272268) (lf 974919) (lf 974919)) (lf 17114783975))) (node (node (node (lf 7231862348606289805445) (lf 3293453) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348927599370608644) (lf 123155906297886) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12953460897) (lf 122606285062156) (lf 12953460897) (lf 12953460897)) (node (lf 794719) (lf 936839992696242214) (lf 794719) (lf 794719))) (node (node (lf 774698310208405636) (lf 3473729) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 109963645616186) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1053955576194228362) (lf 1071979317867429924) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 9076870068535266164902) (lf 8781505953182282924068) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7674638256168252833928) (lf 3449251) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1098977826827436180) (lf 109963377180726) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510223433) (lf 720657313366704136) (lf 6510223433) (lf 6510223433)) (lf 7449747505)) (node (node (lf 88520954912905) (lf 6862900447727854010392) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078634) (lf 7600977391653600460852) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1630359) (lf 8707664920497642422284) (lf 1630359) (lf 1630359)) (lf 8523833403))) (node (node (node (lf 1122313) (lf 3391773) (lf 1122313) (lf 1122313)) (node (lf 12215181446) (lf 6862999530218191224862) (lf 12215181446) (lf 12215181446)) (node (lf 1026932878649892996) (lf 1071979316256817164) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8302034753247350751392) (lf 1071953479075741744) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 113809185431687) (lf 3391821) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289668611578937106450) (lf 123158724870216) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 100344827939107644646129676) (lf 1004407181917274154) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960491) (lf 8560118009296671146032) (lf 7449960491) (lf 7449960491))) (node (node (lf 46732801155093) (lf 3506559) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968418983) (lf 112163071557696) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008921229322190992) (lf 7674638242969750470664) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16577880243)) (node (node (lf 221195) (lf 9371720692151699734552) (lf 221195) (lf 221195)) (node (lf 1024065) (lf 9298077847537477845046) (lf 1024065) (lf 1024065)) (node (lf 14564368537) (lf 1071944681774759950) (lf 14564368537) (lf 14564368537)) (lf 8389501021)))) (node (node (node (node (lf 1161938600137375748) (lf 9408965512754617893054) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 105014166282395) (lf 9371765728147973521432) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200686117051) (lf 9298113878533520130106) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056415) (lf 6789140490831622602772) (lf 2056415) (lf 2056415))) (node (node (lf 1006739467) (lf 3195179) (lf 1006739467) (lf 1006739467)) (node (lf 3288703019) (lf 1523770) (lf 3288703019) (lf 3288703019)) (node (lf 99135754527527676485877828) (lf 1062972117538930708) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 1062957274937262148) (lf 7315693605) (lf 7315693605))) (node (node (lf 44533509398537) (lf 3375457) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638579237) (lf 109962706092076) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929465358) (lf 1062972119417978928) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104127639725)) (node (node (lf 1677910023) (lf 98965710602256) (lf 1677910023) (lf 1677910023)) (node (lf 101717107974297) (lf 139652204838996) (lf 101717107974297) (lf 101717107974297)) (node (lf 134705007206549) (lf 792721504743063564) (lf 134705007206549) (lf 134705007206549)) (lf 1135041812513980628))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454617) (lf 8265096191712208519192) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356228145) (lf 1004407179635572744) (lf 35738356228145) (lf 35738356228145)) (node (lf 761941) (lf 801730904363253796) (lf 761941) (lf 761941))) (node (node (lf 1140957195) (lf 3277113) (lf 1140957195) (lf 1140957195)) (node (lf 130304007577771) (lf 138550545711156) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262138234951729288) (lf 134154579869812) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274567) (lf 7010555471708161441828) (lf 7047274567) (lf 7047274567))) (node (node (lf 114908697043081) (lf 3408241) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716973740181) (lf 100067638165556) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436465229) (lf 1071979320820219984) (lf 5436465229) (lf 5436465229)) (lf 140203773452495)) (node (node (lf 31337759301641) (lf 6863008529720864587792) (lf 31337759301641) (lf 31337759301641)) (node (lf 67624193450035) (lf 8264979113515059462196) (lf 67624193450035) (lf 67624193450035)) (node (lf 1777875) (lf 7231889365801174908940) (lf 1777875) (lf 1777875)) (lf 7986913385))) (node (node (node (lf 2617368583) (lf 3522833) (lf 2617368583) (lf 2617368583)) (node (lf 98967590576260) (lf 6641602572536254922782) (lf 98967590576260) (lf 98967590576260)) (node (lf 11953940561512800755716) (lf 950352989259120652) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1843423) (lf 828755800662409258) (lf 1843423) (lf 1843423))) (node (node (lf 918828891447050372) (lf 3178821) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288702993) (lf 123157785346106) (lf 3288702993) (lf 3288702993)) (node (lf 59928551710733) (lf 1004399485067329574) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108541542600) (lf 6789194546121779052586) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772796967) (lf 123157516910646) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858317001) (lf 792721504474628104) (lf 114912858317001) (lf 114912858317001)) (lf 7047094321)) (node (node (lf 119309428007061) (lf 98966247473176) (lf 119309428007061) (lf 119309428007061)) (node (lf 9224227823600260169882) (lf 9372080995515052818484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288981) (lf 8707908114877520871436) (lf 6510288981) (lf 6510288981)) (lf 16980599019))) (node (node (node (lf 9739988966106397196292) (lf 3408159) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 126456052375686) (lf 9297969747952281223198) (lf 126456052375686) (lf 126456052375686)) (node (lf 5302198343) (lf 950352989393338382) (lf 5302198343) (lf 5302198343)) (node (lf 876647) (lf 936846589766008882) (lf 876647) (lf 876647))) (node (node (lf 711647915559436422) (lf 3440975) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 102816619602099) (lf 116561923440716) (lf 102816619602099) (lf 102816619602099)) (node (lf 130306155323589) (lf 1004417077522071594) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 8707746005082144538672) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516071190675) (lf 86871082516496) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 138551351017536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679955) (lf 7674701293364533772296) (lf 679955) (lf 679955)) (lf 8389566579)) (node (node (lf 10671579283) (lf 105563317338136) (lf 10671579283) (lf 10671579283)) (node (lf 11658900736126495391788) (lf 9371954895824997842998) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 1008925627771322520) (lf 7231916388498450808846) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 16980549869)))) (node (node (node (node (lf 1138823) (lf 16980385985) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843104918) (lf 8264979098121896673304) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309471) (lf 7600977402648716738632) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728667) (lf 6789194534027151147028) (lf 1728667) (lf 1728667))) (node (node (lf 5033517067) (lf 3211569) (lf 5033517067) (lf 5033517067)) (node (lf 7315234859) (lf 1687630) (lf 7315234859) (lf 7315234859)) (node (lf 114912455614661) (lf 116010289201200) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 1071984265401319528) (lf 15906709733) (lf 15906709733))) (node (node (lf 79724190736521) (lf 3490145) (lf 79724190736521) (lf 79724190736521)) (node (lf 29140480991253) (lf 139649520484396) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405666967695) (lf 1004410480989077554) (lf 131405666967695) (lf 131405666967695)) (lf 139104127393965)) (node (node (lf 3691241495) (lf 109960827043856) (lf 3691241495) (lf 3691241495)) (node (lf 864792845495992472) (lf 6863008549512073887796) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9003002018649834406036) (lf 882793497290637324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9298262528114529304756))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 1008911880453079192) (lf 1294366) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691389089) (lf 1004417075240370184) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305045) (lf 936838893184614436) (lf 15101305045) (lf 15101305045))) (node (node (lf 5167751181) (lf 3277117) (lf 5167751181) (lf 5167751181)) (node (lf 97318390243469) (lf 109963377180726) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302231115) (lf 950356289404665892) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 8781442902787499622436) (lf 16577798375) (lf 16577798375))) (node (node (lf 97317584773257) (lf 3506545) (lf 97317584773257) (lf 97317584773257)) (node (lf 134702322573461) (lf 112162266251316) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535523123217) (lf 1071986468652433516) (lf 44535523123217) (lf 44535523123217)) (lf 139654017663182)) (node (node (lf 10330573028832560988180) (lf 7527172381168909221904) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015911276715) (lf 7527136372163099492404) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777815) (lf 6789194529629104635916) (lf 1777815) (lf 1777815)) (lf 1693418338862825528))) (node (node (node (lf 11208302727) (lf 3293461) (lf 11208302727) (lf 11208302727)) (node (lf 1026919682631049348) (lf 102265185058846) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 112713432342661) (lf 1004400582834143244) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 1044928582776586282) (lf 1843297) (lf 1843297))) (node (node (lf 43431850270731) (lf 3342661) (lf 43431850270731) (lf 43431850270731)) (node (lf 105564995944592) (lf 112163071557696) (lf 105564995944592) (lf 105564995944592)) (node (lf 59928820162573) (lf 1071979318001647654) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638249672) (lf 8560081977201117233194) (lf 15638249672) (lf 15638249672))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 109963645616186) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858284177) (lf 1044923083607834632) (lf 114912858284177) (lf 114912858284177)) (lf 1657384043480219696)) (node (node (lf 7969714099905612644488) (lf 109961363914776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 483381) (lf 7822257256844736544822) (lf 483381) (lf 483381)) (node (lf 6510288969) (lf 738678309348737038) (lf 6510288969) (lf 6510288969)) (lf 17114816699))) (node (node (node (lf 110510650499207) (lf 3522847) (lf 110510650499207) (lf 110510650499207)) (node (lf 1342130966025822218) (lf 9371765731446508404766) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 13490512007) (lf 1004410478573158414) (lf 13490512007) (lf 13490512007)) (node (lf 1892581) (lf 936849888300892216) (lf 1892581) (lf 1892581))) (node (node (lf 927828394321764486) (lf 3391829) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133603213615283) (lf 123159127523406) (lf 133603213615283) (lf 133603213615283)) (node (lf 121509793800333) (lf 1062972119015325738) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250155) (lf 9003074054247129382960) (lf 16846250155) (lf 16846250155))) (node (node (lf 117108257235077) (lf 98965710602256) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 116561655005256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 8707800026287440527368) (lf 1744981) (lf 1744981)) (lf 8389566517)) (node (node (lf 12550627467) (lf 123155503644696) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956087) (lf 7600923351756606799930) (lf 69823350956087) (lf 69823350956087)) (node (lf 680011) (lf 765699907515662356) (lf 680011) (lf 680011)) (lf 1139548161054703836)))) (node (node (node (node (lf 1089541) (lf 139654889996480) (lf 1089541) (lf 1089541)) (node (lf 88521357598865) (lf 7600923333064909127704) (lf 88521357598865) (lf 88521357598865)) (node (lf 1144019871287689398) (lf 8265069198701746569292) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 9224371956932425629850) (lf 7010591491709087449108) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13624254603) (lf 3195187) (lf 13624254603) (lf 13624254603)) (node (lf 7315267629) (lf 2080894) (lf 7315267629) (lf 7315267629)) (node (lf 128107132035269) (lf 104464342736958) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 6494019616045590200356) (lf 16443613413) (lf 16443613413))) (node (node (lf 88520417992841) (lf 3309923) (lf 88520417992841) (lf 88520417992841)) (node (lf 7852204085) (lf 8264952087519248678956) (lf 7852204085) (lf 7852204085)) (node (lf 8781650092566125297862) (lf 1062972119954849848) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1135037413930401964)) (node (node (lf 12282175639) (lf 123154966773776) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 8264961099116549947444) (lf 1531963) (lf 1531963)) (node (lf 974937) (lf 1098966279404814348) (lf 974937) (lf 974937)) (lf 974903))) (node (node (node (lf 13221601413) (lf 3178761) (lf 13221601413) (lf 13221601413)) (node (lf 1315079681447600132) (lf 109961766567966) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12953575585) (lf 1099000913752653832) (lf 12953575585) (lf 12953575585)) (node (lf 16980353237) (lf 1098968479770247204) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552835723) (lf 3350935) (lf 112711552835723) (lf 112711552835723)) (node (lf 792728653582860428) (lf 123157516910646) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15772262603) (lf 1004417077119418404) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 8560118002699601379364) (lf 16040911047) (lf 16040911047))) (node (node (lf 6493974569610265067656) (lf 3252619) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 134702322458773) (lf 138550545711156) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448841) (lf 7674476113383164837896) (lf 5436448841) (lf 5436448841)) (lf 7449976913)) (node (node (lf 88520954929301) (lf 6346391613663047041048) (lf 88520954929301) (lf 88520954929301)) (node (lf 138001528610987) (lf 7527172400960118521908) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827015) (lf 8560081960708442816524) (lf 1827015) (lf 1827015)) (lf 2056315))) (node (node (node (lf 13355835527) (lf 3473689) (lf 13355835527) (lf 13355835527)) (node (lf 161635054706694) (lf 123155906297886) (lf 161635054706694) (lf 161635054706694)) (node (lf 117111747289221) (lf 1004410478438940684) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348688) (lf 828759099197292592) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 43432789794823) (lf 3457353) (lf 43432789794823) (lf 43432789794823)) (node (lf 12886352016) (lf 138551351017536) (lf 12886352016) (lf 12886352016)) (node (lf 100344827939109294114947140) (lf 1004400584847409194) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8255283307) (lf 8707718980185845383210) (lf 8255283307) (lf 8255283307))) (node (node (lf 1677893651) (lf 3383707) (lf 1677893651) (lf 1677893651)) (node (lf 101717107957911) (lf 123157785346106) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556881) (lf 8707601867903835865096) (lf 123709085556881) (lf 123709085556881)) (lf 8255332403)) (node (node (lf 7969822190145161560200) (lf 138548666662936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 532533) (lf 9371810780636921724982) (lf 532533) (lf 532533)) (node (lf 5973286937) (lf 828750301896310798) (lf 5973286937) (lf 5973286937)) (lf 2072701))) (node (node (node (lf 110511187370117) (lf 3260709) (lf 110511187370117) (lf 110511187370117)) (node (lf 129205167038635) (lf 9371846796239801221150) (lf 129205167038635) (lf 129205167038635)) (node (lf 1035941177416278150) (lf 116009215361044) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1990887) (lf 1098979474886524984) (lf 1990887) (lf 1990887))) (node (node (lf 26939175854093) (lf 3539285) (lf 26939175854093) (lf 26939175854093)) (node (lf 133603213598867) (lf 139652204838996) (lf 133603213598867) (lf 133603213598867)) (node (lf 8117504253868195217548) (lf 1099000916034355242) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501035) (lf 8707908139066776682552) (lf 8389501035) (lf 8389501035))) (node (node (lf 954846693886673028) (lf 109960827043856) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558553) (lf 113263388508236) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632852) (lf 720657313635139596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 112434676543674628493180980)) (node (node (lf 1279072873453092876) (lf 7379508360984463310872) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 69823216705567) (lf 8265042167208377647162) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007643) (lf 855771900063236116) (lf 1007643) (lf 1007643)) (lf 14093884496544365527102))))) (node (node (node (node (node (lf 155653) (lf 17114816703) (lf 155653) (lf 155653)) (node (lf 10551960982613777367054) (lf 7084369463003828371480) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11732696719070832541726) (lf 8265069188806141919290) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 2056413) (lf 1098966279941685268) (lf 2056413) (lf 2056413))) (node (node (lf 900803498022609030) (lf 3227943) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 128655344099466) (lf 116559775957036) (lf 128655344099466) (lf 128655344099466)) (node (lf 44535120437257) (lf 1004407180440879124) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 1071961175657136190) (lf 7047258149) (lf 7047258149))) (node (node (lf 26939175837705) (lf 3391835) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089973376620322962) (lf 100067101294636) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 61028197523471) (lf 1004410480854859824) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 8781587032269226901566) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 138548129792016) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 139651802185806) (lf 4362543129) (lf 4362543129)) (node (lf 134704738771093) (lf 738678309214519308) (lf 134704738771093) (lf 134704738771093)) (lf 139104664461493))) (node (node (node (lf 2483134469) (lf 3195139) (lf 2483134469) (lf 2483134469)) (node (lf 123708011454623) (lf 7600977376260437671960) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 950352988990685192) (lf 1581121) (lf 1581121)) (node (lf 794717) (lf 747687708834709540) (lf 794717) (lf 794717))) (node (node (lf 13624500363) (lf 3506487) (lf 13624500363) (lf 13624500363)) (node (lf 7315234829) (lf 113261777895476) (lf 7315234829) (lf 7315234829)) (node (lf 8560262142083443769540) (lf 127558315409512) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 8707628904894762926116) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844559503) (lf 3260783) (lf 114910844559503) (lf 114910844559503)) (node (lf 7852171285) (lf 9371765739143089799212) (lf 7852171285) (lf 7852171285)) (node (lf 1712209) (lf 1099000917779185732) (lf 1712209) (lf 1712209)) (lf 8523735119)) (node (node (lf 12282159239) (lf 7084360451406527102992) (lf 12282159239) (lf 12282159239)) (node (lf 3959840795) (lf 7527109350565335220276) (lf 3959840795) (lf 3959840795)) (node (lf 581655) (lf 8707601870102859120652) (lf 581655) (lf 581655)) (lf 17114783927))) (node (node (node (lf 1105927) (lf 3375377) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 138549069316126) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194036617376) (lf 950349690724188172) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 778319) (lf 1071947981517602854) (lf 778319) (lf 778319))) (node (node (lf 918813498284261508) (lf 3506497) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062946280693858444) (lf 112162668904506) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1679437) (lf 1099000915631702052) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 8707800041680603316260) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (node (lf 1098979476296204436) (lf 112162400469046) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53331750363153) (lf 7674512142180183867400) (lf 53331750363153) (lf 53331750363153)) (lf 7315726417)) (node (node (lf 101715631349909) (lf 9297870665461944008728) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126004372998078618) (lf 9298077846437966217268) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2023575) (lf 8707691942095406694412) (lf 2023575) (lf 2023575)) (lf 114248139091603013227069498))) (node (node (node (lf 13745036271623) (lf 3440925) (lf 13745036271623) (lf 13745036271623)) (node (lf 15436529831) (lf 7379508364282998194206) (lf 15436529831) (lf 15436529831)) (node (lf 1026937276696404100) (lf 1099000914021089292) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 843877) (lf 1098975076840013872) (lf 843877) (lf 843877))) (node (node (lf 113810124972175) (lf 3440973) (lf 113810124972175) (lf 113810124972175)) (node (lf 11289920815357227335731) (lf 138551887888456) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 100344827939109294114897932) (lf 950367284923760682) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 8707691961886615994416) (lf 16040960235) (lf 16040960235))) (node (node (lf 5704425477) (lf 3539327) (lf 5704425477) (lf 5704425477)) (node (lf 105015642742935) (lf 113262583201856) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008921229322158224) (lf 8707655911099364409352) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16846315699)) (node (node (lf 483355) (lf 98966247473176) (lf 483355) (lf 483355)) (node (lf 434221) (lf 9371864823832450269238) (lf 434221) (lf 434221)) (node (lf 15101272265) (lf 1098966279539032078) (lf 15101272265) (lf 15101272265)) (lf 14020088513050675347548)))) (node (node (node (node (lf 1106053) (lf 17114833121) (lf 1106053) (lf 1106053)) (node (lf 105014166282383) (lf 7379535382582227583000) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691372703) (lf 7822320312737077985344) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826971) (lf 9002749779680795328532) (lf 1826971) (lf 1826971))) (node (node (lf 2885787659) (lf 3244331) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131661) (lf 1572928) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135164195684672269221896) (lf 116009483894820) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 1044949473497514064) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389090457605750796) (lf 3408225) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3557187621) (lf 112161729380396) (lf 3557187621) (lf 3557187621)) (node (lf 100949364644900102929432590) (lf 1071979318672736304) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 130307900154029)) (node (node (lf 3691192343) (lf 100065222246416) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719513) (lf 138553498501216) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704470204565) (lf 801728703997820940) (lf 134704470204565) (lf 134704470204565)) (lf 1135041812513980596))) (node (node (node (lf 4630814725) (lf 3293443) (lf 4630814725) (lf 4630814725)) (node (lf 123708011454609) (lf 9298113859841822457880) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362543153) (lf 936823494854443016) (lf 4362543153) (lf 4362543153)) (node (lf 8389369933) (lf 828752502127525924) (lf 8389369933) (lf 8389369933))) (node (node (lf 1140957189) (lf 3391803) (lf 1140957189) (lf 1140957189)) (node (lf 95119232770189) (lf 139650057355316) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769480) (lf 1004393987374891044) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 7674638258362913259556) (lf 7047274535) (lf 7047274535))) (node (node (lf 97317584773261) (lf 3441009) (lf 97317584773261) (lf 97317584773261)) (node (lf 134702591025331) (lf 102266661453876) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535523155985) (lf 1062977070374420584) (lf 44535523155985) (lf 44535523155985)) (lf 1144045712696983758)) (node (node (lf 31337759285257) (lf 7084369458605781860368) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576050203) (lf 9297996781644673400884) (lf 34638576050203) (lf 34638576050203)) (node (lf 1827033) (lf 8707628891700623392780) (lf 1827033) (lf 1827033)) (lf 7986913337))) (node (node (node (lf 4765048839) (lf 3358995) (lf 4765048839) (lf 4765048839)) (node (lf 125356406571173) (lf 6862963501421172195358) (lf 125356406571173) (lf 125356406571173)) (node (lf 11953940565910847266820) (lf 1004396184787566604) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1827023) (lf 855777398426681386) (lf 1827023) (lf 1827023))) (node (node (lf 918828891648401540) (lf 3227973) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362477585) (lf 138550948364346) (lf 4362477585) (lf 4362477585)) (node (lf 59928820162629) (lf 1004410480183771174) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638249700) (lf 7010555475006696325162) (lf 15638249700) (lf 15638249700))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930791) (lf 138550679928886) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573325) (lf 828750301493657608) (lf 123709085573325) (lf 123709085573325)) (lf 1657385143260479568)) (node (node (lf 101715631349897) (lf 100065759117336) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362559533) (lf 7084387493895012302902) (lf 4362559533) (lf 4362559533)) (node (lf 5973385289) (lf 9003074034455920082956) (lf 5973385289) (lf 5973385289)) (lf 16980598971))) (node (node (node (lf 9740205138888510980100) (lf 3440927) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 9371756724247253647390) (lf 1400875) (lf 1400875)) (node (lf 12027736546106405347334) (lf 1004396184921784334) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 942183) (lf 1098976176351641650) (lf 942183) (lf 942183))) (node (node (lf 7600770206283894702214) (lf 3457359) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 100617462112403) (lf 123158993305676) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912724033677) (lf 1044951123436044330) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 8560226095687728234544) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108257235091) (lf 86871082516496) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925142) (lf 139650862661696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1745107) (lf 7674728314962298044424) (lf 1745107) (lf 1745107)) (lf 7852679253)) (node (node (lf 10671579275) (lf 109961363914776) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 9372080996614564446262) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 9002803819577788989454) (lf 761931) (lf 761931)) (lf 16980549853)))) (node (node (node (node (lf 1204359) (lf 17047716064) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843104910) (lf 9297996766251510611992) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551866551) (lf 7822338331533634011208) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056395) (lf 8707655917696434176020) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 3244337) (lf 9597722763) (lf 9597722763)) (node (lf 3288703013) (lf 1736788) (lf 3288703013) (lf 3288703013)) (node (lf 128106595147973) (lf 122607358967856) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 1099005863165591656) (lf 16443580645) (lf 16443580645))) (node (node (lf 88520417992845) (lf 3514795) (lf 88520417992845) (lf 88520417992845)) (node (lf 64324987412501) (lf 6715425585324827770924) (lf 64324987412501) (lf 64324987412501)) (node (lf 113813078204559) (lf 1099000916571226162) (lf 113813078204559) (lf 113813078204559)) (lf 1135037413930598604)) (node (node (lf 10268893331) (lf 112159850332176) (lf 10268893331) (lf 10268893331)) (node (lf 101717040857240) (lf 7084369478396991160372) (lf 101717040857240) (lf 101717040857240)) (node (lf 9002984002601856041108) (lf 936836692819181580) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1135041811574325428))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 1008911880453079184) (lf 98966650126366) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953575609) (lf 1044957718224109576) (lf 12953575609) (lf 12953575609)) (node (lf 15101305037) (lf 1044925284241702948) (lf 15101305037) (lf 15101305037))) (node (node (lf 81000834017446539126980612) (lf 3162431) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 112162400469046) (lf 130304007577765) (lf 130304007577765)) (node (lf 7181279307) (lf 1004399484933111844) (lf 7181279307) (lf 7181279307)) (node (lf 15638257863) (lf 9002803831672416895012) (lf 15638257863) (lf 15638257863))) (node (node (lf 114909770817673) (lf 3178869) (lf 114909770817673) (lf 114909770817673)) (node (lf 101716973625493) (lf 113261777895476) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223439) (lf 1099008066416705644) (lf 6510223439) (lf 6510223439)) (lf 139654017630414)) (node (node (lf 84628054252196339615170568) (lf 7600959357463881646096) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015911276699) (lf 7600923348458071916596) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728711) (lf 7010555458514021908492) (lf 1728711) (lf 1728711)) (lf 1693418338862694456))) (node (node (node (lf 13355786375) (lf 3375385) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 109961766567966) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 1004403881369075724) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 1062942981286101034) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 17043571204103) (lf 3342663) (lf 17043571204103) (lf 17043571204103)) (node (lf 12886352044) (lf 113262583201856) (lf 12886352044) (lf 12886352044)) (node (lf 59929625468997) (lf 950356289807319082) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638233288) (lf 8707655929791062081578) (lf 15638233288) (lf 15638233288))) (node (node (lf 12013756563) (lf 3441021) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 112162668904506) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085573265) (lf 1062937482117349384) (lf 123709085573265) (lf 123709085573265)) (lf 1990771)) (node (node (lf 7969822190145161576596) (lf 112160387203096) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389091381) (lf 9297996782744185028662) (lf 8389091381) (lf 8389091381)) (node (lf 794713) (lf 747685508603494414) (lf 794713) (lf 794713)) (lf 16846315707))) (node (node (node (lf 110511187370119) (lf 3178789) (lf 110511187370119) (lf 110511187370119)) (node (lf 10994736881380184383498) (lf 9371783745845017919518) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 15503843527) (lf 1004417075643023374) (lf 15503843527) (lf 15503843527)) (node (lf 1925349) (lf 1044936279357980728) (lf 1925349) (lf 1925349))) (node (node (lf 927828394254614662) (lf 3424597) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133602810945683) (lf 138552290541646) (lf 133602810945683) (lf 133602810945683)) (node (lf 130305886822541) (lf 1071972721200316458) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 9002839868166017318962) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136316053) (lf 100065222246416) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 123158724870216) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 8781587002582412951560) (lf 64327135043605) (lf 64327135043605)) (lf 7852564565)) (node (node (lf 837756402512576650) (lf 138548666662936) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823350956063) (lf 7822284280641524072506) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007699) (lf 792721505279934484) (lf 1007699) (lf 1007699)) (lf 2089087)))) (node (node (node (node (lf 872488965) (lf 17047486656) (lf 872488965) (lf 872488965)) (node (lf 106113677910169) (lf 9371810764144247308312) (lf 106113677910169) (lf 106113677910169)) (node (lf 9371810785588751548574) (lf 122605076635662) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810525) (lf 8560117993903508357140) (lf 1810525) (lf 1810525))) (node (node (lf 10403045515) (lf 3227955) (lf 10403045515) (lf 10403045515)) (node (lf 59926672416781) (lf 100067638165556) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455598217) (lf 104464342835262) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 6789167521225479897124) (lf 15906676933) (lf 15906676933))) (node (node (lf 97316511015049) (lf 3342691) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339638464533) (lf 9297969755648862617644) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191291231262545068174) (lf 1099000916973879352) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1135037413527748780)) (node (node (lf 10671546515) (lf 138548129792016) (lf 10671546515) (lf 10671546515)) (node (lf 4228341811) (lf 9297978767246163886132) (lf 4228341811) (lf 4228341811)) (node (lf 729111) (lf 6272631652368769122316) (lf 729111) (lf 729111)) (lf 8523800631))) (node (node (node (lf 11074183301) (lf 3211529) (lf 11074183301) (lf 11074183301)) (node (lf 1315106070263595045) (lf 112160789856286) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 106115288670369) (lf 1004380791624548364) (lf 106115288670369) (lf 106115288670369)) (node (lf 16980353229) (lf 765703206855852070) (lf 16980353229) (lf 16980353229))) (node (node (lf 95117487743109) (lf 3375425) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907620) (lf 138550679928886) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13758980235) (lf 1044957720103157796) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 8707691955289546227748) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674566190327676371080) (lf 3375481) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 828761849185206420) (lf 139650057355316) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510223437) (lf 8707493781512778776584) (lf 6510223437) (lf 6510223437)) (lf 7449976881)) (node (node (lf 84122774184073) (lf 86871619387416) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816351084699) (lf 7600959377255090946100) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023647) (lf 8707655913298387664908) (lf 2023647) (lf 2023647)) (lf 8523849851))) (node (node (node (lf 11208417415) (lf 3490073) (lf 11208417415) (lf 11208417415)) (node (lf 1324114369164140550) (lf 138549069316126) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 125908377182341) (lf 1004417075508805644) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457315920) (lf 855780696961564720) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 87420906365067) (lf 3293515) (lf 87420906365067) (lf 87420906365067)) (node (lf 105564995944592) (lf 112163608428616) (lf 105564995944592) (lf 105564995944592)) (node (lf 100344237589254090412032012) (lf 950360687853895722) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742795) (lf 8781505956480817807402) (lf 7315742795) (lf 7315742795))) (node (node (lf 5704425491) (lf 3408255) (lf 5704425491) (lf 5704425491)) (node (lf 135802102669491) (lf 138550948364346) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085524113) (lf 7674593206973476683784) (lf 123709085524113) (lf 123709085524113)) (lf 16577896691)) (node (node (lf 1269787) (lf 139648178307096) (lf 1269787) (lf 1269787)) (node (lf 8389140533) (lf 9298059833138968330294) (lf 8389140533) (lf 8389140533)) (node (lf 729113) (lf 855771899660582926) (lf 729113) (lf 729113)) (lf 8389615725))) (node (node (node (lf 110511187435657) (lf 3309861) (lf 110511187435657) (lf 110511187435657)) (node (lf 102266125508746) (lf 9298113863140357341214) (lf 102266125508746) (lf 102266125508746)) (node (lf 1646665) (lf 950352989795991572) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 882809991307231294) (lf 1990891) (lf 1990891))) (node (node (lf 44531361898509) (lf 3359063) (lf 44531361898509) (lf 44531361898509)) (node (lf 837769598330101906) (lf 138553498501216) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 8707800064226900869260) (lf 1004400585250062384) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742797) (lf 8781695115361749106744) (lf 7315742797) (lf 7315742797))) (node (node (lf 954862087250813074) (lf 112159850332176) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543159) (lf 123158993305676) (lf 4362543159) (lf 4362543159)) (node (lf 134705007239381) (lf 6051198665889813790732) (lf 134705007239381) (lf 134705007239381)) (lf 139104664576213)) (node (node (lf 1302559) (lf 8264952076524132401176) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 9298059835337991585850) (lf 69823216672799) (lf 69823216672799)) (node (lf 104576584825608356753915930) (lf 936836693356052500) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884494345342271550))))) (node (node (node (node (node (lf 90119) (lf 17114783983) (lf 90119) (lf 90119)) (node (lf 86441664369572064459407374) (lf 7600878297068635340824) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691405495) (lf 9298086856935755857978) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810587) (lf 6493992585651732906004) (lf 1810587) (lf 1810587))) (node (node (lf 900803498022609028) (lf 3326247) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1417261) (lf 1474612) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 1004410478975811604) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 1098982773421408318) (lf 7852630117) (lf 7852630117))) (node (node (lf 44531361882121) (lf 3490139) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482805) (lf 102266124582956) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 1004417077924724784) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824868412175078228012) (lf 8707908152260916215888) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1677910035) (lf 139647641436176) (lf 1677910035) (lf 1677910035)) (node (lf 11511056563710617616408) (lf 123159530176596) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 134705007206597) (lf 747685508469276684) (lf 134705007206597) (lf 134705007206597)) (lf 139104664330421))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 106113677861009) (lf 9298077831044803428376) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592313) (lf 1004396184519131144) (lf 4362592313) (lf 4362592313)) (node (lf 6241820749) (lf 765702107344224292) (lf 6241820749) (lf 6241820749))) (node (node (lf 7453250302387237781643) (lf 3178809) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 116560312827956) (lf 97318390292645) (lf 97318390292645)) (node (lf 7969930299079227113608) (lf 129757338665068) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9003074085041038983332) (lf 8781415881189735350308) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 88520417976457) (lf 3285391) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987297813) (lf 7822257251347178405932) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523156041) (lf 1062972121565462608) (lf 44535523156041) (lf 44535523156041)) (lf 13503584176538450182222)) (node (node (lf 6715326495144419672198) (lf 9297969740255699828752) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8254873651) (lf 7600896326860307644468) (lf 8254873651) (lf 8254873651)) (node (lf 974871) (lf 9002749775282748817420) (lf 974871) (lf 974871)) (lf 16577781943))) (node (node (node (lf 1006706695) (lf 3408145) (lf 1006706695) (lf 1006706695)) (node (lf 125906229502117) (lf 139648580960286) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 1004392886252634124) (lf 1613893) (lf 1613893)) (node (lf 1040479) (lf 792727003643379754) (lf 1040479) (lf 1040479))) (node (node (lf 7527046280383705464964) (lf 3522881) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 113262180548666) (lf 1450033) (lf 1450033)) (node (lf 59928820162635) (lf 950352991003951142) (lf 59928820162635) (lf 59928820162635)) (node (lf 860263) (lf 8707908128071660404772) (lf 860263) (lf 860263))) (node (node (lf 3422724115) (lf 3506553) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 113261912113206) (lf 1499191) (lf 1499191)) (node (lf 5436416017) (lf 738678308946083848) (lf 5436416017) (lf 5436416017)) (lf 7315726385)) (node (node (lf 101715094446217) (lf 9371657641756916432920) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004372998013082) (lf 9371864822732938641460) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076798002143725928598) (lf 8707718963693170966540) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114833147))) (node (node (node (lf 13745036271621) (lf 3522845) (lf 13745036271621) (lf 13745036271621)) (node (lf 15436406918) (lf 7822230222052832739358) (lf 15436406918) (lf 15436406918)) (node (lf 1026937276964839556) (lf 122606285078542) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 876645) (lf 828760198708920370) (lf 876645) (lf 876645))) (node (node (lf 113810124955787) (lf 3457357) (lf 113810124955787) (lf 113810124955787)) (node (lf 11289920813158069854226) (lf 139651399532616) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 130305886871749) (lf 1004410480452206634) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 8781505959779352690736) (lf 16846266603) (lf 16846266603))) (node (node (lf 5704687637) (lf 83572547584016) (lf 5704687637) (lf 5704687637)) (node (lf 135802505322663) (lf 116561118134336) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008921229187940496) (lf 7674647250169005228040) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 9224480056519836713138)) (node (node (lf 2080595987) (lf 100065759117336) (lf 2080595987) (lf 2080595987)) (node (lf 1024053) (lf 9371873831031705026614) (lf 1024053) (lf 1024053)) (node (lf 15101272217) (lf 8781388847497343172622) (lf 15101272217) (lf 15101272217)) (lf 16980599029)))) (node (node (node (node (lf 1138821) (lf 17114833089) (lf 1138821) (lf 1138821)) (node (lf 87421577519247) (lf 7527109335172172431384) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200686117047) (lf 9371846814931498893376) (lf 140200686117047) (lf 140200686117047)) (node (lf 1728715) (lf 9002758786880050085908) (lf 1728715) (lf 1728715))) (node (node (lf 2885804043) (lf 3260715) (lf 2885804043) (lf 2885804043)) (node (lf 3020251173) (lf 1638472) (lf 3020251173) (lf 3020251173)) (node (lf 99135754527527676485877768) (lf 122606553661476) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 1062963872007028816) (lf 7852564517) (lf 7852564517))) (node (node (lf 10035389090457605750792) (lf 3440993) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3557187605) (lf 113261241024556) (lf 3557187605) (lf 3557187605)) (node (lf 100949364644899552838074382) (lf 1099000916437008432) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104127590605)) (node (node (lf 2080563219) (lf 102264245534736) (lf 2080563219) (lf 2080563219)) (node (lf 106115288703129) (lf 139653010145376) (lf 106115288703129) (lf 106115288703129)) (node (lf 9003002018649834406084) (lf 828750301762093068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1135041812513849524))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 864779649745617040) (lf 9298167903037351002136) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1441187619047669808) (lf 950373879711924232) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 761933) (lf 855774099891798052) (lf 761933) (lf 761933))) (node (node (lf 3020038157) (lf 3178813) (lf 3020038157) (lf 3020038157)) (node (lf 130303739125925) (lf 102266795671606) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 950352990869733412) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 8560081973902582349860) (lf 7449927719) (lf 7449927719))) (node (node (lf 114909770817677) (lf 3457393) (lf 114909770817677) (lf 114909770817677)) (node (lf 99517816152213) (lf 105565196386356) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412361) (lf 1071984269629177960) (lf 53331750412361) (lf 53331750412361)) (lf 139654017663206)) (node (node (lf 10330428896601853558792) (lf 7527109330774125920272) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 67624193450027) (lf 9371783757939645825076) (lf 67624193450027) (lf 67624193450027)) (node (lf 1777863) (lf 9002776796880513089548) (lf 1777863) (lf 1777863)) (lf 7852597305))) (node (node (node (lf 9597689991) (lf 3391763) (lf 9597689991) (lf 9597689991)) (node (lf 125355869642884) (lf 98966650126366) (lf 125355869642884) (lf 125355869642884)) (node (lf 11953940565911115702276) (lf 950356287794053132) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 2089183) (lf 882798996190953514) (lf 2089183) (lf 2089183))) (node (node (lf 1171471) (lf 3260741) (lf 1171471) (lf 1171471)) (node (lf 1369129474381414416) (lf 139650460008506) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 44535388872717) (lf 1004417077253636134) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 7231916403891613597738) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10403094675) (lf 3277179) (lf 10403094675) (lf 10403094675)) (node (lf 65424767508519) (lf 139650191573046) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912858316945) (lf 855771899257929736) (lf 114912858316945) (lf 114912858316945)) (lf 1657385143260282928)) (node (node (lf 119309428072601) (lf 102264782405656) (lf 119309428072601) (lf 119309428072601)) (node (lf 532539) (lf 7527109351664846848054) (lf 532539) (lf 532539)) (node (lf 729173) (lf 720657313769357326) (lf 729173) (lf 729173)) (lf 17114816755))) (node (node (node (lf 9740205143286557491204) (lf 3473695) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1342104577746755594) (lf 6863008537417445982238) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 13893181639) (lf 1004399483456716814) (lf 13893181639) (lf 13893181639)) (node (lf 942187) (lf 855785095008075832) (lf 942187) (lf 942187))) (node (node (lf 927820697673220230) (lf 3490127) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133602945179827) (lf 138552156323916) (lf 133602945179827) (lf 133602945179827)) (node (lf 130306155323533) (lf 1044957720505810986) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 8707800048277673082928) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283283) (lf 9371657637358869921808) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 112163608428616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990867) (lf 9002893888271801679880) (lf 1990867) (lf 1990867)) (lf 8389566565)) (node (node (lf 12550660251) (lf 112160387203096) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956091) (lf 7379562422871689527354) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007709) (lf 738678309751390228) (lf 1007709) (lf 1007709)) (lf 16980484317)))) (node (node (node (node (lf 1204363) (lf 17047716032) (lf 1204363) (lf 1204363)) (node (lf 8191210140627843072142) (lf 9371783742546483036184) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551866527) (lf 8265060189303468556360) (lf 140200551866527) (lf 140200551866527)) (node (lf 1663131) (lf 6789203541226405904404) (lf 1663131) (lf 1663131))) (node (node (lf 10403029131) (lf 3309873) (lf 10403029131) (lf 10403029131)) (node (lf 26941055082509) (lf 1835104) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035271) (lf 101165807853624) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 1071986464424575084) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316511015053) (lf 3539297) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825639461) (lf 6862999537914772619308) (lf 3825639461) (lf 3825639461)) (node (lf 131405532717199) (lf 1004410481391730744) (lf 131405532717199) (lf 131405532717199)) (lf 1135037413930598572)) (node (node (lf 10671562903) (lf 113259361976336) (lf 10671562903) (lf 10671562903)) (node (lf 105565532897432) (lf 7527091336166825705524) (lf 105565532897432) (lf 105565532897432)) (node (lf 9003002017000365523092) (lf 1044923083876270092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023543))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 1008911880453030032) (lf 100066161770526) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115691323553) (lf 1062972116733624328) (lf 106115691323553) (lf 106115691323553)) (node (lf 16980386013) (lf 1062939682751217700) (lf 16980386013) (lf 16980386013))) (node (node (lf 95117487743115) (lf 3244351) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577741) (lf 113261912113206) (lf 130304007577741) (lf 130304007577741)) (node (lf 12175328513094859710474) (lf 1004400584444756004) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 15638257831) (lf 6789203550022498926628) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844559497) (lf 3277173) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702591025317) (lf 116560312827956) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750412305) (lf 720652915320127496) (lf 53331750412305) (lf 53331750412305)) (lf 1144045712696983758)) (node (node (lf 10330573028832560988168) (lf 7600977371862391160848) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001528610995) (lf 7822284277342989189172) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023635) (lf 7231916387398939181068) (lf 2023635) (lf 2023635)) (lf 1693418338057388088))) (node (node (node (lf 10134610055) (lf 3408153) (lf 10134610055) (lf 10134610055)) (node (lf 161631833481222) (lf 112160789856286) (lf 161631833481222) (lf 161631833481222)) (node (lf 117111478853765) (lf 950363984375562252) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 1071950180540858410) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 43432789811215) (lf 3408201) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879678096) (lf 116561118134336) (lf 11879678096) (lf 11879678096)) (node (lf 59928551661581) (lf 1004399485335765034) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 8781442906086034505770) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 113262180548666) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085556937) (lf 6493992579054663139336) (lf 123709085556937) (lf 123709085556937)) (lf 7852679219)) (node (node (lf 7969822186296669536392) (lf 116558433779736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 483373) (lf 7379562420672666271798) (lf 483373) (lf 483373)) (node (lf 6510288921) (lf 765699907113009166) (lf 6510288921) (lf 6510288921)) (lf 16846250171))) (node (node (node (lf 84122371432581) (lf 3195173) (lf 84122371432581) (lf 84122371432581)) (node (lf 1342130966965346314) (lf 7527172388865490616350) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 13893165191) (lf 1062972117136277518) (lf 13893165191) (lf 13893165191)) (node (lf 1990885) (lf 1062950677867495480) (lf 1990885) (lf 1990885))) (node (node (lf 1187857) (lf 3473749) (lf 1187857) (lf 1187857)) (node (lf 102816619585683) (lf 139651802185806) (lf 102816619585683) (lf 102816619585683)) (node (lf 130306960629901) (lf 1071979318270083114) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023324234301610) (lf 8560226100085774745656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283269) (lf 102264245534736) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813337) (lf 138551887888456) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726248130400632900) (lf 9002947931467330224136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852433461)) (node (node (lf 172045) (lf 139648178307096) (lf 172045) (lf 172045)) (node (lf 34638576148511) (lf 9298023806540972556346) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007691) (lf 801728704534691860) (lf 1007691) (lf 1007691)) (lf 14093884496544902529118)))) (node (node (node (node (lf 1409359877) (lf 16913268928) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954585) (lf 7600959361861928157208) (lf 123705863954585) (lf 123705863954585)) (node (lf 1144019871287689374) (lf 116009886015530) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6510321749) (lf 8707691946493453205524) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476787339) (lf 3309875) (lf 11476787339) (lf 11476787339)) (node (lf 3020201997) (lf 102266661453876) (lf 3020201997) (lf 3020201997)) (node (lf 128107668906181) (lf 122608298491966) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 7010528450110397169700) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059465) (lf 3178861) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864357) (lf 9371756731943835041836) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092566125297806) (lf 1062972120357503038) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1957999)) (node (node (lf 12282159251) (lf 139647641436176) (lf 12282159251) (lf 12282159251)) (node (lf 4228341803) (lf 9371765743541136310324) (lf 4228341803) (lf 4228341803)) (node (lf 680007) (lf 6493992581253686394892) (lf 680007) (lf 680007)) (lf 17114783987))) (node (node (node (lf 13221666949) (lf 3293449) (lf 13221666949) (lf 13221666949)) (node (lf 1315106069726666756) (lf 113260301500446) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12953526449) (lf 1004384090159480844) (lf 12953526449) (lf 12953526449)) (node (lf 1135030266232471756) (lf 828753601639153702) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 112709673787525) (lf 3408193) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707655931444491223180) (lf 139650191573046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772278987) (lf 1062965521542905892) (lf 15772278987) (lf 15772278987)) (node (lf 16577781927) (lf 9002839860469435924516) (lf 16577781927) (lf 16577781927))) (node (node (lf 7674638247921714299016) (lf 3408249) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1098979476296319140) (lf 102266795671606) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53331750395921) (lf 720654014831771656) (lf 53331750395921) (lf 53331750395921)) (lf 7449944145)) (node (node (lf 101715094462613) (lf 6641539518842936737816) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001260109995) (lf 9298059832039456702516) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826967) (lf 8781442889593360089100) (lf 1826967) (lf 1826967)) (lf 8389615675))) (node (node (node (lf 13356032135) (lf 3522841) (lf 13356032135) (lf 13356032135)) (node (lf 1324114369164140550) (lf 139648580960286) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1026937276964864197) (lf 1044957718492545036) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15101272225) (lf 1044931881311469616) (lf 15101272225) (lf 15101272225))) (node (node (lf 113809185431691) (lf 3342667) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466419) (lf 113263120072776) (lf 1466419) (lf 1466419)) (node (lf 100344827885064449117683724) (lf 1004403883382341674) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315742763) (lf 8707908131370195288106) (lf 7315742763) (lf 7315742763))) (node (node (lf 3556974613) (lf 3441023) (lf 3556974613) (lf 3556974613)) (node (lf 105015642841255) (lf 139650460008506) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008921229322191048) (lf 6494019600652427411464) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16846332147)) (node (node (lf 253979) (lf 94568200896536) (lf 253979) (lf 253979)) (node (lf 532525) (lf 9371846809433940754486) (lf 532525) (lf 532525)) (node (lf 15101272277) (lf 936836692953399310) (lf 15101272277) (lf 15101272277)) (lf 8389566573))) (node (node (node (lf 684626317392527492) (lf 3326245) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128655344107691) (lf 9298167906335885885470) (lf 128655344107691) (lf 128655344107691)) (node (lf 40136939708425) (lf 1004396185324437524) (lf 40136939708425) (lf 40136939708425)) (node (lf 133056612319460) (lf 936853186835775550) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 26939175854089) (lf 3408215) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089973376620331187) (lf 139653010145376) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 8707854109071898132620) (lf 1004403883784994864) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 9003074058645175894072) (lf 8389501005) (lf 8389501005))) (node (node (lf 7822230218758660702340) (lf 113259361976336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825655833) (lf 138552156323916) (lf 3825655833) (lf 3825655833)) (node (lf 121510599237781) (lf 6272559594774731063308) (lf 121510599237781) (lf 121510599237781)) (lf 139104664576181)) (node (node (lf 10551960965571011592206) (lf 9297969744653746339864) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11732417495893935570974) (lf 9371846811632964010042) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1827037) (lf 1044923084413141012) (lf 1827037) (lf 1827037)) (lf 115457101795695841518534718))))))
set_option maxRecDepth 524288 in
private def p32508 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb941a48d511ad610ec5464fd39fa63e2a7f3c5730aea3f962338d6c9fc7017c2e34fe19ae21bc43588fc09fbf249c49b4fdd9f560faa7ecc94b115d3f4e01c8fc905723f3e7ee8d7310a63f3a7e8c4c501893f264298d63049e1a6434f8d710e8e35ca7c2c05904cd3dc64a688928d0f1a8c343824d049e0cec7c246878d46214c3438fd09247004c1344687857234ec343833b1f111a1e543829d860e1a1c1cd829d1ee2094400889231aee3f4c7c682af1ace0e8c6b04923860e3dc4128803d12453dc614e82870d0e1a7c3518f711aee35841d1831b1fb2359a14ec30710a6358c126824b0d3e00e46b9829d1f913f666b4839b060e0e7c6b5835705fe0bf43b081511aee248e1928d44906720cc4914fd7929622027b8cfd31f923f5c6bb4687860e214c6b18687050e0934125869f007235cc14ec29d1a751a1e18386870d3e094401e8d45064a0c3c6bb8d670ec21fac3c64687860e3f6c6b68d731fa635dc3438fd91f923f5c6b08fdd04a2006c01c803d1a76351404684d71ee23e8413a4fdd9ae6214c6b186990e8e35c27edc0410d4a09423bcc687004e135c22787790e0d3f266b983071efe092c6b680391f9234ea7eccfd31aee35cc18386d70dbe35847eb8f3104953f5e6b98307055a34ec1928d45007a09443528d6d09fa3f5626b8a909fa7214c3518fd19ae63f3e6b187471e2a35c47e6c6b10d993f2e3f587149f9313f426b8b0c910b20ac442491d8ce220cc48e4fc7838a35427e2c05b0a321aec23d4fc38dbe09c27e0c8090e5d3efe38a86e98dce1ba430d428d850e214c1468d629f7b19fc00c82610cfe00643d381a506e13eee00b827906053ee6351876104a600441804fb78ec21e32146c28d04e234ec36f82b91ae50a36046828d04dd3ed64418fb3929a222a281cfb1049e19cc33a85029f63003400782670cf20a027c7c27f04fa19d47c74faf8d6e1b327d6cd731ac23e9637582809f27051c1714f8f801e093a429cf8f10a635dc3518f931f493eae7d088ae9f5300e41274fa79132252c4534f9d88720b527cbc0410d4a118a7c1c0410d4a1192411c8231102096249acf9d1aa1214e7c789351ad23e0c7cb482f905e214a7d2cf85049d3e0e7c78f931a8a1a647c1824e9f4719e43664fa1929622227cfc6eb0e313e7609082d89f371a7c1274f999106226e4a6889a9f2700f47c789351ad23e4c19d8d77049e1a647cbc7af1ae13e4e01e8f8f04953e460968d508a07099c009828089fb140c30184fc9f1f0acc69d8f8f1f2235b43528f9304a13e56106822e9f270ad46b982b31a760a9c6b0808d050e3e4c7c448439212210a7c9c3070dbe0cd4197833b1ad2359c6bb83a30fbe1d5c13a8889111a208c41588af113a0fac1be82e49f230acc69d82a71ac2023415a8d730dbe0a1c34484d71f223e4c6b383a304ea2224411891f0e0e07dc3ef8d45067635da7c9c32f1f113e461598d3b004e0ad46b984d70d120a9c6b08f8f011a1b7c14382510cee1a8c6bb87df0e0e247c4908823105622244668275089e0e6c1d185751ace3dcc6a24f8f807a3e227c6c761060524d67c389349f1734ec7c4c1f71a893e1e01e8f859a8a3e0e01c8f8183ee34ea49acf7f1ada092c1278307066a0ca419b86750d021a7c6a28d671aee35cc0a385750eae1f7c3bd893510462264174839b074609fc6b04f7f80821a941274f7d85b23dee21b8d509ef324ec43c4f778d1600a41214f758dea02941414f7382a20c0a7b8c8cb02ce113a7b7c09f1edb1bc4140471d8c66177c331471b8e3619d438e4f6b8096096a7b4c8451ecf256c43440f38b5221b44a1890081e303c400980f29ecb1d841988790936b35641908d44936726d42a3853b136526d67b289b30a5626d27b2c5410a72304a4dbc37d070a27324d9c9b70a6226ca7b1c0491ec31ab412d4d6f805a113c2258d6f090615d46a24d6f9aee120c6b74f5f814a186a7aec7610d2a1e2a7adc09f0dd60a127acc6bd0dca1cda46dc7990f6e20de21789411286230241ac6c9147506d64a28947106a20dc46d885d091e16940da4f579262236a36ac64b0bca157433146d38daa19cc3694f558c9615b42ef85c69ea7026415480c2893f127c24a85c69a0b1bc43984d039a0a340c2e34c5798ae31642e34f5187660c1433e82849df71bcc1404ee39dc61d2c3a48efa9dc73b8c3a28ee49e9f193c2108cb89e9b0f247a5c7d70faa19fa7a4cf2f043212be0f68018895312bc2d784a88ddf163435084668ddb1bbc376861a9e8f17a40ec4f45921a3d0e4a988f291eb07ec47a8865928621927a0c62503f6195c79fc86312a6243279ec64f0b8e200430d48ef906e23ba79dc64d08de12e42a5851c8a43192c2a8846f0a413ce63e687f28e6b1bc414247338e6a19e43994f3790d2256c42a4f358c9207a43e1820307871fe40edc871122a258a0e8c1db0b6607421e0c3c30c320f02799c24f1e63003c1404f2f833a07ac10c4f2d8d2a1b2a795c7090e1e19fa794c2cd0a8202c40864f278c92077c78f4f258e161c4433f4f2383de084a170c2e106a53c862ee837f0f693c7e1f88f169e3b0e440ea4f1b8c86172c30f86589e33084c0f581789e2f064c1004f159aea35cc39e8d629e27190c2a485d70cb93c462eb86548137025c04d861a9e1f0e7c1384f0d82a20c02785c0370189) (ReplayFast.packedGroup 6 0xa3c1508d3b1ac235cc04c86eb200922661468d59065a35dc347832b1a8a00a41838153048621d44a5888111123f6480c8899060a0d1c1ab83591ad6357412f8d6105523f4604c827c84bf0e7c138826f0cd6001c12f4899851a356434783070052090c43c893b1242005c0088d51025a3d4c06180c51ac20adc80e44f38022005c1468d590d1e00a41218879127624846178c330ae615d46b684f31ac2226434e8d731aa21f7c36f812d1fa21c1a279c2a9200a3dd433a86f308ce13cc30d48998aea35b42b98011051a35643478467113240762628d730fbe406e36f8706a0330cac7c550178d6619fa802c2a905053f660a98307065635141968d7705de0a346ac868f0052090c43d8927126e1a1c21f839705ea1d943aa867d0cee30bc6198fd90ef615cc2ba8d6d1f0200ec23284670bd213cc256809b1fd711cc00c4fd98fb61f7c6b9871703ee0adc69d46878cf619dc36641cb8aea11320a9cd630d0e405c1ac81cb04c60e6c1ac828d1ab20034009801500b20c046a08307065a35dc0a9887510ee21e44a5894d1276222444988b11fb23584047900a9fb30a346ac8295076635ac2148fd9059e35cc07b80fb1a760ac406141cb87360d646178c330cf60bec3b1876105e609ac6bb800d00be017402c85c71a82072c6b083b3200a3faa0e5c28d1ab21a3c144808f04de223449d8879047a0c9c6a281cb02f1405e3438359202e19ec132501786b20c1400a8262a02719e433e826b002a0c12808cd751ad63c3e3718f0e9fd3004c00b826b0cf60c12343cd630d0e252c43a8152950b05440c04153851a356414a87791aee0cb40a98d730d1608f411f89b5003600b40a890131ad9054e3b08153065a0a346ac8c2f18661a6c413823b047e26d434886851e1a35b46b8835d007e163424f8464904f1a6c1468d59003600b401480251ada351469d858d10bd1de6347832304791a1e6ae8d63051a35643bc8827060e0cac1968d45052a2a147f48d61201a0e7c6b586871aea3fee35786e31ff51a1e21a86869fd33fa4378900f8dd63c527f4cf8101320a12542c28d1ab2358c14a8d45005208ec43c893b116235dc4448d5d185e0e6c7ec900d1ae6358437583b31fd235ac34e84291ada0fac2ba81f70fb634ec1588a848ef322d44448881068e1de41ab82570d5219ac3578d6b000e012c6ba8d411fce09cc6b086f1013e0a141cd842908021fd43974fe7851a0a546ac48279aba358c1468d59104e0bf418087611aee0a541468d59073640346b083b31ad610a41918fe6a01b2224440827104de19ac003825a9fd30e6c1d98d6b08520fac0fb87db0e2e0ac469d4fd987363f0c6b083b31ad610a43ef83ea904f22246b1828d1ab2005c00881511a8a00a44138fe905fe19dc33e87550ec235dc3478327048221e443d893b124e248449b900d201e0a0c1468d59064e1a3c8088d730fbe3f64383501185623e02807c28d1ab200a4193868f048221ec4938937111235841388273011a34ec58182bd11320f643bd500d851a35641438289050635827f4c28d1ab20a541cd828d04e235841d98d6b136a3fa2413c28d1ab205446a280290022005c44488811aba358c333866b04b6001c413839b201635841d98d6b136a0a54214824110ee21e44a6893b112622c416783eb01ee07dc69d86fb01860ac46b9500b851209ba413c28d1ab205446a282ff0ec235dc1938a868ef30d1c1ac82591ab909b60468d6b04da0e7c137426d90ea0a346ac802504da08ea0a9c32d06b6054c180426d84da35744458827110621d41468d59004a1de46b54d678d2e0e441cc835b06ba072c368c49f0b8e1ad43684779860e0a346ac87791aee08fc3328259068e0d446b387611e1a26d2804c5e10b8d1de614683231ab109b643a826d051a356401280a9201235c435b900b1ace4034808900f1ada1de46b9891f8d261b323bcc28d1ab2009448f88cb0dbe135c3bc844b1aee11f4796500f851a403c1615015807e404e2c68180a01f1adc1468d59201e35dc18f8d6906b20992807c697060e403a808c307051a3564340868b0d1e35cc6bb900f8ec23c943c6500d8d6e0a348068d58a01740246b886b710ea0a346ac80252016403612186810d99402e146830d1ab1402643a828d1ab20094803c685047d09a602f82688ddf00fc3775005860e0a346ac89b5061a0c8c6b38d7706b21d8478650038dca1c5a800c1f303e200627ffc05904d53ff60a881789ff72204444825b000e09ca7fcc88d110a3daa410c82100153fde2128d51041a202420f4ff59f4a35ca7f9c1f107893fc6440894b11220b3a412c82500153fbe3b08d769fdb1a7c38b4feb9ad63fa62148fe7965e11046a84fcf841a35427c3cd7301323e9249cc93b124122662b985751ada217e27a846690a717842c944f189e2139c30d428d9f0e0a3241cc94b113120be0db882b9072217a146c28d1f9d1a1e404841a853b20bc49c428d90a635144158d690d0e35dc14e869f049e094415783291ac2359c1d18757028e0ba4146889d127622327ecc77b098a3f9a7e9c3eb1fb22262429c82b1ad20cd412886990d3e214c6b84fc99f8e0e62429cd7310a61d1c6b1482b9f0e20aa542ca850e3618e42cb482b8d0e35dc7e7869f10a6358c216829d1f9209441578d611fa60cbc6b3875707460a34446882b113a)) (q (ReplayFast.packedGroup 6 0xe4224ac35f060a3d4433d892287231f7c0a8828d1ab21a2c01281451ad20c5c121887d1212234443d8927126e21e449d892110ea252c4408c2f186605ec2b98b190ef635b43d787550cde19b42c18d71060a1c1c34b8347098a118c24a82591aba0d841b185c686b70a346ac868b001e00fc6b684d70e0e1b5c142432782a20a1c1558d73055234ec0e2828d1ab21a2c01281451ad20c5c121887b124e24dc1818f8d0cfa1d546bb87df0ef615cc0bf800f050907161468d590d1600940a28d69062e090c43e890911a221e449d88b107360ecc6b5842707d61f7c0fb8d771a8a0ccc0a8817902fa00fc58e4153813e0a020a2c153087e05141ac8d5d06ae35ac19382f906ba0d6c175834702a60a346ac81c50722358427982871fde0a847c38d3a89e70e446b0828d136a351458183dd85523e021c8c28d1ab2351401489b5185e30cc1478fc7129621d412188990d1e35c41c88d76838b05141ac8d5d06ae35ac1a38153038a0f7414382ab056e358469d8fc7129609b21eec1c5064e0a346ac8c2f18660f746b68d671ac20a3c6198c2f02a60c9c0e283dd1ada359c6b0814506b235741ab8d6b068e3f1c4a5887517420a346ac80251a7613d42794d678d3a0ef41df86eb09e21c625d0c327028a0bac6178c331132359c6b843dd838a05141ac8d5d06ae35ac19382f905d60d1c1468d59088e1a4401683dd1ac20a3c5d0887512963f1e440888904bd2e861468d59048622641918d711aee1a4c5d043dd828a071419382eb02a630bc61983bd077e0f747f78d3b05f613ca1eec6eb051a35646178c3305022c0c58480a506460f7430d8d770fe22c42368c6d90e0d07161468d59028a0d1c6b982a11f8e21d44a5888906b235741ab8d6b1102097c6b08327077e0bac17b86d11a7621f448488d1038a0a346ac80251ae61a2c2b98b191ada16342c48d770fe60c8c3ef8b3a9f8f0a346ac8145064e0bdc1758fc7004a1b4469d4fc7851a3564150868b028a0c9c17c82eb185e30cc1218899064635c46bb86951ace2e863c886cd0da6161435a84a6963b35b42b98b1989ae113a368c0371f8e05e2279c03709e50e4634a86d0828b0a346ac8ba11ae60a841468d59072234ec0128ba11ae605148038d770d1e3f243ef824310f6249c49b81f7038a35142b9832b1e1a1d543bd4391974235cc1468d59028a401c6bb868f064e0e6c0a98b1d055235847e4839116313f3e00688af9f9e03aa1c8cba11ae6054c58e82a91ac21b7c0a290071aee1f7c7e4828d1ab20c9c1cd8003005209d46a288890656252c45783eb084a0e4258ecba11ae605148038d77051a356480c801b005a00a46b68d4506563c3433b87651f921f7c58e87f30c7a18ec2335019828a3f245d08d73051a35640a290071aee1a3c193839b02a6090c43c893b11621f7c1f584251aa204b416e4b198dbe2c641214ba99f4221d25d0c28d1ab205148038d770d1e0c9c1cd815317522e840f983bd03de35847e4828f2032090c43a894b111209bc046808f1a76350415b81170186406e00680eaa0330a346ac801b005a00946b68d3b09ea0adc0655007865a35be3b0830097530514193839b02a60a346ac86e70eca0efc3e683011ac20c1c195832d051e35146bb80290d1e090c43a887d1296242444488d11ade0adc69d8ba904dd35be1468d591aee1a3c38b871b0d3a1a4c2628d6d1ade35c25d0cc2f18662e8426284f105f635b469d8fef051a35640168691028a3f240e282430ae621f42279005921223427f7c28d053e35625d4c089011a35841558fa4838b07dc6a28d51065607140be4ba1864e0e6c0a98ba9050e0aac15b8d611a7602345d0826e9f930a346ac830706463fbc1804fad8fb61c547bbc6731f812e861468d59004a223449d8879113235c47bb8307065a2e827bbc1450d0e0c025d4cc2f18662ea43758281014a186c3f7871a9ea73f5c43a4ba9864e054c1e3843105a92e866bb868f04852c6643a894b111209c244cc28d200e3562279cf910199051600b84f30289208e17d80ca89e70a1c1468d59051e0a847d642fb89d213dc30d414582a23514008801702a605146b981f71aa234ec09682b7018505160a8828d136a3514008801702a635643458f7710f224ec49081451aee1f7c0fb8d5109e634ea0a2c151051a26d46a2832705f60bc40a28011002e054c41181a90729208e1468d591eee21ec493885110f224ec490868b005205a42b981f70f1e354469d87db09e704b47a980c51ac2131480d432782a610fc0a9828d1ab2226441182ff0ec235dc17e81511a8a0c9c802868f0052090c43d892710a205540a2839303ee06a469d84f302d1208e1ac8d5d06ba0d6c1a390051132054c1468d59185e30cc58c8d770ec23e340a88d45136a00a480c88231ae210fc3684823851a356434286ad1046090a368c3990f1a1e4431d86d096330d5c6b5835d06b6401444c81532042408c6b8828d1ab20c8c5d48ba116320e7c6b082a91a7607dc7e48d4497530a346ac83230ed230bc61983cf1aa21b4c1cc849f0bd207146b685951a8a15d45d45023851a35641ac8d5d068e401435687791047208c43a5021887e054a80fc151203b00dc0bc46d18bc61b442c85019851a35643408695048635c443a86ad104540161468d591fb2054a44cc153051a356444c8fd9853e) (ReplayFast.packedGroup 6 0x358c0dd8d6b08560e6c1468d5905120c7c16c887510ee252c4a68889116a4034449826f04e235741678089011e1b5c35e80f71a820164397826b01d61fd41a381fd08090c7e0668d63051a3564144839b1aea1b8c138888d127621e416cc1451ad20a346ac8317104d06ee1cd81451ad20a346ac80cd1ac60ecc1db83b51ac20a2418b882710ea252c44481bb1aea09b63718270837705146b4828d1ab20c5c0668d631ac20a24216882710f224ec45883eb0fb621d44a58889185e30cc13686d70dbe35cc7d681bb05f60aea136c0cd1ac60a346ac8d61051209c20ddc6d70dbe35cc7bb8716819b05146b4828d1ab20c5c1468d59063e34ec01280cd037609b41cd83b31fde358411d808d10ea21e44a5893b1112210413a86d70dbe1b8c6b98d7505b2131405a80f71ef90b667bb871884db09b441388751296220424a82d91ac1125606681bb04fa09fc00b809f0cfa0c1424a8d41068e3574265c04b04ad0b66066843904da209c43a894b11120a346ac81bb05b235440908d411116160c6ae8d7506be404c40486bd0e5d0f76051861a863f0c7c13681bb063e3f446b083dd022e03340dd8f7c87bb0f746b9831f038a209c43a894b111203340dd828d1ab230cc6a0808f111635741af866f0b0635d435e826b0e62005402f83050a3a19dc274871887bb0c7c0e2882710ea252c44486df07ba022413943dd8376132c06683dd0dbe0c7c0e28f89104d132e36f828d1ab21a2c18f81c5104e21e449d892110ea252c44480cd037613143838439126a350404783d904e90c7e06681bb028a35a41468d5907360ecc6b08317051e209c43a894b11120c7c6b986df04ea023c6a081171ef90f761ee8d40863f30cc61780cd076e0ed417d81bb063d0f7608b8fcf018d0c7e7c880c8819b0c7c1468d59051e358418f8fef1a7606ec1468d5901320a847fa40c98192003c06643919172249c447431f863e35ac0dd81451ad2109c584435b8dd609fa18fc4431aa109b61468fd91ab107e645388ab1296249c440887b04b2095c3328001048107160a28d69051a356418e831f1a8a2e846bb41bb838a0a1c0a28d69051a35646178c33062e09b46b082ab055235cc69d868b004a090c43c893b124207e46ba86d906b635dc3ef87390e0e35c426284d71ada1a5c1ee839b03ee35446a28151007e06ec1c884d902ea132a26cc697093e117c23185e3007e075a1eec28d1ab209b46b082ab1ae61a2c0fc8d75050e05146b48317055234ec012824310f224ec490835b1aee1f7c39c8d710db21c1c26b8d6d0d2e131445881c5185e30cc1ee83eb1a8a109c0a8803f1ad635441c88463076606ec0ba849f09971d8c181435b828a35a41368d61055234ec1ad842703ee35ac6a283b317410d6e0a28d6904da35841468d59062e0aa469d81f71aa235142218333165d07e60a28d6904da35841468d59050e0c5c1558d730d160aa469d8025048621e449d88b1058e1bc40fc84cb1aee1d841ad83b31ad6109c49b87db03ee35446a2844306661bfc5d984fd0d421e32265c28d1ab205146b483170d1600941218879127622c449087df0e0e1364265871f028a35a41468d59062e30c46168c331f0e35ac21383eb03ca0e8449541f984da3584378871f028a35a41468d59050e0c5c1558d730d160aa469d8025048621e449d88b1058e30c46168c330db61b747c38d6b084e1bec6bb87df07d607940fc892b8f5e17f4482895312561d4237dc28704da35841558d73055234ec0a28d69051a356418b868b004a090c43c893b11621bec49b435b8ec209b46b082851f760ccc1ad4f878de20ecc40482850e5e1ccc04f80a50d76147249bc761028a35a41468d59062e0a1c1f581f70736351414283331f7509b60a2826d126e35727bdc6e5058524de1438d69051a356418b882710ea252c4448f87111635047bd8273011a24dc69d4f7b851a35646b48287062e209c43a894b201a0e6c4408f870cd61b8c12c8d75068e20247bd841a84db05146b4828d1ab20c5c0e281a9050e209c43a88771296253444488a904da3e2e7c58265002a016433d86bd060a35046ba839b011e1b8c13b45838dc62c72136c1451ad20a346ac8317068e0d7c1c384271ad5071614381c51ac2160c6ae826d00b23e2e0a28d69051a356418b882710ea252c444826704c61af41af90108eab1adc7c2426d9a8207146b0808f0b06357414381451ad20a346ac831704da209c43a894b111209cc3718d750d7a1d52413c28d104e3562136c287051a35646b5839f04de2234444893b129621e4136823d1a761a2c15b8d728b0707146b08287028a35a41468d591f0e160c6a083171117012c445825b0cca19ac11e8f8997522c72445c8811106252c4a68875111608f43338b1c9f0f0a346ac82871ad60d3418b8fc7129621d4413c23d0ef208ec3458d77104e35ca7c0ca89150e0bac54545839ef6160c6a84f5181d6015c2e34d6790f60fac459c92711652e860a883331f192c760478272936b10dc16d4937822e248e21c82da91330d3412f475586be0992337c6d704ea0e7c6b5835f2025160e0908f9489e718cc2c941c5855234ec0e28f888723131426b8fe486b70aa47c5432780be099a0e2c1451ad20a346ac8287055635cc34582a91a76009418b8243038a21e449d8921064e0ccc6bb87df06b6))) (q (q (ReplayFast.packedGroup 6 0x19be175866e918b190c462458f88aa163a429c56d0c761e1c429505d917a10ba808c5d120213ffe2b6863b1ffd416e0cb8651043608440ec81d501ba05ac81848c5918a403a822c7bf0f32411a337c38b0cdd25468228950a08f0fec1e1c647078521962ee904690b318bc058885910ca07ea82cc5dd0c6215a40b087710af6415e81987b4a07715a40b0903aa0ab05dc0b78018a0a719440d181ef043141462e185c106d9413e31d87f2a09b02c40fd504b8972186a824c6170a01209e2ea8f1b0eee209a805c6430c461ef480548f38c5223ca823c1b3051a1ed2822c953127d0dae16b844486d30da42e2836a91e71ef43cc85690b9e1dc44794fe99fd21ec21e1c3c30401410e0cd90418bc6075281fc6050c0e0f1281ec56920771dc42bd45938ada1e1c2c949378ca224da37dc2010df610ba81cc51301e1358630385ff1ac140de20a8d3aa06b01f47a348f38af623cc47c8953122a24fc4ae89570f621fdc39c87e4a0673d0c49f503180ee01c400c48ad92a622b2450c95b114140be49f87b4a05b350449e48fd92b623f42d4502b8f3e1e8c33f48c5918a10ba814c5fb1859409e2f18592a04b1b2473a5023861a38b2463c8c9118d40864b088ed926223b280cc1610ee22202809c069036d40460b081b29ad319241fe8d6885c31e6c1bc82e0a01f17543128658a01b190c3cd87c307f2402e3fc8d450cb1401e32884171e453ffe0ba85929ff717647fbc6c90f6d19562e985430ca93fd60728f3a9fdf15bc30d4fe98b46123a7f3c5a503613f3e3288fce9fcb19442068fe5009e085a7f2c651081a358c24a81eb003135a63de8d691e2d3f862e985450cad3f662de85c51f9f102479149358c4a24d2279c56d09e53f2649a8189122e0804439c8c910e53f1e31a855b0cc5228e4a188a29f8718942eb893503663f064878fbb928621626b4c1db18591b6e36d895890d335a44344fad8a261cc27cac7d10f9e19fa7c8c03702f2005c0654f8b8ade1f3c3b34f898c9e1f4c20b880a9f0f039428e4f7d8ada18e42c94f778ada164a7b8c4510b1d3cde34987169e2b15b42c74913922a244a6bbc15105f935d642e88569ae73cdc0d94d718342021e23985c6810b021400680869adb0bac1e04d6b85d60f12438c64710e135a64ad890a9ac719442068d618346084a438c6591216256c434895910e135760f680dd042122062e885691101231648989151189222644488f29ab31ef478d8c2d1a8b242c6a0c95b12b134ee175836c986303e40fd4c2f8c8e1e741f987f8985b191c3ce83fd0ff124de20981a31e4524d62eb8658925711bc256492192a6254246bc90d1e35234624888b591e622be4a988d6913315a42e5857b1e8a3c6a444c95312b922062bd81b310f323cc4a9885690e308042d387f890c72454438485d92a6218a413c7b50e3b244c48a89468df721a436dc95b117919be0cd87a506d91366434895b10c113560cb8f22893f192c38e449583da084a215c02d047d101631c84510b210eb61c285dd036d0d8604c8f6c86bf1b0435f85c6864f1bc439742698d8209a218fc5c70d820c9a16cc03701950a364a381c5922a21720ddc09901850516350858d0f29033634a86cc80bf05141af8d5d075a0b6443a894b111222046b481c51ac2017c44c8d6a80bf0d7c6ae83ad05b221d44a5828d019a07146b08ffb1aea2a0c44082bd0dca017c12d86a91f81017e0dd8d41051a03346b1835f075a0714541805f1aba0b6443a894b1ac23fec6ba8ff70576025443b894d11260b3c07b8045115d07160dd831f1a8106ee1af8d5d00be07141d682d910ea252c440828d1ab2222c0258d6104b606ec35786ad1ad63f846ba435f80be0eb416c8875129622241b08d6b06be404c7f483af050a35046b085831aea100e35e8264875f01641314361837635841b08347075a0b6443a894b11123e2a1d6c0cd1fce358a1b1c6eb01320ac41414361819a358c1468d590376358414482d910ea252c44483611e1e35d21b0c495028a35a41468d59019a358c0dd8d6108560a2416c8877129a224c16780f710fa24244688875129622d44448c31185e30b4619871f0d7a13646b9868b0e8e1b7c7e18d7104e60eb41d780030126023c6a08059080a03ac1b0836303fa100c3fa87990e5e1fdc33a895d0d96254c23e849f120a35b42fe84d50895136635e80cd1ac606ec6b081451ad210ac1468d5905120b6443a894b116a1b9439787f5073e100224ac0cd1ac606ec6b0828d1ab20a2416c887512962224044839f201506ee0a28d69019a358c215828d1ab20c7c6a08495013234ec14b80fb05b206ec167449580be033439a900f05090c7e02f80cd013e3d6c39a8f1483773dc443b405f851a35640a28d69062e06ec6b5839b00be35741a68f8080bf0c7c6b084950de205146b4828d1ab203346b1829505b221dc4a68893037635ac21582cf01ee0e6c43a894b116a30cc35e8d050e5e1fd4200834704d60034009805900be350428e80fb0972031469d4495851a35640668d63063e358414a82d9028a35a40dd8d6b08560e6c18b8879127622c41f587db10fa24244688875129622041df83bd185e30cc6ba8f150e821bac6b886930e2a131417d84f11a7635b40128691089611f424a8d5d0d6e1b2a24ac34d0d5e0962202c6b71ffd0c7e0a28d69019a) (ReplayFast.packedGroup 6 0x444e3de91098f324422043c057010d44463de8c2ca21f424430d506b8ed241aa886c3830366442e2d387b4a2131c943fb5107888e13e2882c4f90076119226ec62f10ba23740fd85f909b9440e01b80c2a203417c3bb905685df1e841778766a1ff17dc3fb50fd8bf61fe2063c09b018d43ee7b38d41205340a478b50f98ed23dda3ebc1ef05d6414c1e283c10fae054a87bc7bd21eb1e643fb484f8ad212b42548469088e213c7a18576851b43a4146907ea1e707bc10c50e1802e05e2616c3fd21c230b2878c5a50f5e06da877c7c321db1e643fc50938ed2424a28bc6ed0a2e130a83fc37f20fd43ae237851c897b12f427d50e9831a0dfc0db4f958d863e52873c7711fd31b247f450e58b660862871c69b0e2d43267b390c8833f06940cf50e192c6218c10248f58c62058447a903aa1bf06240ef81fea1bb189432c81df12163d9c0ff44d989b207fa86dcf43121a1962473c4490af2136c47388f6a1b3187c3bb90c4926715e47a1890d0cad22d63138449116a15e2477c5070e9a23bc49948af891622bc26d50d7829e084286ac19d0031434e3cc90d18f7a1fe2867c6ff0e9d43363508462a19740cc2bb47958972146a3c7c7950cee1e3a817c5d10ee218a42bd88811e86169c81745098bf21422864c0cf03fd431e30f8771218b195c7a2857aa187165c7cb834492b718bc0b090110892256a860c69708c542fe39c8506a17b3eec47185dd20ee4042822c5dd02c240ec807c87903613f0e7e187b09e9f1b242484f4191c63d047a784470ed2165a7f2c0410d4a094a7f0c71d0c893f0e2d1848a9e9f1b243dc4f499ece242c3224f4191b2238c364848b0b461eda79ac4b30a0d3c6617583689ae33c547bb817708c5357601f8462963312e428e495b90f215e2420c8291081254e412883c929f00c401a8590929b069402ac0550b8d252e3b481590b29250e01e8594833f067c00c49418bc6357249dc1a31fc924c63218fc2836b176c0da49278ca23d2248dc6431e8124663288f18922b07a482248998c3e2262484c5d52019241e3288f4e920b0fec79a49038c863f82215c69108552406321900e91ff19446b8465d8d122c62101c64904051916321865c8a131914284457b8ad215ea2bbc5690aed196e321865a8ff3191c3fc42078c92081a0ffc64903fd081632482048ff7191c3fd47f78c8e1fda3ffc6470ffd143e322850e8a1b191428645078c8a141a285c6450a1517f648a85fc905324ec4144825929a209243bc94d10ed239e49888e6909324c442445a9928616a2471c943128123564a988d49063254c41848dd92a6238a45dc95b11b9052e4ad814a909b22ec426446d917611b2469c8bb11a512de48484b6907f242441f47c5924e1f1245cc927117122ae49388aa90a3249c4284671929619c2410c94b10411f164a787c48ce3246433848df923619c22fec9070bf9237648185fc91ab24142fe45a9920216a2427c8ff0b5112de46e84b6909b237c25b446d91aa11b20a5c84d029520c6427814a801720c400548299052002a85dc799208f1f0c0f49046a1731ab412e46558c86195285bc1930403192410046578c86195a7b8c5e10c723dc23fec6470ff93c863cd8f209e3f192478f458f8c76163a7e3c64b1f8d42362f4908c892b194424a44d58ca213527b2c6a31ec93ee61988fb8a16b1af468247678ade1d9a0abc57102ad198e32586628b2f15b42cb45918ada16422cac56d0b2942ce04b8f0a8a3b193428e451f8c9a147a28dc64d0a35148e32685229017193c40542178ca2085a108c65104213c8e3288f228427194410942158ca208522abc5e50aad414e20990529f171e7c7c54503854e140a797c6511e5d42c60ca81d28433194410c50af88e2171a856c46f0aa612b2788c5d70c8606dc7e08f10a15712e427f482f905e245a816d02d0f6942a6017807ea14f10646b0458f8ada1e0c2c750a58c9a11bc2e34d5d83aa07640b69030927319446ae45578c9618d42ab8662919b24e4466495783be35a247cc8f912ad22be45788e2916b22d424549358c8624d2851c0dd01c2006281dc5dd0c6240ea850c4a9094e1a5435a86cca13f065c80346598c861962822c189208942760db828d0f6d426e10f8936a133192c10f84d4a0870e2c0ba9042a12f19240c48200a12b150c3a846db8db610ba849c1591eed42463e587c90cfd423e30386190fe523664a188d891933f040d748679192219a846c197043601f40e9508b8f6e24f44acc95b0c8e25643fc489d92762272844c85512b62564843c7c30c8e0fe43ce87f8a10b1894841c7c303ca0fec438c8710b3a166c1e15081825e13e27c3c65108de154c7c3507f8f361eda7ffc5e31ffd41f605f80188af315a42bc507b82be18ac3bb8880a0f318ac0b088808df7192437d50778b4e1eda826c62f209941d63a98941128624b2839c2290da941c601e817aa0d30cfc8348340905b002c484882c8cdf1054337506f8c4a077c7e4c6491f913ffe3c38ffe9edb07cc7b6506d831206ca813c56d0c76409a78bc64907fa3c5a835c56902b215ea834c03d049d419e2e181d2a0cb02c46c548f9922a23e2425c8c9109523a64ad88e8a0c71ac439650618f9a35aa0dcc02f018506be0dc859d035d417e2b485cf02ce1ddc315857a9ee315b47b844058ada1012497c931125d)) (q (ReplayFast.packedGroup 6 0x494e1cf8a8aa4a3045c098851ca49f003c00b817aa49b003400a817aa497175429e91b2a49313bc2b14ecd838601fa755cecd051e3aaa862c5cb2189491e4258916a48b087410952438d460932920cd89051e361291fc039049544fe89f81fea47b026c88151b1a3621eda91dc017030148e604d9209018548de0728730a46b1a7c12646b38d661ea2919c773142948c62ea8658a45f1044851522d8c4214f432b522b812a0312914c3d91745489e01e8596a44b00f40208590a34b19d4398426b84d61e8c35e880aa31f064c3cd85d507fa4694849d18f0cb13fde4718fbb21253f862ea85431fc23fda8d1c5e11ee210143b481592345488e497874ea4433454486521f8bba06ca146c5dd0519424e2ee90931e41486e316921aa43b17dc2835093a12606ca90dc7bd0dfe177c319849f0a4a12cc889895d11ba248426d91270fc9468e3cd91a2a4331d8490bc69b0f19484e78a92131eed48567bb8f1502a2484e01f8178a423181430383c683b70ff40ed8f16a41f15949058562a41b3cbc9068219124e185c23b851ca41b170c0d0851d09820062905c5e1080936e62a080b11b71482601b803b0b21428e0ce90a2a2370f1c88d83c0a147428c257c19d042e08540d084aea37f00e48df4f118a8a3c42338c4e109ca12d4338844ca40f175c32c52058f864702901c40903de0f12900c1ef042947fe2d985c3095546168c290b6a3fb3c8438e8934a3f711dc071851c8d5719f43c8446d8d5611b28dec799237947468fd830f23a147ee6fb83211c5506760f5819d0425436e30f90da85c3234c225420787ee064c17081e9114a218c10351f9833a3f3a8fbc189233947d63898500a3e706348ce51f18a26158a8f7c18d126147b601780c4a3d714a48f4c4b30a15479e1f28a82a3cb1da443251018b9e44028eac2e123aa44ba8f1c7cd078947860f88300a1ab1d9418050bf83424352473c53b096642fc47351df8bca157425651dd83be425a8edc79920b10b860c982e0a3b319f438c51d78986186a8eac8631149474e0c483c2a3a30c346f742e187ee0b828e7c7d11015473615d8f5b05892fb63cd879917d9069e0d38295051e0a7c6d441a7834e367c1488e9a834f0a2c14c8d9c829b05340d34ed99b820a4476c51cb807a47263518252a38f471c52883fb167d471e1fc83fd14a528ae2ea8a2a9ae706246b99096a38b00fc2334f1180d23c428e1c7fd1a8a195a515c5cf0bba28aa35ac6b50d66171a68ac8dd09c133166628d14a383256432b4cc5862233128dfc69f0572094a8dec61f20ad46ee0c681b29a2b345473651b98b9e1ddc3139056a36f11242bc502d8f7a40b43fc51b58f321e6c5f451b38f6a46c638e8656a35f1e643cd8a0a97d71e643cd8beaa35b17744718fbb0f6e169c0d951ab878a3bec1e051a9811e09ba68ac30d1c7533161918e2a996f331468a8323196d3316188830d1989469e1588fa4a34b17c42f783c2a34706344324a2d8eee1dcc51651a18ee22e727d9cfb3112537663cd90589a7f35e469f81051bb1467e2a4865aa317462c252519d82be24c28c9c15f2325466e20382eb207d3f9e1fe8b0492b3256448549e1a10627820c1cf4520bd05f60c1801102f9246e29f80b1123530c60b0893091f71dc43da48678312077c2e881610c563f9c2bd88f111f63d9c4338c3103fd466645d88609197057c1c1893080cb2474032800a8faf10343eb46718ce2232a7b6c2eb0fa645dc3d283c11eda202a7f6c6eb1fd9465e1c18826a32b3eec0d8519386ee06ca8c8c0990501463e87d890aa31b014c854518b806a119a890c77322414626351878aa30f187c32b518590d23c6a0edc1db0ff90a3603486c90519460e1fb81e912163d9c85b51818dea02941404d3b8b6616c42038d3aa2ff229445188632053257c814506183de4182838c2eb20c20d0419f814f20e145f63cc87b488db11b4005517b8d3645e6372867ea2ef0bac8bac7d3078944b606b912d0a1545ce06b81fe91a7234c43f51718e561ca433f516f8d3a118a073c1ed01ce08428b6c6c90bb21e6432384b308d61c9428388eb11da456c4b085f50fed3c5e0ef8f16a2d7077c100447b88f6171a819c57720661ec28adc8e311b216a43db848f030a0dd48ad51698d2a3cb48b3c67b0f193cfe79f8658a2cb1d7c3c65163833202028b0c0950185457e1bc87b4a2bb1f4c405515b80c607628acc19b03b1455e237851aa2ab24e44a051538c723df42c88769088e3f0a8a8c8e311b23f0a878c6ff21e2136a8a7c03b08c145362e281d4a2971a84232514988d63cd28a3c0e30031436e86d857aa28b119434e84fea2871ebc73b5141a2321fca89fc8690cad44f617c8766a27716bc2e181d68dfb1bf427051398f3a4342873c8d911c6439a352c6a508cd3d7619e8f5d068944de2e281d8a26b23b44885133832e0762898c71f0a523cd2897c3f703d242da896c5f903fd44ae2378562a253129c2238578a24f111c3b48f1489bb02c426e5125831a0dfc80851238832084a890c3830f692346224862711a215e288fc0d71209415e82b857aa23b00ec231511b8eca3c3247cc8f90fc9403e28390210fed3f9e807857a8923124424785751fcd43c62fb87e4891b176c3b48597088e1244878848ca233185428051178f4a10644055115819e086244bc82d112d) (q (ReplayFast.packedGroup 6 0x192c2df85ad187e075c0d689d90c4a206a3f0c0bb18ca313412382450c1a182c2ff85ad06520cd41e48c53187e3ddc1d18ac9159a15d4389846718b5036e327864b0fb6036c220881881b7164c63287e10fb63084626860d0c1616f432785bf0ca216b462a842d1036075c19781750792314c20e80db074610ec51c8acf15920db46ac8aae90373154626860d0c1616f432785bf0ca2206c19783c918a610741d18a39159e273c56085d70876424c1b68aae90371834305864f0c96194461f8233035a10ec4dc89dd13b20f1c84189ce8b273084626860d0c1616fc2d6833706620cec0eb8c550792314c61f81ad0746273a268d2810c9e192c15a84d10886206a268c60b0c9616fc32885ff0b5a1fcc19b833b0886131e0eb8232883b3134306860b0c960f244ac8c5281774a04306860b0c960ae415980bb083a13442c984c7079233f44acc3a31595164e328864b1486193457981271306035c63780952511134615c82b3083a342c05d92810c9a182c32885ff09a2164c19884c70fe6343c09387df148a261406b8af48b271934306860b079233f41d18737158e25dc09780c11a0e14a456244c79852342c30585bf0bfe16b41978331065232043f98d0f19fe075c3ef84c689a30acc20e92810c9a1944637811501e1131e0d689da883b4a04326841d12b2131c60e84d115ee164c3cc8905199225dc09780c1022a2b1463a8529158d3326306860b19912bde268918f18391346326864f15ee261c09780c1022a13445784c1d8c9a194451f896b025e030408a84d11479164e3268975156e04bc0608115156a13462948c74898f256420e82b92502091c12286410c9e192c32885ff0b5a2bfc5218983025e030408a8aed18ee307463a84cd098e13440ef8c7308ce1e646688abb07fa42dc435885d11aa07ec3de81590b262bf2668c6510c96290c3278aff0c1a182c4828cc91595256620e80bb186a25646688799120933460f4864d0c9e192c57f8af70a6e33444858f67073e080a668c64f0c962bfc636c5d50c8930b62e5918692b31934306860b0c9e192c2ff85ad12b22bfc57b8acf0a6e0f241e382eb065e0cc41f68abf1eee064c6368afa92b30ae4306860b0c9617fc4ac8acb07920bac1988abb0fe6064c8888afc92b30ae4306860b12b20fb41e38a8a92b31934306860b12b2169c3ce82051ece242c6168ac7156e332617583c8985b166c29b864492b319346168ac70a6e332456686230f7a256432d4cc98c9a2b1c29b860b0bfe1fcc3c38ac90baa187c7a485fb238130b6326860d0c1617fc2d683c905d60cbc19887f31eee30b457a8abd15f214dc0c98c6d8b96461c4348204985b1ef4805859d0b9630b455c4c358ca228ca20ed281083a049c44bc9710c9a194451980d715251cde32686511472035c563441d8176023c15c9281050e1934327841d084a225c07b8fb3059e1b5c33586df0dc6225469988851ed6334435e8736912f0ae4123897101fe30dc39e874718723f3461a441d8c96194411a82b9048e182c327864b0ca217fc09780c10466107419b87f310311076306860b0b7e17fc2d681d706760cbc0ba87f30792471406d842d1a36344468e8d191a2e0e8c3ef84cd1801036e56d80d387b22b0205dc2b925021934325865125064a1405d8c2701a631b407f80db046a107409780c119be33ac2168ad915aa14a456940db99e6182c2df85ff0b5a0e3c11381d7067633ec3f980d98fbe2612069ccf30c9a182c2de864b0b7e19442ff85ad022a02540768059046a33241c78cdf03ae0cec1978cfb0fe6336c1b787df06962af205dd285057233cc326864b0ca2049c0e18235245602ec069928918d9034e326865101b6034c4b580d912fd034e326865101a2034c51f40db884a0a1c326864b01b625c4081856519d5036e63f864d0ca216b4202928d12d625fc4c080db02ba059444b82cea51b040c67584a30e8e33ba915c127245631b49458ceb02064a1a945c64b0c9a158a20eccf30c1a182c32786510bfe0ca419b838b079233ec3f9841d0fbe338c2148adaa513013c07652878c9a192c4c1897f0a5225f2942c2b919e6192c3288231025e1d246755283a506335c1598c4ca5070a9c1568c50a4ff193c325865124fd3ece7d982cea503310c15c82b3194e325439e927d195149fe54d8a33210a2a5a93ec64d0c9e1cca93dc6bd1f0949e6012823aa4ef016407a414d837a053293ac33f0b1a0cf2939c021047d3eb637286bd1f5949c6012823e9f673ecc1394e17a4e2385c1908eb6a4e30c3c1868e0aa4df179c1148fc69e93035c29b8f49040549b62f3822b03a948ae01781132455304e29e8c12982f14ac2988c16982714d42a18c12a4d71b9438a451b8a36148c08f8566a4d3116427c510f8c7a443a933c4a10d2e00d42325265829e027400c526380b209aa2ccc5990b4a195c4348200a4c3068c2068221042d45462ec86c922a13be62f1807702e6074a77bc5d30a864702770c0350d2e12842314e979df23b843a38ef69d271bac34f82af0e31398e74b8e630e8e3a4a92fc2ad0072032a911c5d50c8a488c488525d8d922a8a92dceb5053e370280dd01b01893a8e92d828b052a3a8a92dceaf051e3b4a6ddd25b1b760a546d1525b853e0a647575259868a495e0a88304a4ab4954148829f1d4949566d6828f1b49) (ReplayFast.packedGroup 6 0x1a2c22540918c9a192c1d480c10ac90016183808f0292107430482c701760a1c15e800510ea21f47eb8fa1200a20fc25086670d2200b404882710c8212142c184ef0751160e326865119d61b8c2c1827318ea02240038ad524ee333a320c64d0ca2112c26283a90c8203dc07f810b18ea0254076804500b22b54667464180da1d0c0038ceb0dc609ca1d4c64d0c96157a138c0630c9a16ec32585ad08fa129c277856301ee04bc08c806d008e319a048c2870cce00b434886f904e21d040484271850e1d0c13884ef018219343288ceb18661b8c2c1827318ea022494442718c9a192c32887430abe33ac61986e30b0609cc63a808902264a22048c66708fa113422585690c4e190433486e304e209cc04980910e86138447083a9117519a66138cef09461a02333c6670dc6339a250c005007613d434e84630cd21d042504005860e08ec002823c89431a7401d84f508c621c437188751f421282334c3070e8221c437180210cd22ea411d4669860e008411d887d107e1d04334887199de126c340c74319d519a623e803b04e60224003806d01ee0312333c64d0ca2339c2c1827318e602240038ad524ee3332250c03b09ea118c3338c27094233ba333c27104e6022406280f7079e0b3a002c68f0d0a1a4433486670d020c1c00d8003000a0084014887104e6223444e8885190e34941998d1307460ba2442c4f508c622143778d311dc230ea442cc2309423222304c287112a22447bc8fa1085608ec11e8003004200a434086670d0a1a3c3458609056209cc438cce718fe33ec27a858d238918264428d2c883b0524163808f01760a1c16283070c9e192c20e823d10fa21dc80288930c121d66212881c8c13193432582cf0e8603dc62e85650ac613ac23e84c518b600b4225441d8c9e192c3478c650fd620520a4c5bb0b7a193c32585bf0b5a2e140a4841d0552315c21c881c883b0c1c04781490c1221d47d08b85050e1934328875918b2338c93e8d210b06107463847598872107e3278651158e10820a4c08f01760a1c183864d0ca231440a482bd19ae241c43a8fd71f4249f4686858318de025407a8059008a2b5466541e7822603c20a4cb8518a2023c14382b11a02193c3288149068e079c21041498ca228cc32781491535079e21d8c9482930c1c685868b047a21d441c8d010c9e19444388425083e0e6c1d98cfd05ca0b8c3ac875b0292079c1e14871860e342c345823d10f622cc4558d010c9e192c3288a8910e2107c1c48cff070e1e6460e87c303d2474a60ec64b20de2d6a438c39b080e0fac5b4863103be1f744384b858c1a182c1f68897078a0bac57bc64f0ca22ba65448a3307fa2a6a483c5bb0b7a16fc2d6842b04761de468180291a1e13d43778c80912f193c328873795162a6c1fd8a328c130a1c215823b047a008401486850d1e1a2c3048885056e316c6108c3f0e6e3192442cc37191634d469187378b1a499a304cd2d056e317a20ec11701e1023e05d8c47083a023a08dc64f0c962072047c64f0ca2221408d8cb5011e10a465c8ac7120d08ce93f8a8a8237221430485bf0b5a04b4094811b04661cdc40dc38b03b11826658864d0c9e1944078881b18d21cdc664841f0c120e7c65c48858c9a1944212808f05a203c444b8c68811f32c4143864d0c96194465a82bd24fa330c371888501e231a40478fb30206492465d48858dc60a1c326865101ee02dc7d982cf000e023c44a8c69110a03d402c8cad15ab1abc12d481b8c9a1944078881b18d12b1e664841e90371934327865114be2e1406b899e8fc3122454747378c1a182c3278651120e10841e38651238d1826326865114a62d5c06b898e8467192c3288233191d107605d841d188d131e0258f60883b0aa465a82b11982131c20e873d198514b62518564898f0aa465a82b119821d1c65e441d8c9a193c3789062817702ec08dc64f153502ee05d82ad02360e6c94085bb0b7a193c2df86510b5a30d41fd8c570876107a08dc0bb055a0abc9408a8b0c16183408d83c50c9616fc32885ff0b5a1074203852d0fe60cdc19d87e1098d14b6327864b1031107632786510876108208dcc610c16193c32885ff06620ecc1758c650fe631643ef8b01148a036e1fe8abc81774a04306860b0ca202ec62680db00c6046c0ac832f03860f24629841d074628e44e781890bae06c442b885d080b077c31281fa823702ec06d8c4d25020a1c326864f0c9619443f08425080a08c407b82d1023631441608c3d011e3ecc167866b0dc6225463188851ed63d646244405a50202ec06d85ff0fc2091432686090c96089c2028c5d0a5a158c2b2849d0a0114b6326864f0c96158c3898814880b1f84326881b0e6e31444ac84050a5a14dc29f8ae88a5b19343258af30a5a2bb2202c5250c1217fc2d6840509f6499c3a58c5e92b31934325897f0a6a260a39bc525189a1934306860b0c1219442ff82b5086e13fc0788c59078e4a1c61e839f0e6d206e292864d0c1217fc040804f187a206c62882b509fe26ca40dc10312e11f86326864b0ca208cc11a81cd00fa04d40998c5518ba3144216859395b2134656a852f15a1036e05d84d118a231349408287060e1834305864f0ca20b042c98c6501b61f8462a842d10360cbc1e48c53083a0e8c3ab8a39159e0fac458889d231e0b9240dcc551842))))) (q (q (q (ReplayFast.packedGroup 6 0x253c0e949fb87020e144fd4d358312411a699c00d001e03aa495c5e50aa224aa698d0750f6d0b261648a829a5b06243cc8d2d195b3d9c6a08cac9a5f0c0c1b94d2d870a177449e88550f6a0c9462b4d158bf23452656c3f50db743b42fd909687df0fbc36d8cac9a5717741c287b68cd317743344d279cde0e7c725495192a21f92692ceb1051e3b52691c7030e9d348605b80bd0031347e2f1816d2161341e2e78d069a3b0bc40ab4d1b9b8215d46c04157832a055a68cc5b12299345e0cc80609a2716bc8334d1188e60182687c4ad094e1a5c2334d0d8ad2189c46a481b8336206a3d9c7b30b361ee2468c53b0d922342685c7250ffa40848f44d07a1961ee247cc5cf11f1340e1a2833d0ec20c12680c19900ea074a67fc55321d533f63d2879f060133ee2f285510cc533de2aa86630b5e16cc28e8617042133ce31391b699df1b244e94ceb8c4a424a673cee31d2d338e2ea91bc99bf06348c94cdb8baa4362468c5cd11a122d62e688b4982f14d460b4cd78d2a3f32669c0311d99334630f90c4999f10548bb4ccd8bba41fa418c5dd21d115ae2b58830829715ac0a54c498d423122665c6b1123d33260cb9244829b01440a64cc38132497a660c033049532f604f827c99770e2469d4cb98346448a65ac41320c11976013865c8ec71d8c33e867b0e621d9440548f38c8e23ca499c5cb0c3e24ca64fc197193d31362ef8c4c99630cec8e5458f8bc2163a656c7c307de43b2654c2f31f15329e318901899470e340cd926c8ff71c9490e87fa993f08747e7452f8ada4022283c52f08d6141a28bc61b0142145a64ac7a5206d322e1a2833d0ec21e2a644c1ef0ca21f3431e861a990f07bc1084c858436065c0ec893920613206640831b06463af2640ceff062e3b2263fc95d12421f9263cc5df0c663c5247cc77111f131de7838eed0e7a3c2263ac5bf03b131ce031813a98e31e6c1bc8621249531be30f91c098d347fc7a34c6787f61fe4632c5a70401318e11c82a124a931861dc861a98b71e9462d4c5f8f9a186a62ec5e9094d316e0cd85c698b3068c1b84c57870a487a62ac799232d130606f84c10a39239e235862f0bb611240b08579116a23c447488e691f318a447c857a98a715048674c4d8c661642624c58d08c9310e2ea90c687ef0fdc8374c29926a35148434897800a225c5414b078bde17ec7e44897823622145d48099234e21c2442c88505160a546584885996a0a3c66b487190e20a541508d0a90e332d414d8cc090bf00ec34e885e8ccf325414c8c428237046c306860b10e20fb41e388968b7b1fcc40a441f801e03d208dd27d083e199c392888510e2046c002860d0c1616ec2de864f0b7e16b45b68439078e338c1488c2918ad199e08d864d16ca10e4333441f90e2348420f84371951221608d8005161210e4002888490e300146268c490dd60a0400780991f3621c465c8c59053e221693e8d210c9a193c5878725162521c64428c49189a2c1c00286eb0502003c7cd8099088621c2624c885088631340028c9f194e2c1c62482a51886314604c8039184f309c1404b07800a193c3288a4916263f9c1fd8641160d311e19783c49123224462382a118c131360028f9c9893329c1508c8e987f0a041e44c3d8132469a61dc6f70cfd30e664a8295191d30de14083c6986b04a48c64c3380a601fa614cc291a3e0d8c671828f197230ae01c8f9a98530a4c1508ce3197202641418039184f19d41274c238d323ea2438c8711885308635b8264983b1d5c1744ba99752314414a8c4697530a7c14c8cb4852f0a5c5414b859ea6095a57bc69915ab00cc1274891853e2242563c87d107e01aa483c90724f125660368907907e21f244ac6790e3122461528cc0910b001416a4871853e323a08dc425023520f635b891e8d03128c040466983124272333c443193d1906306860b1ad5182601880808a5b014c133441d80a6098a119c3c90845001608d80050c9a193c21d8733195219343278a9b03cf1c94549400582360014143860d0c16193c325865104660f141758af7083a20f40f3852d15fe291c2c1d06f13b914b60d4864d0ca207dc64f8c85044e0cbc0e180f1197230ac6388025094303e4023806a883b0c1c43b9279197207dc1978c8483cf182c3068233078a0bac32586511466079c54b43a9946609c654b8a9b03cf463c544414984c20dba076c175159102ee0248ad48123014c047c6bd04cd00161438149000a0244183808f004208ec43b88930c9e192c05d8759059d02ee326865101ee03fc078927d18f102460028149058e023c05d830701220af415d927d19ee30e4076828703ce31e44458cd3005e193432582711a5e1d2c9248d2a84e3014c04084a31a56040c4ac41e78c9a19440f34091800a0244158927d18c502460028149058e02ec162809124fa30e4076c12719510246326864b24fa30e469987470e9234bc2968d2a800b023c0a4841d000a0ac404883a904e204ac07643a98e7a30da138c64d0c961cf43a080ed0aca128c696409185620244076c7430e7a349a048c307050e008411d887d107e401404c82b1012211f4076928b01ee0464036873d008e31da076c0210c9a194426280c109da09c4036873d008a011c076427180421934325865101fe09c411881a900de1cf402280ed81da31da138cca71946) (ReplayFast.packedGroup 6 0x23de74a90cb1d2122be31685df0ed21dcc2798c79088e23dc0ba8bb1115e2ed247bc62d1432286c457c6ff0bb21b2425988ae88d323dc49e844711fa11a4253492d87b22fd247ac3e7172923be34e869b1e291ee61f38bb08cd3034c97a4577806e05ea069c3e316d606241f192ff03be034c7e3855b0bbe2b5c47a9045207602a486440d383be4bfc0c483e301a623d48228771207602a403188f11ece07fc067813d0a4a1574569857715a1034e1f180d316ce0e0c1bf837525fe0f8c24f88170a4a15742aa92f726061ee456986c907060dfc1ba866925362ed420a87a5096611ac8ae871f11dd19a6496866917b124b6259846b11de1c7c9548b408f732ec45eb866985d610543d283c106d242d48ae40d387c6034c5b392ff07c6205c24f855d0a4a18cc2ef81df0bba06249818b610d921ee4436892d03fe08043a68753019e0fb438f82c722ba1e5c3db8669128e018c0e2813b0366056494c53038dfe2d8a864c06311e2432409e5301a4160ce47b852ff87c62da497ec653103d2c662a78b18a5f70f8c5b552f986fe2ac297bc3e301a54bd61f189eaa5e70fa458452f18cf21c5a5fcc5430a6a2fe2977d2ef128d22264af88e30f6118a686988890c514bbe4899146a5db3f6c28052eb8ab2114427d52e98f020bba7e4c6231f91457e1c4915ea5cf0b442224d598c4635628dbc53b236d4b96027801891f7173c47d52e38ee24aba878c62d21e134760f88d1ca28b451427d514f89da453a37dc3f103261bea1f1c3e315314b862ad849e984f00e404c82ad184d3da67b48202a5bf0f644f452dd8972153c27f52db8a863d0296cc15923593e660b581711a1e170c7f581d904f23e62683c4471a0d4b5e13c83c8a5ab081421780cf058e0502969c2e910d94b4602c80eaa59f4824062514988ae253c90492250085149e2939148a59b17541fa8799031232b458385f1921617c41e151478baa4ae2314c629228d4b2e22885e11fd601cc25350a18ab24282964c6c915b94b1e0608142a58b0e144f252c38aba127a960c5e70cc54afe800861aa57710a43a848a58f36064c1a988a51226218c95d52bda52a24f44a38f6712264aee78f85f18be2196295cc6230cb14ade31191b38baa46ca885c59d22154ad61c2906c8bef17dc26d48198ca62062859d0b30c354ace1668968a563433c39847b98d92176447187b90b463fea957c53b0aed26b60b089e4934b1ddc59d4627934a0de44d645778c4e11243648576a55b4a8c30d52ab8b4a0802857c7a7215d031e14380c6a5531e9420a915ca54f1a7422f45778bb215da952c46f0aa6343a819cfeb09553f0e23785510bca462c25286a1224e1fca47bc5cf206515de2bb88f71e863d5c49f8fc2906f20dc3da52a38fa63af41e392a18dea130a457c46b115d4a7e3648ccca53b1dcc3b88b368b53177c2794481890216a294dc38306fe2e528dbc6270d9246dc45a8f430b4624fc7fd52998bbe48248e5518b8aa211bc2f2918b1255449e34e869309491ee647188d90f72449c2454e8d8da63a3294bc8c1085d43f61c285dd0f320fd487e4f699ed204322cfc59f11a94a563cd837d0f691b2e34986ca91472304174c38511c63eec4518ccd1e42315c1d6835306aa1d5c0a382e89f330cac1e442e985d23e647b14c8b868a1a6c645489b9106226c17452938f46202a36dcf671a821b6a948c79b0bba22f446088a111c63eec1a98f21062a06ca947c1430a2604ea946c0392011459e3399166a5170c8475f50e98ce643a2355c6ab0fe5415e2e79056a5130254943c04f01d54a161b883690f420c0a941cd410ff91a9602086a4a5030e0c1bf8b9c9f4719d47d1527f866a49f601e8250a4ef45fc1fe8352a1fb1ed449e8f671a8243f484b525f89461b4a92cc15905bd492e01e8252a493496419f52458cea19dc3ec522b9f2e31e28ecc26304ca01741af51d3a18245a463c51cfa25e2afa8e5c5df09e6433462651bd84ce01741b651a7893a253c23151978f9a10d41e25193814a0a122f6c67723b11396375828289bf137c2f684e4a31b350487651878f0e3a5a8bbc445081620528afc445081e2052860c49b218145360a883c4a28f173c81e512ba25628041bf8b9ea2570e0c1bc8a0aa2471a7c12851118dd61c52875c69522ce1b32874c6790e2943662d885b306d9433e33a867d0f19432e81b9216a18f013c03f4c7f8f7a31fa6aacd551ced43163cd8799157d430e33a867d0f1542c635182b31f51355670081ad1aa94276350803b08cd41fe81b8fe6a0eb06248b94c7f98fe434a833c5ad0c35418e3b08ee2a0c31a6c34e8596a06f19dc33e8714a0531dcc7af42538d3e094a432c37f03262192071c0e30281037e06f9146a03309e41e3500b9fb612a2804c6a304a10fee5c783fb16b53f9e34d878a9f6721b481442df86fe1e6c47188a31e420d4c3b482df068134d63cc8d349f3b06dc2448e729f371934237852e9ec30fec8774f5f8baa196448788e31f7644327acc0e504293d4e255912b09513d260ff80cf0a453c2642f84a89e0f1a748e24eff8f36457a776c02f088a0dc4094805301013b8e351878c9dc3147c291846f0acd3b3634d8ec9a4d6473c38a4ebd8c9e1f4c7af83c69d2f3ddc2f090c28d5719d43554dc18eee15ea6b5c6c509591fe658387f89ab341b47e092069a77)) (q (ReplayFast.packedGroup 6 0x23a47b380d7040a080c2d28508960f17546e04827972e209c5f046db87020e1450045f1960e06242ea87990db617c23d4c6b90f513d3e2248f4ea15b17a48ff81d6a143462419e46458a92191284bd28312151d36364874ca12b140427e84b90ac9055e17b81568a3f12e428f508b8e261fca6e0c61f1b81315e0c48c5690a32144467504b8c9a412a83dc45b0b2141de92c890e9e83482c7b8815923c904de2ea86c9026e150c48792d91e81413e38f874ea08b411429b912c8ce31bfc3384fe980d23fa2822c5a50a1940f63b887b0a04b12e42a591569f8f12e43958fc69fdf01a40874fc78cfe3d2c7f74f9986fe2ad279fc6251e7e101275dcf7108a2428245ac159116935ae3bb92ae8307060c78d4d2d8d6a1b3268ecb2f1a0f0f4c5a84cd18b6244da656c189070641ea624c09b019530360ac885297b307dc26f40d381a62a325ebcf770b2e17847cb4bd38c3e058c3bb8f5e95431a742334a1b86463aea3d9c9d107062a82210c0c102750eb601f8c4884031e6c7fd41378a861912069c7b308fa07f41d686d316ce08041be8a1b01a62afc36483f508423a02069c0d30f660eb45b38201143611f4369819b0d920dd409b4a1b86fa2a241c0837d06ea0e6c0cd87a5082a3e041b642018f661b241008a1b218a1ecc1d685d901a61edc40e893d0c6e49bc2f386631ece14942aa8f27156e2afc8b68ab494371ecc36487b308fa1b4c1d68e7507162292100c20101a6203454b420196ce1ecc3298a1b103a1b243d2841522ba1c7c4808911125e077c2ec82010a864aea09bc81d0c6e179c33181d9026e10b472f4bcf8ca620725dbc6c921292e562c890cd1eed2d9e1e78a8a96c70f6c59e42019216243c7b388e320ee08025b0c3cf16bd21a63cc908a890318f4060871325b90eb64e487b310d2077c54d8385031217643248799195a0fd41e1893d10aa425c2fa87b7075a1204436486981a620343d9847d10d20e6456e86d3204921a606987c710d22d841ba89b7192a10543d282eb034a202c047836896c32a5c43487b316c610544e48901121e1ecc0c48931186205645b04b6388fa1b4c1cb902496c31764175903f25b62a52434c869070a2722434c7b301a621a42ec83cf1202243c4e786c9031242f44988ac902b218ec96d4b3185de2c8679587f295bb0e04962481b86e61af433f47b39036034c31b87b30bce198c2aa85250daa203493781df15ce2b7c56e879907ea1c943fe896112c623b443192ab1e692b460b58d1c9037206c54b4a218276050c2a980f4909f1ff43a087b690371ecc427881b143724044858f67118f3c9c54448c58bd205cc8a4481b8bd201f440d88a587b62a1a427cb75103a213c480890b1ece3c9c5a1484f8f66213c33783db1661213e4278869879e2b2a427c84f079e1ecc50d8869114a2cfa434c0d30f66286c2ea85e900fa28847ff8b6310d21564480890b121a245c7b38f43118e2b4430f88c506ea40d40e885c302b244a2462c8690ab22d84462819325a9231646282c711ee0f7c590486990d22f3a5b1c7b30baa188432c890b1ece286c7938aae96c30fc459f4ad19e4e2f4a510cb9310d33c9c434890094370f6c03e85e910362cb23d9c0d30f6618dc36a89ed0f66034c31b86d51442203450d8d2d1661288606983850bba1ecc31b86d5101a28840ef8d7302b2058450c8b7294430fd45bc4a1b87b62f0250cc7870b511ece3d98a9693f71df489e495587b627923d9c7b3139124b64888cd1125e1ebc3a948a5870217541f892bd062222923dcc3cf13d11ece3dc8385259a24b44aa87b30312467459e47b381a624041c281890f6646746188b368f6717541c28189121e3eec0db806320da0564471890b11d21f3431d85e124163ddc3b487b50f661e5c2d186c5215a467483783ed10162ccc8988b3492ab1ee40698901070a17544878fbb20da0564429818918622a52496c3cf125a0e140c4919d165924b61e78901070a06242ea80d3121e3eec836815910a630c45ac48f78ab24b1a47ac787209d22be31d91868f732dd44f687b913f606248ce8b308f731ee44f68189070a30c4069884f070a06240ef890120de24c4485890f07e205647b38fbb03fe06dc067806316e61e1c31d85971e7222bc27584f5027922be7cb86691685213e1e78b528f7317542ee8a208cd30bac1a140d381a64bea279c06302b20742069c0d30cd249bc40f4469a3f64002069c3e316c6034c40f83e30cd213cc457877108d24abc47b44698ee2179c31686d50aba01f4302860708d21bfc4278d131ad61ee2427c15911f21efc5e688f507d23e6458447b99a26074425383751a0d11a603e855d0b9e15a42f3864903261e6c42787b90d8a11a247bc3e315a122be1f180d316cd13ce45792e30cd2034c1f184f3102e19bc49648af903e19a406983e3115e205c2e787710bce066c31687a515a21b542ae807d206a180430286071036074c1ba90a502b240f47a1893f0f661b14254803f030205441ec8ac10f4a10548ae8373216a0f2a457c81f0cd2179c06983e3181a01f440d84f28f7301f43da87b106ea1b1481a85c323bd13ce1f38bb681a70f8c56983e301a6207c4f5849f0a4a15742aa88af12aa1ee437f86c909e605cc8e988f689e7177c279916911ed255624f855d0a4a05d4626844715a24544472895521e1) (ReplayFast.packedGroup 6 0x291437f8a3c8d6b0e341c785e903a606040a785710cee3c340ac86530df21c44891869b0c7e186c3dd8cc5155623e455346b3948a23e452044d9829e0b448fc821109b2452408c8f088c17089c81a838d071e01f42f481d301c6060400a801705a223dc0ac83750baa17fc3b38f3e8bff43145208a3d237228d226cc14f002e0b448fc821122920a1408c900b0579125e1139035071e0e3403e85e903a6187433b867505a223dc07192a502b20dd432986c50d261a540c08015002e15c40a784c30bfe182c24b81410286033c05486b301ea203c21a819d09b2189453492dd14d2336c8da44d994ae3cfc2ce84d881eb050426186530c7e186c3ec922f01e91ace64f80f48c1717a40e9814f0ae20e342e386b3101e15c4329863f1e7917fe32788150c1617fc3f9461d844e40d403e85e903a6038c16888f7238a187423884ab094e1494362838f071a0dd431281810ae21ad432790c514d11d9e0548a208c3b089c81a838f00fa17a40e980e3030205440a78571002e094416888f7238a4a940ac87f10152187415e8a3f21223c9436684a90956149408c85c10b7608443b34a3f844e40d41c7825105a2187415e807d0bd2074c07188f7238a194c03e85e9086a247c25585c11d92205230ec227206a0e3c03e82d111ee17a40e980e3238a060400b8571029e05443f88251254a0ac4054822700fa0b4447b85e903a6038c8e28159206a1b3425484ab0a4a04642e085bb042218743e5c62521d628fa30ec38f21221d9c3c887cb0c3a203c1c6838f06ea17548628f3f236628d43bb8a408ecf0e341ba867d0ece130c3b4861b0c3a17548d9879b1e7e28da3f8c251044e01f416888f70bd2038c95282c522521b3437584ab098619fc38a85c10b761f243b387f10c3529fe03e86cd23fd16fe03e86cd18d1038e113807d1a3e15b416888f70bd216fc05480bd016e34847f58d01033205640ba9035071a4c14071858f26061bbc62f8a7f196e34440678a331512064c26c4cb7a3b2099433d8301196e2a1a53fc22725862a5a3e5c2bd0fe63ce43e5828494d317548d840e381c601f41138d1f0b7e3484680817502b202a49618a590baa3cfa26cc1df09b2101252cd2b71719038e03e822705a2347c2df8d2101c617a46808175017a02dc7f58199206a0e3405492c30ada23dc62f8a6914b6295e52c852914ad29a603e8a6901c7154c0714a69a44229a41f38a7ea443189451fca3d148a48842598a3ea1d71894202885d121a196a62fc65101c2476468b45bf844e01f468f82d111ee17a409d85bf18be0e3c8759129013e3fac98282c50dd61c5422a90e9123e12aa982cfdb04a21a6425552b787ce2ce2875c07d0bd2115c77c81730b2a43ac8ff513f83be1754312913e98bf16fc03e822705a2050c2ae813b03a205d462f52658ee64ada7adc5d521b9317e8bb91488b7f01f411382d10286154c2ae8525027615b447b858f0c7623147ad8f4703a2408422285bf0332066c07a880f24ca028462f84229eb73ffc067838d04a20b1415d8f5b193e203c54490c5260a290c57f8aed15e60ff46855305946617540c990dca60701f42f484a70956046436686b71a2d488637f92210cb54bfe11186d4a5f7491c08652f78fa6412c25c85b709fe144c8ae426f84de09667da8258a5eb448c160824aa5bb1e643cd8b9ea5ab0f6496a471d8baa1b2432a871d0f614b6e0ec81d5009e00c493252d98d32094296ac80f16754b362b8856d03014b1e27d85011f5a202c40a4ee988923ba269dc5e302e634ea962c197127208440a081eb20614af619d927ca55b011c00e80f900d9498e0e6807ea293473401e912304a20b0433a8da5813e0a126cfcda51b3d3bd620b81ef0fa6193c956448f8b3a1694247426b84d6498c0d082188357176c2d281ab091d3afe2f091488de71bcc1414eb99d7e3ae418b8ef49d7f0c241868ebea57723a46a085a2a55f1bac37383c6a5570cdc804529b811602d26d2c29505420a7c6de4d9f9b4a0a6c1528d9e9b4b3ac414c8da4a50738ec6f785751c6111ee1af847a86ab1e741aa52598de609fa810c197043a3d1a29fc6210a7e196a7f7c14f02f115162a28fee99ef1e9440545a38a1a142c2d190fe8fff039467b82230c06181c28e85c30421143e1c69034840b081410185a50b4e17e42fd850f20421ffa91cc197043e085a8f2c2af04a5382e71083231c15416e82d81eb1909474e3758152a37b05846b951a38a7a136a8c9c189119546263128908a14342841a051878a5a07628b6c21d03360e347a3807b127545a63128658a2b7403c2f99130a2af0584479515386d219ec3d091bca2a306941b64f49830a170c7a4513d8c46196a67bc22319ed055e0f88156a26f1e8489e4cf38b9a33ca680c5e91a011bd637a9192a26317648ad510d8bb2454a7fbc37f1fed439e295916c8923176c24850458ada48e27e3c5cd21cd3c162ee910c9e070dfc8d1495b8ba2256a473c52b11cd319e0f48d411ece1f0c6334f018c9e3f1a6accf051e061ce4780453783263562284c0d70a6e142432d83ed1216202c7b388e90e3e4112284c5370cb61424485512d8d461e4a894c2c122460aea570c90b0cb526064c0806915c13f067e081b0a1931f341e350b58ae215bc18047fb8ffa168c3fd4dc188ea14726acc79d07852f862eb8d588a13))) (q (q (ReplayFast.packedGroup 6 0x3f7c3ef877b0f5e1d5c72583291c914c5698a931b8536391a98ad3191c4e0a1c01986f9260e04a498a53198df24c3a98bc01301854c5641380c2a627125c0424c1d828e3072983d3071b120a4c6cc53119c4e0a4c71b4e8b8aea3a2a987c2a1051e3952986c03522dd4c2e148829f1c4d4c26143871aa2873a648a18e90a60f0a941488e54a52340bc948829905163622948d02f1c8e0a446c5502f850e0322451d02f1145034e11480d28d6b123c35a502f831a4a42476c161205d234e111893690df06347fb45a390e6259443788ed01ae1c942d1444d8d221134469842aa60b0164077406580ce0192913c0550c1101060209226a60732e430c9116a5e308dc11a819721e54bae85f85c6a5bb0e343d28370987730ec61650ff8f3a4812816c5cf0f931dc43cc902c85df1f241774507a1fe141a965c1610af1425e84b89348317011c0c581b0a57b1dc486d52b785a240a611084448c6318c40af9028a54b07bc30d529d82ee3afa94bc77d0f9a3c341e25293858e1112945c013018949de22384dc916f18ac0b081fa87ff20a445b83fe891b12340ac81af03621ebc0d552718c76186a643c1970436321a553c22b0bce0e3c0ba8aa703a149561e083c703e235ba305c197043624e43059030a4734bec32d48ff91fe006288ac185222946367dd929691e3463447844bd88a6185c303855924164bac25e814f1fde02e4965905488a7185c303855908a602fc27d51418c7a1c4c8a052218a261cca8e2c80d12561cca7dbc6a307820cc47db4c5f832e317a696c6991a5946ee35192bca3730f6454c4b1d83de1f4c20b83c68cdb19b412e466b9fae3e847b5866b163946d629d852b16e146c61328403252523264648658a34f0bac2038f1907820cfc8cbc5030889458e7ba86eb07ba0a0a89fc0f9036144a62b18f710ac929f60ac85a88df7077c37d4a6794fa299a535c19b06e207640ea80530c110b261648b09059625e2533ca6714d5028605080ee94fb1dcc3bb8a7c9a97362c07c8d4a94cf1dc45334c5b8c9e316a02ac19900a9448e33992f0a187430c87149a5a53a26945c450d7859a10ba84fc0e524c112de0fd904d015612da830c19703b2321408e90d6a043032431e809aa033102420683049c17382c192928a9d6f0c8c75b501386223ae2805c3d716b501ee0a88f0d080e0c0a03ac07500f63fe600c8f3da0024062784c21b213d367631e87131e710a8e34582a324e1344e0cb821f190d343e3cc871c9a1700c40c04d018b624b6a65bc6b10e5e19d43664c698302075a28fc54d0a3d317e10f85e724724b6c1094c3ba576242a578c19900ea3d1a0d9c18d06fe06ca575c94f17292a9e319894f23952a1667b87a524f60dca53fcff91639295e83085971eee13d42f0911c948315bc3078611187528fe51f8df90636381251fc319064a39ea4c0c98113ad288634b846491ef1b7c58e4719850e1c621d1c39d07463932479c6df04e9214606180970421209e009800f01011ffe009800f00fd1fc692a82a505263672173c75705cd1f2e34282408dab0dec8dd46b58bb6404a359c5e91fd6006403a84a68c3b065c0ec8c850c17047c0f582108987068c3d2911706e21cac7c244bf8aaa1ffa25ec07d0bd218e4228920b0ab22314253816d1fd602e425e449783aa458c0e8447383a2469c24f44678f3a49da14ec52b1a1505a60a385750eae05a414e877a889f05a4428844e883f1a8488e423386663c32103c4bf0a4503d600a801701dd038e10380f504660e3c071822705a210d426183c104f209ec20f8497017a40048cb83c50fa6205220fc00d002a0604680420784660e341c780e3044e01f416888f70bd2081c20f8d0103a6065418086770cf619f453f8fdb08ce0aec0078496883f01f411382d101c608cc1c782070286154c09d80f5193e0e3447b85e902a23c3433b867b0d9a47142558473083e0602261c07d0aba1b540a1903f040f02f4542860a81eb08cc07a80e3044e01f416888f7098602f4103460b80fa17a468081d3032a3482103c5e900fa089c1c7838d06ea16fc409855d0daa05046878607102210d40678d13199205642ff820715562ab44798aa68bff2bbc57588f315e1081e103860b1591081e2ff860b040e2ae2305d0c5237116fe55483d31595130e119838d071e03d4168822700fa04ec0a180cf0aba130c168822700fa04ec8a4908c8987130c52144d9829e07d2261cabb1552081c565423385a2089c03e8f47032a0664690813b033640840e880e311ee2884007809d013e060422282bb05820cbc1238aa10b7e43a440787e9046503d6113807d05a203d40cc81951a42050c292813b019e065c0c2913f146503d6113807d05a217a40e980f5017a00f4162807d0bd2089c0e980f5001a00f416880bd001e0aec3758497844e01f45108c9f0509124e04f813a81eb01f411382d111ee038c81a861d092e17a49528675071e074c0c0801709861364305864f029e15c40ac838d06ea194c07a8fdb101e12a431f85250c361f2c3dd80a90276033c24987670d65124e312864303be196c485890d1ece07fc2d085a70326235441384b3156d03d603e822705a223dc07190350c3a125c2f492a50cea0e3c0e98181002e130c26c860b0c9e1ad400a814f0ae219dc329880f0c7e1e3c30d86a70fa603d42498f3c8ecf) (ReplayFast.packedGroup 6 0x8fa83dc63920f549b6328861b0b72084a748c00f013e12ba747c24d049619d4007828292ff32f44bf4e899d1e135c7444e638d1649ca72fce630e7b397c39e87411d21397e73087391cbd491e2ca863e92ff08540f6827c8a5725f4295897e83f307e41c3522d83464a1290ece831d0a1cec73f51c1a00e17147c451b5881203949004941830200640cc894082cb067417e8e68815b18ac056816503f546ae3c5878d189a0ce42224d7d9b020a546be410d815e0432475cc4d067231e235ac8eb12be1ad28aacf15067616428a4c32f0662165a884cd9f1505436e58e88149ebf057c7af507587d22a0a82ec16121b53fde978920092973c844a581b28ba7008c73045278ba6149a283c7250a0d3b5e2138c309da3058436a4eb98f86442275bc41119913a9e3b88e949d433b5c14a8ea6990b3b4414a8ea08a4f48b489a852698c7088c9704b8b874639a25c3c1e920e91fc663187f096b33ae475b8b4b86363ae24f9c5d52579244e98793108f934bec32b4545a48e151230fc63b1e290e4609780c884ef10041c882768bff10ec2ff87db16b2104440a45ff92262d6482e863b0bfe1024206841107da187c7ff85bf1516321431285d50a92195c4858d4121de23c230fc3ed13e6187c5c589e88c3f0fb45a5861f0f912d2e4c78f13121e2cfc0c6828d1fee2d4a30fd0ef170e187a4f9cb4b16b62e3c4cd89f30f86063414690ed16ea257c7fbc5e11fed41762ff8409081a10441f68b5d171a2e444ce8bed0f8617542a4905ca0ef0f4c59d49138822244c54d4d4587ae2c125c3cd451e25244e5ac8b870812244c5454b878baa173c5c3491387da43bc4b1891316b217fc83b8b870c8a266283bc5ff12e22d6487f862b20ed43fe2a48a96a0ef0fb4877896312262d6432b8a9696b3204c5ac8a98a07b0f645bb4b5987b22d622e6c5cd0d9240f2830c37f13912d66204840d08220fb459f8b5f0f3a10d44098b5d21a2257c471906116a61b247fd85d9199a0de43d889e9165a1dc40cb903516b141862ab8b550dfe18b463f877116b2127c90d855116ad416e07d8d36a08327240348a8ea06b05d48204ce38f8643b46a29230990b0f4c4c54b8b93ce46244fb486987b22e323e4c3ed169e2d2421a87c88c3f46244c6461d87ae2c422ffc61d081217fc5ad83d9171517fe5c58409081a187c5c585ff04421024208886918df0f645af48698f360dfc82c85dd07da1ef443486c9151e4b0c54a4b8b8c3a2a5c4098a988bff18742ff89f31716204c4fa4b8b8bfe2dce20492de96e327a41e989e496932d7c478c3d316791f260c6837f126a41dc498461d881218742088a9b23122a2a30fc3d9167d18762ff840d13ce10445a78409167e1f0c1f690ed12c6244c49a45ff8812103420883ed169218741c785ff0c3e2cfc5a787c30f32173c82d85e718de2d2a30fc61d071e17fc5a4840907da1f2430f85cb11e243fc54548f188222a6a3e4cb71152d18765a48409081a104430e8b3f16be2cb43bb837902ce0f9c6718b5d10262d6a30ecb49081a10441f6861d169e2cac3e188f120bd18765a4841107da173c1e98b3d16e62ce4409861d16760dd43e44b7396920f4c315841112122cf25a4c435190a08840cb89390812103420883ed0bfe2dcc2e9903516922e2c5ac879d0f86417631291c0a06b08840cb915496e740d44a08b72990b08840cb893908122dc45ad8b8712820e3c7ab4b71886a18760cb926d0bce08848308221032e179c0ec807724da204c93784090c3a416c08991490e362a0c1258d9e923b1abc48e45ff8bfe32140cb822116e13216292819704420394108861703d614742d78c848bff149411085ff01ca10e496245ff832e088481a85ff16ea14c45c145ff8a4a065c11090350822127c937881324da05648da85fe96e340d429a854316e13d5e1e98b38987746ac14089478cfa0c0230ec61d20c24b124a2c5350e4a30ea137c6ad04dd228e16683f30b4641721f7c37f031a1e6c1f983ef114610ba35ac46b0a621c9490e90f4838b01a436485471ff625144a38f57038a1ad2177c77f05dd4c76110926124f64c0a98dc39924f60dc28bfc7a105f20db2889c2eb1e320db47b6c7a7230d1fee2058f6c8a73064c8bf8354840b14e410245a39a8223a439285390ff508161fa82048b3f1ef43cc852b0966444c392900f0b3e2572102c7250b46035c102531987ea46f28d3c389234d472691291c890cf1da44334fe3870a46f223dcfe308f508ce3b082329a9b353420e8e3ea047408c73353158cf61e9c181836c9aeb35d480851bd83be17448de4fdf8bae337a729c3af04c600342574b0782c62c1a48cc5e11e2a3ddc22b89188e0b089449b444fa4860104125416989da43020a3c5750d12051c0b48705089d1d5e0c081790057178c78a402385264c6437c82871c4e008c23e8fdf1c9e1d5c725930700720a6c723802b04960cd46f947578df24c6471393151cb20a1c9838c230f5e394a015cc231ca600ac3ab5315850e1a8c1278039260d072e01581ca9fbf4c6471388cf850e3dfa011d3191c4e1be414380231ca6308c9834023a632389c1438023007a32c41258e59066a1ebc7254023a62a352498c8e27050e3dfc727848700464c6c37c8df30eae4c1a3bdc63900811d5e7bf8e4f0d1200e4858824b1cb20c1c2ba81cb119e)) (q (ReplayFast.packedGroup 6 0xa5454140018002331c0228cd5085a0a54035802510ee224c04482ce81f715bc349917881133354044875518d5022607b80fb01fe040c6258c2519d200bc0298680804b011466a8295062e08ec11e80250d1633c2035c04519aa33b4035802501123242012c56d005a0094672885f189502260008cc704aa3094029804519aa0c5c14a8ced0d0a08f443e88430ada15c40e5803502d21274550885f003233a42628c4b0112042405a41cb84aa30940228cd519da08e467281cb18960aec14b41cb805e049c8338c7d039611f42418ce909de4b720e5c04519aa0c5c14a8685047a21f48028001198e15bc3a081cb19ea33e435e917a84ab33b40228cd5052a08e42b68a8304ae0aec243885f19c9011649182550c1e16d402284271922338421b851d02720b6a022c001198e011467a86bd0ade19b4372867f0d261a6c00d466d8b6a183c12a82391daa2c24161925105b51996372873084ab0004663804519ea024461280210d7a0c5c11c86130c2215bc2b887330e6220243728ce1078e3b54213823b10f622ac491866516120c141618347070e06a40d6866c808b248c18b8001198e2f3467686b70a5a099c16d82d5184a003402280f7050e008411d887d107e32440368139025a11f46748255090a33925e6c92319220b6c09c873f19d126d609c8c909247110c648466599c2109c1ba85b70b7233641b6839d06922f32224c02f0b6a16ac041807f0256129218ec47d090e1224672914f19d1095e0108317047621f441f8001198e1d041068cf524f631aa106c04701fe01b20b4c0350ada119434e806b8e8e33c200dc66519d9000618b80010ada006c43e883f02d21a44345868f0d0a33946788cf919da217c9338c4b184a0094024888300da01ac23e81ad075a31f20b4c00104ae05a421b8c9082d3006c43e883f02d2339401684491896095c9728c250092452c04a80010472335414a92851506324415e820d09de406a12bc44918960c7412b87cb824e324212bcc910892312c18e802f003631ac12b834b19b215bc1a38571060a0e6c180887b116621d47eb8375047215b483387cb19aa10b414a8f6b07d61ab43ed8f5d19d91f2e4918000863b006c0b48ce5005a31ac02580010892312c43e883f184a427418e80ff192226d466a431d863a1f2c035509d8ada15c407b831d00d631f40d4857684af1124625801b10ea3f5c84e8c250092095a942cc2519ca16d42d58ce9094e1214085897aa29703dc08c806d090a33a284ec25700964b946354449a13a112285cc1f718f942762b6857103ee31f40188fe782f612860e18c908893006c0b48ce5005a21f441f884300023094024888300da3244612848519d2220c054802d047215b414f8461027210dc4cc8c6b08924a6a230c2bb150505a643e883f000208e42b6857102d2312c01284a1053e118484e8c2488c315bc2b6926719da118467487450f5e33c467c87eb1fcd0956307856d0c020952230c6110ada180424e8461229613ac67c8cf105861fcc3ef8b10a13b0124441831d00d631f40d4817a910703e444144a1800200d401f8c2518fa01240d6831d0942220e0828c6b192210dc66a4255a28a11820b4c87d107e15b401d816919d2095467692671442309423e8021009201bc94287cb835219b66de8c7c82d300ec2b6816909da33b484e86658f5e33e212ac56d10be09063a28cf08037006c2b68664800309541ba856d0b6e16e41b8866d0002220c43b82410ccb1a443458ce519e2217c625829f24f10906000888310ee16dc1ba85b904aa0dc4336801b8482006c0108029184a31f4004d067192100062db83750b7209541b8866d19c20d342b68009107221d400090b904ba33b43328241005a00846729267184900062b68001009209043e58c250d2233b49338ce48cdb0c1c18590b519b10026670834d0b6e0dd42dc825506e2184c308856f0ae20c5c1e3830519b20e7417182e5001219b2972c02f0ae20254972531f8ac226cc67450678ada15c40e1817a9dab0a841478cf09b7b15b42b88576958f16ac833431d80420c740d68ac7048136a66de82a5052636a26decdbd05223b52169c28705a54c467cb91bb1e294c3e123833ea60b19cc33a872e8c9b091c16145158c9a16d428a861aa5e3005400b80eaa02717041b74b59a0262d6296ec6610acd3dee39783271ef5383634a87909c17382c18c83170636383221bc43702420b6a630c6e301763ed413943bb8776318280bc7a1202d36de0a8817a9a37346c6db52cb8cea19cc30a84b90e6233da8bac1ef22e94a863648d52821b0b2c0865289812a04642899304a45f08849174f4f8a763d3a170c02d05c1128600e84a0a0bb172c82e41b38bba06ca226c02d0899498e0cd92dc9fdb17449654fe98266498a60ec2af1fd90c5618a8c1c8d1b044c94441cb8d1a072a4fdc7d513f53c0601992aa98570ae461540a5814a4a82338c62d0ce11ca63948f00966318f45984f9d8bb23fa22edc5db1f390b7e0c682dea547180c9514fc38c6e3f0a7a7c5cf1e9d46de2e791b6a243177489044678326119a75ec1f31d792b762eb906c93f71e844fd47b395ba1eca94cc63325313be60cb8ef921454b160179160a57b058450051378faa44da942c1ad00dd0b8634882e1085549ce01e833504952e1620d85ff0845000e0038003170a) (q (ReplayFast.packedGroup 6 0x10b458482c109420004657802d000e335414c833519ba10b458486110c260cbc1e48cd9183e15b42dc85ab184a07640828ac112f22b5c1d383a504520f6456c8adb0e263c1c5698ce50992343446b402d800200b465740498ada15c42dc85ab18d100b60168c4b009200f485c4049800e000497a8cae805b000465791bf19e200e40038cd525b2006e3a38cec800f000465786130c2215bc2b8800700360ca4181830106ae0f1a00dc007000232bc00d82b3189600b4022c335217100b60008caf0036336401686110c260f2400382b519e20acc625860f0c023f6c672850109ae2e941e7839d176610c4670402d800232bc187831118fa46ec67c4007800232bc00d82b519e20acc6258007184a184c308860f0c0233740228cf90fe60c6c3ef8aab005a0cbc66c83c9159a0e746708883130a324409c8ce909fe134c577402d800232bc016801a808f42e46254045800232bc00d82b3189646ec85c401b800232bc00d8cb118fa42c4044401b99f2006c012c001195e00f467c9273049e337434c8028803700046578c7d003633b46118088803731f40008caf003633747bf8ce50aea001c612801f0ada16d42dc85ab0d8a121c2558b29004a06a40e9843d008a312c01c8c2b049633c41838329028e3362022c56d1652183c30080a90166305427d813905b900962da85ab000e1b142558c2519ca121c307856d0c022604648812d0272312c67484fb099e305200dc00718fa16e42d5837503ae001c61281ad000232bc2b68f7f19ca15d44eb4007800e006c63e92e50111006e003804f023a334c6484007800e33740008caf003646ec67c802515ee00a63d78cec804b0004657801b237633e40038cdd0066184c308860f0ada15c430082b3056a029c3f98cf100320c6c3ef8053004a331c6788c4b19ba0004657860f0b6e16e43008ce50a02135c5e2832f06de33641a58be2803700046578c7d0052001c66e8001195e2b5457b86a30035001e0008caf0066184c308856d0c024aac67c800718fa011456a8cc11efe1a7c1948ce519e21fcc1e485750fbe18746054045800232bc003802d98fa00a61598088804b1a947c1849d09fd001e019856d0ae20cd40e3817e800300040228c7c80033244003800119ba0094099806e804b000466e8007039a011c6358029005a33b40128239057600bc093806b10ea3f5c2638c33198d011e0168007004a000466e8239009e011c64881cd0092112415d4049800233740038239004a0124037c43d05b5011e0008cdd000e013c0148035021200b46768cd500d6011c66387410169012608e81130575011e0168ced0d5a001c01a88751fae009411c856d19aa3dac635804708ca12743a58ce8808f1a7497282be805b01140168c7c808b001c0188008805b011c003800119ba00b467484a3008a0212016c025047200b466a82bd19960a5a016c525004a0a1c003856d24ce339401686910642090c43e9005008e0124037808983ee312a037c60f0c0200bc15b809509f20312024c52519ca183c2da86010a3a07dc62582b719e213e4266844b08fa4c7a023c047192208e4012800702660aea023c7cb000f01246748c2500de31ac08080470042001c23e895900d5001e369800680df03ec66a816901f6335416d80fb02063352024c0fb19aa000466e808901f6335416d80fb136a3352003cc25004a08e467680070912072c12a8ce8800f33b40248c2501f6335400380250002337430885b7041a33a40378cf50e7233c421f82b7103a312c441880a841b012461280fb19aa00940838c4b056e0902037cced009203dc612802100d621f441f80fb19aa001c0008cdd041a31ac023806f192206a421e8236841b33b402480f7000e009411c85b50b56144c8f8856504ae12ac27582c28093000466e8c25004203ec66a806b10fa20fc0248ce9004a08e410681cb04ab0954161420d809233a4036804718d6049421f82da809312240368047009231ac663927b0e7e33d207dc20d19d203ec14bc74319e903ee1068ce901f61d2c67640fb8d6203ec106823f99d21d24678420d984a0b1c106847d047e1b4c676420d984a0084035887d107e0b1c0128239041a31ac14b8c4b057e04140368049198e0b3c41e8cec852f3094010806b10fa20fc1068c6b000e046418e825723e233b4612802100d621d47eb8cf501760a5a12bc025050e095a18ec02100d621f441f820d18d621d47eb874119ea4a247b18cc6859f33540128239057e3eb43a08cf4847f009411c81cb04aa0afa003c23f000e309212bc4c509da0b8467240b5a4f633d2003ccd504ae0084035887d108621d47eb8025050e183c2b6860119d2042c3a58ced059e11f42428ce50d2e288422f803b098a13fc62586cb016a1aa435b800704b6331a167c10b004201ac43e883f041a01b46358049052f1d54663423f8002337421f823e84ab15b423e848719ca13ac953423f84aa0b6a035c025050e08fc11d868f0d0a0c1c67c806b19d9095612a82578cc2324212ac255189600946128287000233742da86010b5633a43318229024231ac12b8ced23be1f8212bc6d3073211f418389072559095630085ab026204b433141cb8ada0c72084cfe91921009608482d5004905a60908c9082130094081c00119ba022621e8c9080d715bc2b68e0c808b0734648402599aa) (ReplayFast.packedGroup 6 0xa5c143839b0a6616a419086ef04660d1c12f82d112e22a442a08e331466389c6478c8d084a374c8d480d7111e2a4c45c84010fea09bc18585118a960f1a185c6171dc2204c185426f8d7a1444982852b1e9642ca12fc3171c9639c421588751fae3e84787825f1cf238fc93d91a91bb5000e001826e8643147471683211bf1147618b83191bdd0a5e2d4876105a20a9c8dd82970d4648447db8d3310261f343c883c7244a3afc30b85af0ace14744d98e73063237f22d4ca3f0cda05441538fdb007a48443ab42578a8a10fc12b866d05660ad41538fdb0b52484488c83c68cdb19b4191831b1c5919b673d83171c75187631e908a84af095c18546018cb62a5a12bc1450a8a095c1de81dd087e204c3f585a905862a5c05486250c02217448689008c0307ec18c83211c5916a630b860705664bb212bc54504ae0a9c8648fb684af05143b0854505a2152c1e382ab0552095c327880f10221e3c3c6856d0c72116430d904b09fa4b2c119920e84af15142a583c705520aac21f8533098a0514168828715d20bdc1f38a9910261fb412b83171932363c73b904b05461a2c399887f1cf220cc3684257898a0a1c6468d851c6e412c0fb87331bde38e480a86d9093a38c423e82568a971f9c185c3e7153105162a2843f207e0f042a582ab054e0aa48e88cc50616051457491530a7e0f1430a87e70a021a841d684510f2514fe30b81f1202a14020a2d03f101e1f4c0a2904907890c2e2a283c1054e47440ac8279087e0b442d483c503ba0c2c4088a9712e22a4429f890d10ba41322d5c5490a7a25f22b0c26504ce1e948a8430b8a8a0b4421f83c1054e09e42d483c50c2e33148e886ef0552152c574915306d24144968852b0a460c2c409878f22ce1e342ef849f0a5a158434a84aa8a571af47bd430b9dc2158c18590ff0a5516a666291d10dde152c3e98ae906d2414496885a8861738cc739830b1cd516a63f3861522ca20543c791670d2a4c142ef849f0a5a148c25585608a8b1514543457b8af628fc7c68011052d15ee01e8f7304a319dc128454b9cde0c2473443a397160e8c1cf8e488a8b0f4c54545339cde0c5c717450f89062a6227fc19d0346085c91693151f0913ce4e48a9b1532455c54a44d395122a2c1fc8a9a899b0b1415d869b0dd63f2a263c38f0109128e0fb8dce8943089c03b81d0893b1c4c31e9094890f062449a90dd1e7e243c07c9194890b059c2bd448387b22a2a225c3d3166911264088b85088910de0b08859202110ce2ba85f903f510c61ed8b2c885b13cc7a74427845a4b821f0c7d307950b7e7dd82df02b206ca12bc68904ae233438343d182fa36dc19f43a78502460413f81f30c350e967128e2f06a238aa1b7c09b05b10c7613f8ebd05010c0e2a48ae30a662bca16ed05524150b3e63c8d5d0b510afe20b9174852f0cc480442578d12009c2254255813e03ba121c441093d090612089b713a109064db92f8847f19cc44a42398c7a13fa106c63719f507367448d94839715244b8417f882208847ac41638bc211bc3e790250a9645c4893816282d31e247bb41638c2a181493441478da6397a09cc00f21c104ce771922a811302241ec87d3165a0f9c04441138baa1dcc9778efe82130e0c0b187771c41040e34b86951e29022604487c70fa60f4c5ae40b58a8a02d207dc2270336143a05ac625120502263e38b3a80df1f1c40f406b8a9a12e488290aa808f319486840458716075a012c56f0ada0092016c3450fd6322a014c1f7113100963f5878a80370d3454440098dca1a6c3f58716800f0b045414001800e33540008caf0c2618442b685710b7218042d5802d005200e400d833b065e0cd467c83c919ba10b401282b919e21fcc3ef804715b6002421d81d902f500260148001195e006c01c8008804b0004657802d00360cec012401b805200b40038cd5000232bc30986110ada31f400d8045085a0f841e88cdd06520cdc1e48cf90fbe33c415c885f164e15d4672404580361f6c0228001195e00a4016800719aa15bc2b68c2b19e20a6c3ef8b0919f2091c3c5401b808a00b40038cd5000232bc308860100d633c414d808919ba10b4584824715b61fcc198806f0036335c35b8a4081130114035802d000232bc19486110c260f2419b86010fe62b341e78ada80d700a40008c2b195d01160008caf005230ac63e8001195e00b4022833119f201ac0448ce50aea18442b686010fe62e22044c001195e00a40038cd50ada1a9442f84ed047d01ae67c8029000232bc3ef8c2b19e1011663e8045005a15bc2b6806b0fb64282035cc91000232bc63e8045005a0d043518cd919ba10940148039060e093c143843b19c20d241ce8fd31f25011e66c8cdd0b6e16e4670836d06920e745ea4045805200b40008caf0c2618442b6860106520cdc1c78cd9079233e46158cf10fe61f7c648843319c20e746058161142900a60008caf005200cc2b685711fce011a014cc4b184a001c66a810500d6109414c802d000232bc54182c1008a3374023833b19f200a40008caf048e001c66a8ccb1f5e33d46638ff1017501166258001195e0114016406b800e33546258299005a0004657806b048a2a0a035c56d0ae201ac0bd804680df337466c85b70b72331c1b7834b156101ae62590b9000e33546258299005a0004657833519ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe40788110872035c21f82d1058e1be415a82ab000600941a28159014e33440ba80b5130626144f98998816b05d40ac814d1a4e21a405a85d515f219142a4892c829b2a5c0a68acd0a92457438f9222829b451c4f98911159224bc8ae8549209d029e21f80d7056a00941a282ab0df2203c4088439058e0c2c0538d2710d2053405a89da829b05641bf85dd016a2af42a484872446291438f9302816b1efc3119147121a2444490892f0fca1ebc2a48752814f05645458b1d234e2a644e48a970bba451c4878fbb0366121c51b402580060aac15b86f9101e204421c80d7087e0b1c34d80250e3e49ac053830b016a1d84199878b2416410469b81f71a8502d61e083a309962b2a053c1d106660f041d1805189062b32012c69b0006203c21c80d7087e01543c5802502ea0742012c43f01ae10e4407881100061a6c01280a7016a1da415582b705a20c2c028833307820e8c5658aaf23fa273a028c0b50d3601543c587690a1e1f4c58e915d24220f1c2d885c50b821e8c0ee8591123e111c33f870d1532014475f84ad2002149403080cf029a058c51b8a4323fa26e20b1c1ff0312064c4e6414d90d63d9c46e8921121644f48788aec80a3118c2b3826f1a66014205ac69b00aa1e2c3d2836919ee0dc476683330b86482c3698f94814f1a6c02a878b05560adc15a80d7000a10fc16880b52086029c18540b5a362476413187d30b0a005468140a78d3601543c582c70f4a4c0c67b92a91d9a185430c87d10cfe0984360814d014e033c0788163016a081c0fc8d4f073e3522103c3d913b507e6034903c816b2b2c4e780b51585053696882dd0a46159418180519aa2365407c8dde8007203c21c80d705a20144001869b00aa1e2c0a6841d0a5a014c82190e9010a1ffc16e414d901e000c34d843900a201543c582ab056e0ad440880d7087e0b44212814d03f2498c0ba90351a3206548ae8d0283f3203c40887ff218e4a1c008803121b64c0c68141c9809e03c407781ed19921ffa0a6c69b00aa1e2c03187f5000a0c1c14381bd03f205340e485c50f4a39046c38e3d1a9a40d4046839f0dc6418413b41f983f2170c2379035010907e6291820709721c520e4c287060e06f434d80550f1600140a685b10b8a17043d19035123e02140fc84a50b1a114438a86d70392128c6bc41f98ac61c34815414d90163b3430286150c3208540fc84fb0aca483c24c852f06660da40a641f98b1a160422d8451262501563e7875d1015000e02882ab056e0ad4408843901ae0014183843f05a20a1c2128345067e054401880550b6216dc2e088010f4a1e8c3cf91d9123e492458e9211078e3af430b92870a4606f400181a902ea01d42b29145136639fc7218e731c660d340fc400381ae0aac15a87a5087e1e7c9249211056e0e6c00285b70b62476419f834505a20a1c1858db711de44a481586d70006361c6ea80fd1c85000e0e48ddd1bb637946f08dd71ba60d34341800283931abc53f8a97039639420dece571c7239144458de280ab0d148ae880b0c221f3c92484f324c6066c0e4835f0a59014615582b50872035c002843f05a2201c40180910986498c0288345039206f428880550b8e182423890a50cc914462b78613078e4922028c0d705a210fc00282b50556130c21c86e51006201c38f86f9101e20441638ecd0d360094288851d00a23cec29981c9244d14ce64585e30c7214ca028c73100a219ec3c585e30c7205d4299c94f092d147600b882700ea120c57e84cb1309144621c809105a210fc06b8005056a0aac26192631006201c2888017013a209c03a8eb70bd2340c0a690a501e1144602784390122498c403880f10224a1c077819d21b6065c28c8d030392171a261c6e51006201c4078811087202143ff84f31d9a1a6c0288f3b250e431c0ce90db098600c468140518e6219ec238878b05ba014429744f38ffe02141a2833f02a200c47f5807f00a214bc92644d59cde3a043d78e8689971524911440187820f1c17581ef15d10c460f783c6861b0c3418888130fea13ca1d2c733260a462a188c81115350c3616388111536204c24f8a99061a079c2a880850da62a3c82092a0861b127c29290f712c224bc3a88c530d922a442ab8a8e86170b444b842978d922b92137c5490a8e2b8a12cc43918bd035e06b826f080e10fc543825784b20a5c12b8a3f002235ba14bc25900f608cc33b927d0cd909be21f826d950e097e12c825f0cda2e84190425f8af6096612f830904b20c5c18d8e2b237639b212fce6720460c3c1888df9237639ea12cce67063237da12bca3f20120c8206bc0d7150d05161e090d5078d035e2a2843f01ae067449b8145054e0f046b785a8828b151406b89371ca607bc26a819d087e0b4433683211ade446c81f83c505560aa44e4861504b240542808145074a0ddc1868e66828b25d40588ab481af151421f814504ae16a414b832101ae162c3f6878e81af10fc2a281450b52095c14b83210dde035c15582a904b2097c7188fd51c6d097e18b8e711faa39da12ccd8f062e361206bc145087e15142d48257052e0c8411983470dde14cc1cd82d1050e097c71380d71c4a25c454885411c6609bc6e99039255238e454d826d0e460962137d1a91f6a132a06bc0d7087e15140a285a905a24b4404e851081af10fc2a2814504ae) (ReplayFast.packedGroup 6 0x3a0c61e829f1b21024e2058093054238ba049c40b00460a1c1528c511b2100a620792628037006c04980290616029c21c80d705a2025405481f701622a440558d6d15160e8c1cf91b91be61c4c19782c2815710e405584d2812b029c049801b00520c2c21c80d705a2025405a881315362a5c789890b1a8243d43dd87c308022a2a062c54925f63c4a04ac01b012600a418580a70872035c1688095015710043e680b4812b006c04992531b120adc04980a709a61cdc6b186190c2e184c21c81a3092a085c21f8d61033a1c7c00d80290352035c00286f7015602543aa83710b62405c69681030c9a1a541a2803707a1025639b81a9012a031401b817b003223d407491b903ce2b3a062cd990e72365a055c93b048a00bc16140958e3e02546aa87391cea06b46a9401b812600a4053843901ae10fc155801b07361cdc2698e91034635846b191b90e6a0a1410b86190cea19e447a87f31f0a1b341b48333012a058454a40959c02380c39c8dfe80370aa415382ab012600a4053843901ae0c1c21f8287084a006c73b8e2d1b1e49e443a887b10fa20e4459900507d607dc3ef8df91cf60ccc7338095068e0da4171852b030e39e483c87390e76197473a8e731ce2126c1d640959cf60ccc7338ae909a602547e78e911c7e06140d0835120f2415455c401b85520a9c15580290616029c06b82d1050e006c1838d991b0a1a2c055823c80372a2c153809300520c2c053843901ae0c1c21f82d1050e031478c801b24f202ae055887a8037006c71240c584f20aa415382ab012600a418580a70872035c18382d1050e14ac04a893725a202ac43d92791c6e374c71c80fd01f21ce47198d4724be38d2055c307084a02aa04ace5315d1024e014830b014e10e406b8307087e0b441438425012a0e6c04982ab054e0aa47418e2f1b220a8c43d80ab916607e41f54093873639bc0d48307050e39341e082eb012636440558d4f083a390406290c71bba222c71781f7065e37ea062c031009502ae04680f9020e377473f83af244239046308e848127327464d81a9050e02a415982b71c5e3a0c345823d10ea21ec7d081cd116623cc6a783eb03c6024c0d687e30fba46640fd4095887210fc73780d7005206a418580a7060e0b4414380ed1d0602ac6c882b3055238bc726868b0dbe08f443a887f106607346a781ad1bf600dc0f48ddd012a0314262870703f31f6c05a41e98d1608f443a8fa111ee39320e6c02f186a431c720866b1bb902ae21c80ed01ae00a40d4830b05a2109405540b5835202d2055c48303ee37ec05880ab01523a0c14381cd054e38bc34582a310fe20cc38386d7050a36943ff8ddd01f2353a0e6ce83060e0a1c1618e4d065e0e8c1f58fab11e503b621c830b056e36440588a8b23721c4c54840b5861a2052025c1951b2100a6053843901ae0c1c21f8287084a00a415a82b70556012c7378e2f1b2249e443a887b1f4222ac4598387068e02d4076819583ee37ea076c0ed0746495c199868709a903b60ac8307159e273c1f5862901d902d6726808d07360f040fb82751bf61b8c1998e8519961352025c029014e10e406b843f016a272402581639976058a025c19b01ae410c21c843f056a029c39b819d092a096440a802d05de1c2c38881711f7900a6053843901ae10fc168804b016a272401485e902c645b439b41638336444a014c439058e410c0cd81630e6e332410b8d610c32033c12c8195130e2bec57f88150c5615243f992390ed200a20cac4390e6e332430c8a95152e2a3c40a862b0fe61da46874163833632ec78c8a6b0d7e461a025c2d10872029c0b1842501ae0c1c21f8e6f070e229c45488771d06012c2928745243a32dc740404b951239fc0ca8e85009625c20cac9c90e723a0492f819b1e8e1b4a025c287244237740258e410122353c07c8e631b220acc717404b9fae19ac025825d1c9a1aa41934163814e10e41a380b51d06058c0538347016a06540538a9b14661cec3ce90fb0326077c4858d6907862a642f788130c01065621f8439014e0d1c05a8e6f1d0a100c720834f1536076c5194163887e029c1a380b5139210e40ce8e6f068e327c66481970c0e186410b8259075e39041a58e69060a1d842de40b593922ba464f84d2814f0b4421f8811101e000c0538439016a00940b140b5814e000c4078811087e0b4405a8163952e072c54c8a891392188c3cd837f23661f7c73b40b5814e0c2c40788110872035c21f82d1058e1e940a680b519ee185454b81cb146627245458c6d031207a44858f67170e07fc54980cf1e92148c1b8847508ee099a05ac7a5060e1c7c40180b5032a0dc40c287a5068e2a5c0e58a991f0228cc63692230c4614240f4890b12221bfc5498f67125e2a440ff8751019e058a0cac71f24f62a5c0e58a99146631b491186230a12244437f8a93125e2a443a881639e761b2454740b5816a0da20a6cf1925520bac05ac6bd0ac100963d281a3004a0dc2053c439101e035c21f80a702ea40d40e88195016a2a6424187d300e902d606b843f014e05d40e885e30616000c40882d1092e00bc01a907b0ace09bc0e68a90814f10e4407881101ae10fc16880a70fa602d454b8a951e36243c54c89f302b2074403181cb1f8e2a3a05acad115e201d40e88ad102e23fe2053c80f0a1d0096981927b042d)) (q (ReplayFast.packedGroup 6 0x492288c17109411426006928a89ff185430b83c489f7102c1c4814c89e7088416884d489db3db41b44163871e101c0b144d5881a0e2422244cd8bfe1112265d1830c89130e633890b0c8a16742cd9046894b18948cf44a387ae126e1ec8b108843018c2104487843624da23bc3df15050ffe1ff90ec88e30bac3e98a8488df14d495d44618ca62052213c0b920f90eee27682c486cf08848da43658f82226c05d41bd859602bc6d941478bea11c2092c3cf25a5014e11692c30bbe18cc213805308ee1182029c22d25861b4c408849f0aaa109c4098053087210fc092813105a21c6c0a384af150606f441a82970c924b24364862d03be2b7c2cf8ae686671c0c57741bd837a0a841528da2837b372c14f8ec6828f1c6c24f85550c664b0c2b6864b001e2a0c3f880a504fa0a0477d861b0cea19f41de82cf0f1a05dc19e4133858a051c15d40538c66177c0299209084e204c1fd8133058a051e477911082671c6c8844093858a4422029c22d2586109c8e581471026204424f8555026611bc0298093067211140de8811170906f611692c3084e18cc24f8555026611bc0a3805306ca0a1c8e581590ed220442b6864b06721334222811908120ccc0de89dd157e291c8628864837b192c2ef856d23b208b424f855510221ccc09981e703790d968668811102618cc2b6864b0e36024c3c0878923560f24199c0a50775024e36990cf22ce0e543968aad15560d9c5524053845a4b0c21391cb028e11bc319849f0aaa204c2b6864b090e014c867809280a708b424380532586109c8e58147093e155440985df0ada192c0b783390666111420383650936133408c80b71a42067c809806089371c6c24cca8307923f446cf4053845a4b0c21391cb028e11bc409849f0bbe15b4325812b0106004c029894d0f421e3419c833306d213341fd840704f9121e0a3878902662a1a23dc40d2145051e2ef822d093e15544088633084e4b0c16786730cea1cb4477822d2586051a1b3c72524364b244ea8ab506fe3bf21b2c36506ce11ea23bcf9722a9024e8b2809288df08b49618813084e204424f855502662a9c2ef8aad0c8e14942378bc525922eec5e187990f7a1ad4392846b22b511c62f9900e88df08b49618813084e204424f855502662a9c5568aa50bbe486c8738bbe885717fc8514139926e13fa099c3e7084e204c577822d0c664b0c40984271022127c2aa830708561b4c09982d10e66397a099c46f15061c0c1168813084e0c1c0998633258610ac24f8471087e04c464087f1219e0a040078139239511c623892991b3d11c67c88d9e8267127c2aa86330bbe4b0c2b6864b1f2e48940998c4d18f219f43af809288df08b424f85551022204c2ef92c316022bd48738ae488c34894988900917ad11360b989408857177c86588ef059d10765ef8be717ca239c5f441d38bce087c0cb81d28143016c2da861b0a2a0282200c65106020bf485a876525490fee0d3846087930c0c54143c3a3f612e41a543af8bae23221d6c79b14d10e7e1cf829524b50e7e75a82991b4d0d3e2f181c715d50c56642828f06290d2e006801301950c9e1478d5e864b360469c81ad1b650c8e3e683c8862b32141458eac86170c2c186c28f052a391a185ce290516389a181c30306160a2c14d8ea486173ac41498e9a86070a541508d2485c70b8c6d9829b1b890b8e15282991dc90b861788ff285bb1f3492c425d81320972141c09905050ae614f8e06856f0adc76582951d390ade147828b1d510ad609c8017001e18ec909817b0bc245ba159cf9114ad0a8e0ef81891aea22da13bc3fb14b509d676c8299051636ba137cda905160a6c14c8dac84c3005c00880ca84bb00bc0654259952e2a6c4e485f1146508f62b69270842319ec3d38d2e83ff2c6c58f8b17210a292a0c0c015001a06020c3c5e3030d07e60118e5481af035c55641e9935a2cda0e6c02f258a21420cac27d197a028c10841878c763f948e4861e82f718ec2cb4107a3923c5207ec01102aa208a07cc0170022030a06bd085146902d6007923a815716e42db836c812b1cb472f409382723fbc8eb408d8f361c7202ac01b0889000e20580031d06023472e80d70126102c02a8e2f00063a0c212839b014e1a5c34a8e7d1d0e10ac19187df1acd0236049801b1505015620580031d06024c40784250736015421f8e6f012a0a9c1598e4d1f6e36440468e8711e61f7c18d8fdc80ab102c222840b1cba000c7418093101e10941cd80b50156015474380ed866e490a05ac307016a3a1c1928dfb007a4b6406bc7471d0102d618391bb20c637ec1878e6880ab102c72e80031d06024c4078425073602ac74383371e021a8c3c691671f6e433c6a780550e620ab49478d91020a25ca055c7df07d622c444e8b3b066a0ca46fd83151cd1000e2058095000638bc34f82b5057211146c8927f0329000e20580031d021a4c053c40b0d9a3f343d1915c8007102c04a8093101e000c21f8e5d01561a6c36487411d0a49ac26282e1014e39f2055c6c90126109420580951d0e0c8c1cd8003087e39743bc887b11660fac40787410ee23a1422686e51cfa1a7438a80a789d61d2c73f40038006111204aca830127203c20580931d06025460e80950816024c7418e4d18560a446c84095881638bc04a828f1c9902562058e2f0126) (ReplayFast.packedGroup 6 0x69631584e281e703cc1f1880d059d03ce1f180f3034a203484d8a46834b11dc1f180f3101a0fbc31587cd0c6e10940d283ed04b632d46b689c7045e25bc0b0838509ba1da479c861d05b60ac48328b8084b70f8c40683ef0c561f3431b83db140229b44d492bd0db613740f789370ed20f1c30e87f305560ac45c086611b7106961f180f3101a0fbc3e6863707b602540d28cb5148d0696325817d14da4af436d81ef126e414c20981a31c36320c1e2865f01420d742e340f388ee03cc1f1825b07da42640d2425b87c60dec1f1880d04b50fce3cd837d106d096e1f78b4f07c618ac2e787cd0c6e1e6c1be8837085e1da445f8f390c3a217446e86f9170202c42a084e10866137a079c47707de18ac1f1863701e6189c0b084dd0ed23ce4406899f07c61f340b0862b09ba1da430e880d17021be45a780b10c5644940c68857086e150468a40f386fa0e144068a0a809b076c29c86af1f66238c3cc85cf0f6a03cc3ba804d123a221c12d42e9870a0f3c2e7879907e616a489282e91056257c4a4884e8be7173c0b092b489c705841c284dd9102169c82b43ef812a2a521bdc80d133d025604a83e31ffe22920d2c80d14bd02561bd838509c60f3c34481a514a6069431985df07c6229450c815906f6138c1f783cf0ada192c04a858f167e068c857847705de136e848855c812b06941bd84e3079e1fd42ee8385114a0f8c50c81770f0e136c11190a3093e0fb404a82c711b61b2456144db834a0dec27183cf0f320e1436c41a5914a0f8c50c81770f0e177c319856d0c963ce426e84db034a11da26dc3e3114a136c31985df143205641bd84e307de0e143448a5087df1e642ee83ef07e621bc36a895f10561ff44a487411a55137631985df07c622943c38f151e721a743718d7089b70f8c45287870c663ce437c87cd06f6138c3cc85df1e2a111c50c817702b215b4325868503de32d48b7861b25fe12c426e8995131a17cc31783ef10de257c47287fd0e86136a26ec385059a0fbc5a2854109ba22fc42b884721ae487c79483ed222917de1e78bfe89c70f8c4068b6108ee138c45283e3143205dc3c386331e72177c78a86ef22de20342b6864b169e069617782eb0349138e1f184e3101a0dec3468a5e89c70f8c45287870c663ce437c880d0f9a0dec2ef8f15088e28640bb856d0c961a140f78cb5170245bc30d92ff09622d3c317886f11ca138c4cf437b8f7222941bd82eb07c60bbc50c81770f0e18cc79c85df1e2a1bbc8b7856d0c96069423b437b936e22941f187870c663ce42ef8f150dde0dec368844713ce1be41f989ef0c5e26f40ef81db0df643ec29b874311c217da377c3e3114a1e1c371cd9d08ed0dee1f188a50f0e18cc79c86d10bbe3c542238a1902ee056465a868522de4bfc959859b13ce0df421789ef12d20dec45f468583de1a1236fc1c513151b664c781c516a51b5e35a89f08da30f8c313c80d13ed086e10d8ef88a730ff429c460f8c2e183a1c0c3810c4d009620c80248d830dd45a543cb8fa60f2a288c38f0a211ab619890628bb318ac7f645298bc614a2174c18d05d112362ec848c8d5317744a544b78bf212da352c787252d1a862a38f9c8c1f183c95140ff9a7e352c07f905a8d2b18cc2ef82c5057a0264967469186fa279a271c0b109c51a3e7f584ac8d1b18cc2ef886f10da3c9a345c7d525d11a262ee81df21fa0fd43b48a7d1ae501160cd804487030df41c089a08d0f45c47c446858f9a15b4325878711ea13c463c468382ee41ea2f7c427027d055e0b68156834b1f340d285ee8d03065c10d8f1c8cdb1e0c79c455d9e4a23d2167c2cd133d025663c85550aba156c167916f218219cc33a80948cd73674599465d815231ca294c17320f50f86800801904f20f8228cc3c123c20f1a1bdc54109b903d607a8f2e86cb016c28c825486ab14a432e91ea86a7115c2ca415b926a243c7dd890b1a8222842eb879d07e60dec0c6863506aa30bc84b8353036e056c1b246658ada23bc7df465da26a196a326cfe51285115622a85948c6b0dec8f7462d827e13ac16245218dd21c5a11cc5211f9a3f0a035cd9d0e2612e42a6862d00d608e466b8f3b0d1a4712316cd9d0e2640943c2806a8c3f2b4464380e10452065c49c861e8c47153488343938446234c1c98df88c3f40c400c817103a516f62de833e8c230bac6b6836921b202ac13d835f0cfd052613d82790cfe00643d381488c131e14987460182e2091419e45f592ae279a2f9c3f3131917c601e82c483b71e740ed4431879e10c22f7d0af1e49174606091408b8333ac5c94199833201c40ec406b8c6a01aa2ded06b067916d62a687948b530fcc2c5837b2319167e0b392bc8b370fcc4f341a5834a067c80092d681e71e743238f17032603ca2c5c5d11da115ee0c6837b12b515be3bf8ca88acf068c20c87a50ac20cac1b944718832068c23890528acb18ac80888791fd9158e05e80428ac31e9420c8c5880df1e9420c806e8a97152c7c445518d6246947e6406f80de202a2a5c4170b8a43ca1e5c41703de0f2a2a2c2bd251a0b02293cab71566149c55a453386be3e12295cbf917f62fe42988c048a47039458c45178c7e145a28ec1891dae41ba0a6c415029903a61e78a5281cf039c07480188a2b038403043f1882e3fda092c1df0f3606341ed8f1f07e2))) (q (q (ReplayFast.packedGroup 6 0x11da04ac58f0bc242bc26d404d823e24044878fbb114a0f8c04a8385009a0f3c28e8add152a056431d8853021e049409b8b52809b043c092804d01d1049609287a5114a0f8c08f81a505de02541c282eb2552333c20a83c1211e09ec38882af0cd2056449881851035013609283e3009a32d45b3404d824a0134087842500de02540d48431034610643d2820c84471cd4160420da636414a092c3cf0249069604a815b8ed21e1c82e8a94824b0f8c04a8385035201342128125021e047c3128901121a243c7a18fbb041a2cfc0ad8a95186214740b090bd0bb2061452883af0d8a1b24223841700c606920adc3850c76056c09b8a511686303462b420d9202243c7dd87c7012a06a4212863523fa162c0ac8769152a18740f4c397115d069680390f3046e048c2548ab282b715bc3e3856d0f0e18ec47a855d1b3a1c443d186871de904961f18095035201341ed815b0c9e1f1c59c8b2b165a1894480863523fa0494486815903d21da452788dd02f615b431d861d03de111c30d8f39166612c437c91a282b70f6c04a81a5167a056c595409596ce272445280950716066c0268425192a207204ac11f1202242c7b388c70129081625c854f23f617ba04ac0951465074e1ec8b9c813f136430d4095812a0f7c04f41cf819218e482240f5a2de0b1204fcb67023e272404f80f5039e4aa493d9052839f4aa43379053090e24dc480890d1e8615840e78b1d06ca316c2b68a95038b417c54340f5a0a6104c0cb865116c60bac1c590d9015614cc78c409f823e27240878f0912e21094784804d07e20f8c07a8b1d013e3ffc54a80cf1202245c42586250baa071416685491e521f2405481f7113224cc3b4844703a646047d28b230c7a14020e9cd9d168907165418901121e238c2ea92950ed23674480891710963ca454840f587c61094784804d07e2240448788e3121a3d0c2ea80f50702071454a905f131507163e98f0903de065c328856d0bc618ec05085c7057e1e5c3cf87b51e1a43e207ac3e3084a3c2402683f1019e240448b884b121e238c2ea80f5252a1da41ed8b031e5219aa07ac425009a0fc4067841703de240448b884b0c4a175416685491e520f6c3e48b97162a02a431e87131b3a4bdc07a82be835f040c36640f581ea35ba0d2c3db009a2ce208fc04d152d043e026875881e7440459c40d39efa3e5a04ac04d0fea1d62035c72508dd019608989c0809b02541f187db00ca19240ef804d152a15a42e7862b00d60e140c483cf0be63f8c0d282a32632159442a885b08521da43b68477088e3d9c497880d0ba2437c5c084d70992133c45d874f0ea61b843e286c70f56249447e85050e4d01ae032804d084a034c4e4404d92e20f3c545842507c60194079820503be0fd404a8a951fc611dc452804d15260b3403582eb0f9a0b6c4e48a91071602c42a086091ed2033c11c86d3151e117c3648ee880d707f46ce878500d62a4a026c0f300ca025454a8a890ad20fd40ef837d03b6119c29b86e10eb60132079c3e3101a2a6a032c0f314660f3c545809507c6019454a8637043e179c331879907b6109484c909b1a260fb4067810f25fe12fc937861f023e1a04899815906ea2ccc8db829d1779043e4b880651a26033c84c83ed043e426c1f18637012a2a542e785e70cc614941668477035e07141ba837d2266018c08788450b462d1c1068b42838b0f8c16687990c6e025486b88db106e22f446186c50ed2168c4248f391b3a3ca43888b7b23162dba0d7c6c911b60df45444065835e0f8c31b83cf00ca4bfc5a983e30c6e019497f81c5035e025454a83db11a60ba45a1406596ce07bc1f18095152a07140d783db00ca32d4543406587b60194174898c80cb0f8c3e681a50eea1db43b4838502c218ac2e787990fea18dc04a82cd0b522d0c79c86f908ee18743888b45016215040328d3121ae1b141f6918b074a0f1c5a382ab05621c946df41c5835e0f8c31b81c525fe27b20e2c7b907c60f6c0e28cb513c9071634892b307c61f340d78095152a173c1ed89ed13ca25a465a89e70b3611dc45183f311b627c43b486c51b3a3f0a0d7c1af097e025454a81c5070a0f3c0e986c9217a1ad45ab41d3812a2a540e281a50ed20e140b081af097e0f8c36491b707be42f454186b51b3a2dea0e2c7b9035e12fc46986910f323fec47186d6835f025454a879907c618dc0d78161070a0f3c0d28769038a074c36483df1ff646dc85e8a83127e26bc35a8f430e2618744d885d90c2a188a0e9c1c5035e025454a83e308ee06943b4838502c236748db8994838b06bc1c28799038906be3dc81af07c632d404a8a950b9e4acc2cd86c913ce0df446d41af92aa0e143cc83db0dbd03ce1f180f3035e203452383e3101a18dc83983db03a62f0430f85f683a702541f1863724de0f6c54a8229101a2e042f386630d922cf430f83cf0aaa1494604860b08d622d40e941af835e20341f141af94be0f3c1f1880d01e6088c25f83e30c6e4bfc04a8a95035e08bc50b8bff18121b2447385311806156c746422f87c632d407984bf0c6e4bfc04a8a95045e2e044fb841d0af62de2117c3e3012a2a544fb81a50ed21b8a0d7c3db012a10945d7817d257a1b6c1c940f387c620340798b6080cb150405888bf1182217446e8fbb235a41340d786c70bf207840f186fd00c9) (ReplayFast.packedGroup 6 0x44f44878fbb11c624347a188dd151240ec0c688310f360a348fe8ccd152a019c08290411e82073a036c0b10822015c2a4913d121e2724034838906a60afc195810d163a09e4488892f11c624347a1903b152a01b406780c503ee11046fa43538a9244f44868f4320762a542a4913d121a3d0c81d890f1f76238c46e83d9155e20c414681b323fa33340338ac303ee1dbc3b586c71e0619c456241e18f1205dc1a240699392015c0588483029a152489e890f1f7624347a1903b152a2a24034883080db07bc879854b0b661c7c629874f0fbe3c840368683156901a603380690a9244f44868f432076243c7dd88e311ba2a2482081b323fa333478181f7039f1dbc3b586c70ce22a420dec4430035043605880570a92203c252890f122e3eec42584db03c241d4588810d019e10444078b1101ee194456687d70fa612fc8798abd088611042d9837f224a06f40e78a9483c3203c17881e116210bc61f489de80af02c44e484f300ae24d44878fbb11c6137c2388977163a0afc13d827905e225d489281b323fa4a7c54a81590ed225ec2b6845506a6178481588fe88e311c44c744df816227242798057101e12de1ec899c80af24d44878fbb11c61044407822105a212dc95b819d0a6e144c89281b323fa4a7c54a81590ed2015c26f8ac28a2724d420882d1096e088495b8537033a24347a1880f0a2640ec54a8aaf00af2c7415f83672382401c9008fd904f20ca468285b300ae42fc33986831a423b241624537926a243c7dd88e3101e0f642899125036647f494f8a9502b21da426f8ae48a27203c55e44f38162203c2799075130913ce0588411101e088425f84db15060fa456644df86a648ba26dc0b1101e128a25fd1c1097e2c7225bc389263a1582248cac3155e44940d98c0d159102c632980b088cb178c26f43ff8ae628b21f8c2210a250f0e1e18432830f3ffc0c3435589ea0fc2165c94102f1095e183825681fb005c07e425f8c0e14fa0fec62106a902862dd80a083c70c1c12f41ab926a243c7dd88d911c624347a1890b0bae190c2a186c91ff606ac23f41e187d2276a058c8150162272204ac56d05de0252088d125157d02c605881111536078449a890f1f76238c544929f036644942988a8e83c332d40d18a8b126a242c6a081e50f863ae487a87210e460bbc49a890f12e22a4c0f08a950c7612345478f9b0b1e1e9c26d41e1926a243442e86250c8615a40b0905d0eea1db446a84b711bd04462798536816317fc49a890f1f76194429d80b116260f5c5af8cb503de1f345a783c7224a460411e8a94816317fc49a89171096243c7dd890d10ba242c6a085d70ca207f402680b1092211940f787cd078e460411e8a95224a0584582898d015e0b2c2a488b7018a04442fd81e103c6062c03383fe88cb24d44878fbb0bae18942328b3f051a06cc8928b530a6305644298a94892330a46a240b1996a2a2c3128799071224d4486885d1216350448785d703ca1f0c75c87f70e3e15042ad83d709222c34058891b116e05644578a9489233eec46c863d0a62343c3648069091a124454a455b87ae26222a0c53d0a92150c4ca8997204a264a29dc53b0a6f2a6c49a890b151230a454582210bfe0d9c90080cf0a6d14ee49a890b196a498484f80cf0a6e2d7c29cc3d7162514de0358a928a670f5c4f44531961e40945854465931e40344c6427f8c7a3dd41ad827f04fa3f4405185010cea003c11e846489171b242e5862522d616642d3848b0aea1c72291c5230a862fba23fc56902c2176447e847f0361148e29a853d17e63fd45f8451d82c227120e6c197039a440c0e8405981de0164680837088f7088423d4513881a144485145059c2a3bac2ba8ef289db249c00c80dd046e1252012c21d0049138e0bb83538bc20d4a270c0e50a46170c10b44558bc21152246c54700d2238c46c8fbb091a1a82087c79b021d137e0e18aea89af4a0426b43a58bce18cc0ba8169074913762f3915889af27fc1bc8a0885470a8c5b644cf9cba36440828d4e836b151c3648069036a3fea25fcf6f2401121e8b3873088ef06242eb90dc88e71bac157869f1e650f8e60983e288cf1bac233835a88df1bac7994469880e09fa233c7cd074d117e79580c8886f12a42f54433801a4c5a218c287050110be1bf89fc87df1ac41f7442d80664022214c287018510762ca8a948837093412586751e6110563029118882701345b443f387e63d4217fd24905fd0fd6820897086af0d5c20d43f38ca24baa036d0bf0431007600e806c854f0a9c3788f3285531bc4154919087e31a7488e43ef8a2634121f1cc17183214ec60d42858dd61bd41ee828487bf35ec6c985751b350f6e33b867d0e2d0f3e6fc8e050f5e37fa1d2cc4d0bbe18cc239439382f23fbc8a6438b9982092c01e81d0870b490c326824a87031034814436d850e0db2159c7eb05650df6110893686f7153c25c846920950dde0e78d9e86db367c0d388ef1f3d0d962168cf286bb01345b242e9871a066c11585e7080e13b41b642cf880e1112166cbff25c6300a158c17320010aae220893685471c945b2429d809a2d4212dc5ff256d08e61bb8aba845f102495b41a5a10e21bc4af41478f321c940d2846b028d06963cc86470d921ad42359130824b178c96d411f809a2cba087c379220103a64f5804d809a)) (q (ReplayFast.packedGroup 6 0x10c0358089034610643d29117041a010c0358089222e1c7c3d281a3011a000c02680b102be24d41e9890b121a243c4748f4311c63eec318838311962c1c7828bf70b4a2fd43b4856d0c76148c09b8bef1ee217848528bf11e6a2fca058c00301d10236021811f000701ac04681450006203c1108223200e06144654003808605140358411072a0234110819d101e02243288653126a242c48788e911c63eec05881ef2382401c1b39201000609ac38f85b3030a16e4067922f02fe08040f48ccd06fe1aa422b83e30abe03742ed8bbc83d32e5c0fe8b9882ff2a540be905d02c230c46f8834d234102c6021814500d610440468221101e02c40bf80e50c0e185c10b8f870b6624d448788e303d22e7494f8bbe83d324d44868f43121e40ec54a886f042102c60588145008608840358411033a0bf40468935121a0e5440781e904260e543128643175a2f1426b81e50966399c7378c9707562352109c80f03d214d41108411033a0bf449a890f1f7624347a180890ca60844109855f207647f40d9837f152a1da40ac8e671cde17847bb83510c0e09ac71f42139cfe39ac1a48e7281630884035841109c2010c0468935121e238c0a28395101e02c45ce8bc909ae4a7c29a8e730ab22efa058c221082213840ce82fd016214d410985591cfe39ac73983490421084e49a890f11c6084494f922884230f645c94145808601ac208880f0442022432987a51972429c981837d24c2427c38f8145019e08441e983e7180e07f4600421183d207f45d283d9178907a60588bc881bb07f4286846b177502c61ec8ba6811b0a74058804300d61044110819d101e022432886250ca6023410881ef2382401c1b392010b6616e42e181e9245e145c06e821308ae01e48ff84a70d620fbc39889470795084e1bc879b24ca0bb4511421180d6203c058829d011a084406e8213246631c2109c3d3016103761f38a08811b0a74058804300d61044110819d101e022432884e1011a07bc8e0900704d616cc2dc8201152a05f43c7839501ba059c1ff8e2106ba388c1a68e0e840318e4376848724250236110806b08220a740588043033a203c17e8353011a482c22885e10ab205e401884a7097a170c109408d853a02c4035880f086e01ac40780b10c4a0804919808d14190806058806b101e18941ea8655121e238c1bc820087ab0f54511443794120f5450144178a6a150c50f435d8a6a281a1a9ca9502fa1e3c1ca816707fe38841848e18853b02c4021806b0822203c11080890ca2194c0d187a51972429c981837d24c2427c309814503d20374108829d0bc2246485792b0853b033c38f86251f8a171c2e48657121623a48f48a1107b228a2108ca0f07aa289a06eca9501ba3d1461641e98a7a14d45124145834611ec93080e10c2e184c1be8221033a194421384531f8a171c2f5845b0a024b1c3728211246d048e4878fbb024503763128653152a28ac1ff84848163010c4f2406b80d6037449a890f1f76175c0588043009a2cbc091ccdf168101ae05880dd103224d448588e9009a05148298937019e048c072873305460d7429a91e900d6142c6948c11096232220a2c0430162013468e40dd809a27ac058c0dd00860a740588b49126a243c7dd85d703d20f4c66f8b3e81bb010c14e80dd016308840f7840923f2051474880b1072a4ada176c5430d9229a214ec221008624dc930909f019e0a745a48935121601ac2258b56853b4984067909f0c4a27dc4f8853500d62b82111c935121e3eec2eb8cdf07a618c45ea41e9965630a459641cf946204861f38a0081df0f9c4fa40dd80862dc2058cc3b0289010e0218223087a02c40e7815b1b3a037454a8cb500ae048407740dd8ade105c0f787cd0ca20372090c18d048230c2077c223008632d402b835281bb08f42ae860f0f461cac7c440c5a17e11748b840958b2a111c5ec404380ae01345a8809501ba1f1c0e78935121e3eec02180b100ae031454a87870c3a03bc0d9815903d103be02b804306a5037602b804d07b22b6a04ac4710086015c04a8935121e3eec471804d02422f6c94f9125036614c4607409580ae010c312804d140a242450e404380ae0a7421e841903461e9411187c710160bbc05880570ca2194c0e7893502b62434488861d1e8624bc04a8a950086176411b8447214e32e410b84950fe6184c8f887111e4a45c435886bb01de171c0278436812b088c05887c708321e94405871f03460bbc02b8651009a15b431d88f5050a1be438880950aba45c426886bd0ac2159c1b9832914ae0aec163874e8087073c49a890d1e862174111843d02b610640d187a50f8e202c0f282ef0162015c3128a9502c222dc2ec80a9088e010c792908f01b9010e20c81a30f4a194c35e86bb0ac2159c1b9837506520bb41d7806300861454276422380ae4bf207acf9701e904860268c2916810376109821910160374090822288e3015c40c443d80ae2f3a062c935121e3eec21e40b1818a02c402b81cf0f9a32d40f78651126a243c7dd8bcf163a460411e8a95087b44941a9c04d1561073e02b80e8821b1e1c0bd8f7f06890316026805716120f5c5a840b180ae01345b58057009a4bca036c37f157901a67bf914880af015c058880f1531019e40789f480af01a41c483751392015c086806700da10f400d40678a92) (q (ReplayFast.packedGroup 6 0x44bc1e981d281f7089c04487a5081e03ec1c6880b0e3e0f645df9293176d04160198a4e81cf0074407808d009e12dc54a8f1b12163d9c897890f11b224347a1838f03ca089c07383d907ae2c4407182d117ba1114364854306ca0fb45f1820322d603040678c73091d039e113865322be0b44251408d803a203c0278a95020a081a027c01d101e013a045c51d138a29c41bf91ee809f00cc013c3d91489007654a808d003a060c596401d811a2d7c046804f003a009c54a85cb19d6263c07d8b3e804f2a5478d890b121e23644868f43131e0e3c3cc8d4111d2089c5a986c90a86141c1b2822716ae2d542a78e8c803b2a54046804f060e039c23e8f1b1216172c675890f1f7624347a1885d1ece077c4f4816120ba062486f88b70bb21db40d8818b01160074013883b10722084172856a81cf2a54046879913d206ac5a9404f809e023654a80e7011a4214478408d811a00cc0858a6d12de059c0878cdb14e6150c07d8a7a82170234085803312da00cc07d91c721de25747a1905f149d042e019862514aa343c3bb8a4e811b07942e586250c86023478d90851216243448783d30b3e28047b38f431f763cfc56e88990af241bc0c490df073a1eb401381b108fe052c0c5808b12a64ab2073c0e702160474842899e823b2a5478d890b1ece44bc48788d9121a3d0c842838f03ca089c08e83d7164a0b44071844517be0fb4364854306ca080c8b5848f17ca033c210411d952a089c78d890f11b2242c7b39085071e07942e5811d05a211141f6820322d6033c09186c90a86122c247865d1e7d048e07d8b78823b421429c410b821600cc52f410b81ce2a54085803312d9042e1c785cb0066089c08e842325ce042a08ec461044e1f0c1c780330c4a03ec08582d1088a0fb43cc92051dee14d429e8a79090229da085c03307ae2922073c0e5152a039c082cf1b121e3eec4868f4310ba242c7b381e50b9615a4312864302c241bc0c490df116e17641d0839d02960f5c0c58027011622ec2648841253503a63f4916281cf42144fb40e5806628ca046c03300b30f4c527404f8066294a01ac5e303aa075c88684648067000c012c04d1519000e0278033004a000c64f803500b2023454a821d032e3adc3038d3b101e178c208821703da07ac3098c9f0ca2194c09280e700320dd40e4805b0b8e1e5c3d181af01ca499456640e58a4a12b4295408d82ce043c66d8549135501660278003193e016454f4035809e000c0198411101e1894046879b006a043c10d8a94806b08740cb821701ca327c01a821b175a2e9c54a853518861dc40ac871d211a2e8a046c003043a065c0198411042e03940278025193e2f4401a821b0a6a2e4c54a816719b5013e0018033011a0e3c027408d8066000c046821d08220094222801b043a10440cb82171d6e07b40f5880f193e073465e83a3060a0f6c983849a811b000c0198411006a013e1e992d4806717fc00180e9071e023410e819d032e125410b804f0066071c0128c9f09a605946fd8e2f06262a1a046c5ff01d210fc04680e9000633240ee821d071e009464f862509a6353c72e81650216041432d890d10ba07ec1878a8681d317fc074403380660062074c003043a023407b80dd888a006c16b408d8006327c02c804312e60f4c4bb4081801a005416540438006010c040800308c2016432985ff01c60b4464f821d032e33240ce82170c0e185c07080e5011a34848e6408d9fb634840a191f50abd0206040843f153617fc0018c9f043a065c0ca805908c20094664821701ca1ccc04684d31506079c7738edd05123b0a046c6190c0e490c91a87f28103000c10e8197011a020408e8439042d020654d8003043a065c0ec85e3152a17fc10b80cf01ca251454940598006016410e801b01010236001821d0999016602c8003043a0e3c16b84cc810308741c784cc80b3000c288821d085500d62888034808717fc03b8035843a428a012c003006a0e340124035800600d42068c9f071a08740ce922d032e4c547c28216806b194c00188150086016410e8197081a125410b8d6309aa05c401a4059808608746b18197081a125410b819d071a039c02c40358c2e0e340ea8d1903a216bc2f483711dda013c048805901020b5c28d80350939010e10e840d071a0fc409c4003809a010c04680dd126a000c2eb81228007194c0018043046e24dc046804d1a0d0376074804393920234021880f0bae24d44878fbb19be03745a683e7011903760218145255224dc06e9052828b010c407808d07a60f9c56640dd888249ec2b0406b80d6269a021c9c9126a243c7dd85d702fe337c0af88e3028a10240f784610f9a0f1406e8043036a18ec1c18f05235a1b243b481a2836b2f4c54a41a3a42a1784559417f939224d44878fbb11c61184021817f224a333454a863b10de178492e417f81ba010c59540dd828a10340f784610f9a0f1c04689c902be479c13d83c505f2414c0d180030ca218945e98a950c76037405087a70a5e0e0c1fa83ae828b000c4e4808d07a625dc49a890f1f76057c471890d07a618943298acf0a9231541c187991e0a46b40da8a95075e1da43628ac300c63dc42f08f5324ee2b1206ec63b1e4a19b433f40b187ae2cb2046c043150d01ae1ec89a2800702340018043009a01ac3d980b102be47bc558406b8006) (ReplayFast.packedGroup 6 0xfd2036c0fb06ea189409a806301f6194c01980050462056c0ef850f003a3f2423b83ed019e01b43e982e1003605bc2f09301019a3d4c22b8ff90a1203fc4b840fb8ca600cc002823101f60bc40ef8fc907da0daa07dc65300660014118850f0ca6006c8bb405f8ca6143c00e85e12602032438d843f102a03347a98f7f221100160ad81df0a1e03ec02f815b0a1e001483a862506ea018c09a817f02de1f4c170807980e601e47fc4005a0ea00144e440cd8bc2029c3398103010e0cac81f400582b6017c0b7801d06ea143c3128653240e11dc5f0890d121e05640024087814e033422a4005a4163eec06780050ada17848ec82d1088220540a0813b0fa614942a980bd016e0b8400c8feb1a2217148ae8551095606542c38086826b175c0c4882f240d017e0ad81df0a1e017c07dc3ed0816060a02fc0fb20ea194c287917702b6118400e86250316017c09a816f8c4a2724903890f11c62a2494f8a8e826b0f0413c903f0fa60b8494e813500e60f8209acfeb0bc212b4292865b121e2724043c86f1511017e3e982e1236215b402f85af0b66172495c890b121e3d9c7dd81350b0a1ab42be85811d7a2724043806302dd021e2b18086826b16c48ae871f0bc217242d985af0fa60b848d8856d026a0d140ac81770afe272475e81890362018c04341358fa60b848d8856d065e091409a86391d7a021c03189c902df20c4544413597ae180c9088279010e018c09a808323f627240c481b706fe149a043c9c921be033c030801880bf1f4c170864f0ada021c3c482330d5a065c4e4805f0c721a0c060859105760ef40b7405f8bae08cc0cb8653027e02a405e812f016e049c79f8b950032180c90891fb187a0f8c02f81ad19cd065e905813f017a04bc05b8feb024e12b209fc2bb058a09ec38a40878c4a021c069834502b204fc03189c90bae06247e09206827f27242eb8189027e437431c80c1019e18b478a413f8c4a175c0c4920721ba3cfc486890f019e02a47dd813f0a4a0652069c32f01a61652043c7d305c23dc42718087068a065c0938073057609e482a4197832e04bc05b868e832f0aec09982790b1240ca043c4e31ee21f4c170864f0ada1894197824717ae4844156827904f640ac00c808700e604fc292865b121a243c4e48fbb032b2a2454881b30dfe02520c5c7d305c21b4c05385e1048e078408186970d2648441628279025e049c7f584a683073f240bfc5f513ed05be23180c109e20b120b2cd6d04f609e4175868b02ba0cf419f817702de1e247de415d9ada09e43208245048e067c308415b8a1e194c27d8814829b05d42f18045033615b432787a5005225341af8266812b23740ac8094828b00cc8e340f787b241da072c14d142d03561f389f881572e8c1f38bfc803b2a542e586250cb2243400e8f430389007654a85cb003a189432c80e50ca600cc07b80d5008e203c4868f4301562a248498a9a81cf203c5a740d5951603948428047101e2a6a046c3d714a5022e4f089e280cf298c530900d14d9011e54a8183150e2a640728047003a2a542e5819321ba034406a8549185a242c7b381df22e6243442e80ad121e238c2b4864313e61dc43cd808b02ba1ec423688fc808f143c03380470cde2a22045c79b0b99011e07280670a1e011c3298625152a172c32c890d1e8602340ef8a9500662d3c5749184808f019c28780e5152a077c32986250b9619644868f43011a242c7b38d41008e01b60198ae880cf2a542e5801d01163c6c0a2815b13ca2a5478d85cb003a05144fa8625152a172c3298033003a03dc1188f1b121a3d0c036890f11c60514073837502ca1fd40338a9482cb46bc47d40e78c4a2a542e5801d0ca600cc07b82311e3605144868f4300da0fa40b280e713ee05c6205805482cb2a542e5801d1e3605144ef415b952a172c00e808b1e3605144fa8a950b96007478d814525bd053631290852126280a0a5c9f7210a27a20a2c90f1f76243442e890b1ece077c0b0818921be44fc45b408b828a00cc5278a950b96189400e8659121a3d0c329803301ee08c4036808b0c4a2a542e580330cb224347a1903b137905160198027804e294a09cc63d1641047614c82b8803b2a540c1801d150d04466758b2a81cf3c6c4868f430b9633ac5a6903b13cd007600e8970815701b4118808d871e0bac2038cbb1e3219048cd8d6d033602ac2de835f102a11cc2968f3906760112036c2eb080e0e2478c8d6d232e16f200ec08d003a01b41c78227023a2a540738f1b12163d9c0ef8033022242dc1f68ae9088a049640782d1024741d454c4111871e089c08e8b4f0816203c22280fb1699019e4e6879b11f6019c4ee406d803a023454a8f1b121e3eec0369125139101b608e8a9501ce3c6c4878fbb0222203c54a8f1b121a3d0c4f38189207601b461841118222282a08ec06b080e0e2432984fb102a41c40ad89dc81cf039c019811d0216297208ec227071e194c3ed917701f70b4483a40e781ce2a5401980fb0116042e4078a4681f700cc3b8905d1371039e1c48033029a291a046c01d152a023407285cb19d62a22045c033011502363fa8653080e0e24035881520e2056c4e4406b844e058a028d1bb085a0742027c3e71659007600e880f00a200744078a95003a039c046804f07a63c6c488892f00d603ec78d890b1ece))))) (q (q (q (ReplayFast.packedGroup 6 0x8400a803115163d5c54580330baa02942658a34814b46248ea810a806325dc4c18973006647544b54021802a143a00fc245001e177c3198683026500561ba80210712007c4098015101e00c43b48a87152e015e2ea8901121e238c8be910b01b5008600a8031003e1f344078375072a1e1c1968a9524062ba40104015803e00541c6838f102610d407d813e802b10d400f805701c61b4c1138813071a0e3c64f803105a21f34407925515d209ec3f687eb058a02f4060841f027e15b42f1877d0f060d3c68f8591037e1a9430680151ff219fc23c80610b8e037c08c87a907c63562018c4350882007c02b82d10f9a203c409803106fa0e241c68a87017618ec0a085e11e721b4c052835907820abc66240a58f9a187431d8f39014a05042d985b10b5e44dc1b982f701b204ec0a192210d863c9206cc0bd02f2295a052c1410bc204d498685968063015c168801f0f9a187401882e101b207bc1b39201078e0f1405280e1065249b469087ef0589036600f8031071e204c40781a28063007c02b82d11026203c1ca80e3006202163e6861d0c7600ac8138f3906aa00fe01f80f480632a541ba803080af007c4098085003e015c3c380ee80af10d400f87cd0c3a02141c7880f07360a1c06c8057152d03661c4838f060e1f6c212823115d23a1c07783eb0c7622c47bc87791c5e0cd45eb4085887e021205dca95003a290c5548cad13b10216042876901760e34203801f0f9a203c1ba844110261fb43f58545150e036454b85ab0c4a46cc2d3879901b746744ee40d9926e2a1c1a380d9078a0e6c7c089c9152e464c51940d9877a03641c9803704bd036627f91d11fb64a342804085803e1f3430e80bb071a101c2208813126e021469992f102f203bc31d81410bc2165c8b78f38810b02ec2208937003e204c3e6861d080e06541c680ef0c7605042f08f39010a031407f8f0b14ad03164c1896712e6464c4b540bb803e203c1ca8c9f00db204c1d44015802a06dc8ec4031803a2fac079401f803e03141128fcf034247e42048811193e1c141ba801b072a00c40298d2121462a5412282c50c561be40368a99218a4162036c9db036a2772018c01f193e272454c80c5044a006c0188a951f9e06141ba8ca68063327c0628705081208941ca8fcf0b6607bc12188eb032e00c4319864b032e199434a401f80da031400f881100a62a541ba80bb0712036406d81610c561e644d2905681b72f2c6568a8081b323b454a40bb818a007c0298a9500da20441ba80bb1722297406d91bc8177476c03f8dd914e501fe0c48ca680db031400f8053152a2044315837500fe0e241c681cf00da27fc1ff81670f32415a03fc0c5003e08b4029807f137a0e3c071878f14ce20d43698e9480ff031400f881100a62a5403f80bb071e27d205dc37517da440459d407f818a007c4088053152a01fc1c7817e80ff03141168053072a1e3c07186d307ce4974753405d97824b8c5e3401f803e0e240cf401f8882007a025c9dd205a276a018c4eb0775007e21a801e804328cc8de89c8803f10fc0cf838f060e03141438811003e0cac19a903f078209e4018804b15d2353c7178e41004208ec43a8fd70175012e132826304d21afc926805d1ea900c619a838f018a131c01885570bca01fc099924c803f0314408819f071e0c1c143804b15d2353c72e8dfb003e06f411d8e2f066e0ca474383c1055e0ab474184cf01b106f657488751fae02ec720840318423a143a08e808177353c05d8e85260a1ccc7e6892b07e9012e0cf838f018a20443ff84c70aae47b4574804a836f184c1e2401584ca098c33d8015060106d63cc87bd0ee2254447d41b1955a0f9c58041af9fbe29420d5c9c714e647cc53641a395d209620cfc075153103160628814827f04fc54a4197866a0cdc194903f1eed04d6018839281f7178c09a80fa832b004c0078f3c827f0074554810f1575031606280ef803a2a5a062c40b0fa603bc64f82bf163a09e4155839505c20bcc196832b065204fc220840b1f9e48048e085b3034216540628254827f2c7413d822105a20d9c7e791c10e6216cc0d086731efa348409f40ef832a0e241c680ef148a28d44dc8631148503be0ca838d07122964543919301dd06560cb8195071e2a741f38abc832f06541c78a87152e044c54c4195832a29441ba89b9152e1e6c7f091ef23fa24043b4890d14763dc42f08767147a025629e8094832b0e5454b8193800a2a620c5c3e71719060e1f38a2e82df00cc03285d70066189432c890f11c601940af919d23de169c8908a7080cb01944e241699c0a07dc6cd414d9f161d8c1de8728828348547f9921282674b3c09941359fb646ec8048591002235bc81f40fb8bc63f6c0158595207e05cc1288f0c81a70be48a940cda422165a043c03500eb0f9c543406d87ce2792022c38f02ea178c175919b008a0cf40b48ad4806b41d40de800508c2143c329838f22ee102c1c78227003a05343e98ad102ea178c0ef86252362451c485890f1ece238c46c806d03261e6c7ad80cf12e2072c8b98a93010e070403a8a8f0d921c7401a8769207e034c1a240878fa605d456885e32276075c68b85c51ff24574300824503c20bcc8b8406d803a0534544405f8da6029c3398086800b077c312800501f60dd44e48fc9026a01b41f6806300be) (ReplayFast.packedGroup 6 0x2c071926f00ba4974018404f8052002c0298a950f1e0b4400a822d088a0f9c08783d3009e05f408480d5080e2822027c3d3021e0f9c00580e324de013c2038c011ad602aa027cbdd1ad62f8a014c8150052017c0c5840f00160b4400a8445044e0f9c0279193148900a6287800b05a200548bb822700aa1da40148b3900ca47f40364029801600541689177044e00a40c5406d94c2021c5ce406593fe021c4df4055902a015402fcaa91556021c51a405580ca005400582d122ee089c09f840b0112017c1c9809100a9017e00a800b05a245dc113813f0816017c03681830472057c7098e1d0e8e387a048c011017a00f415d8b591e1a33f433b9037101618e40a6406d9c163f6c15780cc80cb005400582d122ee089c014c029070647dc0b740298052019202ac393017a17c2025ce17062e0c641848e08803f012c4cf400b803e204c54b80030015006e2f18fdb244a4024015400b80da006c1188055017603844cd801f101e09dc00d8231050e296c3cc864703520d1c21281df16b6319c7b090bb0f86241488f893d10c224a44ae89630b3a16840c78191019e03444568f57060e3ffc54a862b015a17f40058825105220b4454888d113e02445be84b504e60ec41c382e722f902465c184c51e7621340488b7481c3007c407806d003608c45c780bb803e00747ff880f0176036452780df87a6294a06cd085151502ee00f801d1ffe2d22036c01b00aa08c454b8443003e00740ab85e30c760054203806d033645fc3e6819501761fac3c180d71f7a09ec2a240d7a44a482416240bb82ae18ec0cd917f0f9a06540428f390b1e23143858fbc80db066c8bf82eb1ada2b4430486010291015602a8a97003601b4001823081231b7439085470e9901b600f880f0036087403640559026007a00dc055003602ec00f881314b5006e001801a80ab17fc02a401b81b2035c00d8549017617543cc862500aa0fb4203920514a5006e06c80d70a9202ec00a801f0baa1e64528801d0c4a015400d83ed238602441bc837f149e3ffc4de409181220eb206cc0bb0216007a06bc01f1026266c05d800312d902ee05d801f01a7204c54b40bb803e02ec06980df01b203842ea8015098619144858d4101ae00740a58fff03c62cb2070c01f0176036400e8b5f00aa0fb483789f71ffe23c206fc0bb01be267c2ea80e1121645a2070cc67131d037e06980d9880e015206bc7990ff20fb402a40d3803e204c13880bb901e007a052cbd71c15015600a805481231d0472d408f87b2035203fcb591aee382a03aca95024229b4895807e80b31dc40b4404b809625b2021c34502a20cfa00fca99003e023c0488811044a08ac4e48971008628cc54d89151515010e00a840700b2291c1f39157008628d202cc015080e034c02c80748123024454b80871465023e54c8a89011e007c05282251466255c54d40a59022023e04781a9003e08c4048c003152d023e00f808f04562722047c01f011e00d4519408f843a000c4ec4035952e2a2401a8113150d0166175816502ba2a54433833e8087059454a401f802a010c00d82cf003e11141f6840d081e272401391dd10e625942418b0121de2b32021c04300b2005400d844880b3007c00d8043002a1114408805907da102412b8a8915362a6489c895712be0b7c51a405987da276c4e689dd2272258c4318f1716e626e2027c033005226e2021c01b0086143a014c08713e9007e2878015003e006c167401f8052327c00a804f003629148bb801f07ce28d2027c0590052005400d844522ee007c0ef81b104ae013c555401f8bc605d41d2801f2416125a02cc01502e100a600a805902c600a440a84dd05d2328c17b8d0a8053058c95480290122023c0c081d080b3016464f8a3280b3005400d84450816077c54d8a99009f35a4544404b87fa2632021c01522ed00c63cc87711112434a010ca131386175407240158042005440991b8802b00c40108053152a00541ba8043139e204c4088acd23b62b3a021c0e3102649bc5618acd25c62b12010ca970062012c0108043002a013c480890b1ece350402c80d901ae0e240528a47210e28da052c6252106473a02cc901121e3eec00e863b06ea273c06f813707121242027c38d071e06a431285d5009e0164312908301764754556404f814a2b3c8498a388097203c01040318062204c0258015009e03841c483d915790386025801501ee013e5668aaf0712013a06ac0d51429012e018881300620dd407380e101ee0e3c0258a950bbe18cc07783d9034a2c02077c38f040d012e025818d07b22c048449010809727741fc804a81cf0d1c018801506ea2b340708acf01ce06346538a950bbe18cc437895f09a6434a073cacd139e0e3c02740e1902200c206dc9cb071a2a72018c03100420dd406d80d707122aec4ba85dd120200cc00e890f146e18ec7dd848d20da303455940d7802a203c2df803301be0f4c06b40df953e464c51c40db806206a4010801506ea0d1c1ca80db01be2b2c1468ae3101e2bfc843895f1f7606cc892853081bf0634019801d0c4a175c78891ef0cb2056448588531ece2b0c8978a3a81b725dc4c1803307ee25aa018c031071e2722018c015004200c406d89d9071a2aea06dc0a5006602ec407838d01b3277484289b8817728dc84280e6814b2abc1c689ce8063)) (q (ReplayFast.packedGroup 6 0xa9414f930b06b638da01fc0750ca6015c00e880f006a0014035803f08722a0c3c382310c7601ec7c78069252241a438780858ba60a2c0fc407b8f0e18ec2b68897068a05dc02987e9050a48f40d34079811626ea01fc075000a00fa035c6530462078c002806a80eb015c00e8fff000a203c01a865300c601ae05881fe80cf2ea48b14063800a479a02bc50f006b00d400dc40708c2006c002805700c60e240358cbb1ada3c648cd804f20e21e147d8824e80c7015c2038461000a490c91a8f390836484202bc46100ae0e24175833d067e05643b4878711322a5202fc43f0882017602e82950542398202ece29053638da02bc00515060f945434045a4ba329200dc01b006b203c00287fb00b9006e203801b071200143eb8653006a001400d80450039006e0328063080e001400d805f06ea0b5c002801d0c76113c3e680330ca608c461c80670b9200cc32986250cb2243c471863b046215b406280af00da4084061923d0076165c3b4917d00ae2ab2036cd8b052a3612033c63b0f9a0e140a08c390fd60dda02fc0630066194c118805e8037006c1f28b3a80c7018c032c0051505018e02e8063003a0014203838d033645fc16b863b000a061c1c685e3033615b403281d702e6014c3f5802b00ce08fc3d384f506e22ea418f40678c76117c795836c80cb18ec0c385e30386253c81387eb00a5018e1c6805f880e037202ec00500362cec1f28b1080b3013c03490d880ab15b431c80bf257d014e6cf81bb0605006e00d87db02b501463f8812d1fa2244a027cf7f22a9011e6dd8fd11d4501067f28106807f194c01ac23106d500c600282d680434c2c920401b87d200141f38b02802b27645658d351485002e3f5833e800b001406980210036005400582d1070228ca00dc03101b2005400582d1000a00844078381148e00d4002880f0036160a01ac005004200c400582d1002a0e0440787368037001400e862500160b4400a80210702203c2ea80310036089c0718fff088a0fb45568799006a298c0208a64806b421454f4021802a00c401a804f008e00fc0a286250066194c9188ce3121e008416f906f14dd00fe0198a470b0600cc39b40358baa00c400d8005003a18ec0278047006618940338901006a00fc487404f800a00c400582d1002a089c222880f0066108a01ad0850b8100c600e80150062101c0b2801b150d00c6028801d000a1e1c6ce863b002a3a5c0ac880f009e00d40188053137a24d44878fbb03662942029c5d519d6279c574906e80a3006c02780350baa0444527404f800a203c018801d0c76006c00a8901121e00fc3c38d9d1d2e0564480890f1f7627dc0d98b4e807f44ac5008b9f026e21bc2f08bc0806b002c00a822e8063001400582d1002a089c22280e3003a18ec7ff85e3010a06643f5877d0062035c5ca816d00f600fc00c401b8036014c01980de803700740028035003600cc3cc85d51202243c471805100a6013c41a80550f6d013e00582d1002a0b3c18385e1009e1da48be8055870626e2029d193006a2722028c901121e3eec00d8035006601440d789bc80a3463c8c989e6806b002c00a8035044e078a020c543240900fe0f982790645006e01f801b000a203c1e98033142e464c53a403f800a007400d880f006600fc4fd8051002a10ec02c87cd0c760c1c02e805502823ce405285b10b663c941c9837100821adc0298a47232633bc18d8a1a80bb006c002880f003a014418385e100aa013a01fc033060e00fc8c989f680b3367402ac76900a718947af89dc80a30014407801b00660c1c00582d1002a111416783ed0b0600fe89581aa8037001400e863b060e002c1688015044e038c029805100aa00fc01587eb003501562f1800b002a12845ca40518bc602f45ca816d00a1014e00582d10c760304389801b80360b12028c0b7059500c6005801505a2089c018404f8c761f3421d8140808f203c00240358016089c00a82d1059e095c222403181821c4c6ce8051058900a62178b9a804f18e401540058016005412d800500160b4400a8035045a014c2228a9507da00a42038031008e009c580404798de0f643148161139d00c600582d1002a00d411684450052101c0298a9507da0014071926f194613740ac806300622ddc4688b7e806305641ec86290599009e56680271a6a276a014c029001600d402982d1002a08b422283ed000a2a6454a862b0b9e002c1688771008e00c43148c7f0d8a058437c89cd13721cf40ed4047952a431455f89dd06fe4162014c00b006a014c54a82d1002a08b42228029000a108c0058015045a179c0cc80530a2249bc1688ad120020064690827905760b04123907f21d23d341978059153100d640a80058052001427d850e800b00144088a4310222e344088034800b00a4002804f0a1e102c3e982e11202243c28787d30816011c005805d0bc201545288901121e3eec471890d1e4206cc51e87670ed2025202ec8e3106a333451b40558bc201e475d404f8a1e002c00a82d1102245dc1138192800b00a4408801500160b442879177044e26f400289f48053013c59d80291022002c1168053152a0b4400a844507da013c1ec805500ba101c0479157175d0176005802900a6204454a82d1002a08b422283ed009e01543b8862b0b9e1e3c03a803118fe1d1c73240558b9e) (ReplayFast.packedGroup 6 0x490c1838ad51962001454182e3084a005421d8033064a36040118db4806700145418425053634f46c18dc7035a008e1ce83491f263e9c1c340159b160a6c6cc401180061fac00286a31f522b5492187871eca32c401f8a83088610e498381d10a060da40088d911b1a363c69b8d7b035a0d244e64011854a07dc7004003802200147bf80030d3e093c01e817b001e30ac5418a951f4a0142008c0051efe000c34f824f007a05ec6158a83152a004422180ae80230014001869f08dd001e0fb83ce800700fc002908f000e3ea461186730cea19dc0018443087200443e6813919860f1a008c00515060a0c01191428007001454180071f5219cc33b808110260044001900b000a2a0c7d486750506021401c803f006a023400a803300f208c200ac605000a2a0c0428c23015200fc7bf8221025e12a400e804f021a17240ac8f3f106a0052046c127086603e4669808c802b028404f8ef08007001454180071f5219d4339867701020a0c04280391026203c008803f11ea04e413080cb01920034110924f011a000c00a40a185160a6c76f4081800a2a0c3e68f390272330c042843b2421001e8478011000a3dfc54180a5010210ec00387cd11ea311c0508a94802b005457f4007800a02947c78006810302940038813101e00fc0028f7f088a020401e824f0cea11a47c78409075102968478011000a3dfc221843901020cbc8f1800515063e3c9834081800a2a0c0bd8a9507be0a9474c8e8b1c0100460028a83246a48fc0088e8f260e110c0034011800a092c008800f049a19dc33a9235211e1f340408301080e30da050c0a105320a6c6e48dcd0aea360a040c7cd000a30fa01fc0051efe49cc076803f246a48fc052403f800a03b4194803f0156093c34f8435010102ae00292731efe03b40078039014a3e94056403f800a49cc7bf80ed02f62a0c055800f00720294272803e815f0f7c1488e4f1be615d472c405180a209d2056c00524e63dfc076817b150600fe21f844104ea2a5401f83de814b05ec0028a83087e110405240ab800a49cc7bf80ed02f62a0c12786750d3e10fc22080850506029654a83df0532028628282a51a35014601f80511a35023e3e6808e813f0a4c769409d880e0e246b691971e31020681f8f3880fb02fc8514077800a01745414075902601c2031c3e9167500360388813152e00740388fff00c60032038c005024501ae035829505423bc2035cec705363aba02ac0050931012631c92170b2d011e900926d041e3c8a00dcae900362a5a022c0051fa100ae15e83c8801b01ac0028045008e1f3402a8049001a00ac91a824b0072001a015c035000a2a0c1818435078e146400e90010a5217b2006c005150600341258303034e1fbc3f5802b069501260028a83008a01541138071008e1f34024806a80e301f4660925d0da63a8a024c1d1000a2a0c1c58303110a069c3f787eb006e01241b7802b89ea00ac00e4055808e1f34022806b044e10e41e381f303e210fc818805503a20ac400e405580e202040e84047800a02c4541404580d6001454182272302106c02382dd00aa01f403880770252011413e835b00e9011600282dd2302400400e823d0da6011202ac04700d6089c02a801d1a3e10fc22681d080ab089c0028a8300d6011c02a82dd0836460404c80758146224411e801c80ab00148c08fa506b6028c3e6843f03a202d42f18c750479011e002806b08362a0c1138075008e01546cf91d30275015600281a91fa2203c64f8aad01b6463c51a4047800a2a0c20d918100fa01c4369925d1b76011c04c8c3d04ba1f3414088710c7a01543554075844e0014541806b0836111403a807d0da649746dd8aa3187a0d84095854318ed01d60e88075013a3e9461e8492813b46046cf88711fa2026401b83b905020b649668679221d01d633a8281016a026431d85e311de01d41b6406b967218dc40985e70452203433190730a4a1554026806a8103004c040408d9a06093c33b878501190256277802081230c0c2218912811f1024188400784de001a046c3050681022e16187f11505021e25d86e909f101e62878fff0039016e050809d00b603aa03ac63b0f06040c22c86a680d72ec45dc81471769019e5d48871110a0ecc1b140598066104a02bc05705420a7c6cc40579b0a0a9471b4051851635fc2ba8daa807f0a641488e110aea3b3a01ac0350a1e000c1c6838906ea00d40028653101e00fc019862503fe01e48fb83d3149900fe01a80030712022a001c00300ea00d4002803f07da2a0c299906f011900fe0028a8300ae00fc03a801d0c7600d40028051088601ac045878700b2010c03d808700ce367a045c3e50161019e31d856d0fd20d8c033407b8c7615b40d38303110a02e43f587e909d2027c52b406b8c762404486885d00d6113c03d8261010e0acc18140879eea02641b181f50de621c411e407b9b3e069c3f582b509c901ae31d856d00b222bc44b815900d602a46cf80e9034d01ae312840503f6079451c405180ae00fc03a801d0c7600d4002844504da1e1c02c834502b20144480806b121a02cc42e83d7080a28e2028c63b00b21e1c1a2817702b2010c08d82ef1ee21b4c03d805126161fa4384870f16623ef405c8087106a365a043cf3f21d6175c292841708ea130203dd25904fd01ae2ea8a3d1e7e))) (q (q (ReplayFast.packedGroup 6 0x13c409930909de011c27a8c7902963a8c08480e50085011e11592c0808700842bb90a9068a12a492e40318882019400d800707f6013c0198001110a40bc07284f500620e3c02187e901d2295c02040438066001c1fd8031071e0194084801b205e13d427780e5088210d402780010082090c52b9055102a3af4287404187f6019454a8577008100c603280070061004e1a280128067001c1fd801b00ca011c01983450882013c52b8a9510be010618692828067011c0198435067e001c1fd803700ca0004442801b00ae01041db83b505f50106006800707f600dc019843507a2019400d88850002015c21d804700ea01ec07e915f249100ce00383fb006e011c0328001110a006c019844506560f0402b80b909b20bec3f4850e8067003400383fb006e11041e88047008601940978315022a049c03a8001110a006c019804100af013c98487e901e501067b88205008100ce032801b000e0fec027800d006e11041e8804700860cfc15b8115024e056403a80a900022214179803300d21fa407584f51ee2109c09c8f150b92018435b805680d3019400d800707f6013c03a800d01524c2408784f51ee23c5436585c900af3a8c41a8f3f0009011e0238062809f1fbc27b9308808f003400383fb00ca0c1c01080318882047a010c30716b2407c705401b8056001e041803100ea10e42218065004204c408b80070552036461e920100364872003c08300ea001c023801b009d011e023804f806201d40418007001a0962023c0830e6e001e0188021022e10e40418141000e01940479261008e1fac0344047810600c401081170872110c10a8617042e170c92886190c0e498421f8141011e04c403a800700ca1fcc027807d0176492417f80468043110c03280070042110c018843f010605040328007001a015c3f587ef0fd2032407b801701460274927802d0642018a04ecac72426046c11e4083824a00c2034c4d30231011e0a683a3175614d45d3404187ae14aa01ecde7051e37a2009ce0b00c5004619f8062801f032406f8e910142011a003c0070872003c032800307d201d45c6400f8006019400e850f242201a41e040078872110c03280c9001e00c44678003016e042c090809d007a010405283bf000e3c8c02385b3248d001e0328443006202dc085809d0082029421f8439007a309c00188cf001e3a4c0a480070ce619d4124801115d20514741401180ca10c400980af0886048400680c908720b1c00880050c42027c8ae871f1a0a33fc041813d0a4a196c488892f1a45027e2d885b70b2a18fc070400780ca110c0078e93006202dc085809d184e01041df80a5087200f409088cf054e055c00d80a71016001c2d8841c808310fc21c8031007a019405b810b00060d0481f86a301ea0a9c33e878b0006019402085b122ba050201ec065001a02dc001803d02b6027c33a843101460f143e9814082b700f41978ffc801f01940648439088600c44678c2708e602dc0858501082a02743038639207e311c54a80a502b6003c04f8699000d056e03280c90a0218e454a84fd0ab210c433a86790d9e001e221843f000e0f7a0abce83054a36420a9cca118f615d4655414d9ca20a3c719414b80ca204c087891e829339dc1528d8e80c316bc2d98060828f40bc21484f7012e026c3f480f8828b1c0419940818192032c1ee8080824301d4046411f810a047c14c82950516389c8df8d88823f391c148828f1b1646fc714411982320a4c1478ec082333a7c1508eda822300bc01b81d0820b03dc00791e480c7048408f81051672204c0314105820a04640888b3c8233019440780628223463c01a8b2a80ff19d408c404f860e01fa020c04f008101a603481108207040c0324143886201920a0c0751029038e2b880e2827f0c9c6ab413b827632cc14d8cbe82770a541508d08826704cc777413787320bac1cb4135826a0a6c1508d56826b359414a8d5a82670a84756406d82660a64036413380da0a7c714412b8192186a094c7650fb1048e02685928243019408f41198cf212ec8874023850e008a089c28720050446143844e809f0a1c0274041850e0102029c28700a501a61438068821f0a1c891410d850e06e2085c287083504261438432820f0a1c2334103850e11a207fc2871f5103f614383da81f70a1c88140f9850e148207bc2871f4903d61438f3281e70a1c62440ef850e0982076c287078503ae143836e81d30a1c91e40e7850e0e9a072c28701f1038e14380fc81c30a1c18e40df850e25fa06ec28722c5036e1438f3681b30a1c7e84009850e002206bc2870591035614384e481a70a1c1c840d1850e474a067c2871fc9033614390c281970a1c92c40c9850e4602062c28721c5030e143825281830a1c92540bd850e0d6a05dc2870bd902de1438f8e816b0a1c8b040b3850e32c2058c2871f2102be1438152815b0a1c16c40ab850e3dd2052c2871f7102861438efa813f0a1c127408d850e0b52040c28704f901e614380ca807f1c4c541403981822a0a019c4071ad9008e309860d0c32025c91e81b903a10006000828b051e32ca008cf9913a900164ec837f1575000e002800319621fac0088023000a2a0c14c82a503ee3852011c01100061fac00286a31f52490c3c38f651506008c6e1829b1b61008e01f80030fd600143518fa90022) (ReplayFast.packedGroup 6 0x198404a404587f613bc015402182020082021c091007101064898038807f127c9608576807300fc0458039010600aa00dc5b500b6147a009c0b30036004c1fd403b910a000407440358132025c442800105f5006e3f580b30d3630f498480c50226027c442800109ea13dc373808701d2026c01a801b103d00d60a780b300ea49bc80e85770672318c15b881709b24aa4120401b80360884007403385a60002014c235061500465ac8010804711040074015a146005200bc0170192020405081f10c35007616983fa802b02d4257400f803a00540038065001e007400a80650132050c33a80fe803b001c0328085002a30ac1854015800e019400a801d05320a44723401580ca001c0118667002a01b460e80650fde041a011cc410532324a00ac0151cc20a646cc4015854a0052004c00918560012010cded1bd615d46e840098012000c002400980ca00144678008803b36241458d8a80130074002832f00ca009c0048021000e019454a8c1d00a1008631c9148803b009c00280650012030c3bd80c1019e001c019810500c90026059876106621fac89680cf009100160038065000a00241fd809300271bac3f580c4801300143b0800700ca002400987eb003a11140338c3d0036104420490190146038a00ec7eb065a4862009c00700ee00260328009000e009c015809900f200ec81780d300423e8c2184009800a1d840038065001200ac438813b013200741df83bd002610c2010c065000e01ac04e8441015201d40068221024e04d4254848915c6274c51d8ce70bae06b479f40138976004a00ec0070012011401540138cea186c03f86390f1500260028761000e01943f5869b09ee004c1b188850036000411080e5060a03e41b1801b044a019400487eb0876186467b881480270194009805f03de006a009c0050fd610ec03292af0189003e61e805c800b004c013800700ca00142b68639001e10ec00e8651044200841fd84f514ae00dc0748f15016a18648724021801e007421d8013004e001431c806500be008478a85b301490076002801300360074010c06500be009c31c856d000e13d42738ba90c360efc038401d8036019405380050026009c31c8f150b5a019400d86eb0ada039a007c013004e001431c856d0046001c032800f00361bac0108f15003a16b4222804307661d9406e402189ea01b200ec6390b2e0544195901d00d9003e013863900ca0074023800e803b009c31c83fb14ae407c19584cc800b008c03a8013000e0194002801d006a11140108c3d00360adc206806900520bd42bb8344806b004c013801d09ea13a427b8005152a008c0038065006a006c1b183bf00be30e4071861b0aee054a01ac4350026009c00e84f509d213dc0028023000e01940ce804100be0d8c1df926c803b013c002c02300ea004c00380650882018461e8057006a0d1492780d505d600740024035800e019402b8a9502fa382c014803513fa058408e8d7c8053007401440a581a20862030c4410046001c032801b07f6088401080e50aee0182034c409081a0bfa021c4450766040c17f40238026009c003806500461fbc27b83fb0dd6036c00380690085008e003806500460fec05280a7877e032a052c0130046001c1fd86eb00ca2ea403e80e68047004c61e802709de13d4011800700ca221400d8001010e327c75b82fb0fd204a2011c00d000e0194303861702aa017c00d83fb043a008c1c6838f0801017e30c860d0c26181c1de80dc8027019402f8007005602941de83bf01260264032813b10e2004c01b80fb015a00341e8863902550296003805481471b9c3ec409f89de4c2204ec13305360a54762408f80960cf4031407d80fa0a6414f8cb2811304b4169408380ca0b6a038c0bd00c9009e0138031800601c2013c031004e001c1fd407d989e0a54622403180621bac01380651d261c64349869b00d3001c032839f1b761ebc220805780ae0a7c14c8ea880af36cc14a8da0809f001c0214047808e0192018c06500623a4c013800700d9011e20480bc808701b4032403380a22a52018c00700ca4c24013800307f5009e6158c3d00ca4c24817800d01de001c44280010fde1fa43f5801b00ae03ac52b82210076010200dc01b004e1a6c3f5800700ca00041fd88852612043c03d803300623cb425e80cc8063001c1fd801b004e1fac032930909de0c5400480308067001c03283fb0036009c3f5930909de0c5406286e7021e013c0048001110a03a4066920b1e5a00c6751802f8e961cfc0234027800e019400083fb110a006c37c8033009e00c4021806900fa40bc27784f5004e2a54017814708521a4c387809b1d461eec041834502b2070c25488f9052d020e0448814805f001c03283fb205e13bc27a802f006e44ec1a28e0b010631743694083800e019475190ad24b901f6034803100ca006c00383fb006600044428111028e001c1fd80690062044403282b70036013c0198001110a01f43f4870f018d01f6032804f00fa03a404d810d03a101f60038445100a49141db86c1002101a600380650062006c1fd804f00660004442807d088a01a40748619100a1fa403d9245076e0cfc08f407d8066010c118407b809e1ba407c87190fd20bea034c345023d010e018801b0066010a030c34500c5011e750828f1d65010e032800707f6)) (q (ReplayFast.packedGroup 4 0x109c0768122803b225c2b8801d00f5000640e80b9017e13bc44b812d022a000418a807b003a00a458e820b005a14ac1e68592805b13bc906402983ea0dec09140158036008405c80bf008213d427484ef003e1fa43f5870f009e225c01c863d24de203463c8015025a04540938001062a3a8c017807b003a081439940158cc62b1c00e803f005a0d0c09b81f506ae0052010c039011a0fea00fc039011a01043f4801b009e225c01c83fb0002011401a82fb0da61fac05f87e9003a109c27a8f71003e3fac2bb8073094e00b41a185e5103a04dc665839700de07d200ec897029e007200fc8970d6605ac00ec0e30685006e00d803905a60164014401b808200e40238039003a203401c863d00821fa400d80d70fd6013c44b84f501ca012400f803305f6026c08682d3062a04fc1858209009a2a540108990803f03a401f821f1b79006e40680410fd21fac0278897007218f400d805105a60fec0008045007600d407282fb06860b4c18a83fb01e207d408682eb076a035c755813f003e013408082a30079014600d880d0e65006e40680410fd21c2402788970072153400d82d30e5e0fec00080350d7211d40288d3307e6197c185401b80821fa431e801a808300ac045803901120102028c4b91b81013e03183e50071012663c881c808f) (q (ReplayFast.packedGroup 3 0xac00580990002225c001800d00ca008c002903f09fe0cf405684f924ea005c2bb401180ca008c002808f00260042005c0090002018c0078003001a01940118005207e13fc0058b590096024c0be858d210202c2001c031000a01940118007011e00440098093006e014a000c50f0006001c00080548017012c0098b588003143c01380650c7a001c3f4800300020d8c06a80ab00fa2ea41ee40098876003a000c001009e0054011800900150056021800180821c3c027803900361fac3f4801f004213bc27a80bf0172007400084a900e60062000c039009e010438787eb0fd2008400e8015003613bc31e8001029a) (ReplayFast.packedGroup 0 0x128031000e002400780030022024c09780650276)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32508 : (runProg 6 (evenMask 217) (s32508,get4 s32508 0) p32508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h23 h30 h56 h64 h78 h84 h87 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4257 u20 20) u23 23) u84 84) u87 87)
  have u81 := (R (R (R (R Z4258 u20 20) u23 23) u84 84) u87 87)
  have u33 := (R (R (R (R Z4259 u20 20) u23 23) u84 84) u87 87)
  have u97 := (R (R (R (R Z4260 u20 20) u23 23) u84 84) u87 87)
  have u14 := (R (R (R (R (R Z5074 u20 20) u23 23) u78 78) u84 84) u87 87)
  have u60 := (R (R (R (R (R Z5337 u20 20) u23 23) u84 84) u87 87) u124 124)
  have good : Claims4 f s32508 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3238 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z747 u16 16),Z4990,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1594 u23 23),Z5730,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2314 109),(R Z7184 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3498,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1091 u81 81) u87 87),Z5312,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1847,Z6188,Z1847,Z1847⟩,⟨Z2522,(R Z7372 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z360,Z3719,Z360,Z360⟩,⟨(R Z1304 u81 81),(R (R Z5417 u20 20) u84 84),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1994,Z6464,Z1994,Z1994⟩,⟨(R u56 Z2749 56),Z7803,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4793 u20 20) u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1426 60),(R (R Z5565 u23 23) u87 87),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2195,Z6905,Z2195,Z2195⟩,Z2982⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,Z5024,Z811,Z811⟩,⟨(R Z1623 u87 87),Z5956,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2331 45),Z7255,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3572,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1113 30),(R (R Z5342 u20 20) u84 84),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1879,(R Z6266 u16 16),Z1879,Z1879⟩,⟨(R u113 Z2556 113),Z7417,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z387,Z3813,Z387,Z387⟩,⟨(R u30 Z1324 30),Z5443,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2047,Z6620,Z2047,Z2047⟩,(R u56 Z2789 56)⟩,⟨⟨(R u107 Z556 107),Z4826,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1470 30),Z5598,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u43 Z2218 43),Z6936,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3375,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z5202 u20 20) u84 84),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u128 Z1670 128),(R Z6038 u16 16),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨Z2382,(R Z7312 u16 16),Z2382,Z2382⟩⟩,⟨⟨Z289,Z3616,Z289,Z289⟩,⟨(R Z1145 u94 94),(R (R Z5363 u20 20) u84 84),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 Z1931 109),Z6336,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2617 113),Z7464,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z404,Z3860,Z404,Z404⟩,⟨(R Z1356 u94 94),(R (R Z5522 u23 23) u87 87),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u56 Z2065 56),Z6742,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u56 Z2847 56)⟩,⟨⟨Z596,Z4925,Z596,Z596⟩,⟨(R Z1513 u94 94),Z5624,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2238 107),Z6980,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨Z139,Z3451,Z139,Z139⟩,⟨Z982,Z5235,Z982,Z982⟩,⟨(R Z1779 u97 97),Z6088,(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u128 Z2481 128),(R Z7339 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z331,Z3671,Z331,Z331⟩,⟨Z1255,(R (R Z5384 u20 20) u84 84),Z1255,Z1255⟩,⟨Z1967,Z6418,Z1967,Z1967⟩,⟨(R u49 Z2692 49),Z7646,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u14 Z472 14),Z3884,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1400,(R (R Z5542 u23 23) u87 87),Z1400,Z1400⟩,⟨(R Z2098 u120 120),Z6812,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4955,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u30 Z1534 30),Z5681,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u107 Z2270 107),(R Z7063 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u30 Z3177 30)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3246 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z752,Z5000,Z752,Z752⟩,⟨Z1601,Z5737,Z1601,Z1601⟩,⟨(R u109 Z2319 109),Z7191,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z194,Z3517,Z194,Z194⟩,⟨Z1096,(R (R (R (R Z5328 u20 20) u23 23) u84 84) u87 87),Z1096,Z1096⟩,⟨Z1856,Z6216,Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R Z7377 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z369,Z3756,Z369,Z369⟩,⟨(R u30 Z1308 30),(R (R Z5421 u23 23) u87 87),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2018,Z6478,Z2018,Z2018⟩,⟨Z2768,Z7834,Z2768,Z2768⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4799 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1440,(R (R Z5575 u23 23) u87 87),Z1440,Z1440⟩,⟨Z2199,(R Z6919 u16 16),Z2199,Z2199⟩,Z2992⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3321,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z821,Z5040,Z821,Z821⟩,⟨(R u30 Z1627 30),Z5984,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2335 45),(R Z7295 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z247,Z3582,Z247,Z247⟩,⟨Z1124,(R (R Z5347 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1886,(R Z6284 u16 16),Z1886,Z1886⟩,⟨Z2575,Z7424,Z2575,Z2575⟩⟩,⟨⟨Z391,Z3826,Z391,Z391⟩,⟨Z1335,Z5475,Z1335,Z1335⟩,⟨Z2051,Z6662,Z2051,Z2051⟩,Z2827⟩,⟨⟨Z565,Z4837,Z565,Z565⟩,⟨(R u30 Z1475 30),Z5602,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u43 Z2225 43),Z6959,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3395,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z929,(R (R Z5208 u23 23) u87 87),Z929,Z929⟩,⟨Z1742,Z6048,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7321 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3620,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u56 Z1216 56),(R (R Z5367 u20 20) u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1950,Z6352,Z1950,Z1950⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7484,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u1 Z420 1),Z3864,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1361,(R (R Z5526 u23 23) u87 87),Z1361,Z1361⟩,⟨(R u56 Z2069 56),(R Z6766 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u56 Z2856 56)⟩,⟨⟨Z606,(R (R (R (R Z4938 u20 20) u23 23) u84 84) u87 87),Z606,Z606⟩,⟨(R Z1517 u94 94),Z5636,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2242,Z7018,Z2242,Z2242⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨Z159,Z3460,Z159,Z159⟩,⟨(R (R Z986 u81 81) u84 84),Z5242,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1784,Z6112,Z1784,Z1784⟩,⟨(R u49 Z2492 49),(R Z7345 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z344,Z3680,Z344,Z344⟩,⟨(R Z1279 u17 17),(R (R Z5390 u20 20) u84 84),(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z1979,Z6426,Z1979,Z1979⟩,⟨(R u113 Z2713 113),Z7668,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z483,(R (R Z4737 u23 23) u87 87),Z483,Z483⟩,⟨Z1407,(R (R Z5546 u23 23) u87 87),Z1407,Z1407⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6842,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2946⟩,⟨⟨(R u45 Z634 45),(R (R Z4968 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 (R u14 Z1539 14) 30),Z5697,(R u30 (R u14 Z1539 14) 30),(R u30 (R u14 Z1539 14) 30)⟩,⟨(R u107 Z2277 107),Z7104,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3300 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z772,Z5005,Z772,Z772⟩,⟨Z1608,Z5767,Z1608,Z1608⟩,⟨(R u109 Z2323 109),Z7215,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z211 1),Z3545,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u30 Z1103 30),(R (R (R (R Z5332 u20 20) u23 23) u84 84) u87 87),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1863,(R Z6242 u16 16),Z1863,Z1863⟩,⟨(R u49 Z2532 49),(R Z7388 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3761,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u30 Z1314 30),(R (R Z5429 u23 23) u87 87),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2025,Z6496,Z2025,Z2025⟩,Z2778⟩,⟨⟨(R u43 Z530 43),(R (R Z4816 u23 23) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5586 u23 23) u87 87),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2203,(R Z6924 u16 16),Z2203,Z2203⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3327,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z825 u78 78),Z5056,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1656,Z6007,Z1656,Z1656⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7300 u16 16),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R u14 Z262 14),Z3601,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1131,(R (R Z5353 u20 20) u84 84),Z1131,Z1131⟩,⟨Z1890,Z6300,Z1890,Z1890⟩,⟨(R u113 Z2602 113),Z7430,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z395,Z3830,Z395,Z395⟩,⟨Z1342,(R (R Z5512 u23 23) u87 87),Z1342,Z1342⟩,⟨(R u56 Z2055 56),Z6684,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R Z587 u16 16),Z4852,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1492,Z5608,Z1492,Z1492⟩,⟨(R u107 Z2229 107),Z6971,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3417,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5223 u23 23) u87 87),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1768,Z6056,Z1768,Z1768⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7326 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z302,Z3639,Z302,Z302⟩,⟨Z1241,(R (R Z5373 u20 20) u84 84),Z1241,Z1241⟩,⟨Z1957,Z6388,Z1957,Z1957⟩,⟨(R (R Z2678 u84 84) u124 124),Z7572,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R (R Z5532 u23 23) u87 87),Z1371,Z1371⟩,⟨Z2080,(R Z6773 u16 16),Z2080,Z2080⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z612,(R (R Z4942 u20 20) u84 84),Z612,Z612⟩,⟨(R u30 Z1523 30),Z5656,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u43 Z2246 43),Z7041,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨Z172,Z3465,Z172,Z172⟩,⟨(R (R Z1064 u17 17) u23 23),Z5256,(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,⟨(R u107 Z1818 107),Z6140,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7355 u16 16),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3707,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1286,(R (R Z5396 u20 20) u84 84),Z1286,Z1286⟩,⟨Z1986,Z6434,Z1986,Z1986⟩,⟨(R u113 Z2720 113),Z7678,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z499,(R (R (R (R Z4785 u20 20) u23 23) u84 84) u87 87),Z499,Z499⟩,⟨Z1411,(R (R Z5552 u23 23) u87 87),Z1411,Z1411⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6869,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u109 Z663 109),(R (R Z4972 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1578,Z5709,Z1578,Z1578⟩,⟨(R u45 Z2301 45),(R Z7174 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3201⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u128 (R Z3313 u124 124) 128),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z776,Z5012,Z776,Z776⟩,⟨Z1617,Z5797,Z1617,Z1617⟩,⟨(R u109 Z2327 109),Z7246,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3553,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1109 30),(R (R (R (R Z5338 u20 20) u23 23) u84 84) u87 87),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1870,(R Z6254 u16 16),Z1870,Z1870⟩,⟨(R u113 Z2552 113),(R Z7393 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z383,Z3765,Z383,Z383⟩,⟨(R u30 Z1319 30),Z5433,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2041,Z6548,Z2041,Z2041⟩,(R Z2783 u120 120)⟩,⟨⟨(R u107 Z547 107),(R (R Z4820 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5591,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u43 Z2212 43),(R Z6928 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3339,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,(R (R Z5197 u20 20) u84 84),Z883,Z883⟩,⟨(R u128 Z1660 128),Z6020,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2360 109),(R Z7304 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z277,Z3610,Z277,Z277⟩,⟨Z1140,(R (R Z5357 u20 20) u84 84),Z1140,Z1140⟩,⟨(R u109 Z1918 109),Z6320,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2612 113),Z7442,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z399,Z3848,Z399,Z399⟩,⟨Z1349,(R (R Z5516 u23 23) u87 87),Z1349,Z1349⟩,⟨(R u56 Z2059 56),Z6719,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z591 u16 16),(R (R Z4921 u20 20) u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1506,Z5616,Z1506,Z1506⟩,⟨(R u107 Z2234 107),Z6976,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3434,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z958 u17 17) u20 20) u23 23),(R (R Z5228 u23 23) u87 87),(R (R (R Z958 u17 17) u20 20) u23 23),(R (R (R Z958 u17 17) u20 20) u23 23)⟩,⟨Z1774,Z6072,Z1774,Z1774⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7330 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z315,Z3654,Z315,Z315⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5377 u20 20) u84 84),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1963,Z6406,Z1963,Z1963⟩,⟨(R u49 Z2682 49),Z7576,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,⟨Z1388,(R (R Z5536 u23 23) u87 87),Z1388,Z1388⟩,⟨Z2088,Z6787,Z2088,Z2088⟩,(R u49 Z2908 49)⟩,⟨⟨Z616,(R (R Z4947 u20 20) u84 84),Z616,Z616⟩,⟨(R u30 (R u14 Z1529 14) 30),Z5665,(R u30 (R u14 Z1529 14) 30),(R u30 (R u14 Z1529 14) 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7056 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3153⟩⟩,⟨⟨⟨Z180,Z3491,Z180,Z180⟩,⟨Z1076,Z5278,Z1076,Z1076⟩,⟨(R u107 Z1830 107),Z6160,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2511 113),(R Z7359 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z354,Z3713,Z354,Z354⟩,⟨Z1293,(R (R Z5406 u20 20) u84 84),Z1293,Z1293⟩,⟨Z1990,Z6442,Z1990,Z1990⟩,⟨Z2734,Z7755,Z2734,Z2734⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4789 u20 20) u84 84),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1417 60),(R (R Z5558 u23 23) u87 87),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2177,(R Z6885 u16 16),Z2177,Z2177⟩,Z2965⟩,⟨⟨(R u30 (R u14 Z691 14) 30),Z4980,(R u30 (R u14 Z691 14) 30),(R u30 (R u14 Z691 14) 30)⟩,⟨Z1585,Z5718,Z1585,Z1585⟩,⟨(R u45 Z2310 45),(R Z7178 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3239 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z748 u16 16),Z4991,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1597 u23 23),Z5731,(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u109 Z2315 109),(R Z7185 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3500,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1093 u81 81),(R (R (R (R Z5313 u20 20) u23 23) u84 84) u87 87),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1849,Z6202,Z1849,Z1849⟩,⟨(R u49 Z2524 49),(R Z7373 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z363,Z3733,Z363,Z363⟩,⟨(R Z1305 u81 81),(R (R Z5418 u23 23) u87 87),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z1995,Z6466,Z1995,Z1995⟩,⟨(R u56 Z2750 56),Z7804,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4794 u20 20) u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1429 60),(R (R Z5567 u23 23) u87 87),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2196,Z6913,Z2196,Z2196⟩,Z2989⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z812,Z5027,Z812,Z812⟩,⟨(R Z1624 u87 87),Z5964,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 Z2332 45),Z7270,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3575,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1114,(R (R Z5343 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1882,(R Z6268 u16 16),Z1882,Z1882⟩,⟨(R u113 Z2557 113),Z7418,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z388,Z3817,Z388,Z388⟩,⟨(R u30 Z1325 30),Z5446,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2048,Z6640,Z2048,Z2048⟩,(R u56 Z2792 56)⟩,⟨⟨(R u107 Z557 107),Z4827,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1471 30),Z5599,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2222 43),Z6941,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨Z87,Z3378,Z87,Z87⟩,⟨(R Z908 u17 17),(R (R Z5203 u20 20) u84 84),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u128 Z1671 128),(R Z6040 u16 16),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7314 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3617,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1146 u94 94),(R (R Z5364 u20 20) u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z1939 u97 97),Z6340,(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨Z2626,Z7465,Z2626,Z2626⟩⟩,⟨⟨Z405,Z3861,Z405,Z405⟩,⟨(R Z1358 u94 94),(R (R Z5523 u23 23) u87 87),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u56 Z2066 56),(R Z6748 u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u56 Z2850 56)⟩,⟨⟨Z602,Z4926,Z602,Z602⟩,⟨(R Z1514 u94 94),Z5625,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2239 107),Z6988,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨Z141,Z3452,Z141,Z141⟩,⟨(R (R (R Z983 u81 81) u84 84) u87 87),Z5236,(R (R (R Z983 u81 81) u84 84) u87 87),(R (R (R Z983 u81 81) u84 84) u87 87)⟩,⟨(R Z1780 u97 97),Z6092,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨Z2483,(R Z7340 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z333,Z3672,Z333,Z333⟩,⟨(R Z1275 u17 17),(R (R Z5385 u20 20) u84 84),(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z1968,Z6420,Z1968,Z1968⟩,⟨(R u49 Z2694 49),Z7647,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z475,Z3885,Z475,Z475⟩,⟨Z1401,(R (R Z5543 u23 23) u87 87),Z1401,Z1401⟩,⟨(R Z2099 u120 120),Z6823,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4965,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u30 (R u14 Z1535 14) 30),Z5685,(R u30 (R u14 Z1535 14) 30),(R u30 (R u14 Z1535 14) 30)⟩,⟨(R u107 Z2272 107),(R Z7065 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3263,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z753,Z5001,Z753,Z753⟩,⟨Z1602,Z5741,Z1602,Z1602⟩,⟨(R u109 Z2320 109),Z7192,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3519,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1097 30),(R (R (R (R Z5329 u20 20) u23 23) u84 84) u87 87),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1858,Z6220,Z1858,Z1858⟩,⟨(R u49 Z2529 49),(R Z7379 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z372,Z3758,Z372,Z372⟩,⟨Z1309,(R (R Z5422 u23 23) u87 87),Z1309,Z1309⟩,⟨Z2020,Z6480,Z2020,Z2020⟩,Z2769⟩,⟨⟨(R u43 Z521 43),(R (R Z4813 u23 23) u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1442,(R (R Z5576 u23 23) u87 87),Z1442,Z1442⟩,⟨Z2200,(R Z6920 u16 16),Z2200,Z2200⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z822,Z5042,Z822,Z822⟩,⟨Z1630,Z6000,Z1630,Z1630⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7296 u16 16),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R u14 Z249 14),Z3585,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1125,(R (R Z5350 u20 20) u84 84),Z1125,Z1125⟩,⟨Z1887,(R Z6286 u16 16),Z1887,Z1887⟩,⟨(R u49 Z2578 49),Z7426,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z392,Z3827,Z392,Z392⟩,⟨Z1336,(R (R Z5509 u23 23) u87 87),Z1336,Z1336⟩,⟨(R u56 Z2052 56),Z6664,(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z2830⟩,⟨⟨Z573,Z4838,Z573,Z573⟩,⟨Z1479,Z5603,Z1479,Z1479⟩,⟨(R u107 Z2226 107),Z6964,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3399,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z930 u81 81) u84 84),Z5209,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1754 u33 33),Z6050,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7322 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3632,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u56 Z1217 56),(R (R Z5368 u20 20) u84 84),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1953,Z6356,Z1953,Z1953⟩,⟨(R (R Z2675 u120 120) u124 124),Z7568,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z429,Z3866,Z429,Z429⟩,⟨Z1362,(R (R Z5527 u23 23) u87 87),Z1362,Z1362⟩,⟨Z2076,(R Z6767 u16 16),Z2076,Z2076⟩,(R u56 Z2859 56)⟩,⟨⟨Z607,(R (R Z4939 u20 20) u84 84),Z607,Z607⟩,⟨Z1518,Z5652,Z1518,Z1518⟩,⟨(R u43 Z2243 43),Z7027,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3462,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z988 u81 81) u87 87),Z5245,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u43 Z1789 43),Z6118,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2495 49),(R Z7347 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3683,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1281,(R (R Z5391 u20 20) u84 84),Z1281,Z1281⟩,⟨Z1981,Z6428,Z1981,Z1981⟩,⟨(R u113 Z2714 113),Z7669,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z488,(R (R Z4768 u20 20) u84 84),Z488,Z488⟩,⟨Z1408,(R (R Z5549 u23 23) u87 87),Z1408,Z1408⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6857,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u60 Z2947 60)⟩,⟨⟨(R u109 Z657 109),(R (R Z4969 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1541 30),Z5701,(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R Z2294 u124 124),Z7111,(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3306 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z773,Z5007,Z773,Z773⟩,⟨Z1610,Z5789,Z1610,Z1610⟩,⟨(R u109 Z2324 109),Z7228,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3546,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u30 Z1104 30),(R (R (R (R Z5333 u20 20) u23 23) u84 84) u87 87),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1864,(R Z6246 u16 16),Z1864,Z1864⟩,⟨(R u113 Z2549 113),(R Z7389 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z380,Z3762,Z380,Z380⟩,⟨Z1315,(R (R Z5430 u23 23) u87 87),Z1315,Z1315⟩,⟨Z2032,Z6508,Z2032,Z2032⟩,Z2780⟩,⟨⟨(R u43 Z531 43),(R (R Z4817 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1462 u124 124),Z5587,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2204,(R Z6925 u16 16),Z2204,Z2204⟩,Z2997⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3328,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z826 u78 78),(R (R (R (R Z5194 u20 20) u23 23) u84 84) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1657,Z6008,Z1657,Z1657⟩,⟨(R u109 Z2356 109),(R Z7301 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u14 Z267 14),Z3602,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1133,(R (R Z5354 u20 20) u84 84),Z1133,Z1133⟩,⟨(R u45 Z1892 45),Z6302,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2603 113),Z7431,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z396,Z3831,Z396,Z396⟩,⟨Z1343,(R (R Z5513 u23 23) u87 87),Z1343,Z1343⟩,⟨Z2056,Z6692,Z2056,Z2056⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨(R Z588 u16 16),Z4868,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1503,Z5609,Z1503,Z1503⟩,⟨(R u107 Z2230 107),Z6972,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3418,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z934 u81 81),(R (R Z5224 u23 23) u87 87),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1770,Z6060,Z1770,Z1770⟩,⟨Z2435,(R Z7327 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z304,Z3641,Z304,Z304⟩,⟨(R (R Z1248 u84 84) u87 87),(R (R Z5374 u20 20) u84 84),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z1959,Z6392,Z1959,Z1959⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7573,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,(R (R Z5533 u23 23) u87 87),Z1383,Z1383⟩,⟨Z2082,(R Z6774 u16 16),Z2082,Z2082⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z613,(R (R Z4943 u20 20) u84 84),Z613,Z613⟩,⟨(R u30 (R u14 Z1525 14) 30),Z5657,(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,⟨(R u43 Z2247 43),(R Z7053 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨Z174,Z3467,Z174,Z174⟩,⟨(R (R Z1065 u17 17) u23 23),Z5257,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨(R u107 Z1819 107),Z6144,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2506 113),(R Z7356 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3708,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1287,(R (R Z5398 u20 20) u84 84),Z1287,Z1287⟩,⟨Z1987,Z6436,Z1987,Z1987⟩,⟨(R u113 Z2725 113),Z7683,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z500,(R (R Z4786 u20 20) u84 84),Z500,Z500⟩,⟨Z1412,(R (R Z5553 u23 23) u87 87),Z1412,Z1412⟩,⟨Z2155,Z6870,Z2155,Z2155⟩,(R u60 Z2959 60)⟩,⟨⟨(R u109 Z664 109),(R (R Z4974 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1579,Z5710,Z1579,Z1579⟩,⟨(R u45 Z2306 45),(R Z7175 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u128 (R Z3314 u120 120) 128),Z35,Z35⟩,⟨Z808,Z5014,Z808,Z808⟩,⟨(R Z1620 u87 87),Z5818,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2328 109),Z7249,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3555,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1110 30),(R (R (R (R Z5339 u20 20) u23 23) u84 84) u87 87),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1875,(R Z6261 u16 16),Z1875,Z1875⟩,⟨(R u113 Z2553 113),Z7411,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z384,Z3773,Z384,Z384⟩,⟨(R u30 Z1320 30),Z5438,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2043,Z6556,Z2043,Z2043⟩,(R Z2784 u120 120)⟩,⟨⟨(R u107 Z548 107),(R (R Z4821 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1466,Z5593,Z1466,Z1466⟩,⟨(R u43 Z2213 43),(R Z6930 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3351,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z5199 u20 20) u84 84),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u128 Z1661 128),Z6024,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2361 109),(R Z7305 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z283,Z3613,Z283,Z283⟩,⟨(R Z1142 u94 94),(R (R Z5358 u20 20) u84 84),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 Z1924 109),Z6328,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2613 113),Z7448,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z400,Z3854,Z400,Z400⟩,⟨Z1353,(R (R Z5519 u23 23) u87 87),Z1353,Z1353⟩,⟨(R u56 Z2061 56),Z6725,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u56 Z2843 56)⟩,⟨⟨Z592,Z4922,Z592,Z592⟩,⟨Z1507,Z5617,Z1507,Z1507⟩,⟨(R u107 Z2235 107),Z6977,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3436,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z959 u17 17) u20 20) u23 23),(R (R Z5230 u23 23) u87 87),(R (R (R Z959 u17 17) u20 20) u23 23),(R (R (R Z959 u17 17) u20 20) u23 23)⟩,⟨Z1775,Z6076,Z1775,Z1775⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7333 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z318,Z3656,Z318,Z318⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R Z5380 u20 20) u84 84),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z1964,Z6408,Z1964,Z1964⟩,⟨(R u49 Z2686 49),Z7608,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u14 Z460 14),Z3881,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1389,(R (R Z5537 u23 23) u87 87),Z1389,Z1389⟩,⟨Z2090,Z6789,Z2090,Z2090⟩,(R u49 Z2911 49)⟩,⟨⟨Z617,(R (R Z4950 u20 20) u84 84),Z617,Z617⟩,⟨(R u30 (R u14 Z1531 14) 30),Z5671,(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,⟨(R u43 Z2251 43),(R Z7058 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3158⟩⟩,⟨⟨⟨Z182,Z3493,Z182,Z182⟩,⟨Z1077,Z5284,Z1077,Z1077⟩,⟨(R Z1833 u97 97),(R Z6170 u16 16),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u113 Z2512 113),(R Z7360 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z356,Z3715,Z356,Z356⟩,⟨Z1299,(R (R Z5407 u20 20) u84 84),Z1299,Z1299⟩,⟨Z1991,Z6444,Z1991,Z1991⟩,⟨(R u56 Z2736 56),Z7759,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4790 u20 20) u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1419,(R (R Z5559 u23 23) u87 87),Z1419,Z1419⟩,⟨Z2178,(R Z6901 u16 16),Z2178,Z2178⟩,Z2971⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4982,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1588,Z5720,Z1588,Z1588⟩,⟨(R u45 Z2311 45),(R Z7180 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3241 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z749 u16 16),Z4992,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1598 u23 23),Z5733,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u109 Z2316 109),(R Z7186 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3501,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1094 u81 81) u87 87),(R (R Z5321 u20 20) u84 84),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1850,Z6204,Z1850,Z1850⟩,⟨(R u49 Z2526 49),(R Z7374 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z365,Z3735,Z365,Z365⟩,⟨(R Z1306 u81 81),(R (R Z5419 u23 23) u87 87),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2015,Z6468,Z2015,Z2015⟩,⟨Z2754,Z7805,Z2754,Z2754⟩⟩,⟨⟨Z512,(R (R Z4797 u20 20) u84 84),Z512,Z512⟩,⟨(R u60 Z1432 60),(R (R Z5571 u23 23) u87 87),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2197,(R Z6917 u16 16),Z2197,Z2197⟩,Z2990⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3319,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z813,Z5029,Z813,Z813⟩,⟨Z1625,Z5978,Z1625,Z1625⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7293 u16 16),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3578,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1115 30),(R (R Z5345 u20 20) u84 84),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1884,(R Z6276 u16 16),Z1884,Z1884⟩,⟨(R u113 Z2558 113),Z7419,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z389,Z3822,Z389,Z389⟩,⟨(R u30 Z1326 30),Z5453,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2049,Z6648,Z2049,Z2049⟩,(R u56 Z2795 56)⟩,⟨⟨(R u107 Z558 107),Z4828,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 Z1472 30),Z5600,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u43 Z2223 43),Z6942,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨Z88,Z3392,Z88,Z88⟩,⟨Z926,(R (R Z5206 u20 20) u84 84),Z926,Z926⟩,⟨(R Z1672 u94 94),Z6042,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7317 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3618,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1147 u94 94),(R (R Z5365 u20 20) u84 84),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1943,Z6344,Z1943,Z1943⟩,⟨Z2628,Z7475,Z2628,Z2628⟩⟩,⟨⟨Z406,Z3862,Z406,Z406⟩,⟨(R Z1359 u94 94),(R (R Z5524 u23 23) u87 87),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2067,Z6758,Z2067,Z2067⟩,(R u56 Z2852 56)⟩,⟨⟨Z603,Z4935,Z603,Z603⟩,⟨(R Z1515 u94 94),Z5630,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2240 107),Z6997,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3127⟩⟩,⟨⟨⟨Z146,Z3454,Z146,Z146⟩,⟨(R (R (R Z984 u81 81) u84 84) u87 87),Z5238,(R (R (R Z984 u81 81) u84 84) u87 87),(R (R (R Z984 u81 81) u84 84) u87 87)⟩,⟨(R Z1781 u97 97),Z6096,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u49 Z2490 49),(R Z7341 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z335,Z3674,Z335,Z335⟩,⟨(R Z1276 u17 17),(R (R Z5388 u20 20) u84 84),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z1969,Z6422,Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z7648,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z477 14),Z3886,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1403,(R (R Z5544 u23 23) u87 87),Z1403,Z1403⟩,⟨(R Z2100 u120 120),Z6825,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z4966 u23 23) u87 87),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u30 (R u14 Z1536 14) 30),Z5686,(R u30 (R u14 Z1536 14) 30),(R u30 (R u14 Z1536 14) 30)⟩,⟨(R u107 Z2273 107),(R Z7066 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3293 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,Z5003,Z758,Z758⟩,⟨Z1604,Z5755,Z1604,Z1604⟩,⟨(R u109 Z2321 109),Z7200,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3521,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1098,(R (R (R (R Z5330 u20 20) u23 23) u84 84) u87 87),Z1098,Z1098⟩,⟨Z1859,(R Z6234 u16 16),Z1859,Z1859⟩,⟨(R u49 Z2530 49),(R Z7383 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3759,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u30 Z1312 30),(R (R Z5423 u23 23) u87 87),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2021,Z6484,Z2021,Z2021⟩,Z2770⟩,⟨⟨(R u43 Z522 43),(R (R Z4814 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1445,(R (R Z5579 u23 23) u87 87),Z1445,Z1445⟩,⟨Z2201,(R Z6921 u16 16),Z2201,Z2201⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3325,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z823,Z5045,Z823,Z823⟩,⟨(R u30 Z1636 30),Z6005,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 Z2337 45),(R Z7297 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u14 Z258 14),Z3591,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1127,(R (R Z5351 u20 20) u84 84),Z1127,Z1127⟩,⟨Z1888,Z6296,Z1888,Z1888⟩,⟨(R u49 Z2579 49),Z7428,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z393,Z3828,Z393,Z393⟩,⟨Z1337,(R (R Z5510 u23 23) u87 87),Z1337,Z1337⟩,⟨Z2053,Z6676,Z2053,Z2053⟩,(R Z2834 u120 120)⟩,⟨⟨Z579,Z4839,Z579,Z579⟩,⟨Z1480,Z5606,Z1480,Z1480⟩,⟨(R u107 Z2227 107),Z6967,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3401,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z931 u81 81) u84 84),Z5211,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1755 u33 33),Z6052,(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7324 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3635,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u56 Z1221 56),(R (R Z5371 u20 20) u84 84),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1955,Z6376,Z1955,Z1955⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7570,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1365,(R (R Z5530 u23 23) u87 87),Z1365,Z1365⟩,⟨Z2077,(R Z6769 u16 16),Z2077,Z2077⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z608,(R (R Z4940 u20 20) u84 84),Z608,Z608⟩,⟨(R u30 Z1521 30),Z5653,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u43 Z2244 43),Z7032,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3463,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1042,Z5246,Z1042,Z1042⟩,⟨(R Z1807 u33 33),Z6120,(R Z1807 u33 33),(R Z1807 u33 33)⟩,⟨(R u49 Z2496 49),(R Z7351 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z348,Z3684,Z348,Z348⟩,⟨Z1283,(R (R Z5392 u20 20) u84 84),Z1283,Z1283⟩,⟨Z1982,Z6430,Z1982,Z1982⟩,⟨(R u113 Z2718 113),Z7673,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z489,(R (R Z4770 u23 23) u87 87),Z489,Z489⟩,⟨Z1409,(R (R Z5550 u23 23) u87 87),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6863,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u60 Z2949 60)⟩,⟨⟨(R u109 Z659 109),(R (R Z4970 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,Z5707,Z1572,Z1572⟩,⟨(R u45 Z2299 45),Z7116,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z774,Z5010,Z774,Z774⟩,⟨Z1611,Z5790,Z1611,Z1611⟩,⟨(R u109 Z2325 109),Z7234,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3547,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1106 30),(R (R (R (R Z5334 u20 20) u23 23) u84 84) u87 87),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1866,(R Z6248 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2550 113),(R Z7390 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z381,Z3763,Z381,Z381⟩,⟨Z1317,Z5431,Z1317,Z1317⟩,⟨Z2035,Z6528,Z2035,Z2035⟩,(R Z2781 u120 120)⟩,⟨⟨(R u107 Z542 107),(R (R Z4818 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5588,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2205,(R Z6926 u16 16),Z2205,Z2205⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3335,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z827 u78 78),(R (R Z5195 u20 20) u84 84),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u128 Z1658 128),Z6012,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 Z2357 109),(R Z7302 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z270,Z3606,Z270,Z270⟩,⟨Z1134,(R (R Z5355 u20 20) u84 84),Z1134,Z1134⟩,⟨(R u45 Z1898 45),Z6304,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2604 113),Z7432,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z397,Z3842,Z397,Z397⟩,⟨Z1347,(R (R Z5514 u23 23) u87 87),Z1347,Z1347⟩,⟨(R u56 Z2057 56),Z6696,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨Z589,Z4869,Z589,Z589⟩,⟨Z1504,Z5610,Z1504,Z1504⟩,⟨(R u107 Z2232 107),Z6974,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3432,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,(R (R Z5226 u23 23) u87 87),Z936,Z936⟩,⟨Z1771,Z6064,Z1771,Z1771⟩,⟨(R Z2456 u64 64),(R Z7328 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z305,Z3651,Z305,Z305⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R Z5375 u20 20) u84 84),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z1960,Z6402,Z1960,Z1960⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7574,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z449 65),Z3876,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1385,(R (R Z5534 u23 23) u87 87),Z1385,Z1385⟩,⟨Z2084,(R Z6775 u16 16),Z2084,Z2084⟩,Z2893⟩,⟨⟨Z614,(R (R Z4944 u20 20) u84 84),Z614,Z614⟩,⟨(R u30 Z1526 30),Z5661,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7054 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨Z176,Z3488,Z176,Z176⟩,⟨(R Z1067 u17 17),Z5267,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨(R u107 Z1827 107),Z6148,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2507 113),(R Z7357 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3710,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1290,(R (R Z5401 u20 20) u84 84),Z1290,Z1290⟩,⟨Z1988,Z6438,Z1988,Z1988⟩,⟨(R u113 Z2726 113),Z7695,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z501,(R (R Z4787 u20 20) u84 84),Z501,Z501⟩,⟨Z1413,(R (R Z5554 u23 23) u87 87),Z1413,Z1413⟩,⟨Z2175,Z6871,Z2175,Z2175⟩,(R u60 Z2960 60)⟩,⟨⟨(R Z665 u78 78),(R (R Z4977 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1582,Z5711,Z1582,Z1582⟩,⟨(R u45 Z2307 45),(R Z7176 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z809,Z5020,Z809,Z809⟩,⟨Z1621,Z5882,Z1621,Z1621⟩,⟨Z2329,Z7252,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z231 65),Z3557,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1111,(R (R Z5340 u20 20) u84 84),Z1111,Z1111⟩,⟨Z1876,(R Z6263 u16 16),Z1876,Z1876⟩,⟨(R u113 Z2554 113),Z7413,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z385,Z3774,Z385,Z385⟩,⟨Z1321,Z5441,Z1321,Z1321⟩,⟨Z2044,Z6564,Z2044,Z2044⟩,(R Z2786 u120 120)⟩,⟨⟨(R u107 Z551 107),(R (R Z4824 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1467 30),Z5596,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2214 43),Z6933,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3352,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R Z5200 u20 20) u84 84),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1668,Z6032,Z1668,Z1668⟩,⟨(R u109 Z2363 109),(R Z7307 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z285,Z3614,Z285,Z285⟩,⟨(R Z1143 u94 94),(R (R Z5361 u20 20) u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1925 109),Z6332,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2614 113),Z7449,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z401,Z3858,Z401,Z401⟩,⟨(R Z1354 u94 94),(R (R Z5520 u23 23) u87 87),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u56 Z2063 56),Z6727,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u56 Z2844 56)⟩,⟨⟨Z593,(R (R Z4923 u23 23) u87 87),Z593,Z593⟩,⟨Z1509,Z5618,Z1509,Z1509⟩,⟨(R u107 Z2236 107),Z6978,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3437,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5233 u23 23) u87 87),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1777,Z6080,Z1777,Z1777⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7335 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z328,Z3668,Z328,Z328⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5382 u20 20) u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1965,Z6410,Z1965,Z1965⟩,⟨(R u49 Z2687 49),Z7609,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u14 Z466 14),Z3882,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1390,(R (R Z5540 u23 23) u87 87),Z1390,Z1390⟩,⟨Z2093,Z6800,Z2093,Z2093⟩,(R u113 Z2921 113)⟩,⟨⟨Z618,(R (R Z4951 u20 20) u84 84),Z618,Z618⟩,⟨(R u30 Z1532 30),Z5678,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7060 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R u30 Z3167 30)⟩⟩,⟨⟨⟨Z185,Z3495,Z185,Z185⟩,⟨(R (R Z1089 u81 81) u87 87),Z5301,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1837,Z6182,Z1837,Z1837⟩,⟨(R u113 Z2515 113),(R Z7370 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z357,Z3716,Z357,Z357⟩,⟨(R Z1301 u81 81),(R (R Z5410 u20 20) u84 84),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z1992,Z6452,Z1992,Z1992⟩,⟨(R u56 Z2737 56),Z7760,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4791 u20 20) u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1420 60),(R (R Z5561 u23 23) u87 87),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2193,Z6902,Z2193,Z2193⟩,Z2978⟩,⟨⟨Z724,Z4986,Z724,Z724⟩,⟨Z1591,Z5723,Z1591,Z1591⟩,⟨(R u45 Z2312 45),(R Z7182 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3242 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z750,Z4995,Z750,Z750⟩,⟨Z1599,Z5736,Z1599,Z1599⟩,⟨(R u109 Z2317 109),Z7190,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3506,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1095,(R (R (R (R Z5327 u20 20) u23 23) u84 84) u87 87),Z1095,Z1095⟩,⟨Z1853,Z6208,Z1853,Z1853⟩,⟨(R u49 Z2527 49),(R Z7375 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z366,Z3739,Z366,Z366⟩,⟨Z1307,(R (R Z5420 u23 23) u87 87),Z1307,Z1307⟩,⟨Z2017,Z6472,Z2017,Z2017⟩,⟨Z2759,Z7833,Z2759,Z2759⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4798 u20 20) u84 84),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1434 u20 20),(R (R Z5572 u23 23) u87 87),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2198,(R Z6918 u16 16),Z2198,Z2198⟩,Z2991⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3320,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z820,Z5034,Z820,Z820⟩,⟨(R u30 Z1626 30),Z5980,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2334 45),(R Z7294 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z244,Z3581,Z244,Z244⟩,⟨Z1122,(R (R Z5346 u20 20) u84 84),Z1122,Z1122⟩,⟨Z1885,(R Z6280 u16 16),Z1885,Z1885⟩,⟨Z2574,Z7420,Z2574,Z2574⟩⟩,⟨⟨Z390,Z3823,Z390,Z390⟩,⟨Z1327,Z5458,Z1327,Z1327⟩,⟨Z2050,Z6660,Z2050,Z2050⟩,(R Z2813 u23 23)⟩,⟨⟨Z559,Z4836,Z559,Z559⟩,⟨(R u30 Z1473 30),Z5601,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u43 Z2224 43),Z6944,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3393,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z927,(R (R Z5207 u20 20) u84 84),Z927,Z927⟩,⟨Z1731,Z6044,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7320 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z296,Z3619,Z296,Z296⟩,⟨Z1201,(R (R Z5366 u20 20) u84 84),Z1201,Z1201⟩,⟨Z1946,Z6350,Z1946,Z1946⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7479,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u1 Z414 1),Z3863,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1360,(R (R Z5525 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u56 Z2068 56),(R Z6764 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u56 Z2853 56)⟩,⟨⟨Z605,Z4936,Z605,Z605⟩,⟨(R Z1516 u94 94),Z5631,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2241 107),Z7012,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨Z152,Z3458,Z152,Z152⟩,⟨(R (R (R Z985 u81 81) u84 84) u87 87),Z5241,(R (R (R Z985 u81 81) u84 84) u87 87),(R (R (R Z985 u81 81) u84 84) u87 87)⟩,⟨(R Z1782 u97 97),(R Z6108 u16 16),(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u49 Z2491 49),(R Z7343 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z341,Z3675,Z341,Z341⟩,⟨(R Z1278 u17 17),(R (R Z5389 u20 20) u84 84),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1975,Z6424,Z1975,Z1975⟩,⟨(R u113 Z2712 113),Z7664,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4735 u20 20) u84 84),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1404,(R (R Z5545 u23 23) u87 87),Z1404,Z1404⟩,⟨(R Z2101 u120 120),Z6833,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z2942⟩,⟨⟨(R u45 Z631 45),(R (R Z4967 u23 23) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u30 (R u14 Z1538 14) 30),Z5692,(R u30 (R u14 Z1538 14) 30),(R u30 (R u14 Z1538 14) 30)⟩,⟨(R u107 Z2275 107),Z7079,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3294 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z761,Z5004,Z761,Z761⟩,⟨Z1605,Z5760,Z1605,Z1605⟩,⟨(R u109 Z2322 109),Z7213,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3522,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1100 30),(R (R (R (R Z5331 u20 20) u23 23) u84 84) u87 87),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1862,(R Z6236 u16 16),Z1862,Z1862⟩,⟨(R u49 Z2531 49),(R Z7384 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3760,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u30 Z1313 30),(R (R Z5424 u23 23) u87 87),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2022,Z6488,Z2022,Z2022⟩,Z2777⟩,⟨⟨(R u43 Z525 43),(R (R Z4815 u23 23) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1451,(R (R Z5580 u23 23) u87 87),Z1451,Z1451⟩,⟨Z2202,(R Z6922 u16 16),Z2202,Z2202⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3326,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z824 u78 78),Z5049,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6006,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7299 u16 16),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R u14 Z261 14),Z3598,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1128,(R (R Z5352 u20 20) u84 84),Z1128,Z1128⟩,⟨Z1889,Z6298,Z1889,Z1889⟩,⟨(R u49 Z2588 49),Z7429,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z394,Z3829,Z394,Z394⟩,⟨Z1341,(R (R Z5511 u23 23) u87 87),Z1341,Z1341⟩,⟨Z2054,Z6680,Z2054,Z2054⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨(R Z586 u16 16),Z4851,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1481,Z5607,Z1481,Z1481⟩,⟨(R u107 Z2228 107),Z6969,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3403,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5222 u23 23) u87 87),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1756 u33 33),Z6054,(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7325 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z300,Z3637,Z300,Z300⟩,⟨(R (R Z1222 u20 20) u23 23),(R (R Z5372 u20 20) u84 84),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z1956,Z6380,Z1956,Z1956⟩,⟨(R (R Z2677 u84 84) u120 120),Z7571,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3870,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,(R (R Z5531 u23 23) u87 87),Z1369,Z1369⟩,⟨Z2079,(R Z6771 u16 16),Z2079,Z2079⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z610,(R (R Z4941 u20 20) u84 84),Z610,Z610⟩,⟨(R u30 (R u14 Z1522 14) 30),Z5655,(R u30 (R u14 Z1522 14) 30),(R u30 (R u14 Z1522 14) 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7037 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3464,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1063 u17 17) u23 23),Z5247,(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,⟨(R u107 Z1815 107),Z6124,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2499 49),(R Z7354 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3686,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1284,(R (R Z5395 u20 20) u84 84),Z1284,Z1284⟩,⟨Z1985,Z6432,Z1985,Z1985⟩,⟨(R u113 Z2719 113),Z7674,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z495,Z4783,Z495,Z495⟩,⟨Z1410,(R (R Z5551 u23 23) u87 87),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6867,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u60 Z2957 60)⟩,⟨⟨(R u109 Z660 109),(R (R Z4971 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1576,Z5708,Z1576,Z1576⟩,⟨(R u45 Z2300 45),(R Z7173 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z775,Z5011,Z775,Z775⟩,⟨Z1614,Z5791,Z1614,Z1614⟩,⟨(R u109 Z2326 109),Z7238,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3550,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1107,(R (R (R (R Z5335 u20 20) u23 23) u84 84) u87 87),Z1107,Z1107⟩,⟨Z1869,(R Z6253 u16 16),Z1869,Z1869⟩,⟨(R u113 Z2551 113),(R Z7392 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z382,Z3764,Z382,Z382⟩,⟨(R u30 Z1318 30),Z5432,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2038,Z6544,Z2038,Z2038⟩,(R Z2782 u120 120)⟩,⟨⟨(R u107 Z545 107),(R (R Z4819 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5590,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2206,(R Z6927 u16 16),Z2206,Z2206⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3337,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z829 u78 78),(R (R Z5196 u20 20) u84 84),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1659,Z6016,Z1659,Z1659⟩,⟨(R u109 Z2358 109),(R Z7303 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z276,Z3609,Z276,Z276⟩,⟨Z1137,(R (R Z5356 u20 20) u84 84),Z1137,Z1137⟩,⟨(R Z1913 u33 33),Z6308,(R Z1913 u33 33),(R Z1913 u33 33)⟩,⟨(R u113 Z2605 113),Z7434,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z398,Z3847,Z398,Z398⟩,⟨Z1348,(R (R Z5515 u23 23) u87 87),Z1348,Z1348⟩,⟨Z2058,(R Z6715 u16 16),Z2058,Z2058⟩,(R Z2839 u87 87)⟩,⟨⟨(R Z590 u16 16),Z4876,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1505,Z5611,Z1505,Z1505⟩,⟨(R u107 Z2233 107),Z6975,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3433,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z957 u17 17) u20 20) u23 23),(R (R Z5227 u23 23) u87 87),(R (R (R Z957 u17 17) u20 20) u23 23),(R (R (R Z957 u17 17) u20 20) u23 23)⟩,⟨Z1772,Z6070,Z1772,Z1772⟩,⟨(R Z2457 u16 16),(R Z7329 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z309,Z3653,Z309,Z309⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R Z5376 u20 20) u84 84),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z1962,Z6404,Z1962,Z1962⟩,⟨Z2681,Z7575,Z2681,Z2681⟩⟩,⟨⟨Z455,Z3878,Z455,Z455⟩,⟨Z1387,(R (R Z5535 u23 23) u87 87),Z1387,Z1387⟩,⟨Z2086,Z6781,Z2086,Z2086⟩,(R u49 Z2902 49)⟩,⟨⟨Z615,(R (R Z4946 u20 20) u84 84),Z615,Z615⟩,⟨(R u30 (R u14 Z1527 14) 30),Z5663,(R u30 (R u14 Z1527 14) 30),(R u30 (R u14 Z1527 14) 30)⟩,⟨(R u43 Z2249 43),(R Z7055 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨Z178,Z3489,Z178,Z178⟩,⟨(R (R Z1068 u17 17) u23 23),Z5277,(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,⟨(R u107 Z1828 107),Z6156,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2508 113),(R Z7358 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z353,Z3712,Z353,Z353⟩,⟨Z1292,(R (R Z5402 u20 20) u84 84),Z1292,Z1292⟩,⟨Z1989,Z6440,Z1989,Z1989⟩,⟨Z2731,Z7754,Z2731,Z2731⟩⟩,⟨⟨Z505,(R (R Z4788 u20 20) u84 84),Z505,Z505⟩,⟨Z1416,(R (R Z5557 u23 23) u87 87),Z1416,Z1416⟩,⟨Z2176,Z6872,Z2176,Z2176⟩,(R u60 Z2962 60)⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R (R Z4978 u23 23) u87 87),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1584,Z5715,Z1584,Z1584⟩,⟨(R u45 Z2309 45),(R Z7177 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z810,Z5022,Z810,Z810⟩,⟨(R Z1622 u87 87),Z5903,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2330 45),Z7253,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3560,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1112 30),(R (R Z5341 u20 20) u84 84),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1877,(R Z6264 u16 16),Z1877,Z1877⟩,⟨(R u113 Z2555 113),Z7415,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z386,Z3810,Z386,Z386⟩,⟨Z1322,Z5442,Z1322,Z1322⟩,⟨Z2046,Z6616,Z2046,Z2046⟩,Z2787⟩,⟨⟨(R u107 Z554 107),(R (R Z4825 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1468 30),Z5597,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2216 43),Z6934,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3357,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z5201 u20 20) u84 84),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u128 Z1669 128),Z6036,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R Z2381 u78 78),(R Z7310 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z286,Z3615,Z286,Z286⟩,⟨Z1144,(R (R Z5362 u20 20) u84 84),Z1144,Z1144⟩,⟨(R u109 Z1930 109),Z6334,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2616 113),Z7451,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z402,Z3859,Z402,Z402⟩,⟨(R Z1355 u94 94),(R (R Z5521 u23 23) u87 87),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2064,(R Z6732 u16 16),Z2064,Z2064⟩,(R u56 Z2846 56)⟩,⟨⟨Z594,Z4924,Z594,Z594⟩,⟨Z1510,Z5623,Z1510,Z1510⟩,⟨(R u107 Z2237 107),Z6979,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3439,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z962 u17 17) u23 23),(R (R Z5234 u23 23) u87 87),(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,⟨(R Z1778 u97 97),Z6084,(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u128 Z2480 128),(R Z7338 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z330,Z3670,Z330,Z330⟩,⟨Z1254,(R (R Z5383 u20 20) u84 84),Z1254,Z1254⟩,⟨Z1966,Z6412,Z1966,Z1966⟩,⟨(R u49 Z2688 49),Z7623,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u14 Z471 14),Z3883,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1397,(R (R Z5541 u23 23) u87 87),Z1397,Z1397⟩,⟨(R Z2096 u120 120),Z6806,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4952 u23 23) u87 87),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u30 (R u14 Z1533 14) 30),Z5679,(R u30 (R u14 Z1533 14) 30),(R u30 (R u14 Z1533 14) 30)⟩,⟨(R u107 Z2269 107),(R Z7062 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u30 Z3176 30)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3496,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1090 u81 81) u87 87),Z5305,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1841,Z6184,Z1841,Z1841⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7371 u16 16),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z359,Z3718,Z359,Z359⟩,⟨(R Z1302 u81 81),(R (R Z5411 u20 20) u84 84),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z1993,Z6456,Z1993,Z1993⟩,⟨(R u56 Z2748 56),Z7764,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z509,(R (R Z4792 u20 20) u84 84),Z509,Z509⟩,⟨(R u60 Z1423 60),(R (R Z5564 u23 23) u87 87),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2194,Z6904,Z2194,Z2194⟩,Z2979⟩,⟨⟨(R Z746 u16 16),Z4989,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1593 u23 23),Z5724,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2313 109),(R Z7183 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3237⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32508 ok32508)
