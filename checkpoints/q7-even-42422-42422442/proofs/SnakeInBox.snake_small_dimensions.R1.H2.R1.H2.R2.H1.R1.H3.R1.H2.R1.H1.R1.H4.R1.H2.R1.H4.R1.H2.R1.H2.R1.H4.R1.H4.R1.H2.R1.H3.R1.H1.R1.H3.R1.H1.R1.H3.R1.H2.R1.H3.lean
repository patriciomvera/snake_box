import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s42660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7852679219) (lf 7010528436916257636364) (lf 57349)) (node (lf 15944730714125) (lf 3441009) (lf 8707691961886615994416) (lf 15944730714125)) (node (lf 106115691405471) (lf 8265060162915189489688) (lf 106115691405471) (lf 106115691405471)) (node (lf 5973286937) (lf 116561923440716) (lf 5973286937) (lf 5973286937))) (node (node (lf 40134926082057) (lf 141304358985967) (lf 8781713106670514438158) (lf 40134926082057)) (node (lf 31338833174565) (lf 10940039198) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 13422362652) (lf 15503794375) (lf 15503794375)) (node (lf 141302345441489) (lf 1099000914021089292) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1171471) (lf 3424537) (lf 1071950180540858410) (lf 1171471)) (node (lf 11879669903) (lf 5829855753602429288464) (lf 11879669903) (lf 11879669903)) (node (lf 130306155323533) (lf 138549069316126) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911015) (lf 1004407182856798264) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 3424585) (lf 7674611236765148987428) (lf 7748434236364146507923)) (node (lf 1515669) (lf 112159850332176) (lf 1515669) (lf 1515669)) (node (lf 132506252353737) (lf 1144052852273938476) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080994218402152652) (lf 7674638242969750470664) (lf 1080994218402152652) (lf 1080994218402152652)))) (node (node (node (lf 1335431) (lf 16443547861) (lf 8707718963693170966540) (lf 1335431)) (node (lf 105014031999119) (lf 3416479) (lf 1153025970560024632) (lf 105014031999119)) (node (lf 1441187619047669808) (lf 9298167903037351002136) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827037) (lf 139651802185806) (lf 1827037) (lf 1827037))) (node (node (lf 110511187370117) (lf 141303419248833) (lf 6493992585651732906004) (lf 110511187370117)) (node (lf 57728186064937) (lf 548908) (lf 57728186064937) (lf 57728186064937)) (node (lf 110514274869385) (lf 15033171996) (lf 110514274869385) (lf 110514274869385)) (node (lf 942147) (lf 140752454844436) (lf 942147) (lf 942147))) (node (node (lf 10671480971) (lf 3195173) (lf 1044932980823097394) (lf 10671480971)) (node (lf 16040386703) (lf 900799095143366672) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465358) (lf 9371810772940340330536) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789388489) (lf 140753327874156) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14295408773) (lf 3244369) (lf 7674701308757696561188) (lf 14295408773)) (node (lf 11437512784544570589206) (lf 9372080975723843518480) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1728659) (lf 9371900854828492554298) (lf 1728659) (lf 1728659)) (node (lf 140203907735783) (lf 9002947931467330224136) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 2483200005) (lf 8523833403) (lf 765699907113009166) (lf 2483200005)) (node (lf 864779649745617040) (lf 900827137522073616) (lf 1153035866970128452) (lf 864779649745617040)) (node (lf 614467) (lf 11274616860) (lf 614467) (lf 614467)) (node (lf 8389402717) (lf 139654083887216) (lf 8389402717) (lf 8389402717))) (node (node (lf 5033517067) (lf 3318163) (lf 747687708834709540) (lf 5033517067)) (node (lf 128104447385737) (lf 13423370312) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443753096) (lf 1080950779504066590) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8929278100447367282850) (lf 127558315409512) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10035389090457605750796) (lf 3457325) (lf 1098982773421408318) (lf 10035389090457605750796)) (node (lf 62126769446953) (lf 7822176171160722800656) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434569) (lf 138549740404776) (lf 62127843434569) (lf 62127843434569)) (node (lf 7181262891) (lf 747685508200841224) (lf 7181262891) (lf 7181262891))) (node (node (lf 10330428896601853558792) (lf 3490139) (lf 1153018272770555942) (lf 10330428896601853558792)) (node (lf 32439015923739) (lf 7600770210677578252312) (lf 32439015923739) (lf 32439015923739)) (node (lf 729159) (lf 9298077853035035983936) (lf 729159) (lf 729159)) (node (lf 62129856946225) (lf 6493920523659648335884) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 2617319431) (lf 1711436585663037532) (lf 8560027918612425900046) (lf 2617319431)) (node (lf 55528357437477) (lf 13087473688) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377247941) (lf 1008908577555300380) (lf 125908377247941) (lf 125908377247941)) (node (lf 778319) (lf 140752454746120) (lf 778319) (lf 778319))) (node (node (lf 15944059559941) (lf 3244303) (lf 828753601639153702) (lf 15944059559941)) (node (lf 12550758539) (lf 1080987068958376032) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 109961766567966) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443613413) (lf 1004396186532397094) (lf 16443613413) (lf 16443613413))) (node (node (lf 97317584773257) (lf 3350935) (lf 1071986464424575084) (lf 97317584773257)) (node (lf 132503030800529) (lf 9371783738148436525072) (lf 132503030800529) (lf 132503030800529)) (node (lf 114912858317001) (lf 1135019264605519916) (lf 114912858317001) (lf 114912858317001)) (node (lf 68727060930637) (lf 7674584199774221926408) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7969822190145161576584) (lf 3211625) (lf 8707655929791062081578) (lf 7969822190145161576584)) (node (lf 1581243) (lf 7084387477402337886232) (lf 1581243) (lf 1581243)) (node (lf 1728711) (lf 7600977402648716738632) (lf 1728711) (lf 1728711)) (node (lf 141303419347177) (lf 140748226920460) (lf 141303419347177) (lf 141303419347177))))) (node (node (node (node (lf 90119) (lf 2007157) (lf 1153014972490792972) (lf 90119)) (node (lf 1279072873654468620) (lf 3178869) (lf 7674701315354766327856) (lf 1279072873654468620)) (node (lf 140200686117023) (lf 9371864807339775852568) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101272265) (lf 9298239989218691383372) (lf 15101272265) (lf 15101272265))) (node (node (lf 79791760605869319544422404) (lf 9445881521099733975230) (lf 765699907515662356) (lf 79791760605869319544422404)) (node (lf 26940786663433) (lf 864783491727163427) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 1080976068271767580) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445746397716005191888) (lf 950349690858405902) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 43432789794823) (lf 3391773) (lf 828759099197292592) (lf 43432789794823)) (node (lf 16040468647) (lf 7600743184681767469072) (lf 16040468647) (lf 16040468647)) (node (lf 130306960629901) (lf 7084387486198430908456) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129454243913) (lf 1004417078864248894) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 15944596496389) (lf 3342667) (lf 6567833613938326896676) (lf 15944596496389)) (node (lf 2007205) (lf 8855364976076177129488) (lf 2007205) (lf 2007205)) (node (lf 8855446076609906966728) (lf 9371810782835944980538) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1957999) (lf 1153018270757289992) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1597579) (lf 8523800679) (lf 8560226075896518934540) (lf 1597579)) (node (lf 8191210140627843072142) (lf 3539325) (lf 8781587028970692018232) (lf 8191210140627843072142)) (node (lf 12953575585) (lf 139648178307096) (lf 12953575585) (lf 12953575585)) (node (lf 1827019) (lf 9371954912317672259668) (lf 1827019) (lf 1827019))) (node (node (lf 110512261177481) (lf 9482770506746634698944) (lf 6494001592850987663380) (lf 110512261177481)) (node (lf 101716168335525) (lf 12483584058) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455598217) (lf 1144046255204073500) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990885) (lf 122606687879206) (lf 1990885) (lf 1990885))) (node (node (lf 13892837519) (lf 3326245) (lf 855785095008075832) (lf 13892837519)) (node (lf 1071953479747289230) (lf 9663905808) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405532717199) (lf 8265060171711282511912) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080992019110461640) (lf 6272523563778688778248) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2080579607) (lf 3473749) (lf 8781587017975575740452) (lf 2080579607)) (node (lf 3825541145) (lf 900803493189877784) (lf 3825541145) (lf 3825541145)) (node (lf 64327672045589) (lf 9372026955618059157562) (lf 64327672045589) (lf 64327672045589)) (node (lf 17114734831) (lf 1153052355618258952) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 10000343173) (lf 16980598971) (lf 882793497424855054) (lf 10000343173)) (node (lf 8265006124671624741008) (lf 13087408144) (lf 8781695128555888640080) (lf 8265006124671624741008)) (node (lf 1613893) (lf 109955994976284) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 1004379691844468744) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624254603) (lf 3178761) (lf 828752502127525924) (lf 13624254603)) (node (lf 128105521160329) (lf 13825761358) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893214411) (lf 7084387480700872769566) (lf 13893214411) (lf 13893214411)) (node (lf 7047258181) (lf 134154579869812) (lf 7047258181) (lf 7047258181))) (node (node (lf 88520417992845) (lf 3162419) (lf 1071964474192019524) (lf 88520417992845)) (node (lf 11216124835161333661736) (lf 837748699420786704) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62127843434513) (lf 1008908577555300396) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906726059) (lf 828750301493657608) (lf 15906726059) (lf 15906726059))) (node (node (lf 10330573028832560971784) (lf 3408225) (lf 8707691956389057855526) (lf 10330573028832560971784)) (node (lf 12819325107) (lf 86871619387416) (lf 12819325107) (lf 12819325107)) (node (lf 974931) (lf 9371873836529263165504) (lf 974931) (lf 974931)) (node (lf 62129722499121) (lf 747685508469276684) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 11208302727) (lf 17249050861) (lf 7674593210272011567118) (lf 11208302727)) (node (lf 10773348921001831055364) (lf 116553869975580) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670172896167502018) (lf 1144016568389681180) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827023) (lf 122606285062156) (lf 1827023) (lf 1827023))) (node (node (lf 42333143932933) (lf 3408145) (lf 1062940782262845478) (lf 42333143932933)) (node (lf 26941055131661) (lf 15033983072) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344237589254090412032012) (lf 7822347315643144585246) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547813) (lf 140752454991910) (lf 16443547813) (lf 16443547813))) (node (node (lf 6493974569610265067656) (lf 3473729) (lf 140753461575790) (lf 6493974569610265067656)) (node (lf 3959840787) (lf 7822284257551779889168) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573321) (lf 1135020364117164076) (lf 123709085573321) (lf 123709085573321)) (node (lf 110016824881924623630630988) (lf 6494001586253917896712) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1946378259) (lf 3342697) (lf 8560145027595900534826) (lf 1946378259)) (node (lf 16913006778) (lf 8264979098121896673304) (lf 16913006778) (lf 16913006778)) (node (lf 2023647) (lf 8855365006862502707272) (lf 2023647) (lf 2023647)) (node (lf 141303419347121) (lf 6789140486433576091660) (lf 141303419347121) (lf 141303419347121))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1675403390463279188) (lf 7674638245168773726220) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 3309941) (lf 1153029268558086192) (lf 10551960965571011592206)) (node (lf 17114325151) (lf 9298086838244058185752) (lf 17114325151) (lf 17114325151)) (node (lf 1007709) (lf 8265096221399022469198) (lf 1007709) (lf 1007709))) (node (node (lf 92918464454791) (lf 141304359002353) (lf 882793497827508244) (lf 92918464454791)) (node (lf 57727112241161) (lf 11275624488) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 1008919572671741980) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445746397715736690848) (lf 1004399483456716814) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 9731956875) (lf 3522845) (lf 1044931881311469616) (lf 9731956875)) (node (lf 12819194023) (lf 83572547584016) (lf 12819194023) (lf 12819194023)) (node (lf 8707854109071898132620) (lf 9297996775047603634216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13282160193960349040680) (lf 1099000917376532542) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10182981044251920580612) (lf 3490125) (lf 8707655926492527198244) (lf 10182981044251920580612)) (node (lf 4228325427) (lf 116557896908816) (lf 4228325427) (lf 4228325427)) (node (lf 8855446076609906933904) (lf 9298077849736501100602) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 69826572574799) (lf 8560117987306438590472) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 1089541) (lf 139654554599654) (lf 8707908114877520871436) (lf 1089541)) (node (lf 123705863954585) (lf 3441023) (lf 8707746012778725933118) (lf 123705863954585)) (node (lf 17248559289) (lf 900806791724777500) (lf 17248559289) (lf 17248559289)) (node (lf 1728667) (lf 138552693194836) (lf 1728667) (lf 1728667))) (node (node (lf 7379454313395251101828) (lf 3187075) (lf 8707655917696434176020) (lf 7379454313395251101828)) (node (lf 97318121824393) (lf 12885426211) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668971721) (lf 6862945487022662680606) (lf 128107668971721) (lf 128107668971721)) (node (lf 1990887) (lf 122607358967856) (lf 1990887) (lf 1990887))) (node (node (lf 26939175854093) (lf 3309863) (lf 1062950677867495480) (lf 26939175854093)) (node (lf 1450033) (lf 7084261372214724771856) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 7822347321140702724136) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080992019110232232) (lf 1152998479547695112) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10268893331) (lf 3408215) (lf 8781713118765142343716) (lf 10268893331)) (node (lf 12953526425) (lf 1080947480969052184) (lf 12953526425) (lf 12953526425)) (node (lf 102762974726248130400632852) (lf 7527172407557188288576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040943823) (lf 6272532573176966791180) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 11074117765) (lf 16846315707) (lf 1098966279539032078) (lf 11074117765)) (node (lf 352291) (lf 878307490654584856) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 123151745122332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305045) (lf 1004393985495842824) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476885643) (lf 3326217) (lf 1044925284241702948) (lf 11476885643)) (node (lf 8560118009301034123400) (lf 14227767363) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893197963) (lf 9297996769550045495326) (lf 13893197963) (lf 13893197963)) (node (lf 7315693605) (lf 1004393987374891044) (lf 7315693605) (lf 7315693605))) (node (node (lf 114908697059465) (lf 3326259) (lf 1062963872007028816) (lf 114908697059465)) (node (lf 12953460905) (lf 1080943082922672144) (lf 12953460905) (lf 12953460905)) (node (lf 62128917192781) (lf 12885426220) (lf 62128917192781) (lf 62128917192781)) (node (lf 16846250155) (lf 1044923083607834632) (lf 16846250155) (lf 16846250155))) (node (node (lf 101715631349909) (lf 3514795) (lf 8560226090190170095654) (lf 101715631349909)) (node (lf 12550824091) (lf 7822176175558769311768) (lf 12550824091) (lf 12550824091)) (node (lf 581655) (lf 9371900858127027437632) (lf 581655) (lf 581655)) (node (lf 13577312605488510795824) (lf 828750301762093068) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 13356032135) (lf 9445872513900345131228) (lf 8560054940210190172174) (lf 13356032135)) (node (lf 15369281669) (lf 123158389325852) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172895966150788) (lf 954868679756480540) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517712) (lf 1004403881369075724) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787531) (lf 3178773) (lf 792727003643379754) (lf 112709673787531)) (node (lf 59926403964941) (lf 1135039060579942512) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 8855392005370522796062) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047274535) (lf 140752455024682) (lf 7047274535) (lf 7047274535))) (node (node (lf 7674638256168252850312) (lf 3178821) (lf 7674593222366639472676) (lf 7674638256168252850312)) (node (lf 16308986035) (lf 9371810759746200797200) (lf 16308986035) (lf 16308986035)) (node (lf 123709085573265) (lf 1144030862041055276) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057873101) (lf 7674593206973476683784) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2080595979) (lf 3309933) (lf 8781713122063677227050) (lf 2080595979)) (node (lf 69823350956091) (lf 9371783742546483036184) (lf 69823350956091) (lf 69823350956091)) (node (lf 2023575) (lf 9298113886230101524552) (lf 2023575) (lf 2023575)) (node (lf 141303419117745) (lf 8560027917512914272268) (lf 141303419117745) (lf 141303419117745))))) (node (node (node (node (lf 1335429) (lf 16443662549) (lf 7674647252368028483596) (lf 1335429)) (node (lf 86441664369572064459407374) (lf 3187075) (lf 1153055656837546032) (lf 86441664369572064459407374)) (node (lf 1441187619047669808) (lf 9298113859841822457880) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1007691) (lf 9371900865823608832078) (lf 1007691) (lf 1007691))) (node (node (lf 84122371432581) (lf 141304358772929) (lf 1071944682177413140) (lf 84122371432581)) (node (lf 31338833158153) (lf 123156241842220) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135164195684672269221896) (lf 1144027563506122780) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 827459) (lf 140752454795278) (lf 827459) (lf 827459))) (node (node (lf 113809185431687) (lf 3473695) (lf 140749300826160) (lf 113809185431687)) (node (lf 16040583339) (lf 756683904920027152) (lf 16040583339) (lf 16040583339)) (node (lf 44535523139655) (lf 7600923341861002149928) (lf 44535523139655) (lf 44535523139655)) (node (lf 13282160193960214593576) (lf 140750642372676) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 14295408787) (lf 3440975) (lf 7674674287159932289060) (lf 14295408787)) (node (lf 7986470969) (lf 9298239956233342550032) (lf 7986470969) (lf 7986470969)) (node (lf 679955) (lf 8265096210403906191418) (lf 679955) (lf 679955)) (node (lf 13503521126143666995278) (lf 1153029265873731592) (lf 13503521126143666995278) (lf 13503521126143666995278)))) (node (node (node (lf 4630585349) (lf 8389615723) (lf 6051198666989325418510) (lf 4630585349)) (node (lf 106113677861009) (lf 1597475) (lf 9003074061943710777406) (lf 106113677861009)) (node (lf 141300197695665) (lf 1080950779503951900) (lf 141300197695665) (lf 141300197695665)) (node (lf 9224371956932425629850) (lf 9298240000213807661152) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1138699) (lf 3252619) (lf 1153025968144105492) (lf 1138699)) (node (lf 101716705222821) (lf 918844288233209928) (lf 101716705222821) (lf 101716705222821)) (node (lf 7969930299079227113608) (lf 837756396002181150) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925315) (lf 104464342736958) (lf 1925315) (lf 1925315))) (node (node (lf 44531361882121) (lf 3244331) (lf 936853186835775550) (lf 44531361882121)) (node (lf 35737416605713) (lf 9297870661063897497616) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412365) (lf 123156577386536) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315742795) (lf 720657313366704136) (lf 7315742795) (lf 7315742795))) (node (node (lf 10671546503) (lf 3539287) (lf 7010555472807673069606) (lf 10671546503)) (node (lf 1531963) (lf 711652306961285144) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406036) (lf 109964048269376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372026984762366017742) (lf 8781289767206029213708) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 13221798021) (lf 1711436586065756268) (lf 6567779558648170446862) (lf 13221798021)) (node (lf 1400995) (lf 1008913529116033048) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 139646432804892) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353237) (lf 1004407179635572744) (lf 16980353237) (lf 16980353237))) (node (node (lf 15944059559947) (lf 3293453) (lf 140748495519780) (lf 15944059559947)) (node (lf 10994736881380184383522) (lf 1144030864524427348) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 59928551710789) (lf 8855301933377975222302) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906709733) (lf 1004407181514620964) (lf 15906709733) (lf 15906709733))) (node (node (lf 114908697043081) (lf 3326265) (lf 1062977066146562152) (lf 114908697043081)) (node (lf 16174817457) (lf 7084387473004291375120) (lf 16174817457) (lf 16174817457)) (node (lf 53331750363153) (lf 13422362668) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727060930667) (lf 140748226887688) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 6789122479188201341064) (lf 3228003) (lf 1153051258119880742) (lf 6789122479188201341064)) (node (lf 105015911276715) (lf 918817891967926296) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827033) (lf 9372026958916594040896) (lf 1827033) (lf 1827033)) (node (lf 141303419363565) (lf 1044923083876270092) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 13745036271621) (lf 14093884496544365527102) (lf 8707800029585975410702) (lf 13745036271621)) (node (lf 11342766215) (lf 138546787147804) (lf 11342766215) (lf 11342766215)) (node (lf 4899528711) (lf 1144019866924613660) (lf 4899528711) (lf 4899528711)) (node (lf 1585320401457315920) (lf 1004410478438940684) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 918813498284261508) (lf 3293461) (lf 882798996190953514) (lf 918813498284261508)) (node (lf 59926403915789) (lf 17046986878) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 8855446048566051340318) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040927463) (lf 1071979318672736304) (lf 16040927463) (lf 16040927463))) (node (node (lf 3422773267) (lf 3293509) (lf 6494019616045590200356) (lf 3422773267)) (node (lf 1466533) (lf 8855337954478412857360) (lf 1466533) (lf 1466533)) (node (lf 114912724066449) (lf 1135039055815114796) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104396091597) (lf 1153012773199069192) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12550660251) (lf 3285391) (lf 7010591507102250238000) (lf 12550660251)) (node (lf 4228341791) (lf 9371810764144247308312) (lf 4228341791) (lf 4228341791)) (node (lf 5973385289) (lf 138551887888456) (lf 5973385289) (lf 5973385289)) (node (lf 9445818464107209818288) (lf 7674593209172499939340) (lf 9445818464107209818288) (lf 9445818464107209818288)))))) (node (node (node (node (node (lf 90117) (lf 16577880243) (lf 7674611223571009454092) (lf 90117)) (node (lf 1279038238836817932) (lf 3457393) (lf 8781478938181588418608) (lf 1279038238836817932)) (node (lf 140200686117051) (lf 8855355973274968883224) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101272277) (lf 123158993305676) (lf 15101272277) (lf 15101272277))) (node (node (lf 79790579942186610048679940) (lf 141304358953151) (lf 9003083042754686468110) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 10603749406) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 1135017065582231580) (lf 13490512007) (lf 13490512007)) (node (lf 123709622460577) (lf 140746884276236) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 43431850270731) (lf 3473689) (lf 1098971778305130538) (lf 43431850270731)) (node (lf 16040468651) (lf 7084234350616960499728) (lf 16040468651) (lf 16040468651)) (node (lf 130306960629957) (lf 139648580960286) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781927) (lf 1044957721445335096) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 3539273) (lf 8707628904894762926116) (lf 1220629)) (node (lf 2007225) (lf 9298077826646756917264) (lf 2007225) (lf 2007225)) (node (lf 123709085524113) (lf 7379562422871689527354) (lf 123709085524113) (lf 123709085524113)) (node (lf 1135039063399416012) (lf 8560081958509419560968) (lf 1135039063399416012) (lf 1135039063399416012)))) (node (node (node (lf 1597575) (lf 1135041812513980628) (lf 1153025967607234572) (lf 1597575)) (node (lf 8191075032088930599054) (lf 3441021) (lf 1153029269094957112) (lf 8191075032088930599054)) (node (lf 175926222979120) (lf 131951596797976) (lf 175926222979120) (lf 175926222979120)) (node (lf 1810635) (lf 8855446078252865290324) (lf 1810635) (lf 1810635))) (node (node (lf 110512261111941) (lf 1157564759124345056) (lf 7231862348601457147924) (lf 110512261111941)) (node (lf 57727649128457) (lf 1597484) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035271) (lf 1135030259721961500) (lf 128107132035271) (lf 128107132035271)) (node (lf 106994141370981130044981282) (lf 116009483894820) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113810124955787) (lf 3227941) (lf 1062947379332612146) (lf 113810124955787)) (node (lf 16040583311) (lf 927820693310242832) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929432590) (lf 7822320299542938452008) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132506789388457) (lf 140753864745076) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 954846693886673028) (lf 3375445) (lf 8707718976887310499876) (lf 954846693886673028)) (node (lf 1515577) (lf 711652306021744664) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 123157785346106) (lf 1744981) (lf 1744981)) (node (lf 132507192058063) (lf 1153035862943596552) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 4630683653) (lf 17114833147) (lf 792721504877281294) (lf 4630683653)) (node (lf 1008894837821472912) (lf 9663963152) (lf 8707908145663846449220) (lf 1008894837821472912)) (node (lf 1614019) (lf 1134999473395925020) (lf 1614019) (lf 1614019)) (node (lf 6510321693) (lf 9372081028500401651824) (lf 6510321693) (lf 6510321693))) (node (node (lf 9597722763) (lf 3326211) (lf 765702107344224292) (lf 9597722763)) (node (lf 101716705222793) (lf 927853686511222860) (lf 101716705222793) (lf 101716705222793)) (node (lf 1663051) (lf 10603560990) (lf 1663051) (lf 1663051)) (node (lf 1876069) (lf 129756533358700) (lf 1876069) (lf 1876069))) (node (node (lf 10035389090457605750792) (lf 3178801) (lf 140750240350270) (lf 10035389090457605750792)) (node (lf 62125695639569) (lf 8855193839290336739344) (lf 62125695639569) (lf 62125695639569)) (node (lf 44535523123217) (lf 139649252048936) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040960235) (lf 765699906710355976) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330573011789929414664) (lf 3539291) (lf 6789203551122010554406) (lf 10330573011789929414664)) (node (lf 11585104751532957909018) (lf 7822131139562495524888) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 974937) (lf 9371864829330008408128) (lf 974937) (lf 974937)) (node (lf 62129856913457) (lf 7231790286609372577804) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 2617368583) (lf 17249050875) (lf 8707601871202370748430) (lf 2617368583)) (node (lf 10773096719422698307588) (lf 1134996726496591896) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 117111747289221) (lf 1080966172666970140) (lf 117111747289221) (lf 117111747289221)) (node (lf 1040479) (lf 1004380791624548364) (lf 1040479) (lf 1040479))) (node (node (lf 24740957921293) (lf 3293455) (lf 882796797167697958) (lf 24740957921293)) (node (lf 15772115115) (lf 15033172003) (lf 15772115115) (lf 15772115115)) (node (lf 59928820162573) (lf 8855355976573503766558) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676933) (lf 1004399485067329574) (lf 15906676933) (lf 15906676933))) (node (node (lf 114909770817673) (lf 3375425) (lf 1099008062188847212) (lf 114909770817673)) (node (lf 132504104607889) (lf 7379562399781945344016) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085573325) (lf 1144026463994478636) (lf 123709085573325) (lf 123709085573325)) (node (lf 68727060930605) (lf 8560027915313891016712) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7969822190145161560200) (lf 3228009) (lf 1153018273038991402) (lf 7969822190145161560200)) (node (lf 16980123835) (lf 7527109335172172431384) (lf 16980123835) (lf 16980123835)) (node (lf 2023635) (lf 8855355999663247949896) (lf 2023635) (lf 2023635)) (node (lf 132507057856721) (lf 6272631652368769122316) (lf 132507057856721) (lf 132507057856721))))) (node (node (node (node (lf 155655) (lf 68727329415253) (lf 6789194529629104635916) (lf 155655)) (node (lf 10478164980977407000588) (lf 3195253) (lf 8560145030894435418160) (lf 10478164980977407000588)) (node (lf 12819325087) (lf 8265069170114444247064) (lf 12819325087) (lf 12819325087)) (node (lf 15101272217) (lf 138552156323916) (lf 15101272217) (lf 15101272217))) (node (node (lf 79791760605869320014209030) (lf 9445881521099197104318) (lf 792721505279934484) (lf 79791760605869320014209030)) (node (lf 57727649128487) (lf 864783498371137576) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 13690830876) (lf 1646665) (lf 1646665)) (node (lf 8302034753247350751392) (lf 1004392886386851854) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9961376916589078724614) (lf 3440925) (lf 855780696961564720) (lf 9961376916589078724614)) (node (lf 12819243151) (lf 7822104113566684741648) (lf 12819243151) (lf 12819243151)) (node (lf 8707854109071898132676) (lf 7527109343968265453608) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454227529) (lf 1044957721847988286) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46731190542357) (lf 3375437) (lf 6789194542823244169252) (lf 46731190542357)) (node (lf 2007189) (lf 113259361976336) (lf 2007189) (lf 2007189)) (node (lf 8265082710607389065360) (lf 7822320309438543102010) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 69826572574827) (lf 7674647250169005228040) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 1335443) (lf 1040503) (lf 8707800028486463782924) (lf 1335443)) (node (lf 8191210140077751713934) (lf 3359103) (lf 1153035866164822072) (lf 8191210140077751713934)) (node (lf 17248559295) (lf 9372080980121890029592) (lf 17248559295) (lf 17248559295)) (node (lf 2056415) (lf 131955623329876) (lf 2056415) (lf 2056415))) (node (node (lf 110512261243017) (lf 1157564758318907584) (lf 6789149498030877360148) (lf 110512261243017)) (node (lf 92919941079177) (lf 13087752250) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906181) (lf 16912449564) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876163) (lf 116009886548010) (lf 1876163) (lf 1876163))) (node (node (lf 7600770206283894702214) (lf 3162407) (lf 882806692772347960) (lf 7600770206283894702214)) (node (lf 1071961176731369614) (lf 1134986279256293392) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8781650092566125297862) (lf 8855355982071061905448) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080992019110461608) (lf 6789032397843495747592) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1677910023) (lf 3490133) (lf 9002947946860493013028) (lf 1677910023)) (node (lf 35737953443865) (lf 918817891967795224) (lf 35737953443865) (lf 35737953443865)) (node (lf 64327135043605) (lf 138550948364346) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194319) (lf 720654015100207116) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 11074084997) (lf 17114816755) (lf 1044923084010487822) (lf 11074084997)) (node (lf 1008911880453030032) (lf 837759151089598488) (lf 8781713142954398154832) (lf 1008911880453030032)) (node (lf 46734412161093) (lf 112155286667292) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369933) (lf 1004380791356112904) (lf 8389369933) (lf 8389369933))) (node (node (lf 10403045515) (lf 3211529) (lf 855774099891798052) (lf 10403045515)) (node (lf 6789194545579406164104) (lf 13826023502) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15772262603) (lf 7822257243650597011486) (lf 15772262603) (lf 15772262603)) (node (lf 7047258149) (lf 134155385176180) (lf 7047258149) (lf 7047258149))) (node (node (lf 97316511015053) (lf 3195187) (lf 1098986071956291652) (lf 97316511015053)) (node (lf 11216124826914660876304) (lf 918813493921415184) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53331750395977) (lf 1080966172666970156) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846282987) (lf 855771899257929736) (lf 16846282987) (lf 16846282987))) (node (node (lf 84122774184073) (lf 3440993) (lf 9002839861568947552294) (lf 84122774184073)) (node (lf 12819325099) (lf 9297870665461944008728) (lf 12819325099) (lf 12819325099)) (node (lf 679959) (lf 8855392024062220468288) (lf 679959) (lf 679959)) (node (lf 62129454063665) (lf 765699906978791436) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 13355786375) (lf 17249050845) (lf 8560036925811680657422) (lf 13355786375)) (node (lf 10773348923200854310916) (lf 116559171977244) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7822338331541218279556) (lf 900825483422728220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2089183) (lf 1004392886252634124) (lf 2089183) (lf 2089183))) (node (node (lf 42334217805837) (lf 3440913) (lf 1071947981517602854) (lf 42334217805837)) (node (lf 59926672416811) (lf 16107462768) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827885064449117683724) (lf 113260301500446) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15369543845) (lf 1004399485335765034) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674566190327676371080) (lf 3506497) (lf 6272640672762163413028) (lf 7674566190327676371080)) (node (lf 7718002739) (lf 8855301925681393827856) (lf 7718002739) (lf 7718002739)) (node (lf 132505178595529) (lf 1008922871206674476) (lf 132505178595529) (lf 132505178595529)) (node (lf 110016824881924623630630956) (lf 6567788562548890320904) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1946378251) (lf 3178861) (lf 8707718980185845383210) (lf 1946378251)) (node (lf 1564735) (lf 8855274908481676066840) (lf 1564735) (lf 1564735)) (node (lf 1826967) (lf 113263120072776) (lf 1826967) (lf 1826967)) (node (lf 141303419314385) (lf 7010501415318493364236) (lf 141303419314385) (lf 141303419314385))))) (node (node (node (node (lf 1106053) (lf 13724936101522781798484) (lf 8707655913298387664908) (lf 1106053)) (node (lf 10551960982613777399830) (lf 3342709) (lf 1153035865627951152) (lf 10551960982613777399830)) (node (lf 1144019871287689374) (lf 9371873814539030609944) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 761883) (lf 8855392031758801862734) (lf 761883) (lf 761883))) (node (node (lf 92919001325703) (lf 141304359002337) (lf 936836693356052500) (lf 92919001325703)) (node (lf 31339370061861) (lf 13087604776) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729259970569) (lf 1080977167783411740) (lf 57729259970569) (lf 57729259970569)) (node (lf 843877) (lf 1004407180038225934) (lf 843877) (lf 843877))) (node (node (lf 113809185431691) (lf 3359007) (lf 1062946279820984368) (lf 113809185431691)) (node (lf 11476983951) (lf 9297843639466133225488) (lf 11476983951) (lf 11476983951)) (node (lf 8707854107422429315212) (lf 9371783751342576058408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 108807456308923179341512744) (lf 140752455188542) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10182981046450943836164) (lf 3539277) (lf 1153018272636338212) (lf 10182981046450943836164)) (node (lf 3825623079) (lf 8855446040869469945872) (lf 3825623079) (lf 3825623079)) (node (lf 8855446076609772716176) (lf 7822347331036307374138) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 69826438324303) (lf 1153022668803866632) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 872488965) (lf 2056315) (lf 9003074034455920082956) (lf 872488965)) (node (lf 106113677910161) (lf 3473791) (lf 8707800055974254477374) (lf 106113677910161)) (node (lf 12953460897) (lf 918821190502694940) (lf 12953460897) (lf 12953460897)) (node (lf 2056395) (lf 139652204838996) (lf 2056395) (lf 2056395))) (node (node (lf 7379454317793297612932) (lf 3195139) (lf 1153018271562596372) (lf 7379454317793297612932)) (node (lf 128104984289447) (lf 12886237248) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035209) (lf 7084306415907579953182) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892547) (lf 122607493185586) (lf 1892547) (lf 1892547))) (node (node (lf 26939175854089) (lf 3326247) (lf 1098979474886524984) (lf 26939175854089)) (node (lf 35737416605737) (lf 7526983229984559317008) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092016033906830) (lf 8855364989270316662824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080992018976014504) (lf 720654014831771656) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10671562903) (lf 3424599) (lf 1153051257985663012) (lf 10671562903)) (node (lf 12416524441) (lf 10200776728) (lf 12416524441) (lf 12416524441)) (node (lf 134704470204565) (lf 7600959383852160712768) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773452495) (lf 7674485122781442850828) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 13221601413) (lf 16846250171) (lf 140748226936846) (lf 13221601413)) (node (lf 417827) (lf 954852741401444376) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 131948911886364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305037) (lf 1004396184519131144) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624500363) (lf 3178765) (lf 1062939682751217700) (lf 13624500363)) (node (lf 8560118009301034107016) (lf 14228676692) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8634004080183119200394) (lf 9371783745845017919518) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852564549) (lf 1004396186398179364) (lf 7852564549) (lf 7852564549))) (node (node (lf 97317584773263) (lf 3359031) (lf 1071971071261786192) (lf 97317584773263)) (node (lf 11879653521) (lf 9664036880) (lf 11879653521) (lf 11879653521)) (node (lf 53331750395921) (lf 918844280247222316) (lf 53331750395921) (lf 53331750395921)) (node (lf 15772246187) (lf 1062937482117349384) (lf 15772246187) (lf 15772246187))) (node (node (lf 101715094446217) (lf 3539297) (lf 1153035864956862502) (lf 101715094446217)) (node (lf 16845856947) (lf 8264898033328603856920) (lf 16845856947) (lf 16845856947)) (node (lf 974871) (lf 123158187999296) (lf 974871) (lf 974871)) (node (lf 13577312605488242360368) (lf 855771899526365196) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 7305658333200028598407) (lf 2089087) (lf 8781415869095107444750) (lf 7305658333200028598407)) (node (lf 1026913085091496068) (lf 1335324) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630279) (lf 1080969471201902620) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 950363984375562252) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787525) (lf 3195157) (lf 801734202898137130) (lf 112709673787525)) (node (lf 26941055082509) (lf 16912769148) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 116558836432926) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449927751) (lf 1004403883784994864) (lf 7449927751) (lf 7449927751))) (node (node (lf 7674638256168252833928) (lf 3195205) (lf 8560036937906308562980) (lf 7674638256168252833928)) (node (lf 1089973376418857106) (lf 7527172381168909221904) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132505178595473) (lf 1080987063388209196) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104127639757) (lf 8560036922513145774088) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3959676955) (lf 3342701) (lf 6789203556619568693296) (lf 3959676955)) (node (lf 4362592287) (lf 7527136356769936703512) (lf 4362592287) (lf 4362592287)) (node (lf 9076798002143725928598) (lf 9371900862525073948744) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445818464107210014928) (lf 8707601870102859120652) (lf 9445818464107210014928) (lf 9445818464107210014928))))) (node (node (node (node (lf 1597573) (lf 139104664461525) (lf 8707664920497642422284) (lf 1597573)) (node (lf 88521357615247) (lf 3219847) (lf 8560226096787239862322) (lf 88521357615247)) (node (lf 1441187619047669808) (lf 9371900836136794882072) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 614427) (lf 123159127523406) (lf 614427) (lf 614427))) (node (node (lf 92918464454789) (lf 141304224686305) (lf 1098966279941685268) (lf 92918464454789)) (node (lf 57728185999397) (lf 123158389325868) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485877768) (lf 14227767324) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 876647) (lf 116009215361044) (lf 876647) (lf 876647))) (node (node (lf 10671497359) (lf 3490079) (lf 828760198708920370) (lf 10671497359)) (node (lf 16040419471) (lf 79167790219280) (lf 16040419471) (lf 16040419471)) (node (lf 61028331806735) (lf 8855301938875533361192) (lf 61028331806735) (lf 61028331806735)) (node (lf 132506789404873) (lf 1062963868517163088) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10268876933) (lf 3457359) (lf 8560118002699601379364) (lf 10268876933)) (node (lf 4228276263) (lf 9372026932528314974224) (lf 4228276263) (lf 4228276263)) (node (lf 1745107) (lf 8855392020763685584954) (lf 1745107) (lf 1745107)) (node (lf 140203907735787) (lf 8560226073697495678984) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 1409392645) (lf 8389615675) (lf 8781316789903305113614) (lf 1409392645)) (node (lf 123705863905425) (lf 107212047613968) (lf 1153051259730493502) (lf 123705863905425)) (node (lf 9445602264933327044768) (lf 10603446300) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1810525) (lf 138553498501216) (lf 1810525) (lf 1810525))) (node (node (lf 1006739467) (lf 3260675) (lf 7674728321559367811092) (lf 1006739467)) (node (lf 97318121808009) (lf 927851487487967304) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560226109437932765320) (lf 918821190502809630) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925283) (lf 122608298491966) (lf 1925283) (lf 1925283))) (node (node (lf 44533509398541) (lf 3260715) (lf 1044939577892864062) (lf 44533509398541)) (node (lf 62126769446957) (lf 6862945479326081286160) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434573) (lf 9298167911833444024360) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315742763) (lf 6124985639985762959368) (lf 7315742763) (lf 7315742763))) (node (node (lf 711652314142883974) (lf 3359067) (lf 7231916401692590342182) (lf 711652314142883974)) (node (lf 34638576115755) (lf 6862900447727854010392) (lf 34638576115755) (lf 34638576115755)) (node (lf 9002984002601856041108) (lf 9371846814931498893376) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1974385) (lf 720657313635139596) (lf 1974385) (lf 1974385)))) (node (node (node (lf 7231862348606289805445) (lf 1711436586065756252) (lf 6789140487533087719438) (lf 7231862348606289805445)) (node (lf 1466531) (lf 1080953530968047640) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 864793387331960860) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353229) (lf 950373879711924232) (lf 16980353229) (lf 16980353229))) (node (node (lf 24740957888523) (lf 3326221) (lf 765703206855852070) (lf 24740957888523)) (node (lf 10994736873683535806474) (lf 1144030862041055299) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 42336231399437) (lf 105563719991326) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443580645) (lf 1044957720103157796) (lf 16443580645) (lf 16443580645))) (node (node (lf 97317584773261) (lf 3359035) (lf 1071984265401319528) (lf 97317584773261)) (node (lf 16174686353) (lf 7527109330774125920272) (lf 16174686353) (lf 16174686353)) (node (lf 62127843385361) (lf 927853678659469356) (lf 62127843385361) (lf 62127843385361)) (node (lf 68726792478765) (lf 6125057697579801018376) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7969714099905612644488) (lf 3309923) (lf 6567833617236861780010) (lf 7969714099905612644488)) (node (lf 105015911211163) (lf 954846689523761176) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777863) (lf 138551351017536) (lf 1777863) (lf 1777863)) (node (lf 132507192107185) (lf 1062937482385784844) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 22541666230281) (lf 14093884494345342271550) (lf 8781587005880947834894) (lf 22541666230281)) (node (lf 1035920284480454790) (lf 138551552344092) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6912860231) (lf 927851479636181020) (lf 6912860231) (lf 6912860231)) (node (lf 141302345474257) (lf 1044957718492545036) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 112159850864778) (lf 3326229) (lf 936842191719497770) (lf 112159850864778)) (node (lf 11068532859376786243596) (lf 17046683715) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130306155323589) (lf 123155906297886) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577798375) (lf 140752455073840) (lf 16577798375) (lf 16577798375))) (node (node (lf 10134659219) (lf 3342661) (lf 6567806592340562624548) (lf 10134659219)) (node (lf 1466517) (lf 109960827043856) (lf 1466517) (lf 1466517)) (node (lf 132506252353741) (lf 1144046255204073516) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127590605) (lf 7674611221371986198536) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12550627475) (lf 3342703) (lf 7231952435987167510576) (lf 12550627475)) (node (lf 8523341883) (lf 7822320290746845429784) (lf 8523341883) (lf 8523341883)) (node (lf 5973385241) (lf 139651399532616) (lf 5973385241) (lf 5973385241)) (node (lf 9445818464106941382832) (lf 6494019602851450667020) (lf 9445818464106941382832) (lf 9445818464106941382832)))))) (node (node (node (node (node (lf 155653) (lf 16846315699) (lf 8707628891700623392780) (lf 155653)) (node (lf 10478164980977407000588) (lf 3482023) (lf 9002839867066505691184) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 112160387203096) (lf 12953575583) (lf 12953575583)) (node (lf 14564368585) (lf 9298167931624653324364) (lf 14564368585) (lf 14564368585))) (node (node (lf 79791760533807327459983364) (lf 141304358887615) (lf 738678309751390228) (lf 79791760533807327459983364)) (node (lf 57727112241189) (lf 13087522846) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 1144024264971190300) (lf 15503843527) (lf 15503843527)) (node (lf 141302345441441) (lf 140752454778892) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 43432789811215) (lf 3522841) (lf 140748898172970) (lf 43432789811215)) (node (lf 12819243175) (lf 7379382255796850196496) (lf 12819243175) (lf 12819243175)) (node (lf 121509793800333) (lf 9372080983420424912926) (lf 121509793800333) (lf 121509793800333)) (node (lf 15503777959) (lf 1062972119954849848) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944596496403) (lf 3244363) (lf 8781415881189735350308) (lf 15944596496403)) (node (lf 16443187349) (lf 9371864802941729341456) (lf 16443187349) (lf 16443187349)) (node (lf 132505178546321) (lf 7600923351756606799930) (lf 132505178546321) (lf 132505178546321)) (node (lf 1135037413930598604) (lf 8707655911099364409352) (lf 1135037413930598604) (lf 1135037413930598604)))) (node (node (node (lf 1204363) (lf 2023543) (lf 8707745985290935238668) (lf 1204363)) (node (lf 8191210140627843104918) (lf 3473789) (lf 8560226100085774745656) (lf 8191210140627843104918)) (node (lf 12953575609) (lf 9298239960631389061144) (lf 12953575609) (lf 12953575609)) (node (lf 2056413) (lf 123159530176596) (lf 2056413) (lf 2056413))) (node (node (lf 92919001391241) (lf 1157564759124345024) (lf 7674584206371291693076) (lf 92919001391241)) (node (lf 57728185999369) (lf 139648916504620) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 16107044892) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892581) (lf 122606553661476) (lf 1892581) (lf 1892581))) (node (node (lf 13892706443) (lf 3260709) (lf 1098976176351641650) (lf 13892706443)) (node (lf 855780697633505422) (lf 1008885487810871312) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644899552838074382) (lf 109962437656616) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 128108474212521) (lf 720652915320127496) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1237015) (lf 3391829) (lf 8560226089090658467876) (lf 1237015)) (node (lf 4362543145) (lf 83565836730392) (lf 4362543145) (lf 4362543145)) (node (lf 64327403610133) (lf 131953878499386) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194343) (lf 8781695088973470040072) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 4630814725) (lf 16980599027) (lf 801728704132038670) (lf 4630814725)) (node (lf 1008911880453079192) (lf 10939924496) (lf 1153052359644790852) (lf 1008911880453079192)) (node (lf 1630403) (lf 1144006672784883740) (lf 1630403) (lf 1630403)) (node (lf 6241820749) (lf 139654889193596) (lf 6241820749) (lf 6241820749))) (node (node (lf 10403029131) (lf 3350935) (lf 792723705108496420) (lf 10403029131)) (node (lf 128105521225897) (lf 13691543628) (lf 128105521225897) (lf 128105521225897)) (node (lf 5302231115) (lf 1134993975837818910) (lf 5302231115) (lf 5302231115)) (node (lf 7315726437) (lf 129757338665068) (lf 7315726437) (lf 7315726437))) (node (node (lf 10035389090457605734408) (lf 3211569) (lf 936856485370658884) (lf 10035389090457605734408)) (node (lf 62126769446929) (lf 92368640737296) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192783) (lf 918836583665713196) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846266603) (lf 792721504474628104) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330573028832560988180) (lf 3318163) (lf 7231952430489609371686) (lf 10330573028832560988180)) (node (lf 11585104751532957843482) (lf 8264852997332330070040) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 729111) (lf 8855365002464456196160) (lf 729111) (lf 729111)) (node (lf 62129722695761) (lf 8707529812508821061644) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 9597689991) (lf 16980599021) (lf 8781388847497343172622) (lf 9597689991)) (node (lf 10773348923201055662114) (lf 105564055535644) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 125907840311429) (lf 12482723868) (lf 125907840311429) (lf 125907840311429)) (node (lf 778271) (lf 1004384090159480844) (lf 778271) (lf 778271))) (node (node (lf 42333143965709) (lf 3326223) (lf 936839992696242214) (lf 42333143965709)) (node (lf 1053944578863022218) (lf 15033720928) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551661581) (lf 112160789856286) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676901) (lf 1004403883113906214) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844559497) (lf 3408193) (lf 140753327358060) (lf 114910844559497)) (node (lf 1080969475564830864) (lf 7527136352371890192400) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 132505178595533) (lf 1080977167783411756) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722466349) (lf 8781388844198808289288) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1269787) (lf 3260777) (lf 8707664936990316838954) (lf 1269787)) (node (lf 2072763) (lf 7600896311467144855576) (lf 2072763) (lf 2072763)) (node (lf 1728663) (lf 112163608428616) (lf 1728663) (lf 1728663)) (node (lf 132507057856689) (lf 6493992581253686394892) (lf 132507057856689) (lf 132507057856689))))) (node (node (node (node (lf 548875) (lf 68727329300565) (lf 7010555458514021908492) (lf 548875)) (node (lf 1279072873654419468) (lf 3228021) (lf 8707718983484380266544) (lf 1279072873654419468)) (node (lf 17114325179) (lf 8855364980474223640600) (lf 17114325179) (lf 17114325179)) (node (lf 14564270233) (lf 139651667968076) (lf 14564270233) (lf 14564270233))) (node (node (lf 79791760605869320014209028) (lf 9445881518900173848766) (lf 801728704534691860) (lf 79791760605869320014209028)) (node (lf 31338833174537) (lf 864783491928686632) (lf 31338833174537) (lf 31338833174537)) (node (lf 40136939708425) (lf 1135019264605519900) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445746397716005191840) (lf 1004393985898496014) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 9961593089371192508422) (lf 3473693) (lf 882802294725836848) (lf 9961593089371192508422)) (node (lf 16040583345) (lf 8264825971336519286800) (lf 16040583345) (lf 16040583345)) (node (lf 8117504253868195217548) (lf 8855274917277769089064) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129453998121) (lf 1062972120357503038) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46731190509573) (lf 3391821) (lf 7010555471708161441828) (lf 46731190509573)) (node (lf 16443023509) (lf 9298086833846011674640) (lf 16443023509) (lf 16443023509)) (node (lf 8855378520966094717072) (lf 109963645616186) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856929871) (lf 7010591485112017682440) (lf 62129856929871) (lf 62129856929871)))) (node (node (node (lf 1597587) (lf 17114783987) (lf 8781587004781436207116) (lf 1597587)) (node (lf 88521357598865) (lf 3383707) (lf 1153051259327840312) (lf 88521357598865)) (node (lf 12953526449) (lf 86864371630108) (lf 12953526449) (lf 12953526449)) (node (lf 1826971) (lf 9298239993616737894484) (lf 1826971) (lf 1826971))) (node (node (lf 6198790635083801870468) (lf 1157563658807279808) (lf 6494019607249497178132) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 900825489529700416) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502109321) (lf 17046683676) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876131) (lf 122606956314666) (lf 1876131) (lf 1876131))) (node (node (lf 1187857) (lf 3211559) (lf 936849888300892216) (lf 1187857)) (node (lf 1071961176731336846) (lf 1143993478645252112) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8191291231262545068174) (lf 112161460944936) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855486620552901755048) (lf 7674476113383164837896) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 204823) (lf 3539285) (lf 8707908128071660404772) (lf 204823)) (node (lf 1405158271937216536) (lf 927825091356753944) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 102762974726248130400632900) (lf 139650460008506) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773485263) (lf 6051171644292049518604) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 13221568645) (lf 17114816747) (lf 1062937482520002574) (lf 13221568645)) (node (lf 303139) (lf 878304192119652376) (lf 1153051260938453072) (lf 303139)) (node (lf 55530505183301) (lf 113254932512796) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241755165) (lf 122606285029384) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476787339) (lf 3227913) (lf 882795697656070180) (lf 11476787339)) (node (lf 8560118009301034123428) (lf 14227767331) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980235) (lf 8264979101420431556638) (lf 13758980235) (lf 13758980235)) (node (lf 7852630117) (lf 17181179987) (lf 7852630117) (lf 7852630117))) (node (node (lf 88520417992841) (lf 3227955) (lf 140750643003460) (lf 88520417992841)) (node (lf 11216124835161333661712) (lf 927820693310373904) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62127843418185) (lf 12482723884) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943819) (lf 882793497022201864) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094462601) (lf 3473761) (lf 1153022670817132582) (lf 101715094462601)) (node (lf 16845889723) (lf 7084306412609045069848) (lf 16845889723) (lf 16845889723)) (node (lf 778263) (lf 116561118134336) (lf 778263) (lf 778263)) (node (lf 13577312605488510992464) (lf 792721504743063564) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 11208351879) (lf 16980549869) (lf 8781397854696597929998) (lf 11208351879)) (node (lf 11342749829) (lf 116553870237724) (lf 11342749829) (lf 11342749829)) (node (lf 8412634141899923931268) (lf 918839882200645660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826975) (lf 1004396184787566604) (lf 1826975) (lf 1826975))) (node (node (lf 80999653353768227677749252) (lf 3457297) (lf 1098969579281874982) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 16107724912) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 9298086841542593069086) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1892455) (lf 1004407181917274154) (lf 1892455) (lf 1892455))) (node (node (lf 7674638247921714299016) (lf 3522881) (lf 6494001601647080685604) (lf 7674638247921714299016)) (node (lf 11289920815357025861650) (lf 105562780467216) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912858284177) (lf 1080980466318344236) (lf 114912858284177) (lf 114912858284177)) (node (lf 110016382146554406048989228) (lf 6789149491433807593480) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3959660571) (lf 3195245) (lf 8560226092389193351210) (lf 3959660571)) (node (lf 4362592315) (lf 102264782405656) (lf 4362592315) (lf 4362592315)) (node (lf 2023623) (lf 8855392028460266979400) (lf 2023623) (lf 2023623)) (node (lf 141303419314353) (lf 7231862344203410636812) (lf 141303419314353) (lf 141303419314353))))) (node (node (node (node (lf 1138821) (lf 1675407238955302996) (lf 9002803818478277361676) (lf 1138821)) (node (lf 10551960982613777399822) (lf 3252619) (lf 8707908134668730171440) (lf 10551960982613777399822)) (node (lf 1581121) (lf 8855392002071987912728) (lf 1581121) (lf 1581121)) (node (lf 680011) (lf 116562057658446) (lf 680011) (lf 680011))) (node (node (lf 110511187370119) (lf 141304358904033) (lf 1044923084413141012) (lf 110511187370119)) (node (lf 26940786647049) (lf 102265520603180) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 13825064988) (lf 57729796874249) (lf 57729796874249)) (node (lf 876645) (lf 1044957718626762766) (lf 876645) (lf 876645))) (node (node (lf 87420906365063) (lf 3408159) (lf 1071953479075741744) (lf 87420906365063)) (node (lf 16040419495) (lf 9371630615761105649680) (lf 16040419495) (lf 16040419495)) (node (lf 8707854109071898083468) (lf 7379562412976084877352) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13282128667113555558440) (lf 936856480203276356) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10268876947) (lf 3359055) (lf 7674647265562168016932) (lf 10268876947)) (node (lf 3825623063) (lf 123154966773776) (lf 3825623063) (lf 3825623063)) (node (lf 696403) (lf 113262180548666) (lf 696403) (lf 696403)) (node (lf 69826438291535) (lf 7674701293364533772296) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 1409359877) (lf 8523849851) (lf 1153051256375050252) (lf 1409359877)) (node (lf 123705863954577) (lf 3506559) (lf 1153035866567475262) (lf 123705863954577)) (node (lf 17248559281) (lf 927828389891653660) (lf 17248559281) (lf 17248559281)) (node (lf 1663131) (lf 9372081013107238862932) (lf 1663131) (lf 1663131))) (node (node (lf 7379454317793767399558) (lf 3219847) (lf 8707691946493453205524) (lf 7379454317793767399558)) (node (lf 128105521160359) (lf 12885450816) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906121) (lf 92369580261406) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892515) (lf 101165807853624) (lf 1892515) (lf 1892515))) (node (node (lf 44531361898505) (lf 3162411) (lf 140749837697080) (lf 44531361898505)) (node (lf 26941055115281) (lf 7600770206279531741200) (lf 26941055115281) (lf 26941055115281)) (node (lf 1712209) (lf 116559507521576) (lf 1712209) (lf 1712209)) (node (lf 1925227) (lf 7674485120582419595272) (lf 1925227) (lf 1925227))) (node (node (lf 10268893319) (lf 3473751) (lf 6567833615037838524454) (lf 10268893319)) (node (lf 106115288604825) (lf 1134990677302804504) (lf 106115288604825) (lf 106115288604825)) (node (lf 9003002018649834406084) (lf 7822320312737077985344) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114718439) (lf 8559928838321111941132) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 11074183301) (lf 9372081034555501134010) (lf 6125057700878335901710) (lf 11074183301)) (node (lf 1351843) (lf 954870333587488792) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 360476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980386013) (lf 1004399483054063624) (lf 16980386013) (lf 16980386013))) (node (node (lf 7453250302387237781643) (lf 3195149) (lf 1071946882005975076) (lf 7453250302387237781643)) (node (lf 1400875) (lf 1135023665269669972) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 7527136360068471586846) (lf 1679437) (lf 1679437)) (node (lf 7852564517) (lf 1004399484933111844) (lf 7852564517) (lf 7852564517))) (node (node (lf 88520417976457) (lf 3424567) (lf 1098992669026058320) (lf 88520417976457)) (node (lf 16174686377) (lf 1134986279256424464) (lf 16174686377) (lf 16174686377)) (node (lf 62127843418129) (lf 1008916274136809516) (lf 62127843418129) (lf 62127843418129)) (node (lf 9224444023324234301610) (lf 1071944681372106760) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 101715631349897) (lf 3162467) (lf 8781695105466144456742) (lf 101715631349897)) (node (lf 12550758555) (lf 8855193843688383250456) (lf 12550758555) (lf 12550758555)) (node (lf 103367511432038938879508502) (lf 131954281152576) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13577312604388730732592) (lf 882793497290637324) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 1122313) (lf 14093884496544902529118) (lf 8781532962685419290638) (lf 1122313)) (node (lf 1368103) (lf 1597468) (lf 1368103) (lf 1368103)) (node (lf 5302198343) (lf 12885426204) (lf 5302198343) (lf 5302198343)) (node (lf 1585320401457348696) (lf 1004407179904008204) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 79174300680324) (lf 3227925) (lf 828755800662409258) (lf 79174300680324)) (node (lf 59926672416805) (lf 16913031292) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 9298113863140357341214) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927719) (lf 1004407182319927344) (lf 7449927719) (lf 7449927719))) (node (node (lf 1204243) (lf 3227973) (lf 8781397866791225835556) (lf 1204243)) (node (lf 1515699) (lf 7600959357463881646096) (lf 1515699) (lf 1515699)) (node (lf 123709085556937) (lf 15033172012) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104396091621) (lf 8781397851398063046664) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671579283) (lf 3162479) (lf 7674647272159237783600) (lf 10671579283)) (node (lf 8523358271) (lf 8855301930079440338968) (lf 8523358271) (lf 8523358271)) (node (lf 1777753) (lf 123158724870216) (lf 1777753) (lf 1777753)) (node (lf 9445818464107210014896) (lf 8781388846397831544844) (lf 9445818464107210014896) (lf 9445818464107210014896))))) (node (node (node (node (lf 1138823) (lf 16980549861) (lf 8707691942095406694412) (lf 1138823)) (node (lf 88521357582479) (lf 3375485) (lf 1153051258925187122) (lf 88521357582479)) (node (lf 175926223028280) (lf 8855446045267516456984) (lf 175926223028280) (lf 175926223028280)) (node (lf 1007643) (lf 131955220676686) (lf 1007643) (lf 1007643))) (node (node (lf 110510650499205) (lf 141304224686273) (lf 140748226986004) (lf 110510650499205)) (node (lf 57727112224777) (lf 360483) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 1135023662652096540) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 942183) (lf 122606285127700) (lf 942183) (lf 942183))) (node (node (lf 113810124972175) (lf 3522847) (lf 882803394237464626) (lf 113810124972175)) (node (lf 12819161231) (lf 837748699420655632) (lf 12819161231) (lf 12819161231)) (node (lf 100949364644900102929465414) (lf 105564391079976) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789404841) (lf 140753059438696) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 117108257235077) (lf 3539279) (lf 8707691955289546227748) (lf 117108257235077)) (node (lf 11437512784544570687510) (lf 138548129792016) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1728707) (lf 116560715481146) (lf 1728707) (lf 1728707)) (node (lf 132507192090831) (lf 8707800026287440527368) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 2483134469) (lf 8523833459) (lf 738678309348737038) (lf 2483134469)) (node (lf 123708011454617) (lf 864780748316999696) (lf 8707800059272789360708) (lf 123708011454617)) (node (lf 1597507) (lf 918826688060915740) (lf 1597507) (lf 1597507)) (node (lf 6510321749) (lf 139653010145376) (lf 6510321749) (lf 6510321749))) (node (node (lf 2885787659) (lf 3285391) (lf 1153029266679037972) (lf 2885787659)) (node (lf 128104984289445) (lf 954873085252239432) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262138234951729288) (lf 954849988058644510) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1990851) (lf 107762877620292) (lf 1990851) (lf 1990851))) (node (node (lf 10035244958226898321416) (lf 3309867) (lf 1062953976402378814) (lf 10035244958226898321416)) (node (lf 62125695672337) (lf 7084306408210998558736) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523155985) (lf 131952670539816) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449960523) (lf 7674512142180183867400) (lf 7449960523) (lf 7449960523))) (node (node (lf 1253401) (lf 3391835) (lf 8560081975002093977638) (lf 1253401)) (node (lf 34638576115739) (lf 7084261376612771282968) (lf 34638576115739) (lf 34638576115739)) (node (lf 9003002017000365523092) (lf 8855355995265201438784) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856946281) (lf 6051198665889813790732) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1105927) (lf 1711436586065690716) (lf 7010501416418004992014) (lf 1105927)) (node (lf 1351717) (lf 1080971123154092056) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 918836583665713180) (lf 117111478853765) (lf 117111478853765)) (node (lf 1135030266232471756) (lf 1004417075240370184) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 42333143932939) (lf 3162383) (lf 792724804620124198) (lf 42333143932939)) (node (lf 90068884532266470469812234) (lf 1144030866671910996) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928551710733) (lf 9298023791147809767454) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638241477) (lf 1071979317867429924) (lf 15638241477) (lf 15638241477))) (node (node (lf 114909770817677) (lf 3391803) (lf 1099005863165591656) (lf 114909770817677)) (node (lf 106114751733905) (lf 8855274904083629555728) (lf 106114751733905) (lf 106114751733905)) (node (lf 62128917192721) (lf 1080976068271767596) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727060930661) (lf 6493992579054663139336) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7969822190145161576596) (lf 3342691) (lf 6789194546121779052586) (lf 7969822190145161576596)) (node (lf 138001528610987) (lf 1008889885857513496) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023641) (lf 139650862661696) (lf 2023641) (lf 2023641)) (node (lf 132507192074417) (lf 1071944681640542220) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 40133852274697) (lf 115457101795695841518534718) (lf 8707908115977032499214) (lf 40133852274697)) (node (lf 1384489) (lf 1080950779504255006) (lf 1384489) (lf 1384489)) (node (lf 5302181895) (lf 954873077803057180) (lf 5302181895) (lf 5302181895)) (node (lf 123709890896033) (lf 1062926485121818636) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112159649513604) (lf 3375385) (lf 1044928582776586282) (lf 112159649513604)) (node (lf 11879669927) (lf 17047249022) (lf 11879669927) (lf 11879669927)) (node (lf 114912724033677) (lf 131951999451166) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257863) (lf 1004407182454145074) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403094675) (lf 3375433) (lf 6789167521225479897124) (lf 10403094675)) (node (lf 2007219) (lf 7600977371862391160848) (lf 2007219) (lf 2007219)) (node (lf 123709085556881) (lf 16912449580) (lf 123709085556881) (lf 123709085556881)) (node (lf 9298240007368016167116) (lf 6567833598545164107784) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12550627467) (lf 3375473) (lf 7674674293757002055728) (lf 12550627467)) (node (lf 69823216705567) (lf 8265042148516679974936) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510288969) (lf 8855365009061525962828) (lf 6510288969) (lf 6510288969)) (node (lf 9445818463007429755056) (lf 6567806579146423091212) (lf 9445818463007429755056) (lf 9445818463007429755056)))))) (node (node (node (node (node (lf 548869) (lf 9224480056519836713138) (lf 8781415867995595816972) (lf 548869)) (node (lf 1279072873654468628) (lf 3506545) (lf 1153022671488221232) (lf 1279072873654468628)) (node (lf 17114341567) (lf 9298077831044803428376) (lf 17114341567) (lf 17114341567)) (node (lf 14564368537) (lf 131955086458956) (lf 14564368537) (lf 14564368537))) (node (node (lf 79791760605864921497911300) (lf 9445881521099734106334) (lf 747685509006147604) (lf 79791760605864921497911300)) (node (lf 31339370061863) (lf 1134996726899245086) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893165191) (lf 954875276826345500) (lf 13893165191) (lf 13893165191)) (node (lf 141302345375905) (lf 122606285078542) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 43432789794827) (lf 3375389) (lf 801737501433020464) (lf 43432789794827)) (node (lf 11879637135) (lf 7526956208386795044880) (lf 11879637135) (lf 11879637135)) (node (lf 130305886822541) (lf 11274649640) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908841) (lf 140752455139384) (lf 1908841) (lf 1908841))) (node (node (lf 46731190509587) (lf 3293515) (lf 1153014974101405732) (lf 46731190509587)) (node (lf 1351829) (lf 8265069165716397735952) (lf 1351829) (lf 1351829)) (node (lf 132506252353681) (lf 105565599039546) (lf 132506252353681) (lf 132506252353681)) (node (lf 1135039063399366860) (lf 9002803816279254106120) (lf 1135039063399366860) (lf 1135039063399366860)))) (node (node (node (lf 1335435) (lf 8523800691) (lf 1153029266142167052) (lf 1335435)) (node (lf 8191210140627843104910) (lf 3506557) (lf 8707800052675719594040) (lf 8191210140627843104910)) (node (lf 12953575601) (lf 138548666662936) (lf 12953575601) (lf 12953575601)) (node (lf 1810587) (lf 9298167936022699835476) (lf 1810587) (lf 1810587))) (node (node (lf 110511187435657) (lf 1157564759124213952) (lf 8707601874500905631764) (lf 110511187435657)) (node (lf 97318121824421) (lf 139651063988268) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035269) (lf 1135039055815114780) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925349) (lf 116009618112550) (lf 1925349) (lf 1925349))) (node (node (lf 10671480967) (lf 3309861) (lf 140749435043890) (lf 10671480967)) (node (lf 1071961176731369638) (lf 1080943082922541072) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131405666967695) (lf 7600977385056530694184) (lf 131405666967695) (lf 131405666967695)) (node (lf 132506789159081) (lf 6051162634893771505672) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1677910035) (lf 3424597) (lf 8707800041680603316260) (lf 1677910035)) (node (lf 4362543129) (lf 837753097467166744) (lf 4362543129) (lf 4362543129)) (node (lf 51132995510293) (lf 9298239979323086733370) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203907735759) (lf 1153051256106614792) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 9463472261) (lf 16980599019) (lf 855771899660582926) (lf 9463472261)) (node (lf 1008911880453079184) (lf 9664225296) (lf 8707908152260916215888) (lf 1008911880453079184)) (node (lf 1663171) (lf 102258474057756) (lf 1663171) (lf 1663171)) (node (lf 8389369941) (lf 630578720192692232) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476770955) (lf 3547567) (lf 801730904363253796) (lf 11476770955)) (node (lf 128104984289417) (lf 13691805772) (lf 128104984289417) (lf 128104984289417)) (node (lf 99740291179273090748661770) (lf 1144001175226777630) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852597349) (lf 130856850292846) (lf 7852597349) (lf 7852597349))) (node (node (lf 79724190736521) (lf 3244337) (lf 1062957274937262148) (lf 79724190736521)) (node (lf 11215908654132547092496) (lf 9297915697060171284496) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412305) (lf 954865381221548076) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906726091) (lf 801728703729385480) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573028832560988168) (lf 3375457) (lf 8560118003799113007142) (lf 10330573028832560988168)) (node (lf 94905178124557991190806554) (lf 8855148807692109463576) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 680007) (lf 113262583201856) (lf 680007) (lf 680007)) (node (lf 62129722695729) (lf 738678309214519308) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 10134560903) (lf 17249050869) (lf 9002749776382260445198) (lf 10134560903)) (node (lf 88255274378863047984037892) (lf 109964249595932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182341) (lf 1135009369000722460) (lf 125908377182341) (lf 125908377182341)) (node (lf 1843423) (lf 87970326142988) (lf 1843423) (lf 1843423))) (node (node (lf 42334217707533) (lf 3375377) (lf 1044926383753330726) (lf 42334217707533)) (node (lf 26941055131685) (lf 15033172035) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 9298077834343338311710) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547845) (lf 1004407181648838694) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844690577) (lf 3440961) (lf 1099009161700474990) (lf 114910844690577)) (node (lf 1466419) (lf 7600923328666862616592) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 13825065004) (lf 114912858316945) (lf 114912858316945)) (node (lf 68726792233005) (lf 1153011673687425032) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2080612379) (lf 3309929) (lf 8707691958588081111082) (lf 2080612379)) (node (lf 2072769) (lf 7822257240352062128152) (lf 2072769) (lf 2072769)) (node (lf 1827015) (lf 7822347338732888768584) (lf 1827015) (lf 1827015)) (node (lf 141303419347153) (lf 6567779557548658819084) (lf 141303419347153) (lf 141303419347153))))) (node (node (node (node (lf 548883) (lf 1675407238955417700) (lf 7231916387398939181068) (lf 548883)) (node (lf 1302559) (lf 3277173) (lf 1153025970023153712) (lf 1302559)) (node (lf 140200551866527) (lf 113259898847256) (lf 140200551866527) (lf 140200551866527)) (node (lf 761931) (lf 9372081008709192351820) (lf 761931) (lf 761931))) (node (node (lf 84122371432583) (lf 9408965512754617893054) (lf 828750302298963988) (lf 84122371432583)) (node (lf 57728185999399) (lf 1008898686447255592) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874309) (lf 954876376337989660) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445746397716005126304) (lf 1004396184921784334) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 87420906365067) (lf 3490077) (lf 936845490254381104) (lf 87420906365067)) (node (lf 16040468623) (lf 8855121781696298680336) (lf 16040468623) (lf 16040468623)) (node (lf 8707800064226900869260) (lf 102265856147496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282160193960349040712) (lf 1071979319612260414) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10182728842672787832836) (lf 3457357) (lf 8560081973902582349860) (lf 10182728842672787832836)) (node (lf 1098979476094877844) (lf 9371873810140984098832) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8855446076609906966672) (lf 112162668904506) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856897103) (lf 7674674271766769500168) (lf 62129856897103) (lf 62129856897103)))) (node (node (node (lf 7158066364012550996100) (lf 17114783975) (lf 1153035863212032012) (lf 7158066364012550996100)) (node (lf 106113677910169) (lf 3408255) (lf 1153055657374416952) (lf 106113677910169)) (node (lf 12953526433) (lf 837756396002066460) (lf 12953526433) (lf 12953526433)) (node (lf 2056403) (lf 9372026969911710318676) (lf 2056403) (lf 2056403))) (node (node (lf 7379382255801213173892) (lf 3162371) (lf 8707628896098669903892) (lf 7379382255801213173892)) (node (lf 101716705222823) (lf 1080969471201927232) (lf 101716705222823) (lf 101716705222823)) (node (lf 128106595131529) (lf 1144052852273938460) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925351) (lf 116010289201200) (lf 1925351) (lf 1925351))) (node (node (lf 9346855575561) (lf 3227943) (lf 1044936279357980728) (lf 9346855575561)) (node (lf 1071961176328683662) (lf 711647908914774032) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125297806) (lf 9298077839840896450600) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1049465172316979368) (lf 8707493781512778776584) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 253975) (lf 3359063) (lf 8781695104366632828964) (lf 253975)) (node (lf 12953526441) (lf 1008889885857382424) (lf 12953526441) (lf 12953526441)) (node (lf 102762089264516544363790356) (lf 9372080998813587701818) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718443) (lf 6124958620587021942796) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 10000375941) (lf 17114816699) (lf 1071944681774759950) (lf 10000375941)) (node (lf 319523) (lf 864780748853870616) (lf 1153052362060709992) (lf 319523)) (node (lf 42336097181701) (lf 116553870049308) (lf 42336097181701) (lf 42336097181701)) (node (lf 8389369885) (lf 1004392885984198664) (lf 8389369885) (lf 8389369885))) (node (node (lf 13624270987) (lf 3293449) (lf 936838893184614436) (lf 13624270987)) (node (lf 8560118005452542083208) (lf 14228414548) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772278987) (lf 102265185058846) (lf 15772278987) (lf 15772278987)) (node (lf 7315693637) (lf 17181696160) (lf 7315693637) (lf 7315693637))) (node (node (lf 97316511015049) (lf 3277107) (lf 1044949473497514064) (lf 97316511015049)) (node (lf 11216124835161333628944) (lf 1008885487811002384) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 44535388905489) (lf 1144016568389681196) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943787) (lf 936836692550746120) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520954912905) (lf 3490145) (lf 8781532975879558823974) (lf 88520954912905)) (node (lf 12550824107) (lf 7379454317788934766616) (lf 12550824107) (lf 12550824107)) (node (lf 974919) (lf 9298113881832055013440) (lf 974919) (lf 974919)) (node (lf 13577312605488510992432) (lf 801728703997820940) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 11208417415) (lf 16980484317) (lf 7674611224670521081870) (lf 11208417415)) (node (lf 15369314469) (lf 116561319460892) (lf 15369314469) (lf 15369314469)) (node (lf 8412670170696942895236) (lf 927847081589604380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843297) (lf 1004399483322499084) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 3522833) (lf 140748629737510) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 1135039058432458864) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939107644646129676) (lf 8265096195010743402526) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449944167) (lf 1071979318270083114) (lf 7449944167) (lf 7449944167))) (node (node (lf 7674638256168252850316) (lf 3547567) (lf 6789149506826970382372) (lf 7674638256168252850316)) (node (lf 12550824083) (lf 9298023783451228373008) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353743) (lf 14227767340) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104396091627) (lf 7231871349203642138632) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2080595987) (lf 3244397) (lf 8781587021274110623786) (lf 2080595987)) (node (lf 35738356244511) (lf 9297996766251510611992) (lf 35738356244511) (lf 35738356244511)) (node (lf 1630359) (lf 116561655005256) (lf 1630359) (lf 1630359)) (node (lf 132506789224625) (lf 7674584201973245181964) (lf 132506789224625) (lf 132506789224625))))) (node (node (node (node (lf 1204357) (lf 16980549875) (lf 1153018271025725452) (lf 1204357)) (node (lf 10551960982613777367054) (lf 3449251) (lf 1153051258790969392) (lf 10551960982613777367054)) (node (lf 35738356228145) (lf 116558433779736) (lf 35738356228145) (lf 35738356228145)) (node (lf 679963) (lf 9298113889528636407886) (lf 679963) (lf 679963))) (node (node (lf 110512261111943) (lf 141304358904001) (lf 1062937482922655764) (lf 110512261111943)) (node (lf 57727649128485) (lf 107214866432044) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877828) (lf 1135020364117164060) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 942181) (lf 1062972117136277518) (lf 942181) (lf 942181))) (node (node (lf 9731956871) (lf 3440927) (lf 1098975076840013872) (lf 9731956871)) (node (lf 12819193999) (lf 711647907975233552) (lf 12819193999) (lf 12819193999)) (node (lf 1695823) (lf 7527136365566029725736) (lf 1695823) (lf 1695823)) (node (lf 13282160193960348811304) (lf 1099000917779185732) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 117108257235091) (lf 3408207) (lf 8707664933691781955620) (lf 117108257235091)) (node (lf 4228325415) (lf 131951059927056) (lf 4228325415) (lf 4228325415)) (node (lf 942163) (lf 9298086856935755857978) (lf 942163) (lf 942163)) (node (lf 13503584177088541573222) (lf 7674728314962298044424) (lf 13503584177088541573222) (lf 13503584177088541573222)))) (node (node (node (lf 2483101701) (lf 8389615731) (lf 720657313769357326) (lf 2483101701)) (node (lf 123708011454623) (lf 3539327) (lf 8707908142365311565886) (lf 123708011454623)) (node (lf 17248559265) (lf 954849988058529820) (lf 17248559265) (lf 17248559265)) (node (lf 2056347) (lf 131956428636256) (lf 2056347) (lf 2056347))) (node (node (lf 7379454317793767399556) (lf 3227907) (lf 1153022669609173012) (lf 7379454317793767399556)) (node (lf 128104447402121) (lf 13087801408) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 9371702681051725103134) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990891) (lf 122607895838776) (lf 1990891) (lf 1990891))) (node (node (lf 26939175837705) (lf 3195179) (lf 882809991307231294) (lf 26939175837705)) (node (lf 62125695672361) (lf 86871082516496) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523156041) (lf 8855446054063609479208) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449976939) (lf 8781289765007005958152) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671546515) (lf 3490135) (lf 6789194543922755797030) (lf 10671546515)) (node (lf 105565532782744) (lf 1143997876691763224) (lf 105565532782744) (lf 105565532782744)) (node (lf 8117540287063797563540) (lf 8855337980866691924032) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114718415) (lf 8707502790911056789516) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 13221666949) (lf 2072701) (lf 6272631653468280750094) (lf 13221666949)) (node (lf 1368227) (lf 1008895936929988632) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 138546786959388) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832804045) (lf 1004403881100640264) (lf 14832804045) (lf 14832804045))) (node (node (lf 1155085) (lf 3244301) (lf 1098968479770247204) (lf 1155085)) (node (lf 10994520700901422022666) (lf 1144030862041055267) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535388921925) (lf 7822284265248361283614) (lf 44535388921925) (lf 44535388921925)) (node (lf 6778560549) (lf 1004403882979688484) (lf 6778560549) (lf 6778560549))) (node (node (lf 97316510998665) (lf 3277113) (lf 140751448309840) (lf 97316510998665)) (node (lf 12953460881) (lf 1143993478645383184) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192777) (lf 1080973869248479276) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941613) (lf 1098966279136378888) (lf 1941613) (lf 1941613))) (node (node (lf 119309428007049) (lf 3195235) (lf 1153049059096592422) (lf 119309428007049)) (node (lf 16845856939) (lf 92369177608216) (lf 16845856939) (lf 16845856939)) (node (lf 1777875) (lf 9298239982621621616704) (lf 1777875) (lf 1777875)) (node (lf 132507192107241) (lf 936836692819181580) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 13745036271623) (lf 14093884496544902398014) (lf 8560226076996030562318) (lf 13745036271623)) (node (lf 10847144904496058220550) (lf 138546786885660) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6912811079) (lf 1135012667535654940) (lf 6912811079) (lf 6912811079)) (node (lf 1585320401457348688) (lf 882782498349154316) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 918813498284261508) (lf 3277077) (lf 855777398426681386) (lf 918813498284261508)) (node (lf 59926672416781) (lf 17046683683) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 9371900839435329765406) (lf 112713566560397) (lf 112713566560397)) (node (lf 6912794663) (lf 1062972119417978928) (lf 6912794663) (lf 6912794663))) (node (node (lf 3422724115) (lf 3260741) (lf 1153012775078117412) (lf 3422724115)) (node (lf 16443187379) (lf 7822320286348798918672) (lf 16443187379) (lf 16443187379)) (node (lf 132505178579145) (lf 16107044908) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057823949) (lf 9002758780282980319240) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671579275) (lf 3211631) (lf 8707664940288851722288) (lf 10671579275)) (node (lf 69823350956063) (lf 105563317338136) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510288981) (lf 131954818023496) (lf 6510288981) (lf 6510288981)) (node (lf 8892402629997261095088) (lf 1153011673955860492) (lf 8892402629997261095088) (lf 8892402629997261095088))))) (node (node (node (node (lf 1204359) (lf 16980549845) (lf 7674701295563557027852) (lf 1204359)) (node (lf 87421577519247) (lf 3391869) (lf 8707718987882426777656) (lf 87421577519247)) (node (lf 175926223028272) (lf 123155503644696) (lf 175926223028272) (lf 175926223028272)) (node (lf 104576584825608356753915930) (lf 138552290541646) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92919001325701) (lf 141304224555201) (lf 6272631656766815633428) (lf 92919001325701)) (node (lf 31339370061833) (lf 1335340) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595147973) (lf 1144030862041055260) (lf 128106595147973) (lf 128106595147973)) (node (lf 942187) (lf 1004407180440879124) (lf 942187) (lf 942187))) (node (node (lf 13892722831) (lf 3178789) (lf 936846589766008882) (lf 13892722831)) (node (lf 16040583335) (lf 864770297587531792) (lf 16040583335) (lf 16040583335)) (node (lf 100948774286038799349235726) (lf 9298023796645367906344) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 128108608430249) (lf 1099008066416705644) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14295441557) (lf 3211601) (lf 1153022670682914852) (lf 14295441557)) (node (lf 11437512781245633052694) (lf 139647641436176) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1990867) (lf 9298113878533520130106) (lf 1990867) (lf 1990867)) (node (lf 16175194347) (lf 8781587002582412951560) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 4630618117) (lf 8523833451) (lf 747685508603494414) (lf 4630618117)) (node (lf 123708011454609) (lf 878307490117713936) (lf 8781587035567761784900) (lf 123708011454609)) (node (lf 565315) (lf 1080956277062172700) (lf 565315) (lf 565315)) (node (lf 6510321741) (lf 138554572243056) (lf 6510321741) (lf 6510321741))) (node (node (lf 2885804043) (lf 3293443) (lf 8560226080294565445652) (lf 2885804043)) (node (lf 128105521160357) (lf 13423108168) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769480) (lf 1008893184392396830) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1990819) (lf 114359947386960) (lf 1990819) (lf 1990819))) (node (node (lf 10035389073414974177288) (lf 3326251) (lf 1071961175657136190) (lf 10035389073414974177288)) (node (lf 35737416572945) (lf 7527028265980833103888) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750412361) (lf 9372026945722454507560) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449960491) (lf 738678308946083848) (lf 7449960491) (lf 7449960491))) (node (node (lf 31337759285257) (lf 3440987) (lf 9002803832771928522790) (lf 31337759285257)) (node (lf 67624193450035) (lf 7526983234382605828120) (lf 67624193450035) (lf 67624193450035)) (node (lf 729171) (lf 112163071557696) (lf 729171) (lf 729171)) (node (lf 62129856946257) (lf 6272559594774731063308) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1006706695) (lf 14020088513050675347548) (lf 7674584203072756809742) (lf 1006706695)) (node (lf 24741763391493) (lf 10939990040) (lf 24741763391493) (lf 24741763391493)) (node (lf 125907571875973) (lf 927843783054671900) (lf 125907571875973) (lf 125907571875973)) (node (lf 794719) (lf 1044957718224109576) (lf 794719) (lf 794719))) (node (node (lf 42334217674763) (lf 3211535) (lf 801732003874881574) (lf 42334217674763)) (node (lf 10994736881380117200906) (lf 1080987066810892384) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928820162629) (lf 9371810767442782191646) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241445) (lf 140752454975524) (lf 15638241445) (lf 15638241445))) (node (node (lf 114910844559501) (lf 3506491) (lf 140753058922600) (lf 114910844559501)) (node (lf 132504104607913) (lf 102264245534736) (lf 132504104607913) (lf 132504104607913)) (node (lf 101553901283135817486237712) (lf 13690830892) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129722662989) (lf 6789140484234552836104) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 7969822186296669536392) (lf 3178857) (lf 7010555475006696325162) (lf 7969822186296669536392)) (node (lf 9224227823600260169882) (lf 10200907800) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777815) (lf 9372081002112122585152) (lf 1777815) (lf 1777815)) (node (lf 141303419363505) (lf 1098966279404814348) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 40134926016521) (lf 141304358985975) (lf 8781695092272004923406) (lf 40134926016521)) (node (lf 26940786663461) (lf 10603487262) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 1080973869248479260) (lf 13893181639) (lf 13893181639)) (node (lf 141302345474209) (lf 1071979316256817164) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 112159850864772) (lf 3408153) (lf 1062942981286101034) (lf 112159850864772)) (node (lf 12819243179) (lf 684626310076760080) (lf 12819243179) (lf 12819243179)) (node (lf 121510062301325) (lf 9298239963929923944478) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257831) (lf 140752455090226) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013756563) (lf 3408201) (lf 7010528450110397169700) (lf 12013756563)) (node (lf 1515685) (lf 8855355968876922372112) (lf 1515685) (lf 1515685)) (node (lf 132505178579089) (lf 17046683692) (lf 132505178579089) (lf 132505178579089)) (node (lf 1135039063399416036) (lf 6789194527430081380360) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 837756402512576650) (lf 3408241) (lf 8560118009296671146032) (lf 837756402512576650)) (node (lf 8523341855) (lf 109961363914776) (lf 8523341855) (lf 8523341855)) (node (lf 6510288921) (lf 113263388508236) (lf 6510288921) (lf 6510288921)) (node (lf 1990771) (lf 6789167508031340363788) (lf 1990771) (lf 1990771)))))))
set_option maxRecDepth 524288 in
private def p42660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec0218f2d1f2e22d47ce82eb09ea3dea45ac507263d13d61bc8f8b06fe3e3c1a7c39107263e541888f7083c70e1c79e92cf1f0213d47ce82f705d63cb47bd8051018e03d407e812d06f23e2c1c48fa11f3a0dfc7c780c725b609f49678f8104aa396c72e8a0d0b563e5c28284f703c61d443a786391f3e49641ea88b526420d3c4a388b913c637f2990c8010d9a10541f48857101d22d61bc8f8b06fe3e3c96d827d259e3e0450588b513c237f61c98dfd1ee1283626a88011f3a1b3406392db04fa4b3c7c082551cb6397497f93151f2e141427b81e30e6a1d443a7863924b20f54990834f082a0fa442b88130ed22834991ca1513dd4c864008945263322d4505881089eb0e1c79e84f51e5a01441c483791f423e2c98c931f09aa141c7cb86d325fe4c5298fc3871e7a01441c48fa12632396c72e80fd263e2196437886524a14c7e1c48fa106f23e2c400837f25b609f49678f810f0e1e143a18f9f26363e6c16886c7102237f498eca0b1436278298dc7e11f454c662d185ab1f2e4c5e22184718a0e11c298ac43f0da616ac22a44f5870e3cf427a83891f414c4e1cd8f70a5d30e447c744f590124b3c7c082e91ef609543a4926f1cb639740c192e906f20dfc7c58f8f261a3e5c98a84f526263d3a98ac44308e21e1496c86590a0718142dc44f58a0613d431c531390ca0f5c1f4842907223e52986c177100210fc36985ab25fe115426a80eb0f0a215c98652e9a59e3e041748f7b04aa005402c92e905ca3e5c7c583b9087e1b4c2d58253100205dc1b68949116223c44b8819301d6115296dd2cf1f02095496d92cb1f2e10fc98a8273002a00c402880551e5a3cf417482f71ef63e74974874905ca0e247c583e51f421e1436985ab26254c5696d92cb1f2e10fc9678f810d861b943748f9d1f420bdc1758f2d1ef60144063838706f23cf47c580fd0b56010c989c4d525fe1152988ca19129124160e388c7918e2412987c3191f3d4c36409819311832304508530b929a285449c5309888611c2983c0710be54c1621f845510264c0e4bb8a0f93f2283a980c31f1f294b6e9678f8104aa0dfc7c792db00a209cc36f8f9b0542341a96dc3791f160e1c79e83891f420954796803b25963e5c21f86d30b564bfc22a84d525b613947ce86e50e9209cc3c2801507ca0b9296dcf2d25963e5c1c48fa10da60e1c79e85ab06f23e2c4008f7b25b622c45048810a5b702f41bc8f8b04a60dfc7c792cf1f0224d497382db25b61cfc1c98f951f3e0c7c7b852ff900222f64bb88bd141e204297ec5a3102127ae39d825113d5235646a8a1b128927ae05e84e50eda27ac458893505b54bee7cf83231e6927ce46289f2a5f3286449552f78df21caa97ac9eb0ed924be45c892ea5e71a8c46289dca5e30bac977c3cf1ef54bb639d82d8a5d70e5c7b847458e8a1d1c31c4943925628644a152e980a23cb400a92cf1f02095417b8f9d11f30f3c47c52e7817a0ba416b52e5943624da967d2d125ca4b3a96dc3bb25b54b961bf8f8f07224b6a971c2fd1ef54b861cb8f94a5bf21b43bf52dd9f461d243f4877e929f22f44a752d19ee24b4496dc3791f15234e96988d2a5b3110c02c86eb08d94b5e2d185ab1f2e4b5622180590dd611ba47cc74905c9230646088f8a5a7286449a52d186fe0e4c7c7494b9436252a967c3051f2914560ad8f4e8a1f1454311850e91b3271446c52cd942a25d2965c25500b21bac13952c9942a248a963c6d1008209aa962c75301a60b92961c8b913b21a8a960c935143227aa6fec2ad07123e6c7d087c30d8e1bbc3884de38ca2180c34547838f061a9c3c34de184a2018c13b4b8991ce2df6516891296f31b743944b758dc621c25b9cb7516fa2dcc2a6853717112dd66f08b7316f214ec5ba4de19bc2378c29e8de89bc315542a48de096fb156c2a785431bf92dce5be8b7f0a822dca95fc0610de209da95ecd070e1a356295dc6670d0a1a0c44386330a554ade95b8ce0a573199c30485830d154ade65a870d19f91cce3f587318e661a9439852b58cce166c30185f2a5670a2c13f8f62a563199c2b184c90a594abe3349286a2d7093c126825122d512ae06380f4893f12ac24f85f29ce739cc73a85f2a55b1d2c3dc485190a6214436052aba4d608ac260c1f7005d12ee26085db09754aa622185b30dce11c2953c88311551d2e3a6874b0c714a9630681dea54718340f052a193921c6651089a48e2f1c643498716a53f07dc06a529d8c9216bc94dc2052533269c50b890aa52f242494aca2113914a4e26284e8a5231344299528f9f8e0ae47e6528d8766067c0ef45cd8ba6173443b528b8cd211fc26485610a594a263338569250f11fc298528588fe199c2b4852ca507213c44552818cce15d43298688a4ff13242854be188162f8293ecf691efe0a3c7c1527b838e49e64898a2d11f949de43b92759236274451a527383da0f0a938c7530c71078e93782e507ae18e20ecc1e30bbe0762937c3d501a20b924cfc9731436267a936c6ef0e7e1e62935c1b703ea08aa934c6db0e51499e1a2855501ca0502932c66503ce497a931c1f9044949862f685dd015612f292fc3f324b5497632f85f70c7a19d292dc1af042549667cf8f9d0f823e0292bc65f0aba17fc33c52558c7e197c2a992538bfe19c2928c0c5019218e2133c24d04cd) (q (ReplayFast.packedGroup 6 0xe1245cc50912460b5c0f18f611f020a4c45c8f8e870b0e149638f3c916b4b1c45a48b983c63d84126826b008222d61c08f3c900b11c4135450985ae078c7b086d51f420f247c08293069d0f2616b81e31ec20c147b88281069f0e0c7c742d783c63d8412682d71ee20c14188831f063a3e047bd8f9f1e6a0b9c9968939142a248c07f42d783c63d8416b8f7b069e3e7417783c8869f0b5c7bd81e31ec209341a783b907920b9c7c0830b061a3cd47cf80bf0e7e1bd450682de869f0d3c1e4c2d71ef6078c7b080ff0d36247c79a8a190646284a1a7c2d71ef6000c7c581e31ec209341738f8106160c342138f351f3e1cfc37a8de1125624b450c8a1b123e275c1a78fa10daa20041348007800e1a8a1a7c86d07d10d1e4368fa085af000c7c581e31ec2096417f83191f023e7c37a834f1256286448f80ff05e60bd47968f9d079624da07fc1e31ec20934131826500620114020803d0da21b547cb8f3d1e5a3e747d085072551000e0f18f61049a0dd47c780ff1f020a4c16b891f143224ac0018f71068e3e541e48f7b062e22d479a43c9868e3e540018f7107920b5c48f8a1906ea3e3c0f18f6101fe3e0414988c50d364bea1a3c0031ee20dd445c400380063e541e482d7123e286449a81e31ec20934188831f063a4cd47bd400387920b5c4908a1b128a247c50c893506ea3e3c0f18f6101fe3e04149824d082e0d1c0018f2d02623cd419083131f3e3dec39f8dfc8007000c1e4c0ff11f23e02001c0ff1f020dd47c7841703c63d8414982d7123e24844938a191436271449a894512f20d241a392cf1ef60f2479a832100050f2609683c905ae249c4e28979123e286449a825b03c63d841268e5b1cba02fc16d873b1f3a03ec26a85090a0e3e5c96b80f5004a49444028372a5af078c7b08045009e3cf41be93151f414b3e1e480ff04b60c5492c89378e920f4606382e480071eec7c081e31ec20b9c1268f9f24b21cfc3e182db1f363e8c001800d017a1bfc36c88691e5a1ca43c1848b09aa141c7cb86d708a10f2697783c91f2a03fc7c081e31ec20b9c1ba8f8f082e0ee4149824d1cb639741e983d105ae247c4908a19143624d44a292e725da0d1c7968f9d025a13e407d43d990da1b843c242d786ea3e3c0f18f6101fe3e04149933c81ff078c7b089371e5a00f416b80ff049a4b3c1dc83d926523dec9928262a59f0dec0f18f61126e3cb41268f3d1f464b5c7ce82f9258e247c50c8935259d4b8e0688638a5af03fc2139336926f0b5c07f81e31ec20bfc7bd893705de3e741be933d06f63e844938f3d138a01044bc8f4f02b603ec26a8507262a3e5a49bc0ff05fe3dec16b81e31ec20c1418589371ee1145618689e303c63d84126830b26750b5e07f83751f1e078c7b08281060a3dc207fd2e305ae4ca479681e31ec2396c72e83cf07a60f447bd82ef1f3a13e428a80fb81f6005407f42d786f6078c7b092d706fa3e8436a92e30772093479e8041079e09ac7bd891f143224d468383751f1e078c7b0824d05023dc41838f35017e0b5a96bcf9506ea3e3c975827d26723dec97183b903c63d8412682b31f361b2c18492d71f3d4ce61e792e2a59f078c7b0824d26724b3c7bd4dfd817a0b6a401c25b100637f413d533d83c63d84126837d06f63e8479e86d5008209a2971d2e31f3a4cf47d153418fca1b6499fc6ff05661caa99ec435266f21a41f452e3a66e078c7b083751f1e09341408f71060e3cd497182fd1ef61cec05f82db1272285449192c706f63cf2971c1e31ec20bbc9715337a66e078c7b086d11f2a0dd47c7824d04ca247c50c893526723dec39d83971ee20c1c99dd3331e694ce61ba92e11f1d4cde0f18f6106ea3e3c17792e11ef54cd67cf8f35265b1cfc99949379e6a1a6e031824d126e09dc349869b04ca4cb49994937849a24ac4968a191436247c49b82650d2a4cca95dc5db0bba4aea999c0bf05b54cc632885b8a5c30bf417f92e11ee14cbe21f84e508a94cb6969891ea65727144bc532983c63d8417692eea64f4be448f5325923e286449a81e31ec2093418689e305b113e627c85090c714c86241802ea63f10fc2d58452a603093417380bf05ae24e496dca15124609aa96bc73f05b24b4649c8a15124609926fec01f06e523e612d81e31ec20bcc17382f51e5a3dec7ce80c711f111c637081e31ec200c40228041007a3e5c79e8f2d088616cc2384a139f3e231637a873f1bf913d636c872a80e301c413d41e3a5a213d47bd81e30e7e3e7c96d82a91f1e0de47c58391260122c64628a1283c74b6c96882ad1f360de47c581e30dde3e7c98092db25a20aa497441e386f23e2c96d92d1055a3e6c27a8f7b04a2078c1c383891e7a3e8440086c725ae22c449a89d505b6003435152d7a5b64b441568f9b0d8e09f44ef8a090e2a204424592d6a61f1d0c3bf52f183fa07ec01752cf817a1cec16d4dfd84a224ac49a827700120b6a506c939125e37824f1c73f1f3d22be457801091730e5c7c748b5872e018c7ca88b504ed22ce4598010869f093c13b839b00c63e5418b8f3483c74b6c9678f8104aa078c35386e51f3a0bdc1758f2d1ef6031c17292f107963e2c7ca834f1f1e0aa4989434fa59e3e040f186e51f3a0bac7bd86a704aa0bdc79680c705ca4bc41a78f8a916b1bd498741e3a59e3e041c38f3d03c6) (ReplayFast.packedGroup 6 0x3f2403c59f1096201a9a2ca2d122649929a1c66b109e103c447533f8b36195c2dc533d8b3616e22dac4570b694cee320865f12c6271c50e841f0cee1f2442e53398986144a99bc0d702d14cd62cd85b4a65327444e743c98e861f5c1e453258bfe3e5433a531b835a0712989c1ed040d4bee10392ef8f0e23fa976c1e703520f6410952eba4f20712974c1a91bc502de33584110f52223205ac0b5002602da970c66b0822222296ec91325b728b496bc963083d4b462e28674a59f25bc4e952a98f5e1ed436052958f52221a48dc18b0b2a246a3d0c83b10b51e6e3cd87a10d81496632f925d138e28b4489925a9f43198c7d04fa3945a271a495c66312553e8633a89c7145a24ae4898a2b1255276632789d8926b193c49a4f9d83ee043c11149498bf616544a44f97a4ba3e5620e89cf13a225aa7c5c9c71f0328b45154f7b906a3dc6331882b07ea21da7b0c66310560ffc43b493587ee24d279ec5ff0ce93cd643b8e5d945628b44b1841c93b320ac1fa89d89cb711fc25f4dfd9442287a6f1c66507de07cc1094a1393924972506c0e500fa3c924f1c0e50ec23f6a4d2c9a513bb28844bf49a7942e269a4ecc663106a13e443b8979943e288451749498b6207144a3c9a5144223fa49ac663106a13e450f8a21122a28bc495c2130ba621da491c40d1111246e2d888f9934e285c4858206918b1be444348b990b619d445ad295143d2196404885a900b274448d4787944224223b5c3f324ca1c1620e851592261426516896289f320d442d447183ce49941ecc207070b244c1a3ca2d120d09a60d9926283c7199c6f140ff83ee0892038c65708ae16da007c7050e0617ca003c2570e0a01c2001c0031f16078c7b0824d1cb639740078f8101fe001c17382f505e63dec7ce8f2d04b21d2449b80c724de0f5c27c83851e7a01040bb8471068e09a448f8a1912920db440083d91f410d1e72e8e5b001e3e040f18f61000e0bd47ce82e71ef609643a4926f05e63cb449b83d709f21b0c36a83470f0911c60078f8103c63d8400382f51f3a0a5c7cd8e5d1cb60b9c7bd82590e9249bc1798f2d126e0f5c27c86d926361e021c2c04f01f9001e0038f9500063e2c97480ff00063e2c0f18f61049a0e0479e804102ee0e0c7d086d5100209ac1b6834da622247a130c6db0e5503fe0038f9500063e2c1dd8f7b04c20c54189800f070a3e040f18f611e5a0bcc79a813101fe09f414b8f9b0dfe11c47ce86d124b200f41268509069a4b6c4a3450983c63d8400382611f2a000c7c583bb1ef60c4c00783851f023cb41798f35026203fc13e82971f361bfc2388f9d0da202ec01e8259049a0fbc13d805d021609ac96488e08a0f1b7424f872e88e33e540018f8b07763dec12c83b90e920b9400e827a81ff003c7c083851e5a078c7b082f301fe003c7c080071f2a000c7c583bb1ef609841898f35070a3cb409880bb03c63d8401e82f3062a3e7c4908923143628544a288d7069603bc3dd92590f8613543a48f9b07931b643c04385800e3e540018f8b07763dec1308313062a09641dc800f1f02078c7b0893704be3e7492c87350da20bd41c289211246286c50a894513de1dac3b6885709aa0f241a483d1882a0fa21e4cf8103c63d841498f8f07d20f2407d4385801e3e040f18f61000e3e540018f8b07763dec12c83b9126e3e7417a824d070a0a4c45a8f8e879310bc0b84385801e3e040f18f61000e3e540018f8b07763dec12c83b9126e3e7417a80fe84c3001c7ca800326263e2a12fc25907a1003e0038f9500063e2c00783bb070a3dea007c0031f1609847d0880103c63d8436a824d07923dec12f8f7106120c1c2838f9f1e6a02fc16f8939142a248c4a689d906da0014007826b0d460bbc3778f9d26823e6a130c1e31ec2142413086c30da21b2c7ce8f9b0fca11c43a492de88e3001c7ca80031f1611c479a8307262511c6003847103c63d8428482610d963e6c3688f9d02024d041974509800e3e540018f8b2626141e17e830913c63dea238c0071f2a000c7c5830926250f260018f8b000e3e541c2c2fd26250d3e12683bb05de4bb2130cfa3000e3e541308f9b0db61fb41c18f8f072e4cfc7b8426184c23e741a780071f2a000c7c581e31ec20934970829b1ef60eec17792d125d909860038f9500063e2c0f18f61049a11c437082611f3621b496e8f7b0776097c7b883071e6a02fc16f8939142a248c1c2829b069d0e160f18f6106d3093413442d7829603d2130c25f26823dc212fc0071f2a000c1cd8f8a800f078c7b0824d05ae0e147bd800705ce0bbc17682611f023e74796830506160c347b88f351f3e0a0414280bf0e7e1bd47c78f9b0fca097c16f8939142a27641c180031f16078c7b0824d1f42141c40086a284bf078c7b083851ef6001c1778f9d05ce3e0416b83051ee20a147cd87e5061a3e7c37a873f06163cd405f806305da3cb4130825f00063e2c12683c91f42200428386a313ba258446183690021141e36c8e5b1cba10fc7cb850700a61e1c43280fc870b0b5c0f18f6105fe0c447c0827f1ee1001e16b81e31ec209340038a15127214547c0827f1ee20c7c18e9334800f0b5c0018f8b03c63d84126892313b2142445c8305061a3dc47cf82810e7e1bd47c780071f420e144028f9c800f0934400800704d50e160f18f61049a))) (q (ReplayFast.packedGroup 6 0x32fe2fa860b153751446ba4a999aa20f946838a9b285232fc795925b24f235240f69453153149e692d94290cbe35340f6945319860fbca36525b9e5635546ba4f2b8caa4fda6aacd4d17be35fc2ff944e997f341c6a88a9b28520f94795945b1122496ca2f8d551a9232fc5ee8601010206a40e392791bc5516e992945b264a35d4a2fc65528593caea298f2aa84319549c74f2b953635441f28d07264a516c68383e51aa22a6c992866d285235d432a8689271e15ec05a80fb16a6357c5ef807b01ca0edc7955325a85235345ef93251afd2a6e6a883e51a0e5084a30889128ce51bca2f8d7495332244a2f8d49197e0fbc3328a9b1532210c33587a9110e20b4417946924be2d3ca358912a8df197c6a68cc303da0fbc1d2946d99862a7c5518891108619ac3d48887105a20bc92f946912262d4ca35ca2d067e4d52a34c58506b61fec3fc87210ede1b02a33c3e51aa25084a299460a8cb06cc11680a703b55186a30889b2821518e0f39408a50f1eac9435461a822517e32a93aaa82335d46a68d7f289e17dca08545d9122210ca2b5453908610449f5542187ca3544a29942128b7226c6ba54219a0e0f946a88d4d03da35d433386550d1250bc2c3856f0af6330c33283ef28415166333865511361a32a2aca2d0cc628ac43b53858cce4e12a29d45324b7210c4488d591a9a07b4321865f07da50dc661925b122628b44e3937128aa50e45a954378cd61ea4a1b54578cd64a52a2ac5fd0c86197c339853f1acd514e6ac85fd28a335346bf944f8c86197c420867526da271a4a6ca151299513632f8f3d2897271ca24ca2d14565106420866307f65102a23c643108251160f683fd1f433e842e294438b8649daa20c82b10ed50fe0728fd6a87b08b40d9866d06b6046c0b88223011e02640fa84c0a87706cc33686270236088a9c7c667046a4e3aa1cc66b0f4e221c2f6811f26f54e0e3039382a86f104444554358cda189c2088224a50f19b4943543381e600ba943c129250d50c62ca85aea85f19b432a860b04621a329f2d3e5120150b6333868d0d1250ae2c38240a8530eac5ef494983162522a13d34526a94efe33293bea84b1e1c4b254239a0e35dc6b38341257a1e44888913b061a456aa10cb531ace357c19f8105042a2e249f7541f8c924f52a0ec4750935506e4ca88e69403285c500541984764ae2a0bc3f3282550561d28341084122fe00889c5117d502e424940aa827190c0f393698cca4da2a08cd6f2707207c9c1540f83520712a06d345138d502e20693eaa81319941ff925aa80f272451089090411501606b8204a69b11fc9a654038c1a029c0b98171018603f4029804f097250062f781daa7ff1e1c47453e5942e4f929fec11f250926ae4e889aa9eeb0514477c96f11dd3d967d28f65050a3dd24caca2d13294fee683833f240d4fe61a0833f16a1072602380f4838307242e281c0a7ef226c9d5534f8cce08c49a753eb8cd64faa9fac61d0c22081a9f9c5770a1d4fc60e2936112cd16d62cd85b4a7df039429e814080e3166c03853ed80a603d29f5c8910f52222a501ca0514054fa632d877910e14f9e32d8870a7cb259c21145038b36196440f8502a7c70cfc211896b13a2273c33b925d26e214d42ae85470aa635bc6ac8d771ace357c32c84570ef249fa9f0c3a508394f7e2fd9398a707166c32c9382a7bb06cc336822d044607840ee810f27b949f68de82a524f94f760ca93b2a7b7273c4e8896b08454f6619f8422a7af15ac95753d58316081a382c6650e094f4e2cd93828a2b0fbc0d4841d0a2a378a9e8cdfd12c94f3e1fe92778cc649da79ac6631e694f360c181c2a79706840cc802ea793132431c53c78f5222b29c8c65f0c8220d49c853c5920e08229e1c90f13a2289a93bd27704254f0630381dc8b73166c40f85b8a77f084c28a8420a77b142420f53bb8306081a9dcc607267d4cde0809336a76f029c95153b58cce22849c753b38132023c017495d944225724a9ca2d12a54ec63d793ae935f28b44d785d4a75f20b441786c0a75b18747b053ab8cce16043048688a75325bc4b653a79466266e502899aa74b1de42bf8510a74701f47a453a18ec20394276539f80fa071a9cec07d1efd4e6e1a28422a733062c0e2539781ca3f829afc66507fe4d7a9cac0e51fb54e4e1d881d8a72321dc7c58674a71f161c347538d87da10729c5c89f27094e26336840f24c54e1e44993858caa1a329c1c19f0b7119c62fe85570ce14e062cf8638a6ff1bfc396537d80fa000a9bdc5730a614de641a8f60a6ef194c2bd8688a6eb01f40e1492b83ce20d41fe8347840e0d1c4955373868e28aa9b7c66d26dd4d7e41a935f24b54dc62fe85590ce54dbe2009262a6db28b45158f709e7b190c79e536b8236092a968c96312d628b44e88913139e4b4410953318b364cc29b4cf3d0352274c109891d92de24729b3c6530afa1a2a4aaca1712a94d9632185ff1e7a07149b1c9cb26c3285c480535fa4ea3d829aeca21143e21729adc8351cb94d664208e5ca6af258c4b58a2d13a2244c4e782130c2619d2382c705042539761fa8e5d1ee114262848a2aa6ab258c20d532587e24c929a9c66d0816498a992c6630c864c929a8c66d269f102c134534d8f4e14aa9a5c66b0812089431b88889f473e8c4895349909a212c3605347804a) (q (ReplayFast.packedGroup 6 0x4b1e29d8761257f139c28e92b3932a262a955c661285124ae327892aa53b197c9b2528d8cbe4d5a516c66525d9246e324891a9443197c9684a1b8da64c1250cc66d2555285e2ca929c93d70bc44f54a158ad64d32505c33327f12816334937a93f7197c9b849f9849e4cca4fac6cf265d27b614492b293d30a4495f49db84a24b9a4ebc24d258d2746303928c842b199410a46798cbe19e21b6c25306d909de127827685b7094416d42dd84a20b7216cc25105b10b7e12882de88a310fc2284453887e114a22ac43f08a90996126826484d70934135451f8cc2147a2d8c5950b6116b62ca85ac8cef197c33b48778cc621da10cc665043108463328210842f199410b48798cc621e243ac66310e921f6331887c8a4b198429245238cc2148a28ec6610a391486330852084c7093413149b993a226e24c4c9d11311243e4e8890e916f285445b48f5942a23d2466ca15119926f650d89bc9167286c45949d59436282a4b9ca1b12e523ce50d88f29243286c49049b7943627b24c7ca05131d2506502894091db281447649b1942e26c24daca2113692636510898c92c328b44db495b945a256a461c961118527164b089fa938725844f4497b92c225ea263c9c5098d238e4e288e2919f2714467495793f2255a47bc9f911ed1a8e50c86a2915f286445749c1943227d246eca1911b91a8e4ea86a2937f276c35149bd93ae1a8a30fc9c30c3d26ee4df861e9373270430f49b79376187a4dac9bd0c3d17564da85d4936726e42ea49b1936617524c4c9b70ba9261e4d885d4898f261c2634985930a131a461c989098d00464618010917722ec00848b7916e00429e7c84103e64f3a338c65f0ce151860d782138cca084aa10c5ff0ce7197c33945b58c0a195c2da487b8cc621ea92fc66524bd231633588c4a6cf199c9b353eb913650829dac60d28c94a1e2b59286a717210c9f540ff8cda03fa9c3c23f27694cb633593869007199c9c547038e06200a98ac04326294a46128932ca50719ac941526f8cd24a42234c44308d111be221846e8b43096493741818b420602139c25504e509ee12b827a8d1f199c347468d8cce1a32345c6670d151a2633386888b7b166c2de45b78b3616da2ddc59b0b75134e22384d288d7110c235446d888611b2296c6690a591a4633386908913111424442e584b20b92297c6690a5d14ae334852a8a6319a429845338cd214ca447c66b111d221e3358886911719ac445437384b60dca114c66d0451088e3368222a4c719b493142258cda0892113c66d044d22263358888911b19ac44653238c124c8a403c82d100d24de12c8936a58b096496252818c124a02935c66d24d5517e08f92b0a8b70134286422b8cda08aaa28c7612261513e2a88761249950a6108861b0a3d509e26284e6a84706b4929c5ff0cbe071c9b19252a823132428853fb808e02b2358c6b10e55231641788c4a7c71dbc9d753c592ba24527cec66d1f39244e4898a2d27894c8e33386530aea1a2a4bad32312e94e6632793129403079c9af4981940226029bbca27132327444c853259356289a96dc66726ed4b3e23a9293093227764ee898ca4f3079c103525b906a193c42d48b98cbe22e2491c66b109e248a79ec9a5092d355632f8f3c821f043c08a802e95331ea49a14a2b83664e2233ac65f0ce9287e2f784be92db4bec0e0490184620772134c667046209a2423ca21143e216a0e2c901108e35441f28d07285235340e28bdf1aea1824301925a838b0714480896d112635d24b6cd511a0e211ca1483e5038a24046a681ed17be28ac3358d75198625b49c34a2b83520fbc382496d920235d454c823506ca25b2503c6650352084a4b6c9011aea341c6a88847285208d44b68b52939f19240c5931292db0edc9fd4901908e2a646a88d07120235da484c53f28392406a14865f0682108c5ef896d259e3cf2423c1c51532354442385dd0bea182c3068d75108619ac683865f0c8635dc1a08675139e27444b58a07083e0fac4478d59257a1e242ab87d2908f354468383a51aa24b6c1f28a99038a211c3358d0712020d046ba93870462330c1f7942692032a646bb48479a0e0e94321865f1a9a211c6bb93e308462d4c4b1896512d628b451089d1122624244e793130ce219d40c18d590b8a51946f18cc2908f0d046bb41c5953235441f28d07108e07149928d4d1aea182493c41c59aaa35346ba81c51afd16e60c1933c838b1954a14884107e235dc5ef834108323cd44b385d30b86285c4809399038a35bc0c185b8908f211c515860b1ae928ae6a88d07074a354496d81ed108e2a6468394111afe198c42083f11aea35dc33386550682108c79a89630ba628b43828a2b198621e411887910d1615a46b354119aea19546bf86670e62341c42083f11ab235dc38683411e6a174c3828cc304621a2ca1191110ae20d929fbc50908354b6e1f28d4c908f2a646a883e51a0e4fdc3038d4d1afe197c42083f1289e170c2fb88771ada28ac1a092da908b211c42286c0a7ef354433783e528214a5650b89808b5f16540c59313253216ba54dc2750f120c9a54ccd5107ca341c54c85d90bba2a6c4218891252932fea128418953717d465f8609153525be4e99313122325bc4884cbf997e4c946a68d7524f3180ca148bdf24b735646b780810c92062c0e092ef2625) (ReplayFast.packedGroup 6 0x157433b52798c8649e2ad5c3f3035e4a3420e4bdd97ba35ba960c73b0d9a1db496082daab1307b4104549da5a60b6a5eecbdd17bd4e862259026a4ff1de493f4bdd9aa24e8411b8c5517ba35dca4e8d512b5a22840c586491afe330cac495aaa7434e845ef55c3a8aa271aadecfa32af94e86ade93a118a9284e3c38a12ab83196c3bc850aab7f062c94e55bd97be31546a88d751afa49744e4878703164e64addc3e11a9956e62bf816c97bb2f746b755b7a8ea56d66fe8914a99f00540574bdd9aa22f74a678c54ab67258448355b18bf2526aa67d4cf293a2f7aad7c18b0c920ffc516549d846e330c0d485fb0316227c32a86492b5e52746ac807d038623f41f18b7d2a023532a4ec1e70c124a043448d5f0ad20394a4e8d66ab5f08fc5a954cfa99e2f7a423c83b1012211aa67c237299e56b66be8a011985533e2fd818b0c9208dc11f94cf198656aead08d4ca99f1eec6be8b53198635fc44c884f080622242ee95ab0f0603eca678d5eab57194c94086891ab214d42b1807d1ace11d4a724bdd97ba35baad4d575120d569e4bd8010ab3f014407a4bdd97ba567c62a53a19aa235d49d0925c930b4b0c4c253a193921e1c0c586492741567e6ba8bdf24ba27243c386491aa2062c9d0c3e3262635325eecbdd18aa567c9d08d6eab4b04a42994077a5e601dc00853a19aa235d46be8bdf24ba272c9b089c90e3226343c38649031616c4a188cc3153a2a844068233035a2d4c0e1855d00f201f403b82070c3607a40f5801112f64e8422854b3a9661c52acfcc551ade2f7cacf8d74ab474a5c6aa55a187f228b2acfc18b0c9235544e4878724f15676a668522ab371ea444555998c461a22acbd361038556569d689c6ab27159429753fb80d24feaac8c4470c71563e3d4888cab1b518433a558b912e562620195878f524a0aac2c0d72b071124286558193a623bc0a1557f8e921e12abec63d0ce555ee3d3852aaaf349d443d5577880e1edc446557596fa5402ab9c5f1045555c692e946187f207cc4e38b7d28c155be0f983fd10823e8238fc71f0e4a1b02ab6c279059526fe4df956ba6561142ab4c72508b212daa7ec10529fa1482ab3c105042153b60f994ecaacb1d846254d6b852a481a5eecbdd17b617fc6b54bdd8bf617dc5ee556380f64d32ab0c97b1251557e90885ab21651eb63d987ad0d815576371846caab700bc0fb8123044555663c888351f0253ec43c810107d608a2aabc1e70425555624485f2a93b0414a4e5553835e4f3aaa8c1052969553e41d8960aa9b06bc9bc882b136228c2aa5c7572a9311242895547920e2df44ca9507aa0e0842aa2d3ef0f8213b2aa1c761206955060d78210aa7f4ca433a553d836a02c2a9dc0c301e954e6427888eaa6f11fc29554918f0e37f4a4855358c3213b2a99ca2727c74ca433b47758eea4f8aa98c4c512c154be2ee85f103b554b6029846aaa5717c40ee55298c6a1442a93c4752851549602b846eaa4711bc3718510aa4308aca8fc121024e00baa8ec1012947159426494a2a4ff159493f52f58d464bd2a8dc73912c128163d58a04aa3309e403955179f4619caa8ac0a503b11f4e29181330fa5544e2ed85ef03bd544641594949187230c00852d18f224b42a87c6eb261154362f881e0aa17266c4e6550983660782a83c5d10a3d541629c9428aa07112425e550187f207cca3054ff8f22148c29085d129fb186c10854fb9f02265441a879110ea173c29154f98e861e02a7bc069059953d63c38204a9e74d8ca1154f18bda14caa77c99b146621eaa76c3fd140d53ae33181ad1056262451a8874a9d314749d38874a9cf4ccc16954e5835204140e193611331538e2f88224a9c311d4082899929bf4a5424d54dda52a1262a6dc5d1038d536606b8512a9af13b4a6ac98f12194b8642192e0918f231c9ef54cf8ec2533aa69c41129a3213c44454cf81ca40d2a66c99b1231532e4228638a99320d443a54c7820204faa62c04d008e143aa61c50b00a611baa60c04f01e952fe30c8874a813187443b53ad96fa3e049d69408a5db180c97654bd83f208aa955c049015d231e4638a369333245c4cc92aaa9570ffca558f60a9774ebc44354b98ba212623a5c01d015d14a63a5852909a552de266850ca96b11d428f54b3937a2782a58c04d08d552be2658638a95b030c07e54ab946a201410b54a9823e14baa53c11f02e152960d481e70421528e3d5852ea5434a842d654a18c8619d40f3949f938e2df4108549d840a0e141084f8b9f1619d2a4dc44b2862139c4c789a8a93327243394f3d8c8a112c79e9430a66f147c99b84ec93bb125c4ee84e6a92f06dc0175495906a21daa49c6350a6552469fa885aa91f112c8a3548d9446216aa45c81f0b795226373846ca177112c85d5487899214aaa42c61b0a3d520e0db8180934b269424c548187d608aaa3fc843111551f645f89bea8f71ef428e54798c0a4cf2a3bc727097551d632787a0a8e70ee41f45471829a026c50c546f915e23c2a36c74f05c951a60e3936128d151ae4218888a8d3272c33c54678f4e51964218886a853131428e54238c8650829fcc4e70c3221729bdc05708d94dc63c8851ca6cb09bc1369308a6af1334017534d8752508a999c049009a16da997c06b0be54c160c185baa5db194434452e78eae2172968c82b10e9)))) (q (q (ReplayFast.packedGroup 6 0x399466f4ee59dca3bcc76a82811dc53b96b708ed105263b92b70c28704fe3b5a4f5c6cf13d55b7e37f96dd80d209eab6dc73b05b55b662d98ebaadaf3aa475282831c995b5675482871d6d3946728827f0512393a728ce51052a3b42b69c51b24d93b6e333866d0489397e72f82a505323b6a72fce5f0536393ab68c05f010d5b3e0de8082ad570334b5556cda4ea21f2aa9c82b2aa55aae334866d06260b2c0a696aaad974c9c68456c98cce19b4b63c3b304895b16b598ebaad8717f46da55e18daa20044074cd387ea19ac33683ed07e6334a076d5e101d95afe2fe964c996319ac3368cb1196f19ac3368cb719660ff46904cb78cd619b41f783f1196d51160a681de9df319ac336841299930ffc1fd8cc89d03193c41d94449cf706f41224e7980c25afa732c3f91b1116ce333866d02c2091a1a5c921128a0d2a132c26304ca1b5474086cb1cf61b5c73c8037008239242d98e649dcf3b9c18583051d193b9e749869b860e3b9a004c0091df20c7c1918ee30d363a42004c73f25220b6c7488009063a5afc7714d0980c65afa658cd0919620fdc68945b38b665a52b60c06304ed5afe37a8276ad7b1bc413b4d338a8e157469956bb870e5ae60ef8244ad6f271cabec5f72af95ad6a038676ad67199c3368246ad6309dcb57c7132d5b270c49956ab80ca04aab54c03d04c55a9e305868c82f7072c0bd4267806e099ab52c0bd25c95a8e01e8266ad4312a496c52e58e7e0d2c97282da91ab0d2c46a80ee92870d2c4a18276ad3f021c4bd88d0ad3b02f416d47a3880a1e8ab4dc60b04764d9ab4cc4750a7e147ab05c60b047a07723d1c2332c1508862f88887063e222210ec221043a10ea059c067039602ca242c7a3090a14aab4bc657099215943bb84610a15532e32d94caad2b12bc36e804d08dd5a4e2fe853f0ce55a460be80cb005d592e2fe964aad1f17f433c4fa38b8217443398fa3042553be3c89371105653bab46c607013206740ed568b8c863e5433a56898bfa155cae15687809a1b74257846ca2b7458488a87c722b53ff602880fc9ed3196432d93089ebb006401380f49eb73d7414b828b05463d6a7aecf5d053a0a147b44f5d9ffa3d7295ed2bd1aed02ce02480b2ad0b431c86f828522415a0e009801f03455a063eb84f4988f2d2462380e51a8959fe0ff8638acfb1b941394fc38082011401e8fc2acf723bc4e95679845e0892adec5f72b7959de2b1868898bb08f44014b5b98ba03ac0718b5a98bb2c740738c5caceb038c59b567398ca038c5af56718e9e097a907c3f9241d2dd692894c09037196440d8b75266959be8f991f907764772b36c8ff2cd71e1c10154998f0e52628fbd1931fee0bdc8d951e5877644128edd2c50e9e168431c5197813e024c017517b85de425a7fec29122d93f9e7fe8fe705de0bb480d4fe7a32e0bc47f34ffda3ca45ec17c8ffca313476c8c491f705ce465a8c4c2eb05de46228edd1e523b60bd48bd5669a4a258cc07a56678c9a03ac105420d8ca2180c34642038406184c10656658df620c2b31d6630aa615746015663961e154458356618bba02dab2fc88b111a59764179348acb718fc33956598812043ab2bc63f0aa219cab2ac4312231594e02a85bcaca3015402c85b6ac9f0fac3c49282ac9b565433a439f849e094c1cf55d9abb22722b25c6410ce5592648c899b122e199408284751362185428f56478f6e4a0aa7ac91501ca1934a7a564588ea26c2b21c6190a391276224849cac8308a431a85ef0a6558fe19e8fccac7b4bbc9cc557987fe55e4a31563b8b0a1c9c25f46e78f52223444585dd105e18942db933d0dce4d22b1cc01301ed58de2c880710b1d58d6298852f0bde18d411540718c0a01c2b19c04f00a616da087d611021d58c64cd85d4821f043c260d6110452089c0dc84c0ac5f4ebc446562d88f651f208bc111022e00bab15c09b012200bab14c33d222553cea7993deac4f4d249d8c8892762222ab12c56b0f4e1feab11c5ff0ce9580e1199602ac432104ae1561f83f2089ab0ec5df0bde12f2b0dc50b0c664fa2243c97311bd046624381190a59586617a917eac2f0c6c1155615a88233dab09c82b272158460fa81b704495586ab08450a90707d4a4144018802089ab07c4c50a415836319888aa9371e4443d54978372525a9b8c54d098a11d49b8547b8a9a1314a3d949aac17046c11355f18ca657c2b04c18b0bf64bae0f392eaac0f28bca2056058ae21a3aafec8992bf9580e2029601823608a2afed5fd0d1a17742ef934aabff18242c184beabfb189c312840929c657ee2048888971f198c3308b8eabf3101411455f78f521fd2ae6c6532b9957d630485830d2157ce0c5909c929319240d68948abe315f434755ed8ec257b2af7c0e50c9a0822af6c83b10b957ae30485810d2157a60948226abcf1adc3c055e589a618e2af1d59d043126e64dc8a26a9cb11d4a7255e1a592235aaefc76710b906ee2ef868c82f705ec0dd52eb83524bac50354e580fa5392aeec6110ce9128e25884a30be51bf637e86fb0be5576e60b85ff1c4957664c684ecab87570c33955d7889650c2992d32509f157563b3844b2461574e323864b1c0157469948672ab9f15bc34755cd8af61a3aae5c6090d195726a248a1ca5cb4b944a255c783da193c10455c59f563ccc09b9042ab5b) (q (ReplayFast.packedGroup 6 0x341c1c396ab05963bb4b7e832110d23c3c78687c12d4916ce76b8d07063a0b2a131c0ed0012098c2d984150cd6199c1f2869b114e3c0a34dc6670cda105412381532dfa3a622d9c263082a3c847674249882a3b6a004c0ed082a199c336800906fe09247498e8b1cc63a1cb7085b3048a105433586670cda0eccb8281c5114e3a622d9c41505f20bcc74b8e9107ca5bfc74c42638cd619b41318cc707de353a131c3f707e232e2124c37f001210542f385e90bd617641248cb104c639cc76c8e5905b216cc68382ed05e63bb41808ef48b670a54141869b1de90b6620a96c884c709241bf84150cd6199c33696b32dc2054c1f282450766229c76f8e851df65b8c2d9424986ea0dfc00484150c5a18ac7348ea51d765c0cb7082f307be0c04758400986fe03b420a800904920c2c7454249882a03b400483eb04c6398c7438f1d1c9609941248d0705063b9a124c6670cda0ecc1a9824884cb0bb417f8e8e84c71054076830b001319ac3368629001239a47318e6f1cd632dc2098265062e0c8c1dc891f1cda39fc969803d8e7e0b62004c629125e00f44ed8eb11d2232c472a800905060c74771400984c6247c97c92d3062e002477549db8cce19b44ed8e871c9e5b1c6834e5190020db2727c297052a09fc74a8e4b056e3a324edc9db052a32dcb798e4c996f32c418e8e5093b700f4335866d04c6247c20992f925a60c5c191831d0772276c7568ee11dde32c473c8e52925f19ac3368ea51d163b54209831706460c741dc8ed31dba3b444ed8939125e32c47278e511cf132c6333866d03aa053412446298c5232c47458ed505d20c5c7694cb185e60bb474883171dd518a67318e6f1cd60b9c18b8e6c81db105433586670c5203b445345b385e6341a076c6290b665bdc20a8cb10cce19b41238245025a0ecc2f385e90bd617641bf83e510d25b847868e731db21b4405d82f9007a071407646298b665bdc20a86670cda5b1c74285b32dee10543148efb1e3a39840198cb706fe3b7c335866d08260c141dc8ee905063bfa65bce85082a3c7473080331e263c1c65b8eff86fe0e041ba83831dbe3a8477f8f23100205dc36a92df86da0d341b44f07882a3c4cb7084151e3a3984316862b06fe0dd476f8f0707bd3c76333866d03aa05841244f0785060bf477446299d0a16ccb7b84150c5139ee13f8295052e3ba473082b71e3918a6333866d06fe3b7c1798d072dc609122d9d6f7082a19ac336862925be3c1c2d98e7b1a0e5c3c1e584129cf73a1477d9711025a3c1c31484150cd619b420986670cda0ee41e582451cf63bc40de8e6113b600cc02f8083119a24e2b88c4152d655c3e77d8e8505d23bc22d9d6f7082a16ccb7b84152d661054b7b92df11523c1c33385eb0cda17640968245037a077c1c58e851e463b7c73086d5007a397e72f83689e0f18a420a970f11520c147838edf05023ba2454c6670bd619b42ec838711515c3e20a86670cda5bbc122970b1dcb3b9415b8ed691eb23d449c570d8db61cbab85c5eb0bb20e1c16081deaddf5bbc77d56df83e6281ab5dc66b0cce32c44534e7b8cce19b473d8246a5bf1054b7b86291cae3c86335866707ca229a160c6df0581395e336866b082a104a160c2c11c93012c13942b7856e5b7a658c3e51df122a612285b303bd18a620a86670cda18a473a8e71082e39bc74296fd07ca091c2d983531c92395c14c8cb08c5322a43148f099e263c0e77d84171e0d18a620a86291e060f94b704f03882a5bf2314c8a9082a19ac3338629114d39ee05282448c533bd409896b30cce19b443482451e1a06f417b86292de2396472b96a9006e397e02f8f03124d18a678686670cda0914314862102c602947848511038a138c62548a9882a5acc09681611152397c783803d082a398414c805f1cf6020c46589212d520da417c82ed0d861b2c36a8f211de23c7479187490fca4b7a73dc6670cda39ea781c8cf0105397e76f84150cce17ac33685d92d7522a60b084152e0e22a4b7e8e578cce17ac33685d907ca09140ef83872dc23b62454c161025a105433586670cda00f472b87ed11520f9412281bd2dc23c0472c829900be020cb8596a89caf09741a98d071cbe395c14e8f02ae17233c49357098d5e1e02b83c161082a199c2f5866d0bb25ae41c396fd07ca21a4b708f0d05f23b62b7bd6f71d9d5c161f98c2cadef1054b7e83e51df25bdab81c4150cd619b41bf838106ea0e0c7528e9d1d663b2c01e86d504d605dc400891f26220db41dc83ed2dd55c0617496a4adfb19ac33388a6adf75becb8083e52df95c066698ebaadfb5bec75d841507d25bf41e78eb32e023b1417c8ea506fe0e4475b5701882a3b3cb7fc66b0cce1fa445456fd8c5a18ac75683df05da0de475256fb882a3b3cb7d88691d8a0bc417f8eacadf719ac33383e911520f2c3f48ead05e23b12b7cc7e506c95bdeb708ebaadeb1c0413d56f384fa3a9413f82971d525b7c76056f19dea3c0414f8e589daf3b5cb788ed505323952b78c29f0526393a76bcef31dae0a5472b56ef9e0e0a8478e4fa38b2a245448b89b5136214647d156ed9e020a4c76c56eb88263aea076c0ed04d53c2e77a8f0105423c2ab74c24702aa077ab6ad6d51d615b9e37f827aadcb199c33588a71df55b8e7678edf03aa0a5473056e18cd619b46698e659992) (ReplayFast.packedGroup 6 0x3b9e91790b70b56488a772c4bf09721b749844ee380ca011c0584a6f881a248c9e3953894d7165432289b4811b29ac537802e8117067c76e400181160004046444d8a9a1d7c22684e69dc31eaca9b4edf83e6553a76ec3b32a290496092926e9db706d404a81da9db3102cb0f4ed7a70a177497041bb844e08a431381ba9dab210c44493b10bba206a769c6090ad21a2a660c7610ece3302768c229044e177c313868a9d9f047c3db85309d8f14ec3e84ec18ae21a2c2ed85df0a5a18d41114ebb8c8a575a75bc6b504ae096435d87b9064d311e321964c96b72d6c6234eb38c9657b2750c1af295533261fa8cc8898f1104263493583ce24d2454c2b111513a7e37c96809d33194cb3b4e97836659e20bdc06702f53a560638ffc942b19ac50a49f5807e27d26f1c1b31bc51e9630187a498bb182c62e4e93846e57f21b8c371100d3a463c8964310f13a3e41a83f71f413a3696e82149d1719c42ab89cd14061f52743c23d0419378e117936e8f3720bc41693490f36222a294cb7d0cca20ec6f181f30b962582067c639019e14a2250c06b09421222742c4c5257d39fe262864b258d39ee0fc866d1092196c31c4e7583f2088a739c22d036607847ce93b29ce3227c1064e6f8afe1432736d5d1144d39ae3018651266939a622384450ae2047c2964e638886111c329857d0a15398622184450d661aac3048583096e12e4054872a9c97392c7b28291053a45d272fc407087539662bc89e89caf110c303819f0b6d395642a86389ca717e45694e4f8896490a726c2bb04e5392e7d291d5050646ba4f6c58513d1250e7ad894313da45cc14a8f7299a70ff443b8cb98ba6084a658c57f19610f6e1ed8638996f2b0c8f382f523b92b0e17382ef24012aee2b28cb095732ae429c854b15752ae6561853f157132c622184472b812d864c789cc93d3110c22280a70c1a12e24edc57313012746805901d05d63ffa4c0c447088a55ea4a1cf5b1f06463c14191bc925f18f4a03957c92370af418e4861ab7a084a268c541283a26043ea411382261344296485988ea1934300844b031650c479e89a3132a51ea3d2c6510b6d1e7e07180e5197518b62fd891a8c570cf42f5462990b2184443045eb8ec61f422f3c60b265916ce1fc94128957271c5be954084c7565433b4091812255b20a6c7a50f3e1b02076c3f916c1002600484150cce19b4076814d2ded03b631585e709561054076970b1db63b3a076c62b0956179c78180ed0772002420a86670bd619b4314862d125e0f2c7678efb1dbe3bc41238edb02aa052413189d11cc23a641c580370b664c02497c4ab0bce3c22316cd071df63c4c76f83cb05ce3bc2315c4ab0bce3c0c0768009082a199c3368ecf1df63c4cb7782471db605541e582631de20e1c1698edf05ce341a314cee5095703b420a866b0cce0f9445384aa8c43018c4a145e9849e27a2255c4ab04fa03b41dc85e8895718a400484150cce19b40a6862b0c52002420a862102ae011c1b2837f09563a947548ecf1d5a1fa43f68ec51d820bbc1428d068c4318ac00486211d523934b6b8291063a3b02310c0ed0772002431085d91c9a0dfc1c0837507063a9499e8e9d1d663b2c01b85b302ee200496f434d869a0db2315c62901da18b4315830505fa0dd41ef48a982ae4fea314c37f01da105433586670c520f944538efb1cf63b7a314c0ed077218a234dc15901e918a62f385e99dfe0dfc1c08edf00823a822f3c0ed082a3c82132c25905ca1ae4017424980a259f20a6c15b048d03b6004841501da334c13281bd04c60e1c1c5819f1cae3c0476c8249029a16cc0968ebb02aa052472c8e93006e397a2d9c6c30dae1b543688f171e3e014c98b414dadda0532132c4150cce19b41228264863b1b7c16cc05104e50996669841504c9053676c8ef50532053472c42658cd619b4b7542638cce17ac33685d92dd20772076c4152dc21054335866d082603b41c1837507020dfc20a86670cda3b6474f8efd1e2201040bb86d504d6249447b8ebb05b209141f481bd038a063a076c37f0012395c76c80ed1dea09240ad8eba84931054b62414d882a5b62076c2f505ce3c3449b8eec80131054076814d04ca179c0048e9105ee3a5c2f48e988013179c1328263029a002407684150cce17ac33685d90b6618a478185e90d36105c77b82f91daa0e1c18e82488d373bcc17b8f048bd319ac33385e88c53105433586671dea0bdc7868f130bd321a445345b38c52199c2f5866d0bb216ca2f3c26504c6053400480ed082a199c2f5866d0bb2398c7388e6f082e39d431485b3870e091418ed445048d099613180ed082a199c33682650bce398a132c263082a199c33685e704c6053400480ed082a199c33682651d325c1c123426584ca22a47454263829a00240768e871cd25bec75b8eb1082e0ba475d83171d59053600480ed04c605347438e691d760c2c2d9831d2da916ce75b831706460c747568ec71d521cfcb4e893925925aa4752839306f23aca0a6c4150cce19b40a685b30bcf054c12345b384c603b420a85b2829b098c00480ed082a05342d9ce932d763a620a6c415029a3bd477c83e52dc9053620a86670cda16cc0a682468b67105433385eb0cda17642f3824503be0e1c2d945e7882a179c2f486670bd619b42ec8e731e265ae472c81372de2))) (q (ReplayFast.packedGroup 6 0x49a697c8276918b2314394926910e15e6e19d841eaf330be488957978aae19e2bcac6eb08dd5e4e4e28932af23060c98954898b6e522499e550588ea5a3c4e389952a0954fea9f896aaf1f0fbc1fb8c68af1b25942114181832a0602bc5c1af07e6085a22ec60d033a11729ddd3bb26795e260f38208af0f05a40b981010a6a147abc2c9650f0e4fd2bc1c35b11221ea43bc857f0ff15e0632a889b0b0e1a3abbfc81f26615df699685dd1e015dee4049330a5f719249ef818b25f55de6080928aaeef11fc76753e987064fa2bbac89110864fa2502c11f1409046608c92f0aebf5d7c9db577388ea14dc24c577180da09ea370c6e30dc24cd2bb7c04f03455db64ce891d04215d8639486d92ec1113e227947ca8af5c1c34785dd0c4a515abb5c64f2ed559de2f685dd0e4e59dabb5c7672e7e5da69e1885caecf131476f576587f24da2bb1d5a32b8d5d86357877eaebf17bc772575d83065452badc7490b411aee35d877eaeb31d5c4e882f105ee4772babc4630a195d5604d8168aea7289c9948670a6d319049b457518fd21e0a9e2d3c507895d3e411838eae9b107ca128208ae9703ec0728fd0830307ec0c05523aa461432ba4c60f04115d1e04f819b03b15d161f993bf835e4efaba1c57d03c55d063518a08ae7f1934b9f52858c464a12b9fc0eb04110d9e1b383c297132e2410a573d8afe143ab9dc82108c216f2a54c76129515ce69d4841eae6f0d1420f57358ca615ec3454a0b94163c7c1a08b428d2f0db434b826aae670ce420f573181c6082230bc61724bd3c1608283451e093c0e1a281051e055cbe19d8422aca302a40b9445d88ba4cccb19965100b54b7696e8212ae5b4aec3d3856f0c46189429585ed110d5cae3b0864f01ca15541048f11921a24444c78a291e21549e29b9526a9ab1314a6a84e8ae530bc49064e8d868a041474657278ac61a2ab92c58303c553762308e6a8eab53744e544cb89960b8c3aa57238c8219d2b90c797138a24a2b8fc1051e095c7644a95ccae371d9c0738f0f2e055c663db858ca7f3192c9fc5717a7860822b8aca0314495c4e22496e0ae2316143fe5547820a1314aa38208aa0711cca81570f8c9a03941a28209284a108ab85c5f114dd5c26501890cae0f161c44a8690ae0b0394a6b95eeaddb1314b7656fb820a1314b7d44698dc611a2b81c64b2bbd205e40e88170d815bfe3b28fdaadfb18242b48688adf7085ca6696ec8ea71d4c26956f78a7a4a4ab79c8510c71172e08284c50c9619940f983ef1076085478e89150b9626d2b78d5b52a015bbe9bb84eeaddb14f428f56b3ad6613baaa8c54f098a5542b75c68725055ba63b0876516a95b9644a9587881a561a998c60326615b8e304847f0ad212e2990c4452641264e4778992adc3060c3d256d981ce40d2b6bc6e30db212dab6ac96708415b264768142ad8f2254ac755cf8aaa039c3b284ec97132e240a052bb912a1e9c2b795cf25761a2278ec665098a041429e8f1d0422171c4da8914ad8b3cb479886871e495aee2b88118ad7322549d556b38892202473556ab8e4e1fdab54c57103c51ca636c8728ad4b131453552238c96488ab4ec64b0ece1074382968192ca18749ae494b925a252c1b6567d903a205c95452af8ada4abab3cd32b08a559de05484beac8713144ca89610b8e50a2b12c00f04f53bee35986bd10623bea35ac6ad0d6a1ca2afec6ab0d661ca2af6c6fd0e51579e35686b504ae09545e8c72905992c2e5e8807f1615575e7c0887a9dfb12a42538efcaba30164a8755c188d611a496c804d0dba0b4aadec56d294d0f1e1288253078d565635386a910a9553e35686bb0f015506301933129121e92236c4a9266611b2a9ac765067a039c809552b8d52579aa8cd2c50c7113c63a482e489d713ac30784f0a9ef0b4c16586ff24d13e9644c84031f4a1a32a63c7611e0d52ee4258638a9571b6439486af0ef952a63b38d7aa8f7041428f40ed87fe03b2a35c3fd243d51169fd9130a8031a9c35b88229a2720ec41a8d1285b31ba416c53fba12e06fc7a95215866e48529e7c1a92acd36a641d88351b5117662ec8638a78f15548a85365866e483276fc6651dbd4c5e44b8e5ea60301d40b852df8a72596a963c89724dd4afe5be8218a4df1e9c93752a18ae61eaca544b058a96154c582526f942a589431984cf0e4252ea917c403250547568ea82d2a44f22d43d0479b8f36563a911c83b2bbd4756a7b80aea35f01d4a6350158ece039c2764ee18ad63b827fec11d044d3e962ee94d0822711fc0894fa18a96112c95086728b2714bc299847f0b253d962a9965a9eb7028c13682ca9e7b4ccc0ed4f23940625a2790c1a9279d396e30485691cb53c7e50583391a0d27de4de89f69e3b13140828211299a147a784cf0922110d061a0833b1a0d3c5e19c84229e270fdc382861d1e693c46787885c9e0f3c1c8984f0f8c2254d2786c7610c513c268fe8687240d3c1e9168687244d3c160f98f0387de3a32780c89328d51c7638e872326913bee222859d0be531ee77d853918f53bfe31f86709dfb4d941694efb8a6e152c6484ef989ea1b64b84418186de060277bd0150b563f0277ad00b09c247f2779c6a70d5e1cba0c0c1b103013bc62eb85e503b93bbe2ee952a80e706d40394eed89065462775c35b0ae6529a774c5db2801) (q (ReplayFast.packedGroup 6 0x249c45788f72656064c06e9314b09705dc0c844b189621cc236ac6d500820da2948c0bf2522238e08688e3127961263658368b08f0a041b458458c6e08aac21c3a727194c6e1d3931ab08308d4afa583f8dba1cbac1ec5830c121a22c1dc23b2d4d4e7e300939eabd31014af4583991421a42c1bc15103ea088ac1ac7610c9e20d49b8935d132d60ce11e96a6a9ab19349988e6b03061124a6a82028a4b15c429254b7836a08b408a822288bb029c306865708ae01c42bc845d0972065c99080f1296d54f60ee953d03b147960ec846d03c5449e8a191e5224d23060bb85ab100206444608812b0630644be1d7c308a9286e2d58801143560be0bb818eb05b133c299582b82fa07fac14c63d0c7e190c643582783ce527c33b58259d6613142ca89b88957079c2558676b047079c92c58218f0e272433b581f8c9657629c9c239014e4e4aaecc4c50a721d84aec8676b03b08d495c581b8aa6039cc0cd8092cf759ec0a0486590ca4cc2b0bc40f03f2534494185f12c2d605e94b9398ad2344a487a83bb223501260f081dd00ca0124b485815a1de0e6c8935813880a10eaafcc1b3045e57e279ec607033a3cf2c08c1b32c05603e0798172843307cc0d783f90431526632580e52932571abbdc6c50de212543e28712a7a71b242f4845112e624b299dc5472fe5473e0679572893717142e8849aa2eb181c9e947518ea20b926f4c5471bd1428e41a83f703ce4b7420f85d3267541b64ca8f81297d3fb632787871bfa4e644f787a09f87241c50e939928ea27be0c1977a91b3226410648d786fe00fe36784e5007e235c39b876d13de27c496488d901de02ec135905491af1b3c272803f1f86235c46d92c913e609ac3b6873722e93f0e8e7906d007e139405d80ee91ab431446a90d29f7b3f0c8518fbd00863fb2851c03b007e428ac06d18b23360a2c8b748d5a07a43347e380bb05ee139446a580ba1ae42142d590ccaaab003caaa43a190560e82a83c99516fa541ac04c63f0aa619dabf7c6610c7e54c2a0dd41b27dd5ebe32c884310e15db62ac97aea97f148c29085cf297d5c066aa89d3275227243c389c71f02256c32185ff10820fc40f68879078a5a2c20f820907565c02292c11d1d8208d431186270a5a17bc1114217912e5fba10ac217042a17442e9861b0c3a14949d3887caa8b131429e81050c9a03940f382112eda245448c898d11da5512c03c1b3046208a2019c0330d8a1394c02c49308a1600e89a8435221160061fa93bd1ef55ffe1f981af27bb079c96e4e73a7ba07d473957fd868a4f6cad657fb8c8619d2bfcc0fb1fb55fde07d9394afeb062c51657b5932a2df4bda45c19336170429157f38c8219daa7ec10516fa2654beb83eb111a1e24a7e547b8a8e5f5c4e3947aafe327246fe8eed8c825f0204bc0971dd93b5e4498ed69d8308d4760559b880e566ab3bc5852ced3aee2fc8eba9dc7051c7714edb8c1a3b6a3e9c5490fa54c3601f930cacd3166cb344e8f8c823a3ab24c5432c915536331954ca59f14dc96748598a7621626f4c55d0ab237a2bf7c4072b361ea41ac958f109a1fe43bb93aeafdb15646fb57eba9e22232bf4c6412f89334e0f98f8116fa210466957e787ee1e4494657dd835e5f72b5bc5472fd25adaa3dc1050a8e5f9c33c86130c1e170410a94cd28f55db6082976d0a415ce6b9c89d2afd3151cbeb568f8ab25a3abf3c5470cee5f5c4e347e18fd61f8428757e5afae258aaeec7770ff951562069538a67751544b1528d96fa3e0443c887b0c3a32e2745cf81267517361fb896312d64a347c093292bba1732691c70d1d152d065a0807d1a455de6bbc8e14afc720d442e57e1968a01f469257df80e237eabe3c7b72f8d5d06ba0880e9d2321ec2e78e90afb74ca4b914dc58bfe0e9cad540d585c20352503c8fd26c22df44e58a069b6f0d6cbed4db39b6637146db4db38aae36ca048c35301215f6603d97d8aac71574ab1559b912e566a503d6230c26281abeec82b24ed5f6e08b816ca7c74f8c51a534d81024d32becc3a9038d5f5e4ca8b7d020a521610b82150ba25212beac1a9042d5dde77987f68adb15b4bbb57d38dca1e02bddc3b32f75044e2b681128e371c8438d86c0afa31d9c27655918b3a5642be7c7a72b255f360e782d0af97157433c55d7abae271abe4c5130a1e13242c844f98c8213e25b4cb6f27062da2be3c11f0ace14be264852eaf8b22d442e57c391ee25dabe0c83b2f7f1d8c42e407384f201ca2b2c4c90aca1442bdec339067e341abddc0ab25495bce39384b6ab271324ac944858b3619a42648565090a5bca9e4c66927915ee623185b6a8d3156403e9468a9ff0414a7f57b792e62782bdac10529fb53f42e885228fab1d8c19e87d4af671edc2b0c4c90ac254dabd8c40d27615ebe03e8142ade75a5cb7953818d8221449c05507820a541aabdc4c90aca55eabd6c4c914294e9623f8a04a3a3196c9d247558a7e1d54b494dc58aae37127cdcf9b234a0a0c8e857ab86a65ea608b97a89b6715146d9574787665d1a93ad27504311bf637e872a9dcb17bc7728057097154362ee950caf5350140b441b1836206540ed57a78f2231babd2c18b0b615e1e06b9786af47494407e57a18306140abcfd33d0b7a181496c4dc58a7e3712a1cc891108650e2bcec0370da20da2bc2d7850839) (ReplayFast.packedGroup 6 0x1a56205822a8c431ddc36044878bfa11d43aa434fa66652221a6c5392cb65fbc4e3434b844a4dac11542c9887e26fa126c6950d3e0d3413540bb8da6121a036c06d1682020403d8b7680db2c2c5fd403d89be12442284011859202ec036837f002209341a586210dfe0adcb73830505fa0c2401e8edb085a0eda01ec7310e5e60fc3f787ed06b21b0c36d834f21b2010401e82ef06ea43ca01ec26b1aa2247c969914307da00f4882434fa1aa44047aa91672292454c1778491069d18861ba90de8a0f182c348434f8da2010431089d6869709341bf834f0695121e2d5931f260620521bbc5ab117a4c7a1a7c3070dfe4d0486991231d863b1482680410e660adcb73834f0a0e3d4c17e830900ba45448a390ff22c20ddc24881350dae02fc28d9163021a121c98f424d86fe0932008c2c9017601b41bf8011049b4214843824d2682425a24fc7bf093d093618390371d363a7437f8733056e5b9c79c82fd061201748449099069e0bbc84981350a364a42008c2c9017601b41bf824d0dfe004436d872b0e5e5b9c1ac8edb076d127e28d855e8023127c18386ff02ee094c0088ec921ae414476587330a0e0104368914b087e0d3c8aa84df056e3d5c02f849108a225c445780bf05fa440a1a7c7ef09461cc2008c49f10020c1c0bb830505fa1bb41a78eab1d5a1bfc399850721f201040bb96e700de004c00e805d00223f2c3f28857220a10e43f688ad0c160eda3f2ca1b09aa137c87d815f01ed1cce2ef806e8df7057c07d434f91aa1cec177891f25a60d3c16d80bf208d1bb681e90cb21861cec376449f8df6127a34bc9392592253434b46fb860e05dc36d86d922c64134400830505fa0c2489e90ff22c21cfc376c0bf07760b7c985836c893f1bfc9a0872b0fda4592126c2c900da09341a5d0e90db21f941a586af0efe21a4877424d849a0e0c876424d859201b405d837f2182010412690eb0da210b40bb82530746200437d891f124a24a498888f706da0edc0de982f309607b42d590e321de1b7439b8ea71d521fb4398872b093e129c37681b321ca4bcc3df8a7d2e8a2aba37dc37f2182010412690eb085a23544eb90db05f23f2487787ed0e620d94180815f255e40fc87287bf0a363872126c6f9049901b61bf806c896322c4408406f800e09ec03785f280db422c862804121ba1bfc7588eaf01760b2400382b704f6004c00e805d00da01bc2f98507221a0e0c1ba9117220e05dc0088fcd01ea03f40b8857f096102ee05d82b7059217742f881db076e10b4b2a4621924e16acb3c40bb8592421c86e80bb0e663d0401a86fb069643a42f685dd0e621cac24586c30dbe1b7436d90c121c612e487685ab08a64cac49389d705f23f240af842d06c909361a590e90fba1cc4395848b0d861b7c36e86db2182438c87685ab08a64cac49388d50606436a05dd0870592437437d824d21c6010c05d862106ca4374399c7ed21dd02ee37d824d21c60d2c874812d029e055c0b2903f1f92439405d84e10e661eec3ee88d705820be486047338d9e1cc4395848b0dbe1144860897b05f2236c0774621887243ba1a5c7e509e900fe185830d007d0b2616282b521b90936257983e81bf5b2c1b4403f856e1bec1648425076e074c0ea837f07061ccc310803f0e621cac27a92a7096612bc35386a91062103406f82ff04be143cc2940df86ca0ca201fc62105920adc21283b703a607541bf838306ea06f41a5848b096612bc050888306525be406f88bb0592109419496f9049a4364021843f22d61b5c01f89eb22c6448c87f90e922c24134400817700c61bd439f80bf28f927ae88286d700860bbc39d88d5123e249c969932b05b6114405c84d501f1093684280450499220e17f89f92cca1fe2126d037210e0ca484496f9049a425a1a5c621059210941ba838306fe0edc0ea81d3037a0adc37d872f307e5f0c35486c30db220c4439888303920d2a46ac2ef13ad22ee86691472092424487190f900820936177824c86971eec01f8fd5219a451c848914921c60be44eb87370dea5c8201fcfe11f7a1eec01f82ff0fde0d2c45d817711aa16acc1884e122ad23568b1910320a2435c87682f9049922ee84489eb212d0d2e8918fe721e6431c86f824d208900fe45d8fbd22320d2c01f90d88c430b2415b8425076e074c0ea837f0df604b4053984f1de61cbc398983f06521b0c36c87bb0796599412f8fbd2232188486c8fe1069600fe179827f007e43a21a5c8d506d20bcc1a546219faa4334824914921c60bcc31047338df6177439980a70e5e1cc4354970710611cce99896950bba614419483cb13f261342598ef30e621ccc12f973530a7614c88c46218dea09fc31058559f7623047e75853a1b245948a690ef1fc222ec272827f167d61462f685dd01be5a9c34886230ca612cc3f785330b19037e37d88830fda037ac27c0a706b61cc2062c0f5018a088ac26c5f10bba1a4434588830c4e088c2095665879617c4441966508261adc2d08222af87007400a80b093f30f2c12c85f10db21d2417285a10052088c9d784129177446482981311fc112d600e801501590936368826b123e4b4c39d89f881bf5994354872a81bb075c25a80b4802316ac12686d3087e037413580df002222ec4bd88f7262a03ac0c940df81b6037cbe1819281bb16ac21f891f124a))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc8ac47478ede1d1c72682ef160d3f7637892a6960f03ec7ed8b071fc1393607d8fca93eb422487985ab25fe27d25c3c04b1c992c1e434975093ef5ab438a48f1a5f217a2437c86f01ce03ac57f486f960e038c5d5476f90de038c0738c8a8e8f03ec64387e30ede012c3a382e91e8604dc437cb8101d62ca23a3c0fb190e1f8c3a383891fbd1d1e07d8c870fc61dbc02c98711f9620243a347e38fc63f2c1738fc68fc70bcc17490c28edf61c4372827304fa321c07d8389070e0de44788fdf1f9e3f2c400874725b2543c24585a30a061e0c3dd87271fb21b1c98c87168e8f3f7c1bc8fcf1002094c37283871f763f5402185ab0da64bfc98a931f0e8e1e144348fe08e8f122c7ef8fd50da63eec2d5843f0e6a1d0c3a38fdd0ede1e942dd85bd0bb621bc3c187e30a563f5c2a785370a962e1a3f1c7bb0b161f8c28b8fd924da1bbc4fb476f97220ce419e854f1fae1dbc3c187e71fc11dbe1f3876f1b9523c6c3883790dca0e1c1c48273190e0ba4881908921e644543a1910111e2168c2d5986ea22b42243728785261a43e496c85032a1d23c664382e906f243ccc3883872112440c4788869220923c60bb880104a600ec37287830f0a1cd488a92d921f210fc36992ff262a03ac270819321f623c43f186a30dde43f288ac7bb04fa122c39390fd0d8e1bbc98c8712990f03ecc3890f11f9a0bb486286e5190e21bc3c187850f761d0c88a8389222e5edc96c92cb00b2543c245872704fa168c88883790d8e1bbc883871310024c6698c89e0af6f0bb4862886f0f060e2488b910d0da60bb48628387211616ac1bc910725fe4c54270910f0fce4462a3cd7b70e2d321e7e682ed218a0e2437283872116321c1bc910730e64c24a3c92d8b0e7445c845910d0b7a61ca643d1172ca6016488685ab1722038c0738c86b0e716ac36992ff1722039c98a5871b0da03ecc35586faa1e43e2c36d86d05ee0bc4878586da1fe0ba4889586b9f9a3f6c1758fcaae9304140f380e30672050447388e92a0e1e1cba45869883a259cc33d3612635126e4b3929526c2126c9cf5865aa3e2862c31c183032a081c01781e5296d556eba3802ea4e706ccba383b324e607840ee858d01260654aad5791a59616ea946d791267948fe1fb928c9f3f3e7c249923ead6b190c0f680e32d6952fe48e8a371232266c0828791297d566630485692b3254dac30c78910f552164cb89152909617e86e90c505063d1203bc07900ed5faebf58ebaaca70164b29585d886a442ac2dc24b048e06cca5e560987e60e9cb0458598c92062c1f78a2cb0af01f42a1813eb0a70fdc66992d6b0a307cc96e578788ea1314bc39292b09f0d740528168b09b11d42a18522b06f131480a47e58fca55f2b10c82b2c41577e32795deb05f190c0718339281150c60c59430b00b0fdca0955d7abae3552bf5c9a3132a549abf2c11b021e58cc9998168afb74ddc42e56b3921a24444c78a2910ba18a430c96b2af7f5cfc30e9702af4b1924bd2548d934e1874a4657b588921262b6ac1a12da95d163db960dac1a5faab93c0d9115e25c422a5721808e02bc00e80f6adf3060c10142058c92062c10256f7880a0892b6fc23710055b560cc951ead97193407296f6ad2b198c324859503da273c42095b29d1f079c747567b920e1e1c7c089c910ee170c33a567983f206cc11682249ceb06cc1168e74accb06cc20594bcacab079c1fb8209120e2df47c095570ba652528a2c48b0896153c7eb952d228955ce2028882aa8f4f0c10554af86ae10eaa1ac09f03bd50a60d9822d1f3a60dc9d9541b86e60e3aa04d67b0ced23560d9823111a94dae0f380e50a7a551a9a2c7b711154d060718144a65f02940ef474d8e9a134a985c11b1db14c0e9b096d4a59317b425c51718c6a189c2bc845b01e61432441c1b311051bf636f86fc8d931b24c024f9ba59245c41488f9aa593097414e8f9aa54f09dcb568710a49f1314a0d851e9e6f41fc83a84931e6d49167d4924f09264912948c65708ae142a93dc4110252223c31986370a6617bc11552738766498e05592a2a2f34b143a492e305c93e567ca8d54a2d7096c12c83dea2cf139c24bc7bd092d458639882c5058e076268dca0b1aa2458468d833d1679458619a833716d545561f997e4a2973f340978f44a2931c348885123836a4cba828d051218942661789178a0a343c41768fcca09b095c12c8328a09314043c150458b2a273c48889b2a06f518c07189129fcf01ec2fd927b2dbd3ef60fb82229eab03ec32d92508f3b1e74a9b4f538e4a09bc1674edb88ea150c08295e29d971524bda4ec9845a28aa762c2310a0d114e01a86c7092616ac22997b70e29100611b84009d6326547c094290b9f173c43a4eaf8ece1d846b64ea98ca65c9a753c64f2f7d3a76bed8a269d372284af54b7792f23aca5a0c8a12b992c2e204822f03663a5c114934b0bba0122557c5fd0a96488c53ec8b52cb5286e41d927293f354fc20f49eb9f023dea4dfc3a70845236e207970b24c5235e11881b3112a2356a1a96a6917b20d439946c1a95e1b02297c5630a5d220e118860b1106601a45dc8410e65220e02482248fcb41b44e347559d1654422e6c9630b9a28847c085c3281102560da809525451cce1d38e5c8ddb55cc44746d7a68a241a361c7872e7d1a7e1fb928d25ad) (q (ReplayFast.packedGroup 6 0x23ee0208711096240f43e3c30721811c4613e86c90d9e00cc17880411bc21c444f089e712e6233c22884d50f8e0ac402f8087025a23ec15380fb1f8d23ee07d8fc88f8f09f401982eb0082431486e8c87055604b4b688f448e2309f436787148dd3430436ac30921a90ac61588f41054e3cfa158c2b105764302364c6cf125a458c49944b184fa0afc01982f105d601041b484a505763f1c81e84af808e055ca9d44a5a18a3f34821804b09490da679f8f451e4a3ccc02882d6857f1bc424980390d9e4f4c2f487652d5d02ee02186cf01be02ec1bb932b0ec61a744f3870e81130a3c69a40558d9e00e4152805508a21d9c3b2880f263a1c5a02ac9772656283c4f3880f0ec61c5a019c08921f21b3c019848b0082015486140df80864c7a02ac055070e010c84440898082430c96582bf21ea02247a182ab01be436a044c2bf011243d215fc04106fe430a044c04121860164965827d0066122c3ab82bf21b60a9c156986d21e243f4c3587c70e2e0e1c4f39089119e00d40df8088857f010406f90c28067010486182bf00660a9c15c90db21ea037e1bc839321e501561c38389095e4222019c04121864b2c87c86cf006643f436f831d04e63f2c02a838909ca42248818369262900ce02090c3070e037c7a1804121864b2c87c849300721b3c84484b11f9600cc96590f906d30e2488185ab06d112c696590f90d9e0b64257d1030b560da498f42bf81be3d0c02090c30eae61b4878986b057e0c7496590fd21f20e1c1bf84930546422487a81d9037e2f3a15fc04121860e1c02090c30eae61b4c3580510712440c36680df1e86422401a82bf21f25e542d1837906fe43cc87a8177100206fc0c884b111f50afe02090c30712440c36685ab057e0da697f837921e50afe01a804121860e2488186cd263e4c54249876721fa0afc87a8379037e230487940df8082430c3ab804b058243f436280df30da43c4c3587c706d209f415590db0de21c444ef92f92d824104252c1472a750da61c4910330da61ac16090fd259643e41bc838721e6422440080430b564bfc1bb9315091e135487d815930e1037e02090c3058243f4362804b170e0aec37486eb220643e40358fcb06f20e1c4fa406b82ae0176be180f480831d5c75582f50da20bbc17c8ead21e23f2c3648f43008e055c06f842d05860d940e684a5016202d4771805d00d601a40e981d70be6436c7268041007e2c1c14286f104ee24b44908368807f1f7401f44a5808e43c40ab84a501e9073603381cd0159129624590f10586055c21683650f763ab4755801d018612d482081cd03a6075c1978b07095a1b52197c7dd094a00442f98275007f00fc19744ad850a1bc403196b081bf0bd417790f105f23f2c3648f4302ae011c75687571d5609748bd80df008a010488a908907160dec07d80f521e6007401284af0b6a12b40d181cb01560e4c36ad62521b512bebe182b12d3d037e12e917b05ea0bbc87882f91f961b247a18157008e1b4407a80df21fa0b1cbe184af2656249cc2382b721b5037e3ab82ef01be42241c5914706f643cc17c8fcb0d923d0c02382f521e2055c07a825d22f61b4414d8369124a24a450789c30726578486d876305621c5c24597c281bf09748bd82ef0d923d0c17c8fcb05ea43c4368875703061b5448f892712524be499589c301be2c1c14d9101091643dc24582ef0d923d0c36887570eca1f1422890fb09524452880d1010562436c3788157008e03d406196c1208144060ab80470162017403496bd21b5037e36882ef05ea43c417c8fcb0d923d0c12e917b0daa249c9958157008e1d5c1639479095e02c477180692082436c8b0828101be1f7488044af85de1b247a186d104ba1d5c24584af09664c3487d84df08a151e602380b5096a122c25780f9261a1d1e26a84508dab0da4c23829b21b60adc87e46c984ba1d1c8bd82990eae1b54986803705de0be47e582f521e21b44bce8927265600f487d815f220a1144364848b21fa1fbca3c908906f643cc39882b32d3f0e4c86d5479a62a440c36d837d21e60e4c86d937f85664dfa882c4d501f51d1e17a82ef21e21d5c216825d0daa4c3417c8fcb0e8e0b14882836528f2057c24890faa8f300dc3688365025a052c0af969f208243ec141803d09be436c96683091342127c88051058fda44124bac9750ed11d1e3ab825d0daa4c3401b82ef05f23f2c17a90f10da22c1c14e84932ea25a7ca3c84d50e8d51e6249829d006e1b44a3c8450ad3f04b40a5815f208243ec02f969f00795d463ab825d0daa4c3424982f505de43c4216803705f23f2c3dd87650f8a43ec0af8365055e4f4c86d50f78e261bc437790db0612440236ac75705ea0bbcbdb9751037a43c487b8e4d037e43d42168383228e1b5448f92f9076e0b141578b070bd2436ac37c1771ca143de17a82ef21e209741c0917b06f643cc1c990db07220c1487b57b785325edc1c090f4aea30bbc17c8fcb05ea43c43688053006e5d441b457b7853a0a6414190fd002243d2ba8c927119e5d44041812d00a603eca9d84fd208204d487d575180be410416bc0c305ad0226044800100be04b4a9d9040a633135437d530da22a43328bdd0c905de43d28b1c973138611443b28712a28f440c17791629d573aac1778ec2a22b451c17790f89c9b45ec8444b07a1fa) (ReplayFast.packedGroup 6 0x433c1c083750022431c030803d025a052c81e80bf00aa4354186839b219501563df86f50a3604343cc8043938a239201ec05506c9002e01982f105d60104021806300160dfc01c86cf0e7643147e390d1085a0b1403590cf09be124401e8971259a4b4c4d0805506ca04b40a5903d017e127c16f90d5061a432c1dd8375218d01ae3f7815f06c9002e0318075008600cc020806b22f6434404281d9210a0bc47e382eb218a00e4367843f00160df436d90c702ee02e44b8803d219e1fbc0af80fb09aa1144245937f04e902e605c903d060e09d2005c2f11f8e0bac862844930160374224980b21ae42140df82f11f8e0bac86280390d9e25dc4bd88f711a2064400580c901be02ea064c2eb218a032460c876300aa3052064c977141e215c40a408986d20fa2042c04100d645ec019806306f60e2c86b82eb218a0bc47e3804f05ae40f402f80891d4a3a8c863880101f203ec07a80c9010a13fc139925084eb0e4c86042738722432c21383cd07d205d643190d8810b017c01c86cf08921d5c867850b092204d401e865712f6068c46881bd010903e602780390d9e04b40af90cf092200f44bb897b141e234404281bd25fa068a06fc12d02be021424890ce81bb00e4367803d08aa4c6486740b984a202fc02f88ae811300e4367843f04a200940ba80f50296057c81e90cf017e017cad3803c80d7018c021806b070e0e248ae912f007242540df808906f24482044c5ab0d9e0222035c06300721b3c01982f105d60e1c05c8fd11f7606fc1c483791fbe3f3c2d5985502ee01aa05cc38700721b3c18e8389057a0de4884908b222e441c0df85ab011305dc460806b8ece60c2031c04300660bc4175806300d63d14792891b1ea101ae16091111fb20e240ab915d070e0de484a80f92241018e0208f3f0082010c868803305d643141788fc7058e055c031836906c9018e021804121a200cc17590c500ab1fb486c403f86fe3a8c75290c51f8e3cfc868842d0586011c0ab81cd01ba0d942578055016a02c4034803f224501561c0832e80871b3c21f803305e21cec175804100aa122c249848f00c6010c1bf90c51f8e3cfc06f82c3008e0172031c251070e43147e38f3f01be013c07a953b2f8640f413e82b100c61bc413b892d137a0e2c86b880106f6431a021c0550926122c01982f105d6010402190851e72423c7dd908b0576012c0ab80b106f201a48468393210d010e02a848f0926122c224843f00660bc41758041008601ac8628fc71e7e45ec06f80470172431c1be90d7301602ec13980b100d20224860427385e23f1c79f804705d6431413e82b105721bc436780631bc24a9c496876512e64c5205cc1771e7e011c12880f52a7602e4be1903d04fa0ac403186f1117e24c46f041cb87260ac205dc5bd0cae03ea035c0550926122c01982f105d60e2405d91171eae01ac7ef40bb80aa124c245803305e20bac05d8f4922123f44035c2bb009601aa05dc5ab06f2010c02a848f0926122c367803305e202ec0e58f251fae3f3c15d816525fe02d422a81bd0ece61520e5c5ab00a2037c07c8f47057602c405a953d00d2181c04490de81f316ac02186cf25fe441422a40df82ae057c7a740bb8b56010c02a848f09261b3c01982f105d61d5c7e68f45221e441c0ac92ff30e2135422a405580660bac0208055218a0e241c391170176422a02ac0f900661cec12881cb08a6014416c8273070e0de41bf86a500aa5b7413a80df224a0e4c89940df8d9e10fc05d908d211e2004378828f296501560e580f908a60dfc1bc838705b2037c7a480551ead037e0e580f908a60e1c16c80df055209d206fc0f90396114c16c837906fe0c1406f9141224a0e4489940df81f2072c22982d9070e0de41bf84a50d9e015406f9691223625c4988986e894b426c02a908e88a700cc0e582f1070e0e247dd80bb1fbd015605d8f39211a200402a4275a10e02ec87641cb80660bc40208fc704ea43040e584a5060e40f418490d508a6137c37d90ce88a71b3c2298450894b00e479f815701f5072e02080f900660bc47e3827521820c1c81e8ea51d461b3c26a830921aa114c22880310072010c79f908502ae01a445480b103961834b1244538dde1ef439d8971265627044f8879724da1da486c88730a36215c21a88a50fe2433a1b4c43521b109d602082751e7e0aa614882be84eb0aa4378804100660bc47e380f90e0e1b3c0ab804706d24324257903d01f603d426a84b504ea074c842427580c602fc13a843f04a211444b892f9115e37840bb83752d090da61788fc7008e1bc414786c91bc20ae6a9d903c85531bc4020803305e23f1c07c86cf006200e40218f3f210a055c07a953b096a40f40e9917b051e0aa207cc6cf00660bc4020827d01f200c401c82b905621bc41b48fc71e7e055ca9d82a920790da615c82b10de209f436782f105d60aec1548368857309f436782f105d643147a282ab094a437437882a993ee378207cc03305d6010407c869d0de20ae486290dd05520aac1c491091e8a015488b42b981f21bc434e80410562114c15c82a721c20e2402a90ec88a7010407c86f10dde1ba207cc27d00660bc417580410e2203e486284a506d20e2488b8453070e422a07cc711096209f4367803305e223ec1538fc9207e1c5402880c30296278407c89730e8d))) (q (ReplayFast.packedGroup 6 0x19543c1862318ae312c3b091650cf64f1c58d91510a764ff4626469386ca282c7e645a981f235446bb95eb1e5622545ef8d7f117a35f207ccd5901f235dc2d486a118aa03e434987610c12200c99187830daa13f4c0e46d581f61b269ca8b528d434c8c6af40f9882a228407c469398aa1a4c5ef469d8ec20cba349c60910064c8c20a86930d42331c28288990d391a863048803082a1a8434e88991afd1a860d486a10c12200c99186c9114222643c18d6329520cba364d323025a03ec7f080e51abd1a863048803264610546c08d6111321a4407c869d0ad235e4aa28d688d3b4c8c07c95f50f062d445a58699add24592349ccc303ce4d7c2d4c609100635f2282c12d01f633143cf8cbb1fc222843c18cc11fb513fe2b7983889fb189c3d144f7aee601d4bc344b18c9218044d29430895f11d43c881052b3a559a252c5691ad1127e30093748927112c2fd81e70316216450b8d6701ca15c45a9448fa5023562085c10b29620762242c6533065114e0728faa80d3330c0d7806887a715c404143cda57a539c8ea43c18c0201f4a7043bb8c9a03940f3891324bd009e32a8689265a207c0c893832efe068499a824109f6160caae40218042009c095904c87274c1caaa4369874e2522197c12d2fed084e0f39279070a084a18ed2972bdd0b660f3814ba8c6052c48a42d7a4e20f7a15dc65b24fd0ae697781c285633dfc7b6827f1ebd0aa61ac9812854f08cc21d427786b24c5a13ac3a704e706b40e6c9cf03974bbc9ef4191903e5eba0c7c7212bb905fe0d6817d874e05d6981939e82af471c14b91b682971e1caf7410d88964b3a085c05708d503e6af593ab0ca22f7206fc5ff01bb06b4bec40c98cae121205dc4092b3602dc31b94e2817308a411385f10c6e57ea044c029005a07fcac8408782025d12042c23f2c09020e11d850680d71924bfa406998aa2d4c6ac8d6703ce3b6a02ecc5316a235746b280558c9a4daa021c38310e10106b6b87fc807f0834a1592ec807b4d8c98d40339aba15bc6ad4011835e5bea005c6d90fae1dfa002c04100660bc402a8fc700164334008917b05d6431402190cf00ba055c0a58f3f207a0da400290d10d8a12543e2803d218202e44ef89c12da61b52002c73b0086433c09681571e7e052c81e80bf00a600141dc83e9007e3a9475186dd1ed201a407e817524a101a602986dd1ed2055c79f814b207a017c1dc80bf025a3a9475184d509ee03c403488d111ca043408585170a36083c86a87dd0df2020a034c857077202fc02f8ea51d461cec03490d50fba1be403588cb11be04340858517041e020e042982b210a06fc01a8082810b18e442192ac80d71cec42b806921aa22c41dc80bf00be3a94751825100d6436443188670c72021401a908506f6431c1dd830d2195021686b805f010a42141bd982b02fa431c10788010216204c47085a3119a5b3c0d1408580be060c0df838f010605fc46481ff11ba083c085406b8d321b3486b837d0716431c8428177006a22ca034c9c513e61efc28d8068807f215c02f805308863a9475182a5051a00fc86890c121aa1b7437f82570f7e146c7b48845021a494446f88e501fa26dc4e284d500d31e643498768800b02fc02f873b00d2435c042808921aa00fc00288c925a60b7a01fc28d007d00160028083010e06fc035908521820dec1c990c6800b001401a908506f6394486340b98f8a12541528716811302fc28d88e305bd021605f873b129e24ec16f406b8916125486886dd0fba4dfa034c0bf00be09441be838b218e42140bb803500d224e416f4069929a22dc350836c80bb010401982f100aa3f1c00590cd00a600448bd82eb218a3a9475180fb01ea1414928805d02ea022202ec3d3079a431c1c890ca80ab0044005803305d60154886912b06f244741c88393226e0c148714055802200cc17882eb00824b2c1c3838906f201547e69109222e422c88386cd10020174887806922220ab403540698d9a09f43e280691e8a0aac035c39321b901a64008495037e1c5c4ef89e113ca4c444ea895730de203c1d683b900c7215c1e8405d80b24b2c13e84fd25b2543cb508c870916168c7a2812d102206fc00088cf142101561bc92cb05e20a9c02a805d00863f447e783931f910176896911f0726439202ad2cb054e0af41bc8055224244bc1c990e680ab4b2c15386eb170e0de413e8389070e0bc417587c500aa0ac484390ed21be438424a8717037e00d40bb89df13c2279498888f312ae0e44c378191031e0eb41e085a92e99015613e80551e92072c7a3405580d65dea021c15f00b90046005803305e20bac020837f002243147e390cd00aa010c867805d89fa03ea021c05500a63a9475180431e7e0b0c0e6805d218201a445481d72c490176161842d095e0d9402981cd0f8a1b1439d806313be0214245805c810b1bc43874063a07a02fc96989c105be018cb6990d480c70ee43d4830d219608a466483f907da337a021c7c50d8a1254021903d00c60c1c8608085061e4352042c6ef0e2601ae47889de80c70a443e3404380ea040405f805f026a010a02ac6c5025a055c0a5815f1e7e40f486780bf00be1f14021c05521aa146c93680430219015679f903d092a00f401fc309218100f637882910e265ab46f040118e7600fc1bf90c51f8e434421682c500d6) (q (ReplayFast.packedGroup 6 0x35da019cd5107e606bc30586550d1214d401992db1d324a046298d571aca079c9328475020a3b6c48c891d0f12266c51b93830a3e35b430c85f91ee259246bd882528c900ce6a8860b0caa1a2402e80330a2e15bc1dd8c528a2f0eec626405d825a145c3508f2b00b91a863508c4900aa354a350c1052f1624644cd95511abd009e5a98069004e08ec5ef40279afa330c0de86a11aa20e9c013876b074e06a462c882b1e25009e3018893004d124e32a889b09251fbe1a283f501f24d52254c65509271fbca1640699afa01a466184a9092657c4ba1889f0d43204c6a8449389522f7cbc08d77000219546af86a11aa2227c106868f1ade124c62a46a19abe00042548bdf0c0206bcbc08d7707e60e9c3508d7f275a53bc4b188fd1ace10840e38571023e0cc498046a19126083440944a9af0235dc000865518ba179c305969b1aa235fc3458d5f07e615c4a778d6680d335f40348b5319861954305868b0a6a516462e8d510bce00041f981af18aa35dc6bf81e710564eb435092771316359c30886192706158c6b78d5f0896039427440699afa0f9c0008d5100d2330c6bf8b5317be06a49d683a70951204e5ef8c552c1235ba034c0010916224c996977d0bba0faca3287890f6e01a23f7c5dd28b91f7642188c48faf12fc25d845b26411f1e09494a28f8b0f9c120479f8202499a3cbc89b25b51da614091fe8e2b5e94a1886d32e811c4620781f92e160d2a374c3a71f291b561c18eb48d932254b96469d8b0e078a34cc75729b11a4e18e98088cf70394c0485d1a52e080a282c19f0b7512a647e939e894b06cc116935284cf042c8a640f99f0226543c885491d21000607c8d5900023154991843901f6317474d878304ce12946af80e51fc23f6c44c94a91b0112963c18b4b16ae2d4444c869884cf10e462e8e9b10e6099c5aa8b510e22378c5008b2e84cf4c8c21c80fb18ba3a6c3c182670a0a06cc6f184a5095235846ae8d450a925564483939903060ec4b0544a98c9a03942628e671fb612a43b08d7c8953198c6bc8d4b106a07b4ad995c6894b4c8c62e850503663a6c3c184a501ca3f847ed84a91da6189c2158224895335943b08d68894b3a6c9918d5d0e2a356a133d323087203ec62e8e9b264628046b08d790daa06bcaa284a48003356499180f90c163544000826718aa12a42e8865528b23b4c345853516a6359c350805c8ba3079c305935f264603ec5aa86c90ba23b4c3458d690a6a16043508d788ba32d549918d6101ca188c33d86d51fae14f47708d68895331541338d51264650642c194030caa0cc48518d7c84cf31542548b530d3a174425493230dd2354413383451aed099e07d8d5104ce0714349879f03f20fa2133c0fb24c6357c07282668d3b1a740e280ab07664a8c374c1b31985099e1338fcc8d3b4c8c25485d10dd215a45a980fb1aa21da46bc8cc51ac20d140d98223044a039434e47699aa220d43b48cbb1aba356c0d98225068a1e441f582ae8ed321cc07288a51fc11ba62e888730c16141c345865511491b566bc8b550dd235822e8d3230952182c2c0868b0c4e03ec36a80ab0ba11b566a88d5f19862d4c0d98223044a0394bde869d86163f322e8ccc3036607841c081da8003356407c80010ba212a6a0c86550f2e330a000c0f91ab21744991860b00021954a2c932d0d1631645538aa5198e49cc0e240019ab24c8c07d80f90ba206f436a869d041a57ac2838fe10f064594272914d2ba2129c25490d922be3d6414e86cb2d46249c467800101ca314c3b08c568d3b17443b48b2f0d3a2d5a3b4d3230ba21b5407d8769198e1e5e9a883e88ed34c8c44a87830f2e1da41f4479781ca3f6c3cb869d19891e5e34e8cc08dab358c65d869d94560fa22e8d3231abe35443cb86230caa1f142e88b531aee160c99187830daa35f22e8cd510f2e19543e28623264604b407d85d10ad211fc2969537061e1a742aa8d768d3b3f5c88780e5068a314a2e8c12d0f0601742e88c4d0d3a35a23e2d5eb112a35fa2e8c53d0ba11e5e3058ed328321a2c29a85811aee359c5a985d198aa04141a295450ba2493a350c3f70d411da69a88c2c8ebf14ec3b088352fc61e447588a1c8e8f262c2764717901245d238ad32318ba1eec3c185691da6189c6af80e50aaa40ac3b095e919891c4621c8b490e222c6a21cd72508711c46388856903c610e45a947118e225c945a9471183da3174991843916962d5c5aa8b4d171e2e44326884130491c3e4dc8eb288734c8c30585832bea500c053843903c23b940ec46fb83661bc608d82228dd70d149cd841f07460fac44146a18f2252fc082821481f3356407c8bde8bd327ac50e45a9905621ea157d3bd10f103e62d4932301f21a8495c85e9055e17a462a80fb16a61eec3c189e31abd17a607d8d5f18aa07145a98d5101ca0d147e683a71fa2099e94782c504ce1b2c7ec42af81f61eec6a887831ac2315c5aa80e5068a4e54349875f04ce0e9c7e8426784fa3f3494782c5055e0b0c7ec8fc91e4a17a499382668d4316a432a86a11af9013e027934703451ba62aa943e8d934c8c6b095f501f64e5c5aa46a18f764c8c32a87830d4245943b08d5e8d431a843dd93230caa1e0c37480fb1abe1d8436446e9a646357c33d87bb264619543c186230dab1d848a8853b27fa359a350c7bb2646) (ReplayFast.packedGroup 6 0x27247c0878712922bf43358843141629d40f689cf0412298406b886b011206cc2088a0f158e14342c88a11845a5802507c5452afa272c94a89c9131a18f42fe8475098a112c8b3950494172b2c5768ae90a8a2b4cabe89c71f02252457e884313921c6431e8ac10bfa282c7d085b1158e060c32d8acb15da2ba42a28ad32afa271c7c0894915fa19acac881e513a64ea44e4878716fa18f400d844714ea082406b89f10b22548a505ca7515962bb457485452afa271c4e993a913921e1c5be863d08864c4c0c185ab248227c42c849d5934a01dc5768acb15d22b0457a85452c9619044e0c9c91bfa5f0455149a5956e26944e089d493eb110c4fa49d5888629d453089d5074e06b40e68ad313eb207c73549d594ea298457a83a7035a4e340e689651fda2b4a4e0c3b913820fa2387c83b0cc2131438749a580ee2bb455b8acb158229d457e81ed10822524519899b26e22b1c4d28a8513aa1ccc53049d58cce27524d2c949146a20141f894ed1d1a26924f4c1b31df52696530969b149101de55b8acb13d22b0403b8a7482072b1c5248af50b962a1203bc10300ed16be3d2838b1cd5040e081889b28e5040e2c392ed0106040c5308ad330b22b1c54282352be1040e97680830c9a394c5308ad3089616ba03bc1ed0cc2006c0148023137a03dc03b8ac714921314326810301ca57bc57a936b120e20ec542895712c208c40578a6100fa391a3c9c44b2d95040e33383b9134901de4de89f5003600a407b81ed08ea1984221843d004628e45638a4915fa131429b864d01ca57bc9b58841120e2a144ab899512c2590c118851f0b2e166473e8e770f2a1e4c0578a6102061b3c03b8e4693ef1934b8249f58eae26f40f686b90d561e1442b8027158e131429b864d2e7e03aca6b49bd8886006c2238029137927a65608ab715962ba42fe89e90c7e4b7c4e389c913a61e1c9d48a7503da4c4caf7818316fa29244f8d501271a2a141d283a7152629841168edc93d32b2c57489e90a7e17f453a81ed0c8619e44e48787041229244f5c0e3154527a61dc8ac719620fa24f3c41102360caa4f2c6571cad278e05684b893ab06cc3058efa938b08d4ba149c38b0e08d40f149c18cd619544218893285e02224dec6530af626e607a850c936f110c22286090b025bca4d2c8430caa514c04449a183da190ca1180e3280d261e0f993ce930b271c96f48df91be46348bf82e91fd525ee9f1944092ef545caab497388ea55324b8c3571cbd114e082845291a7101474b40ef83523c7201dc83b0c9e571c9cc885d007602f407788d32db5255e096866109aa131432695ef01ca03dc4838e6712c125261f8892c926714e4bf789c72fe524c6af792ef273d24b6420879110f114561d38514924b273c0c598671215247e0f9925892370e9c0e6491390ba0dac05e82f10e761b34408c811293a2822484c84911ed23ee0c5931a91ef19b40fc959091e7194472b45058c0e1412478d449120d239629a89e91571238e0f394f52aad23862fe8908813b03cc04e817291bf237c17982ed23bd237e80682e7200123767f48fff05de4072468c6530d110f060d483c0919f057407d48cd802a005c0ff48cb81d6038c5c246c38d862722464c0eb125d231e073864b2afa24bc4e4861b131a4052462c6550d11230642b83e8917f11d42258e7e916f1574b5a447788ea11dc4c247d3898a258448395ee8e8f198426289610e8d0f1e2ad8a2f1bfa191cbe08a331406266c518929512ba210433185f90b2a07b450d9475078e26d4759885d078a200440684410e72030416d8939127a4b0c26384770f2a1c243e9941c826304c479248b3931e13a2458c1ed0c02112c072818b142d22be99497f291530ec443dc19f278121163c395c6902b5c8c2e194948bab0b047a444f78cc214dc23a85950c8a112c4c389af0baa26344be899b09ed204e2028803846619b408d930b0f46580c1ab87ef0c6207dc2ef85f100de1abc38082e506551fbe119811b26161e8c1ab8325065a07dca3647e586ae096412b811b080a0c923e2c2932381123e62781830a063122034c5450f221f92013cd7d004e017462a93eb0a4a08d4350848f0c16180c2fa80011a9a35dc6b38d6f17be198423a81ad10b2357caf8889300d24112247c001265a200c9b38d511a9a0fb424746a1846a4c2a247cd7f1aee359ca778d5e80bb009c6be8c5500ba123c350879fadbe177c9b746a180ba123c6a8879f16a64d44350479f881e5df2350c0011afe1a841fa889b0816450a247c05d091e0e8c3cf8d51038a145c5518a9f0c1606cc0f081dd2e8e024c0ca802f2a3e3ef23cfc0011d26227c62e820d16a635346bf8bdf1ade51040d6818b14624d8424f448f80ba123c749889f18ba08346a68d7f17be35bca2081ad118d123e02e8d511a9a4e344b18f8128823b5c6bf405d846e08c46a8851700ba2d4c1f28d4d03da4e344b289670f0e4d84af78bdf1abe06b49cf848e80bb08dc6a882311136224c3438b531afe01a428b83f51aee1a841a287ef1ab210846b3896312d211fc7c088ed30c20172350c51717be35dc6bf81ad068a0fd40ba4517874e2f7a034c82b1afd00ce79187d0804f35f4034802718ba08fc3e24027998601a46be8d51004e04b412081af07e600cc1a293dd18a90176a4385310f3e357a019c0331136)))) (q (q (ReplayFast.packedGroup 6 0x57f43c89244815b114c046824114922adc5658077155612ac34c8aed068a152453a801b0d7200a43558ac701ee03943c98609015a19f4343890915ea1df4aa140ad8886006c2228023202212e425b82c701591e4e53a8a49158e039400d802901ee2b2c22984ab0d322bb42a48a6100462b04057858d14611a665248a6114ea006c0148023137a255c56380f7158202bc072853d00fa5b12046c45314c212ac00d802900461e4c09582370d3226f44508957158e03dc04646998956008c014879302563a4c57e8077155608dc3cf8af5106a2b2c52489c114ea2bb42a494fb143a1a623c9cacb00ee2aac52484ab1382114c5308a7508022a140d481e7042224644cd89e515da1e4caa28afd158e2264940922f15821e24c2649e5949226f44ab8ac72aa22b023c9c87314ea079c2298a61035229242558acb0d721acc57687b90a9255143c884af20f61e4c56349c182020414542840183f21002255c45300ee2aac2558a851382040476c83e1049527062558a851492114c5308ae91596151c03b8aab088e16744e08af51cf6242453a8ac70cb2508c0728ad31392062cb3549c19492298457485470c822704a1089c71f02279457e8f7b13d30f8455b49e588164d0c94185f12712102c0fc843706952706223859d0f1229d4a1189c7139226546fe960f0a422b1c30c8e7b15ea41b457e87a915da1a667538aa2895729242298a6115d22b2c2a38105035229d40f3949f2845114e565869908a612ac5424335866a5022255cae914ea190c5248547020a12aa229cacb14921a645428105004600a4095807715561ae4359860b13ca114c4e086532e6a413cb5387b9110a3e9482383f3156d27063058a4914ea114c329973515da1e444e08afd1f4a2ada229ca751492006c0148453158d27965248699150a2b2c11e8ab714ea270457689bd00aa2b1a4e0c3452ffd1e4e2ba8ac08d3301dc5558699269e2ba234cc0771556378c55b81b303f2292456585470d322bf4207822b14ea0404c178aa28d332b2c524854700ee2aac6f18ab7036619b4223859d10e63bec1fa85f50c1a181c33c961315822b4c4e48af5131a39ec53a8793158d01de03b83e70d3124ce0828f328d332bd403b8acb14ea24cc576869915d222844f28a6113d24e1c9d58a49137a2b044e08ac711622b4a4f4ca61114229d4221801b005a19443298ad303462b1c0c58a3b217a2a1422582371d362b024f2c0771142199c53a8acb003600a40119833047a182c31386530a0e27a45638587150a04ac524845381ee114a34ccaf50c9e07b441d84430d3229845338aa513ca2b1c33b89c713925fbc2df8a0c954b2bd434c8a6114ce07b441d8ad30b2a17dc1a68ac715ea20ec3278ad32afa27246fe885d0eae07b4221892f01ae2a8cb9e96b514911a660f686991aaa2b4c4e48787148127065528ae9041a270411b8a84954b151c4d08aa294cf151c29f8a4913da2b0251dc5950c9e07b441d866103164e644838b7d12c2261c2628a49158e08fcaf849c195ea110c10688f30f4a08fc5308183149228ec9cc493395ea29d432781ed1596270449988f313ca2ba45638eb30e1e289c2df93292cad24ce4e08a7515ea01dc5658a610d3224cc574469983da20ec22185ff1aaa27245068ac70cae1a62499c443126527063dd8af514ea193c0f68acb0886006c22386b900521aac56985950e1e2b1c4e08ae90ca61dfc73180f50a25270657a864f15a617dc2a289c10ce5290632193d48d33355434c89c89477241c5be898692671e947358183101224ca34cc64f0886111c3c38dfd04121a6442e4a3180fa3cb2507c443088e195c7374a0d9bfa1e1c32181ed1076571c1a6885d09ca3c6421b8ebc934b196422189a48177225c05d49e993d2282e2048e96811b006c01180af088600b4014820d0346282c533808d1476112c03e8f4c9417282c5c88a0d1579282e221818b21223eec22580e5148127c60d48fe693d717744f1c4072d8d275645096a693731944b5c496f87da3e5a4abc443003611140118609136e16044f14925845a06cc507463d845a06cc9db463b87da5d32081c4430036111c01486530aea26e203bc077156e2b2c31d8ad302062ba431e8a75124a2bb42a28677138e27244e98b7d0f0e4ea4989818307da27c420f8345149124960f6863b15a62494524854713d624ba492c9ed14c2568c4e7491f87da247a081cacb156e01dc31d8ad3124a29842ca8a750c92040c4b78aec820729d40f6801b005227b479589bd14922bd45638103107608c44ab496f94ea07b43dd8e61149225bc1188f03150925be3dd8e61149229d40f6801b00524c8c56380f701ca1c3c4ab8fe115ea21044498afc924b01dc5658ab70c762b4c2fd892514e918ee221863b15d21e947358183101227d457a8a751267193c9cc891114521e8231dc63b14ea07b49c18af513ca20ec56389330a7216fcbf99499139229246fe89ed1d662bb231dca610c0a110c31d818312de19644d2c81f266925be2ff8af50c825c8c4b78a748c77181422185b70b7629d431d8659101235549138af480ef110c03b89a513aa282c32c8aed15d22b042fe979713921e1c53a86432626060ca454a2bacae542ca934a0b956e01dc4d28a0b13a9283e208960094170ee45658443088e2ba45768ac115a6151431e957d138e) (q (ReplayFast.packedGroup 6 0x58449488a31a802506a508cc3d1a16349c69485472d69283e26a80e70ece5fe2506c53d306d0afe2188d0713ea0afcc2e90dd072e442215fc2f505ee0afc86880511fb10afe17b82f5141a43047e38053008e3cfc15f90cc941b016402580511faa3f2415f8f2493eb44f48748397226124a668380cd05ca1d2435786a70602046c094831b0e5624a44f6d15b13da1f043e1915893db444c3de911093d316ec1a880cd05ca1d2435b86af0d4e101409487510602046c18d92c50946341c4949119067a2d12494cb431a6e34cc49445bb86a2033417287490d6e1abc35384052c22049c1328129005a1d44180811b06364b1412c866d03663a5c4f289450c4e18c424485f30bba223c4e0894508620764023804d0a26162c3fb83e71145128eacd843b0ff21fd433684a30bbe179410f86390e5e129c2bb83e7070616ec32e44a38cda0894318872f1062128a4f2c1b3128a1cba4e0c3b1087517ce0ee85f308624ec441849458c1a02840ed47bfa0223fbc17a902a86a31014b0892c50cda089c11486270c6218dc0fb975b0b4217bc0dc91db0d4e1abc2998265065a0d5c21a835106b206ec3df80fb00a6011c28585910e565872494cc3f1a6e2f544d08d0c8f7f10d496285ef0a6624a42c787bf168630fc69b8d2b1a6650fa494c5110b220d2622d851282a305445954297882a43ac86e90871f92430487489d70e6e1f043688929124227cc4a2876d069213542728297052a438c87396871e811efe8b491570f7e4592358c6a90d6126f69c485f1268526de3db927a80773acc01d487f88221edc094960d24f621fc37649858f6e06cc208812924f608ac2f6949292db08d42be8ed092af08ec30597068daf0ecc99746b98d721aac36b49338b0e455a484c54329c91b0e36192de91cb195434788c50c1609023cfc5dd28c91e4e07181408efb08bc05d438da66a0e342db44e983662842100d527132e263432684c50cc2112cbf58a6b040213a236bc77f1cc51ace11f95f48d330ffc41596cd28c5185e2a494be8b3b001488944b781ce40aa255c5fb09230e9c9f2931a88a7029c952444f80ea121a221c5fd2a4e26544c2443db0b63b62163c18b04050b0e386941c81ef0e644d740ad874e56fa046c5ff007901de41a97c4805b01dc22184470b3a2aac04680ad005a2a1473d8af514ea193c1618235045a2ba45308d5513921e1c6fe80f70afe10f430e885d0eae5cf428580d70cae080c0c58ad281ef02340168a85058608d45748077155608cc1168acb15da151407b42c380ee2aac0168a8526160232016ca75058e0b0c53081a9015a0234221801b088e00b40f3844f15d215f49b386532e864c8c2fa850d15a6068c56080d70316285c102909312161244acb444f858601dc5558a6107c2505c55b443d8c8629041048ad301ae283a163c2c314c2083c056808d00ee2aac53a82c707c20912163c1e70886111c2be8653047e143455b80d70dae110c1028ad32dc2080a161c07715560234056969b15d22b2c72c8ac10a7e17f453a86430ce6271c5be82c2815b023403b8aab15962b1c05682c715d2239431f84a5150a10f4560867713a624744f68aed094a2a14574863f089e0f9c57a8aa32bb203ac53a444f956e499453a443d858e2ba42fe8acb08ea02b404688e5158e01dc555866108a6213c206843d2716566c57a8ab714de06bcbf98825138e2df430b89ae887b01dc5558acb011a2b1c05682c708a610344278ae90bfa11d4245863f11ca131451c8661088610f457685892cae28ac4e389c913961e243c7878d132a26344479699089a20940848107035e26c42cb8599089e3c52229cae915fa17f431f964c858f02b4563808d00ee2aac565823b26a22a14163845315f90b1e11d82c71582182c56384430d721aacb72932d15da2bd4479877d0ec2523c5694453858e2b0411d83ff29de2bb4bc08af5140229d2163c9ed1cc1040e45085870a0d02b6565808d00ee2aac53080ad15d2040c563853914ea508c4e38b7d26162a14161d26513d1040e03b8aab07c22b1c5658077155602340568ae90a72091407bc1f9156e29845748a752846272c9b089c91bfa17fc221811b081608ac0d683a72636177c2f894f303062b4c2dd89a510122bd4537925b15f902b653a8a61158e02b455b823f01ee2bb47308ac110b22b4c4fa88d915ea60d457e40f7847e22842c38e9b041a2b0429b80f6815b2b1c3268a61088611140568aed0b0e040c56985fb03160b0c29b8ac10c1226dc25c8a9300ea0eac0e088ff0f0e1c6410184e128610b0e530810315a6062c00d802d0346161c3268443088a03dc8498ac1046a18244db84b9150a2a4c03a81e7075625b2081c587088639ac0f192ed101208d444a8a8515fa27d449a8af481ef2984221801b005a2b4c0d1818b217502b65308ac708861eec7308ac110b216bc569408d9596110c00d8445005229242298a61095629d40468ab70d322bb41a280ad02062b1c07b879301ca18247e683a71fa20edc16182c50979040e0568acb00ee2aac22984ab011a2adc5248a61003600a4011865326462b04057807d02062a1409589328207111c2ce8e7b11ee2bd442788bd15f902b60468acb00ee2aac22984ab0d322bb4221801b088e1ae42ce86b3004609040568e7b0ca623dc427810315fa1ee44528ac1015e) (ReplayFast.packedGroup 6 0xb6c40086cd127224f449f92c3098e27cc3c7876c933f08c4b5349819c4a08c46794977a766076a4bac9c9267525360d982310449250ec1e82409253158c26494c32821249e0f6870e92430fdc65c9494921308eca8a47c18f8218fa467c40b2a41227646080268d2f1eec45242dd859a055c683424d92722534c37417782ee093434b82dc90df2484c2447998dba12e237ac501119d17662eb85d88abf0a0c37a4531888a14c4016445188a2267c2af46f58dea3424bc987988fdf5d644e882e923cd1f8ebac92008fc31f8417982f705d2460a3f0c7e11fe60b9c80247e185d60bd47f147bfb012154cac0479d83063aea3c9c54f0a962e5226fc4df249a138481a44df89be139481743dd91ca091a1edc3dd07b51da677b900e8ea75fa433c474f8fc641423a4c33d0f2517361fb85cc8e6b213cbd844b38466596210bc4b3042d1cb632198268da3154ca4c46cf8c0251a234dc64b141918fe32797e2813b15e404e40b98c022422049c409017101ce04980728c6308e4c2745f38bf650c2005c743001517562fd97a4899f133c3ce45939122519a2c7ce69005913e608e8ec081a7034c3a944b3930200b2251c9db0059122655d802c884f1524a7f44258cc2590a1cdc64b2fa10dde77e95c086931914ad842bf880a2f82158c5fd2f2d0a8e054963a853721d49d3984c852f56dca80428d8c8625da145c55330310a1632682850c361864bb495ee850b193407284ed2e0a263c30e8a2510b909f61f7985084d7079cb98424f808e54ea10fc047018e1a6a10ec3892f21075e17a82f71f8d0166c2f8059049e430202cc289050e0ac2028c6572f7100c6aaf921880374b1415f827d00a210c421684250052008c3a882e50d4e1abc35b87490e9e0cb41bf801b008e250c39580591de5006e0288425005210b4172874f065a04a43a486b70d5e1a9c3f780230ea210c415f8259003600c486091d923820bd414b4031886200c4216827d21b20a0c13f91130da2405c8598f8905f2013405a89d72422122c49384e52ad5016674d84a28037006c0098425085a09f433681b31d2e27944a28631128612240eb85f280a3014420287ee80a3016415f821d02ae014413e9813085600a401182e50d4e1abc3a489e501f6087c86090dd049f0a4c870421f843e431414390c8843f00c40ab827d050609fc14082b12402402c02680b50da20be48fd848b096609ac77a9560843b016402882bf258a10d421383032c2200a417287ef06b20c0435b95f903760dcc2c990ef0b1e08741a883a922520e6c88d421da4560a04867405980a20afc13e92c5259610143f7802900460b94018804b04e21abc3a4874f00b210d41ac8301037608a42c985df0bde163c25c872b16e6000c8e9828d0522489202cc21f08761cd4357837904fa4b2c1c483490fd63bcc245828501f60de413e92cb0712093c145829b0546200402c91fd2402402c90191fb0d9a138c37a82c880b30a347a24051857e0144313865b0cae1014b0880290046089c11282e50602087435386af0d6e0dccba780590096087c51d8349843e09f439542a3a40a0a347c3429ba3e60a347be428b850e0a242ea428585160a1414f91c92156470c8e291cb0d9a0dda142cf771ede3dac1428f3a851746ec85491b5237e0a163698376843f087c142927d05420a7c7b94285843e3db48db82a3238d087e10f828505120a2c7c84285843e3dfc14891fe843f0a1c147828d1f05055e0ab821f301a0a1c147918e82af0a140ab8293053646f2142d16f22da0a848b9421f84fe0a143b4405180a21014011c2592c2200a41328023024e1302028c051057e09f496280150ea20b9420286a70d5e1d243a784f90a2614441a492cb009a087c11483010876250c3f5872c80a30afc13e92c5018e097c49b87510d4e1abc3a784050fde03d4029804700a2142c27c821f04520c0421d89430fd61caa10fc405043e0cb421a863f21c23e4c141919e8c7f18fc14082991ef118fe8bb828d1ecd13e633686390bca08921a8d663161a30742aa8c008053096400a8029019a130215fc2bf080a58441a880cd024e099418083af09f20b3402582d089f310141a880cd2c220b9435b8373080a0d44094811b060203343a89611024e099417286a70e920afc357892907ce0ebc367843b04da5d1c7ad87e1113a0b2c404959b0fd6011ca628c8b10de1efc31f84f88f7f2c946288c9101ce14f43df44f998f617fcb2d89c91bfa32ac27c87a118d121be5da8baf174a2e9c5578ba88fc309b41c746cf84da0b3438382cb009a011c03a8f5b2e8e10ec44e87eb0fc225d460286cf10de2f7a4bac9751c0635544e592951bfe23846f2497593d225d40758b5292eb3f5c4ba8fda93d350fc9ca80e512eb137c7ea486f90de1efa367cb05161a153c5fe44558d9e25d422a4929875e10ec450889d84da16ee7ad8bd0857f0d4406682e50e921014b08812704ca0c0418d85bb057e1abc353889d1d363bcc3fa489d8e5627b469e42bf8d5e1a9c450872b057d0dde40083768b770d4406682e50e921abc35384052c22049c13287510602046c09492c50b7627a421889292b36227415f87eb0e5e283c22d8a39147701443f04a0f9a0e283c5a38c431a2234ec69785532d69283e6838d13141e2cec58c8b3f142307b4bb54a0f9a0e283c5084a398d6e))) (q (q (ReplayFast.packedGroup 6 0x1544698cf680df0ec4739400f847e5c94301865119620e341ab823f2e4a19449c3800f041a32c4738860300de4cccb198169016610c4398878306261f8468392bd052a3e0c7c882931ec502ce328860300de4ccc11f963302d25c949c3800f0e62078c2b88cb11ce208342cd866708621e0c16e87e101a60f8400b80150ea2046cb3f406f847e5c94658954107164cc40cc8603016608fc0f1857111b219449c38cb12e4a2dcc35286a70f721ab4354933500ae003c2c7859b0cce20c40378117065205a419680d307b6097a059c23f03c615c446c865119625c945b986a50c061aa499a9331001e02cc25088312569003e3289387047e23642c781e30ae232c430197250b36199c1ae83af2bce0e342d7839326622dcc0cc86a9127e34ccb15835d059a003c0bd81f70f450e4e1c6882108da53da1c6d2d90719003e1c9800f10611856a74861529d524b61fe892c9cfb180404082c29cf71d9490a4e778c1608c40d981da9ad7194c9e44bb582e2011c0b748ddb05219d23e2cbb523ce2374176919c8cd300b4334959083a7181c0e9834e8e5f5bd4192452d8cb61cbcc1f86db2c350a7e18f87fa8503111c296427f853e35ac15b8281240e09fc8e6428185021f1214fd19f23260a7c1438f67056e45da6b5cd6b1f260a4c7c44d6b853235aa737c445088e14ac0164e6d96fa39a6a808cf28a5b1114296802c829b1eac016814c8397079c0d481cb0409378633096a4804b009400b80fc8ae73784850452d8ae614b2733c585280532de94c9666958732dc5614e63811e09ea730c33d3005397ea8f84c09acb00145f08e571d863d54acf4ac39586462a401c80302365d5269dcd3b241535166a28d6489d7153422584ea9cb3035c6434e57800a396472b91129cb3001487f4e5785ce434a643cc8703ae434c1798fda990f4314bcc8fcc818b011c12780c48fc31f846434e538cb216f23f7c7ef05d20bc485847ef9f820bac7e247e38fde1f8a728c3fd00d5393617382eb2365391e17382f3201135ee6bd9192990f321c72382f92131391e7f282ef1ff535966b2918c996f32dc8be82eb2339378617a82eb214d3606012801701e935ee8f182ed202d35e666989069a5f34bc8064d6981c6405a6b2d20d05de477a6b0cff723260ba48c34d5d85ee46726abc1f3278a54026a9d771064d35166a291a305ce47aa6a2c2eb2c3134ee91b82eb23d134de17790b095872b0c8ee42f5a15e42b417a909e9a670ebc1694d2fa0420bd47f54d2b866247dc17a82f3206934a66948437086a444a694d1650866485a693c7b5105e51523cfc79f27090e5e89e839721d1344e0cf81d89a2327f43e84921944e243c10147398aba39b2366ce970c4e267a31fc2390132076214ac29505320a7c8c74295a3fe0a548cd45c987ee525441388290b9220d4331864f03ce24d485189212caa24546fe89b50c7e1ce436682f709ba4bd2490c1e712412dde5bb94409a13342465a4d0d8c823acc2a895329a170fecb094d099a1e342469c4cc98762181c6644d098c820fe40f981af1882084ca809259030624545be8d350f0e37f44e382090c8220eca3a86752fe6217440485f509c64cfc6964cc9843a0e3a565c5550ec22b2a663d3f510b90ed61da919703b132fe32197312e6660bc0f28cbe998b20e4a8d885c998316d4038880903062e1265fc101290132e64e49808996308fcba14c91909e0f7a643c7e123224784176901298f7107c4b1896b102b3e04994881498d3193c2aa80e50ec22b2caf74c57997e5cc2627c33906662d12625c3f307da333a624cda324ba367261fc3ed1b4930f62d0951897c361b4c354bd58e4a49825e8cbd117aa45fc1788fea97ab0be4177900097a340848d182ed23d52f3e1d28b42976b237417882f922f92ebe2f191ce971f0ecca1a4b879bc6354442b8b8f175e07e443f8d6f1ace4cec4e993a908465ef46f1840b0be252f4093812103f221fc016884f22d621cc5c34baf9bc6354420585f1297a049c09081f910fe00b4427916b10e60e946b78d07170f4f2c5c34b8f9bc6354492e89d327522ebc1d28b8f1a0d2ebe6f18d5108465ef45c7c1810366102ca5e8129005a07e45c7819b153e54825c7d34f082a215c5c388351ee228d4994925d1ae92e1e6bf81b3081652f49a781f9109e45ac5c3830f06aa22b49414b87825200b40d983b30302547c04f826d03be0b2c6bf85dd06424d0a5c2c64f29212dce735937b26612d5694c8eba969b10c42179118968f180494a936129b612625a1cbd7074e347259fc65b0a212cee0028fdb21fe0bb48694b0d8dbe0af43954b07805a589c3dc4b058c8660841014acb8c361874bed84ec957b07b4b954abb881208cc7fe4ab990424cf2557d5db0bee17ec60f4aa790962134954962e954b488421b9128952707b4327971728e91e663cc873094fb095c12c832694cf0fe40354a3bac92559a221cc1f17fe303c2218c049473154453e8eb2941f56b45c84a0d9dda00ea4fdc64f2bde1d840728f1093e706b424f49edaf8a19ca4f4c8972bed27963db959893b707ccbb249d78dc224fc3fa49d1913260ca49fc6dd0db64cd249ec5f71c6124e62f6888c90b7190c4fd476d8bfe0e9c263c3ed2d150b6e1f6973684a7094c0f686410cbe1e1c4ae8dfd136a5cc4af783c510b62174220873d0182) (ReplayFast.packedGroup 6 0x38bc64f823f17220f9c6b88e3101c6571c4838b7d130e20f4a524de391e22b624f5cc15161638ac44c89eb25b511564838b7d08a9305660a8d6e9ae310545ee4c1599360f9c6b888d9182a51047194dd1823625b26b8cc9b07ce07b458588991d2635c4af88b9117f638c26e7cea72e2a18aa6b8c429086608fc6798b91067a483a65ec203193b4ffc0a24c8f913238ca60aca2f1bfa3a9c718429b8f220a6a5fdc83b1787193c75393c32e612c2e26a872d1c492aee1fc8cee9533554c679493d927a14b24f6c641107627b2396c045193519e664785450cf114b6a3097ca8a1345c455d4489912e2c2a1dac577042d04ee09d867682d35844a8f8228808b14b41da804502d2190c2448dcd07da14244928b91032635b44c2872d2d69142671583ed1ade38ccbcd88410a123dc252ac6432b5912260b483b50a5a01141dc8e0109120fa2529c0e306725d321c9c1ed0c863dc44bd967b146e08249d4839289133734a2983ed0912190c5678d6f1c6621044bd967b0a6a2b64a1e8b908a5b38040b48045076a14b2506d501107656d47534a078f0e37f4506452d8a5a29546e6896b07da107c715833b1add14b64f483b90cde0fa43bc88912eea51741c1838b0bba17c441781df1dde091c2bf86d708a6058429687fc876b01140b48e01140e2a6452983b495bb00149ae43b5836608bc2048229020203fcb0883e730222e44718864315a62b3c715855d0cee27244e9878711de4e640c183b51a6a0d0c0a1807500fe076c3068dee953338040b48045140e294c1f38d6f14aa289c3218e2b2f8238c252ac8051cd1294e1dc889714a606cc11784091416024c9a596110c6e20b41b9888b0636449a529c64314a62e4420383590f5229f410b85350cee5ad44e395751979294e11c8a0f876209da04ec643013a38aa503c169140e2e44719806d9082190c1fd967b00d9281e0b48045302227a6719884ba88e33ca04ec55d12f5011660b8045013a05a238ec07d090d02763b68dcc808b05a460b8d5513921e1c3218045172201b656c8d6e808b38040b48045182e35544e48787138e2df4036840703da190c04e8e688dbb540467a4455aa0233c2036ca0700d902761ab823302361f9410480d7100605bc0878567005901b660a8c1b288e2f0c321884114aa294ca2083fb105628d4b44932917f6283c2028357013901160b48e010f760d6454c87a9112e566c203888d0c4a18cc42585ed105e55ec0168c171aaa27243c38a7d042e2a9c310857f0aee27a436e871d0dbe144c03680b51ece035c7d48f991f4e571c39b804508a92b660f69730953305a460b8a07a89a38ca4a5c11b17692366420883b1c6918c6321958d178517163218675138e2df47c095012c2905a60b48c9a8b83151c41583f501f2526c3c889c714661704be54193868a5ce4ad6416982d23672088c1b301fe556a078c27f02ad035607884cd03fa044406a4169832605a42e286308f7360bc6b74771970e29ba396c55d0a8e384a310c7710c4118c63188dcc813f027c16546318cde33cc9a884a50816616c5c88101025235bcc1785471c29171670081690cde373439687b914de49943188b7d138e5fec6b785c50bfa2e44bff8def066659dc69a47b983ce190c4a58e328e5b1cb4a05863190e6190c0d7926516fa271c33b86311c5615145c897c71c291cb61f981e70c8628849328b7d138e5fec71985c30bfa2364abc8def0ef21e242b08e1528f62e441ad8a9927c234d20b4c19302d238022e2c1e70c8638c46b7826b120e1e1c5be89c92ff65fccb4785c50a8e37bcbbc821082d3378c5038cf3035e1ee40b48b910c6338ac719855d0e5a04040828e150af313243db94f128a905a63dc81af06ae08e40f386431c5638cc1f397c71c6238542a297f30e5a27244e581010f0e4a5410480d702de18c40b485791a6a01d46f7870d11c1281e6f18a0719e52a662bb96aa940f190c0f383e3129759349af893c91b3190c415964d2af217f471587890f2237bc2b08e14915f22bc513483daa3a38620c7c577031d064e3858c17107a367470085ff0cde064c46c8c9d18e25c8c4e38f811ef61c4464f48d9832606b42ff866f1aaa272c4e99361275223644a58a07074e071c211807506622a643888e2f2e5e35c254cc1f908160d2c2f88a9903f2102c1a581b703722b6456e8cb117223c5c6b84cb1823629b6adc8a6981e250ca503c66f0e2237424a5cd55138e3e047bd8dcc91b3064c3378dcf07b61c4471a4193835a17fc46c8a6914da32746388c372e460e9c1f98a07138e503c0e3936916fa00d40f781f12f16064c02f946e91b333cc6aa89c716fa49946e6483d87c2367225ac4b5039120c6b98861d1d4d0276119809d021d1ee6ac58e3286bb0fd41d385ff06b91c2e1f28d9c87b70e9c1ed4289907a0a244a58e7887b70fd42ff841d07b61cca378c0e3040510862a389a086bb0d7421083db8c2254fa149c35913d106ae9c485f129a5069e42783da83134e6c4b488ed12ce4d841a2807d05264e7c0e08145168e1c2c0d381ab03125c9a2d7c235271e161c31386910bbe1bc2250c625286d126e3b1916488db0cf4071901287b707e4336840f29a62ebc94143938276107a1c6c4150e210d767b883a727ed0a56b76950325250a4e03e849b084505ee0f6883b2ed502ce28385871722)) (q (ReplayFast.packedGroup 6 0x12ec2f684592552515223fc56108fe55a43d645978ab60622283c64f2f820f8e9e8972e863b39f4040829b920a260a036c06d1935040e11c810281d310d480940b38f060cba036c3e100d902763868e7a80db36741f380e907c60274059877d053638040369811172104ae0cd863e80db0394c04806d1392211471a40e9853638041f1864d013a02cc0f6877d11b208bcc0895f90252234c5c881010c4e27547138e291c22198c1fd84c52a2228bc51989b51336171cb7640b387ce306c04e83e3053638040598ccb01d2366411e88a10a0e161c2b78b911b2603940828fe10256414a074cd9f01d24d7c6d040e98536380407485c48167306c04e83e301660c7411e88a10a0e161c2b79553053638045c880e5108221cc331864d19d21314b0a8a2f136a03ec741431d816621cc4f48e24816702741f1829b1c020c74305823d11421a3428386250c4e15bcacd80b31c310c7618e8b911c4a0a6c70080e53012271c4e48b7d0f0e571c36e431d813a0f8c11c810301d227a471440e987c608e4507809d9c5636741f3829b1c02165c5c880e9063a0a6c70083e30b320272366c4050d9916663058873036619b477d8b7715aa0ec4ab944b59e22082a04ece011722027425a431d953207b4712831d14a9165e074981107c513f66bc95c681d303a41f184fd18ba165c6cd8cf1288e388a2cbc3e309fa3174074829b1c0219342cb8ccb1b321544131459787c613f4074859718ba212c6774597aaa603a227ece2b09fa367c0748ccb18364d7a27ec0e9053638045bb8e30896b2ddc71340e987ce38c425a8c1b1b3a0f8c14d8e0101d22e4427e8cf11c5e01544e888991c26162631284ec89fb03a414d8e01157a2e42276c407268903a61f1823d053610e40748e2f113213b2074c0e90ae2323c04140e981d23802276c23d020f0d5c20389c081d33acc5128a03144e264450e89950ec220ec32684fd19ee2b5c56d8e191be61314387853b2a4e52d4276844d0b2e16643c6878f020e0424074947c89fb0d5c11e89d11132101c31280830876222c29a83af0f1210943e68de70e1a34c225ac29b096a2e4427e8e271c5a33d449e8d9e89fb2e447008c1b09fa36646cd855113f513f607295c70f0e272455e98091c4512d614d8e010c9a0f8c11c8357096a1f0c27e8df11c4e367c2a5858889fb0f8c11c8357053612d43e1811f183638046ce864d09fa38aa3e1c0a72b7913f641d84fd080e1edc19582d51d662874513895b26520f1455d8eff1bdd13f67148df32ea63aca25ace01096a38447098d931a1a385a25ace010c9a12d427e8e271b3e162633b89c716fa1b7227ecc1b1c0213f405385891b32366cc0f80eb1a8d162625a83570472193471584c50ec23acc3878a1d144e171c4ca8991266d13f670084b506ae08e460d858909fa36646cd8d8b0bfa1d84515910f22a252ac3e1914e89fb380425a864d107613f47118ded0bfa3afc1a644fd8ec21c3c3c18f1a896b14e429d8e2287c70f8c64d412b818658e409544018ad21a421f1c3e107ce100414d83e3046e2f6c4508e9b096a30646f88c9f09fa4e3a25ac3e317b6100411b8e9b11420a6c6b684b517ce327c6c544b5880208dc74d88a10536380425a829b193e37ba6b6c23711424e3c2c386270d22177cb7b4c9f9c022e44072807d1fc25c847ac4bdb88020f8c7188a991b3a0a6c7008b771c552a667498e3287c7306c1f18e3115324d7c66543e38536380420083e3193e2e445ed829b1c02327c5c880e507c610046b686c91b4233dcad495c69adb0a6c7008c9f172235b466580551b2535b607295c71cda241a64fc40107c6228460d829b1c0208fc2c395f522ae38cc3648c9f1c2e14dc6f84c9f8d9211546c585371b25115641d976b1add0f8e200829b1c020f8c44c8c9f1722367471880e5157a1154ae34c9f88020a6c11f8e311c021e0c75791649837079c0f68cca97b738d467a86c900aa385a585c11f258a0caa1f1cda11c6a38bc1f18cf6907b1d842aa82848c6337f43c397be88030f8420045c58d262e42200c40107ce38c2201c1ed2e7d100664d8d9d0802389414d8e01155e1b445c88403112e171460b823306c620ec0f6865f1c02192c6aa89c90f0e37f4ae3885d01ae138c27284dd136a3afc75e842b0b0a200c2354403955e28e471544019936389455784010536380420181ed1b39100e6ce86d108062e443188233096b2f6c9118a1d1f02510405d8c1a880720ec32f864b082a3554bb589c713921e1c6fe95c710ba13744b08bdd1d99100614d8e010802367441d8a392ed635b2200c61d03da366c2a887610ea50f8eb788eb286bf0d7c28784b509750a6e41e83e3193e2c2c201883d16824c8c3298fa51c6238ac7198cf31bde20d49b784010bbe040441593670d162e442b1829b1c29327e41e83e319362c2c201883d0ca63e9460a8e3088070f9c64d8b0b046e100c67946158c0211d43c8882b0c29100e585823d107a38c460b81e7080630565008e32880706a411f8b910806213c44c8889250217744128def1d32180451d8e14907b20f46ce49eb8f22373a41ecc15161620f4305823d2e6a38aa41ecb0b182a20f45a08e2a930f038c7f0483d993620f4585823f172208dc4f583e71ae2038c4c395c71c61261e4838f8119a6585241ec9eb18362c2c11b8cf7182a) (ReplayFast.packedGroup 6 0x10541db8bcf0e860fb489445bb882a0ab412585bb111b0954136888188221b7cb08802d1cbd16ee20a82ad04961b7c2dd474397da02b46d146df882226dc09485f1045116ee2088415055a092c36f87c30be2089431b888b115a21a436f82ad005a168620a824b0f8617c41128637111622b407f8229105e26f433585a314fa05a44a185a11aca321c353831301ae16ec4b783a30f0e25944e4938d18911c0e43488ac84b717742ef825a8dbf1edc20a82ad0496104436f81210df20c6c0d587030db219243d78743082a092c4a1874f01ea00644348b068e8710544568b0715ca297c5758a45074e5ff2381c415055a092c36f81210f5e16840d5c1ab0ddb0f9445646df882a0ab412584111db2089c114863703ee17c444488ad10d21ebc2d0c2e51cae250a156c415055a168436f92f70e5620bc44645a182360ab420a85a30b421b6c1db8411065a1f0c37f96e70e0609844c146db8e864d0a2d0c2ad25ee1a9c74f86db0f9e10541db8bcf1286168456146db855a4bdc3538e9f082a22b44408415038a104433583b7179e2b0c15a886b12910ad620a8884855b1b6c4fd86ed023a0ab44fd86ed0db6047495795fd056927ee2d18aaf15ca297c0c5803d24b9223620887c3911a1f0c44746ed82361bb24f4c40f25051bb601686db056a0ab6156832d88220cb215ac6db056a10444ea42b5882a22b436d84111086168c5578649111e49ac376882d03ca07e40fb83732c560cb415a8867071e060cbb7820702da242c3c3853526c22724abe931b183d2756446888b0be261124e8c41106551b6e3db86da938307346d1496f8c9225ba3e7d4d30e87103c2f894bc8db71b6c12b82590822046c19246db8df21f3c36d86d90e86104458346db8f9e1b6a1efc40f03f20f7a4c1d683071d25be101958903162fb236dc6f9082a10443d7811b160e49ac35486df0db622144b785a1882216841f4834b0be24b824b7c5a3064a0ad41b9838f2ede2552442c3e50e211f3e20a88ad10d21054456802d07ca1054456886b110222143c487070cd61ebc08d894924d60c9415a8279055a25544a18a6901ae2b0c3e781ed074e2fb23e7c5a3155e19244a18d45158630fc20b8209121a1e1c50189c90f9e19d43b28e0292ab1f844a149498b4230f42f2834a9287145c6ba896f1a9924f66ba95bf17bd096e4448637044900ae12d8019005609540d1838e92631edc01692a8920b10440b448f58c4e088a46cd3c30c51234e1f981af25b900ee41d81ed083e258c4b2895b0f0e37f41e297c10075212e0d783f3109523461a284908f9b062c2fd864926361cb447f87570e32143c22485f28e5b062c2fd8649263623fc3c38dfd198d033e32e80ce8d3315f446840ad835a02b22e2c3a730d10abe03e8543028502de10d806d055e171434c96e5182e36741d383ed016e124c6798e691c6224545be883b0f0e258c6ab95c708320ba46b740b7912a0e9c0d696e51b3a07b4a1b80b70c4a1774b5c938f25b637bc5c889311c011a662e2821b0f7601b43968c1715a22b346798e3303520fdcaab891d146e172471883e519e638cc1fb81a92aae2df44b1869906620d5420c83ab1a691a666ce8e33108233cc1fb81a92aae24544ae81e7078a0b5448b895508260e9c1d08a9b0d311cb67198c170b8a0abc10d872d0d422e443e68f2b1ade37bc19c83f502fd1f3660b85c5117a38c2396cc170b8a22ec6ce42af8b8a0abc60b8e2507b638ca157c2af0436514c0368711182e1714712876d1b390abe2e28c171c4a505c679421b9c56069e0d3872d0c1619bc0368dcd11a633cc4c0934f1b3a07b43e68e3310820fc446c8b91068a0abc20f879112ca38543c38ea9043523660d9969b0a4a046c7008e15044653bc31394191bdd1f360368dcd034e1cb44698cf3269e367433789810c162b4c5678925082226149968b9111062534c038e151c620d141d186270202152455e84230d1638044b4857511da1f346f7814300fe34d2469cdcd24ca2df44b183f311a5212e1a292dc8e5b01b46e681a71c4a1cb432185510cee271c5be926519e6274c9d4884b1c660fd4469d79b1add212e0d986430aa219dc4e993a913921e1c4928b91108b32fc6b747cd8462182c4a686270d1614d4c03810112d223b40a180750f992046052823b0c161f361d995088c7707b431d47c3908622b23c6c40f08791c2eb6d88f53095069e0d38e2a88bf250cae541a7834e305a10dd5ef1c01069e10d85c5034e1f0c3858ad3159e0e9c9c6878d12ca38cc3c388431126104422f93b08f87171467987ad874e1daa3c6c3f1108210744b18f81129221e470a87890a4a04a42978b910146380222fc8430caa215c40e88710ef6009c2018e00843738ac60b85c5074e38946aa89d327525cbc6b740a383da5c3a04bc84325c210449d885f10bda222c3928baf0436025c50c80a308be12f2283c1292561069e2e28e311c56305c28381a68e7708d49c485df26cd141e60b83a70ed633cc05e8d9d0d422e449cd89650f0e37f436e8d6e817b193c0f6883b07da141c9c6896312ca256c3c38dfd14360f14ae3947510ba0dac39d80bd0eba20420d3c06d074e38c43b58cf3117a38cc4568e250e5a1db426a8d9d0cba069a2ccc6090aea166236ec64f106118fe20685710f6e3b3c2f695388b8b01b46e64599897e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5484080819b035617740fb80cf0bba17dc324867513a623bc9d4803d08460e8c0ef807501420c540a1813d0f7e37a418380e31abd0c561d28b44861338ec4928b9508224e2c71b83451aea038c31d83e51b450b5e2ee81f684e7192413885f70cea27244e9878727520fb46ca8d4d0a8e32fa138c3ed1b45027e04f806282830fb45af409f813e00f40d9840f297a040442781f922d63b240c088570cd610542d1898514de0484093802d0bba178c017819b03ee033c138827301c60504183865d0c72134c16b837503be01d409e88e911da18c44e6925d1c050c1e29a882d0bda177401687a91a4e213c31084cb275e1194a6281df09720e8c211896b2652497470d85431be905060718141305e23b469c896905a30e942114273970e35d2138cb95168a17dcb9183a527b507de0cd8b8e819f313cbde8b52813f00f442b8415115a06cc20794bd13d20c842d1866b03f2213ca6885e3019e103ca68882d13d2213c0fc916b036652f47648181082a26141878121024e0c6c498802d005e0f7c232827103360dd41be809f1a3600c204bc18b0c92273c10381e7199d00f601e841503ee025c13982d10926309a168c41510ae0fa401e96e5012d09ce01e86c9181e198444a86490b2a1ea4b7284112d8e50dc5f689d50bba20cc0f6811b25b62c443e98c04812f07dc611827317da025c5e4926516fa258c1f682bc812f07dc1398bed07da308c52f8a61007a19ac20a841105a2309c421865511263b5c970888b276208d42ee85e30f5e1edcb3e88c510e21bd461e86e50ef62f7c46f858d012e0d92168c1ed0c9216541688b1107da07b43248a5317bd0b462928dd1181e1c3c602427383ee308c01e8273058b2f249328b7d12c60fcc15ed79b17bd09ce61183e5184e07e4350887f16222f7c60783450a92088447489ff0e9217ac08087890db508863c38dfd0db907de01e822103ee5b9413941f7835a312c03581f684e70884b048cfd031617ec98d936112ce58241d3972f1985088601e822104e6225420896c7286e177431292db2d7207360c585fb035a0e9c98d81cd11fe363c6c687191d7509ce01e96e504431044110803d04e60244bbe8235031617ec0d683a7039a36944688b5e84e71044110803d031617ec0d683a70e5a17140e68c3f11a21d845af8dd11b1d08861f2827304410ace2b1941084e70cc40c584aa8443103c427818b0bf600f435082730442585c1ef837506f642e48598417216d09ce71f88d11739088601e86a1031617ec0d683a726361cb415688ff26c21e1c4b38203084613941108e07068a2e02110c72d031617ec98d88ff0f0e080c1d3936112ce108c17b80d70c92081c30d88fd132a07e443f840f0f9a14d434389bd2c3e1e2408085211acd07de48d8cce81230e9c139403d807a02445e483f303ed00f6048818b0b462abc01e822084e709cc6d540918566168c5578649183e19d44e993a9139237f43c38091082a514c3888c2717da25bc41d885d07da107c17b89428567024420a81f528a61c420fac1ad074e56fc4e04091812208844e993a903ea0cc4159842283eb105404881f718960fac37681f485670e9cbff8bc88443497460f960919f507de2d18aaf03ee062c0d683a725d656fc67d41f7983e608c5e441f5882a09140fb91350702446484e81f50676062c61141f7a232105c8a141f599862f7c0d4893c83570f945374091856a10543a182b3179e10440488353049606ac180830303ea08a20d5c415056a1d0c1598bcf01220d4c125888d0822250c1d181ab03ee1f0c2f8834b045218dc183888b059e1c0c0628b3a83ef0ad420a874305662f3c048894306a6092c002841106120c3c11482270be218dc4448703072d024620a82b50e860acc5e783a303560244125888d059a088418a81f68443105415a874305662f3c048824b111a1b7c01684110f8616842f88703069618dc44541f7856a1d0c15983a3082a02441258bcf03560b3416982571102011c3a789428123104420a82b50e860acc5e783a30356046c9358221012209b415e87c3065a17c413c834b03ee099215ec221056a10543a182b3179e06ac1d18091258a09bc12c84110cd61e243da87af0f6e0c544988b0705ca00b4168859f115a07dc05483a72996110a048c2590236104416682d301220c5404d87c3110217c40b1853128e1088608d8411082a0ad43a182b3179e0c944e882570e021ebc3db802d044209bc9548b07115a205c1bc88068443046c4e887b7005a105415a874305662f3c208832504f2095c93583a303560b4c04d962b110228640aa929f0c66088438189548567168c5578273098e307a156c64927be251c2f9426182c2053cb0f41f58be21f0a0d5c66b082a168c20881ab0d620ab43e183b7179e17742f885e3105e1bf41a5872b09ea098431b81f503f207dc353888b06e622b41c781c52ede0b943e242ad83561ac420882ad082a3a7c37c8303061e2c34935888505660edc5e7874306e65a42159c415110a092c0ad8415076e2f3c3e2894283571044156866b082a0b141a982bd049658440d589bd0f86250c2f885e3105a08a411283730602189c31b888b07d21c0c4338b3b16ea0e3a0d5c411082a0ab41a9824b058a0acc181830f0356089c11489430c6e17c400288890e0627d2156c415055a092c2dd84110356) (q (ReplayFast.packedGroup 6 0x1b746d181ed14a635d236ec4e5172a1cac0569801067235d20bcc27502f1139605683f5105619242728c1f0e861b746d188412aa6510479a8cfb145e0e8c1d2822d0f0e34e4bae82068e870fd44158ae515d2079430e81e703da3cd467d8da3074a08b40d994b7030234e47ce955a8dbb1b74395c3e51c751b7605683f509ca307c5728ae90c923dec50082ad26b628bc67d8d3907461e1c11681b32a2a5d1c7ce9862815b00f40568dad07da07b436e8b9f0c92294c6bf40ad807a02b461486dd173e38f492e89c716fa499468186f52cca38840808547305e35fa36ec03d1c7a1b746d6803d04ea30a41f6864924ba247c7cb89c91a060e8c1d28787045a350cbae93128dbb00f471e80ad1852497401e89c716fa49942528d02815b00f40568e3c89bb571c26e97e2888f03941b4414d829a111cad2802c8da728bc7bd41cf8366060c0ca81cf0e8514c602687e70a2510fe1fa974d0e56107a1cfc3a527b10da65aa8202855b20d436e41798cc617ec2ca8369035a14c41d3882b07ea0ab447e88ff26c226bc21f86d312a63e0438c83a1073e05e41ce47bf9012586a3dac5df08851ebe06b973c8ef74b5428746f7823a39d22f5c5eb2d2905e637b81788ee7327456c405d825a079c1fb805c84031e4410045eb8c5a241c485895b1f02269c1e285eb07851d0e103951f03ca088a3a0c65312510176529805c8e7b15243c880f91a211c5694296fc8df3158ca43436d8c921be20bcc8010bf6198c32485950e2a203c41f8a0910fa4c4439e836d02f226ea290c6630b2a06b42fd882b0a6223f44d783f5074e254c1d086f706d20e7440088ff0e323e0432485211ee11cb61fa805d083e294c395c9630c3a4db2378c6f100b91bf607189211d4d1be6316948d0ba91bd609496648ddb0fc40c946dd874a3972358d44b24b917ae3a088010b7717ec324887710521c5201dc8350c92273c1f88907122200ec7c08a290f8221e22d8c8f91d75168699285b08a6317ec47d43e387c63a9a290c83f0e2913d67c0878727ea3dc2272c18b0bf61712221c1f908160d2a1b3c7272e210bee1f6819284bb225496d414386f21f8204fc7a727ad00f604f8443007a179c11884e51126182c462853510ae19240a1825d06ce0bec3248cfd199e33943648f2b03da0394af78ceb19c22434262844b11650d9e462853525b63a6467e8e1d2e9235da12ec03d0bce08ec1188595166e2e5c3329265035e1b24795945d122e2e2c5bd88250bf259120a1c09f007a110c2f3823109ca312c42b860b0c920d9c0a1825d05f749941dd89151b1e1e1c56c802684bb195444988570c92333c67281ed01ca57bc486898f004e1d94ae784eb098a3384b7e8cea82871eec421866b0caa022444988c50a6a215c94087dd004e09cc071884302860d143dd8a81199e07b456c8c57121a0e8c1d288ed128232d40a28075276213d49f387570ee60bec9d7825d28ca0c3416944f5871253dc18282ce86cf027c01e84430bce08c42728c4b108619ac32a80890476215c3058649166e2d7c0f39265035e245448b89190f0e25744cd820906ce1dbc01343678cca291444988c50a6a210c2ca814325023a645bd8b8b0bf211d44d8882528ca1e24498967d0a3a201c30c836689cb0f9422144d3874a1daa263c4750e1a537c4b34111846224944c288d5082200b444a98072c222bac5cb8127098e044478f44c78462182c208894d0c4e1a2c29a98070202261401688811106066c1d18e77084601d4b64896889571d943b18e0a8887027c20a844308cb5b941f44443813e00f432484430442312c23281e708e21dac469818307460e941a08909095511966678cc31a0233f40f68a53067600ea110c4650442079c1f988d30957124c6bb8a53172d124e19d834516a508862328cc31a0233f459b822106761d8c071896511d227fc20f83971e2e0e442498ce518d215547884493966e1034427860b0cd6194c24987d1028a1e2403a94550be2178ca8681df16ea0decb7590188927156c2a48ce12f6633aa232d69b047618fc0af81e708e21dac4698183074a3b741a0c3411a79057e3c18cc31a0233f46728ceb0ec60cec075853b22263f6c0af9150888710549a783e8871f112c67041ab8bba17c436b4143903a1dec9f3409f813e00f420a86490286091c18485f70cea271c4e489d316fa1e1c9d48307071e060c1cb8eef0356312cb999265166d06ae20a81aa872f0e8c1d980cf08450e3e93c967504050c2667d8d75172a09ce1f981e714a5050e04f803d0c92050c2fb8675138e27244e98b7d0f0e37f49d4830704e6312c4fc979b24ca333c67e830908065e0c6724309999e340441d958905ee2172183d265198509ce1f281811bfa1e1c20a8a6f0bba17c41399265198632d419982d084e702941a986d703ee060c9fa927904062a045428cc31a02035c07581171d4e33940b6857f19f9050e5728ae919f635d40f383f324ca06bc48a92dd0f0e37f4199833b2e7e082469c8e371c06035c17b80a50f525e0c2bf8e3b10ba20ec6d1818128aa36dc2ee85f103ed02862a980e5125d027e324803d013e0c242fb867513a64ea42088985124a06cc050814304e65ccc6be938b032635da0a1cb9d02822d4c9c5979b172d0286324803d013e0c244c2802d082224940d98415109e06040fc94bd22d6) (ReplayFast.packedGroup 6 0x246671b84911c75242660f8415110a23ee71e88bd0e5523e608d841106a6089c31397e491ab08ecb54417f868a05fa468d4cd2a4d22ce4598b908277190c0f39265122a1e1c1048b7d138e04ecbff48b38d260112446c537296921f63b380eb2ed6577c30d96ee8b77190c2dd419d833a014243bc33b3001219e3138625081a45ac1b888519262515241fc5fd2ff520463c19164901f038c65e47d390125352369cfed0da51f46b8982028f83156c9be475f8342066472f428987ea0a2420f46c183f2102c360470b87da20ec0f6864f068a18ec529841f01b203844b1896512b61e1c6fe8a1b078a4e64385885c8d8345aca9044f590a21b020cbc197033a547a1d0c0e515965caa1cec3f529dd0d761f88643108259ec989428992c613d44b2408d9aaa272c9b089c71f02254c2ff882b07ea0e9c0d6835d011a0e847b895d7073a071c0c282888e87189c0f293ba8e7f060c396c3f5074e5e1437846fb81d62484b8146f19e6a10742e985c327e116ee2a8867713921e1c4c68dfd0b751bae31889652e5d17ae4ad89c9140e0f122ddcf0d10121d8442e93f927ea112498242d18c620ccc4b282d08b630ccc318978c8503195c08d80d508160d6c14094bd24d606e42d8802f266632c22d8c25704b20c92046c08d1aa914861f685c4892300ec1d380bc87571d143bf4395a7960142175c6490b6109d622487d284e7241c20140ad8b0e020a048cb1126162f2202ec55b028900ee3248091015a00ec139827500b90b0eaa98daa84eb09cc5008091812209cc056803b0c920776096802706721cb2048c063015a02449a781dd0e8508064c9814483bb02b4048934f007609ccc0081798672330a0b7c12d004e1bc4a129732812305bc01d8857025a09cc0568649012200f4396416f807609cc0488c27300200f619c8bde807700ec01e816f04e6554c5008b5f07ca2e720b7c27302f205bc3b59553074a343a0e7c76b14020e946a041cd96fa0c1a0bcc16f04e61dac50083a507ca35020b7c0ad0476192476e818308e1025e1d980a52a1100f6056803b0c1609cc324816f007a2cdc5228a4916be06cc11888412882397451783a3062a1e1ca8481dd2e8e073a01ec0ad0c1608ec01e80970b0e5e04345943b1a01025e01e80ad04765a6c3058273012e333c6728cfd1a02210432a94190d16338429a8571040233aa04bc0ad0b1e08ecb4d860b04e6204429284e90df60fac3139419012e21046d28d8f1b2a53bc6c640979cba0e8c1d28a911ce500f6056823b2d36182c139803d0c9220d404b85870d16189c37d81f519ca5dac661409790ae08ec20a88a5012e50ecc1d416f815a00ec3058273269e2cdcb4d823b19ca05bc68086552f0250643458cfd07ea33842b894ef19d505be056934f2d36339413988351ee228bc3188cc2812f215cb4d8ce5082a33f4452875f07a633aa01dc03b04e60fdc03580972aa62fb2060c3f703ce20d4bee409784e60fdc0358a010f81024645e81788077073401d8273015a161c1ad82c301222fb45e4811b046a05bc06b944126e625ba048c7bb04e6192404883db14fe2a0c66781f5012e2104b4a862d120e242c3c3891112b63e044d3896514520f141e18879083e107439f80c110020eac2dd92e505d65f8a048c0ad04e64fac45e8090807700ec0e6cb11148e290c13a8272807709cc05682c30076215c32a81cd07b62f2453f8a83199e07d404b88410bd507361398663015a1654292981d039a2fb4607882b17fe0fd4a2081ed10823cd42fc8475145e28d44c4895d072a0f0a0e6c17904e500ee13981cd1792333c67e803b1a01073601e8415114a02b43248595046a1494c2095f1039a2fb46138c23181e249c60242c384e602b43508bc914fe2a0c13ac8bd0a4109ce01e82751a060b0c5cf864904e635fa161c03d04ea340cb048c29015a08ec01e864908e21dac0c183a3074a54546a14275815a00f432485a30b2a12446d681ed0fa22e7c13a8c290c1608c41618e412e6a51647068e452bde039441d89070fce38842b79145250e37ea161c0ad007a09d461482310c1606cc3e88b9f092236b40f68af915fa1924375896512ce1e1c94a93132bde060c7068e7703ba194c754932300ea0ecc3458e211bf6350c29a85f905851f9e33095308fa7130c2854275807a124413a8dac8fa300f42488dad03da2be457e80ad0c92165411a85251c42198413a8c290c165a6c7398e0d074613149c6896312ca25843c3883b27ea39140c186551cee50a43454491807a1f445cf80ad269e30a42fd818b007a124419c8d7e8fa31a8405647cd9afa038c5ce44e5998660145ef43db87e20fdc66741f583ce07b466740ad815a13940fa83db0f9907d60fa84e5015a49744e38f810bee19241fa944113f22d7c19c8d4c87b71394056925d13921e1c4e38f81132a17dc1fa961307b63dc47cb861927ea0e940c187c103661bd4b32810107ca350470f97bb2d3237e20fac4e5015a49744e38f810bee07d46239441199e07d427280ad0f9b17dc1fa8c472c261d0e1f28d0083eb1394056925d138e3e043e681f5288249744e48787138e3e043248aa915562fb41fa8f71045a3e5c30e83a50e86343a3e6c4e5015a17dc1fa961307b612943e0c3e5184d1d0e05297471dba060c0ca97aa8dbb112c80744e589ca2e5405683f50c92))) (q (ReplayFast.packedGroup 6 0x9c2196c08d15f10ad609083952a3d09c66aa827113910a5606081cd082a110c2ef83b91aaa272401d80b701220a04138c08d044737f43c38e0d2f7e35fa0e6ce3d117a38ea0cbc5531341064e1d38c26818302440608193032e105412281cd04460a520e6c22306b60732111c2710445065e0488415056a0fb40cb835508220d6c1db8bcf049644a215ac19301821054138888517d909c66aa83a727b5094e20887a9023627520c9c331018210540c983ed032e09140e6c2710529065e04880c107da1ea420a841128a60cb441d8197056a286c16a81cd13a2092c094913f1d721ba45888c0f04a625d2196c6e9184d0ad60f6883b032e0f120e6c7a913cd065e41d8643007602dc4af895b2652243c50e8d550cea19dcac493990f4221742fa84e30306202499f8c04832703040c981cd032e0a563748bc902762c420e6c19301820a5415a8339044607346aa42b587e62cda14ac193082e0fac20a824b06620304321803b016e02443d488850dbe29f45f681411b2a22046aa833f035a151c0d089c71392343c3679253132a26346c68075026604dc30280710e4e0a546c741938662030420a8193032e09141384279984e504c68042718c861ba45e484d303ce49945eb891516fa1e1c4e382090cea19dc2fe80d70a6a59445ff41978182105444286e917d9064e04883eb0326065c9c583f31a01065e15a94531b55064e20b83eb0122128c19880c103262fb462585ff1aaa1ea408d832d035a27244e5926b26c2071c03a8d4d15520cc419986311a1e363c13c8cb08327064c0cb822387e62f220cbc4150122064c1228857082e030432f803b016e17fc6aa81ad138e27244e5929d16fa4d840c181c714de01d42ee8825060e3bac19986312b5632d4b3b8ce5032e4cfc36a89b0832f33ac23a8ce08327215c1c640c1983e030460f8091082a514c71d87111b4609c40adc83b03da193c1d3803b083a258c4b2895b0f0e37f41e183c52b12244c3d0409182b600ec10d8091032638dc720819719fa3a3c9c18e3e832f056c0c98e411c6e105445580910076086c1fa81971b4a21041c98223172d065e5768aeb1c6e1294b3286f508162e5c0cb83408327064c0ad80910076086c9c185bb0076086c9c185c10eda0cec3aa476db0025ffc680475599863a3c6be45c19a065ffc19d8d7e8b7738f467d8a011c75064e04881b302b600ec10d86072706067c2e086430b76088c3aa83ed03261db2111c1b3023608b4111887b0c4e0e0c8ba476d87da2e7c4948b9c8eab36b46d586ed87ea20d43aa45bb812200ec10d860702b610540d99383033e17043368efb115607e425286f508160604b1b86430b760fd40c992350a8a2e2a2ddcaf91c8a54842dd80511c19170671e8e3b055a600469c83450dae2e52282c4111da9056e0ad80910076086c233d38307a10d06b1b8e1d0a8e48d217dcaa727610af62fe8ce082b7024420a803b04364e0c456815b057a067c2068a6f25060bec67e97ff0276134c1a081ab172d0bee416803b0436067c9c1860705f6134cbff83410356124a17dca811a0224c42dd8821267e339215ec03b0436534c4f487cf105a103c42781f922d606cc0c086f5024e24c401698651042119c282415b8076086c04893830302067c71b8e3b02b633ec48d97fe82b7193c71b8ae9109e181c0d98ec9172a0e8470180510d81024617d864302b602440fa85c11792308c5f683ef14420af22e0c2fb282e0bec048815b0eda333a17dc15b183e03063d68cfa812302440ad82fb07ca17045e48c290182309a2e0c3b91aaa271c5be9265011a340a17dc87701230bec321815b012217045e48b1118465034ad645c185f6103420a815b048a0f9445685c12285024617d840d082a056c122812d07ca22b48a185c107e602422e0cd550b8207360e689c68b8335544e993a907e60e9cb978cfc85f710540ad824519f610341f28415115a0fcc8a1415b85f6056c2e08909127a190c6148b1118461bb45f6493d85f61704490c90912331db448c4909983e23ee6d188bb1c79170620a82fb02b6092c10783b90816587c080812910ee23ec0488c291846170460748fb91f6023472048fb9aaa274c9d4808d074e4e6c5cf487791f6307a17dc41502b6221443b864312122c4461182fb17d9242620a8877110a24243b68da4921321dc6aa89d32752105444283a70eda242243bc4150076086c0ad888504961b7c2088ae51c6e2e5470d88810a920684b1b8271227105862a28c0e82b7056c0b0887707ca00ec10d881f0cb2248448c487782c2056c43b89190eda0fb46148c27184624a64208e8b288124665f6808d1b5921de0b0815b123230a46138c2326b621dc28b4919877202341d38d551c82274c9d4972f1afd05860b0803b0436207c32c815b123224863b683ed18462f7c321979b067625944fc87870bea4a3248cc2b502b636945f683a71aaa274c9d48909ae5e35320b0c2b507a1056e4848da3183e38dc20a83a707da0584208815b123644a48858353076d05861f68e3d1056210479a415b8076086c60f89091b4624641f683a71c6e2b94574866d082a104476a984312ca1e1c48d892106a6056c0b081671a720edc6ba8f8d080602043818e031bea115c28749219086207c32c859b23f20e041bf8703267a35d46a285dd23b61f0a48dc33b1ae9) (q (ReplayFast.packedGroup 6 0x1bac1f1972f170218744b28051099a1e1ca4b82070d82060c046c36f290500fe00484150d420fa200cc009082a006401f9383011900fe00c8009007e064413c8b37173a28045cf427984761a720c8c03f00320024301825d0d92255cb728b8b17022cdc5ce8b5f098a19342948fc2807f00640048415007e22540afc00905d209e45e488bd1a05006600c938300320ad400484152efe06440c1815f0f5a11c43268c0482bf2f243968d0280330ad416882bd082a0024328983b114a506411d860302be079c8ba819f10422064aa0834f03b254bc0ed8019074606944288c4b0e09057e004823b11aa057a168c2b505a109e613c87ad18510b4616282d105d20b146728bc9074e1bac66142b5856a4e0c15a84150012180c0db88570012009c162833b2efe060cbff82891a050ad600482b52d360af659b8b9709265ffa15ac2b5166e1eb458842b5801210543018699114a0c1cbe382b5058a06842a082bc860f01c41c585b485d334043d68c26858b33f43d68c22857b0af416242d1affe1dac19d8516857b105400486030d322294be382b5074e18040d68009063a1dac65a835319860cec78482ad87020ab215acceb0f5a303a0d0cbff0f5a3382028c1a100a10ab61c1933085475be4bbf429581ca19341d08da51c3a2a4c29e87d2851704a43d5856f2c6909e632781e707ee24d441a88092662060c1a3427183065dfa131c7871bfa081c4f786288447193c07596b32e7d07de5be8fc2839f15f4328859b099235acb5d81fb14d25d5c97841b98c9e1e1c6fe96f910c906de99688930d3209020c8c81f1cd65dfc0d086551126064422f955c812307d4103408d913600fa004c1b7001200ec048808d1b3a07b4459408d83724e0c0464091811a02449c181b980120f42048c09106b6190c004808d00762b4c56780451b3a06e40e78cf32ade49947198b7d0f525174a1c8891138e1dd470a87f925be16142fe8dee839f2b3c569943d124a14d44bd8e32837307b401d804508aa38c20dbc00900763894233808c82f3067ca44413ba766035cadc40cf86b61ea42068a7d105a349c251884f0cae15fc31084cb0fee24fc9d740c1898a2232004c08d0012033c43980c12706067c0db83f50b76190c0bc8e8f2c9a098c5ce85fd0aa604ec6fc41799a022cdc0bc8c7a836f033c0608009011a4e0c43985bb0c860fd404887550eda0ccc0db8e8f2c9a073c2fe81b91bf106de9c18d01196a584c0dc82bc827701c470540cf836e002406781f71a0604ec5cf41f7811a03049c180cf1c8a002468181b70c86067c0c081e715f22bf404686070122499426989151a861e1c11180a5041201442bf80d71b6d06e6053819f0c0e0ecca8982a2819f02340db80c12706002420a8d2714de10342f8882d0c8602340cf93830c0e024420a81b9048e21ec0ed83b3072e01d4067896312ca25a44b58b7d0f0e23b499483070cea19dc2fe82710aa65cc4071813d0a8e079c0808ceb2f9e33920dcc08d270602443d4819f0c0e128c36b835b14fa09e40dc81f7074a134c68085b119c909e6303845d0afe4cfc310970d0fed07de65a8d410ed649941d18b7d08a6271c69285fd2e4506e666184d31a0d06de0608e3d011a002467d84d31a724e0c71d864f033e105453781ab0611030600480910076389467980450c8649945be89c709aa237433b98090bfa14e45c88def274a3852004c08d036e03040dc84a50c860604b328873011a181c0d980091df64e0c0fb843f30021f320fbc1b3019e07dca8f8a4506722a7a0dcc0c1011a06cc01d8045094a2e442a998091392274c3c393a9108906de060808d030200ec0dc81b71c662bf457c86072706067c72281cd173e00ec71986431afe5ccc19c896513f2088c2fe97de839b06cc1168f9d12ed06de0468ec9081e06cca5e8101039a06da138cb9d16f618c40388b80839b103c0fc884f22d60f9404681b3297a3b240c0841514de07346be8b8716a506e6060808d036600ec1f59679297a04040dc8e33173e067c6bf803b1c660ce4c17981b0ab25f7c70641b9811a0facb3c81b3297a04040db81f9109e45ac1f28181037207360468607020206cc4c28121024e00b401782b503ee1dbc62781cd04e2108a0e6c969039a23b470f8b9d27de382a138c315074a0a2c69641cd92ca25ac318932917024cec6ff41b9811a0facb3c84151afa1dc45a941b780762e4402285530f710306046803b1c4a4e0c71d819f0c0e2b9457481f9036606044678d7503ee014469c82d11c05023606081b7011a307c5e48c290c863a3c1fb956f04f20f945f6408d811a06dc04887bb039a0f6c0dc98051aaa333c4e9970127525ccc27241b9837202361dc81cd011a07340db80910f762b9c5718cfb03520fdcaab891d146e172439541cd836e030468194171c7906de06081b7183e30a40e6864317da0fc4420967b2b120d740c181ed007602dc1e88659103e4cf42fa867513f2271c4ad83c505d22f7a0e6c1b7018230a420a84430816177c2f7882b07ca030461483f5183e024420a8c27114e0ab49c8914317ae17f412582a317fd06de06081b7124106e606088fa836f0f9406081cd12320ee406081cd0122105422185ef065a05340db808d1c89053635586bd029906de06081cd082a110c0db81b90bbe102c01d80b7052a10f41dc832d056a) (ReplayFast.packedGroup 6 0x155456584b4869f1014af481292c810d1e0048bf6868337543b08dbe867f06ac537432f83f2233a196c375290507460e897cc862b20d475343098c92193470042e9913615bc47242d188925b8a162c18b05d50af6118860b05790b0e3b188d902dd0af63299735114a267a15ac8f5133d0a561b287e0851710dcc2e4097845a025a144c36106cd09ae42984ca84bb10b45a6424f882a2f3a0a4c1492a7508761c3821c829b11140a64223909e0f7a095c3b102550886449879e828f051c12741fd8c9217ca0fbc06d18e10676303819c83bf15ac26741dd812e49ca0dbc553118d0686220847683331524257419389aa0cba0c8c64b2d6506263258f1082ff1b2c256417d80ea3e6a0bcc543078105be327826a826708fc21c4131ab8a452c099813082b745d41c1887a824f04145c441118a86000a064c767044502f6064863703f2073c12040a383fa13349c0403b80ea21442f8838303bd006649f95ec801300ec0048019043602dc30580a31c6202f4a2c40a3803200ec00480a31c0202dc10d81271b3a07b40888b91077657bc67989071f023dec46b8e32824f006401d80090146380405b811117220eec9a78cf28223006401d80bd0012028c70080b70c16086cb838e331ef620d45178dfd2e0635ba05ec019007600240518e01016e19bc4c0823b07762e42051c0b70c16086c337879704ba5cd47188c15130100fe20882fa807b10443d486e72daa275200cc0a3007e00f442b8019001202f4bbf818302dd028e088803f007a00649c180090c064cb44498843025a10544d28241286e14145548a5f158a2bac1d380a2822300f49c18019007a00fc08880090c061e5c09383450579049e01f8019007a0444004881f2efe16d40c18289056a36b2088c0092706180c4498e99005a4a043cb8415036e14145548a5f15d62afc069c3ed02fd00fe1f2803d8032002401f803d01a6049c7058dab0c9a039431d9589068a241c3c38f8112ca51049c68e450222064a093c03d007e00243288603082a049c0ad81b30462267c79e81e3114a16040bc415b824e034c0be412781a600f401f80190012049c4798651133e225411881b31e7a261448282951589049e0048019007a034c01f86510822062495d88950f5200b44ea8121024e06445548a5f07da056a0c8d3cb0dcd06263278191074206220c8cc051c0e12446c740d3807a00fc00c800901a606447228e0b0c9a07720c8c009007e00f4069934f003206446028c2901ca20d47bd81b9145d0646004803f081600f4069934f003206640c8828b117a3834710853d050a1d9c6bf41998c9e0d141d098011c19034e0fc86510b36199c427887f0c72034c1ef808d86f60df4998403d807a00fc00c80090ca2180c01d8415011a06f40d988f30462267c0ce9735114a24145548af30e162baa046c03d011a05f40c98dab26b239120bec00902fa30a43698bec82fb02f445e815b1b59023601e80190012180c12e808d184e36ac71f81ad07da0d140be83071bf1023604681899846369461f815a811b006401d8345011a1c2c5f6408d803200241d381ad084625944b38fed26c24e7c6608d8c80e32084a6e403d807e0064004934f011a00f47228c270e6618440ee403d801200fc046934f003206240c88071300222f401e40718f8e00242bd934f003219443018c291c420e9c0cc807108ae16d40c18809170a259447f839f0382350c03a9476833330a4205812d1bf601f42a18003266602bc03280672979064661188bd1c81062626a8019001200ec20a87bb068a2294c0092ed25022bdc57d8c290a6a37ec1d38188811b102c0fc8651109e23dc8b5808c82bf01f42a18144811b102c0fc86510c06166c333884f0c72014426694972a420664046403f82be00640048191007e49941dd89151c163fb46c7403f82be00fc00c80090ca234046728ccf01ca1c5c54941918032057c0c8803f001206841dd8e071c165b945008e0c8343002467e96e5044106461a297ff032234020afc1a102be00fc004860303ee097411082c505863912162d265122a00245008fed1b5907de0048cfd1c7e36940fb92648343057c01f80190012180c0d0822107e64994bff891d067228dc6bf95111af9088600486511a02340c38b89d88343002412e8e3f0c9e08820afc019068a00fc0de803b2ffe34040af870b199d057e00c83452ffe1db4681803f1a02193c3dd8221001100fe00c8009025a105412081e3007e0684106815f112a0b120d0c34505d25ffc0c8c64f0742339201fc0090af60b141a28009025a1054120932309aa00ec0d097ff14fe2a0c5e483a70b2d00660c8803f00324e0c5884019832200645cf803f00121cfcbbf401983222924522803f003200244498504832300fc9c1803f0012180c00c8235265a1944c0e84f9138627143508191057b308c72088bb1b49064605e8191056a21043998c05181e53bc5ff42b5801230a46fd860104e214820c8cd8f1b2a3634a778dac817b0fb41fa8dac807f0064004803f11e602f45ce8a45046219440d98f3d269e24145af8b9f028351047c08fc2817b0024328899f082a270c49288a4807f0064004803f173a2c4445e8b9f017a2e5cb728b5f0282056a05ec019007e2e7458888bd173e0e9c3278a49148a002432886030b36199c01d80bd16be07e4427863916a6)))) (q (q (ReplayFast.packedGroup 6 0x1f7c6a8812f001a347c5458a89151a1bbc73786670272417c8318e89092a1cdc36287671a2a1c4c81e8d170976182425f845913be19fc029848109061a8c1f492f10ffe13d209cc8a1113622543f487ed0fe21cac3dd87df1aa204bc0068b3d0e5a433c34280fb2b260fa468c810519660af420594bd143e0e5a006c6ef053a0a44152813920c6415482d87370d8a0bf482b825107020fa481c83b906ea0e0c82c9067100261bc4a8894f25e624ec00682de82730a9414e872d234e1d2c8cc8737017e0e041f490a507720dd41c182df232a09348d5412f825e04e4176817f1f6a0be483e42eda48e0be4814417f826a2db209cd061234a3fc48d6851b026a138c5b3852f16c904be3778751167a0bb439382fd0e7e1b2c097813920f20be47d94139892a04e43898faf13be0184934412f967a347c396812f20563fe439b87670abe05fc68b8105091632cc15e83968e7f1cfc82f81391f591cfe396812f1fdd0bb639f82ed05de3edc396902a8ea30a74148873f0e961cb482b82fd20a91d2e8c082fd02f91cfe39f872d1f5a0bc4831473f9fde0bc48d3472d826a146c24a8b671cb62d8a395c35b0fe21fb43ef88a10e560e241c392cb266212ec5b6837f0e5a04d4841903b1e6e41d42d58db48e5b492491482a51a391cae4508d510fe21fb43f487df0e56420483f907b20ca1cb4177829d092a41cc68a80c727da12ea395c89b11421f7c3f487ed0fe235445b68e6f0e5604d48a9924b2352492434280fb05de0a741f48f5d1b02004c8f782e1005e1f5c0298f9f1a291cae3958b3d1c960bf439f91f1200e0be48c2473f8e7e0bbc14e82ed20611cfe8d882f11fe91cb683f907b1f72419409c829d16791cae09a812f20591c9e3939003026a3ec2393c12f027241ba357c6a50d5d1c5e2ee89d68e1f2dec3c98b808d5f1abc3c2470b9baa1be60048ca486331edc016825906311bce6e980091941007600e94ce8027004c00e80f48dd72c9c0048b6a8ba317446aa46e980122ec236bc6272a511b56ac3875111150c6618c82fa8da71be42ed8e988c5f178c3178886856b08c415a4397872e2f32367c7bd1fb913de2fc84f68d8310443d489d48d7b21041b341bb846a046c20881ba8d6f5e9c63c46ab8c4e189420894e3111110063048400856b06cc15a46a9b0a6326234eca1d24450e3e672838f19e519de6528791192919bebc78c5b07fa31e231dcb1f020a31ba310cc65192a18560f9870e8c2307cc425460f98ca3accada92e88c0b192cbf145f39f024eb4a208c2e8ba7173c6298c890ece329a2e7c5cf004e1d9464645cf8ec655922e4c50d05cd00a601180290036004c13686af04f516c6ae8838707121e0c2d880d71d2a17242658783031610fc5e58bef07fa48e42d592308b931e0c2658309031610fcbf18a27121e17222d8c7830b621e0c0c5843f180a03ac81985ab204917260fa82088b8320d40fa85c10416244451495df1d4e381a2e0c0eb19ca363c70383fd0ec6483417991a28b6316c484b82f7211516ee00783e1070e16ec0959807004652b43f045bbac22068c02788028b6b038c0758b828b633eec7ea85ab1fbd165e1c483872f3d161632488352fc628745138f81121e082c0c58c0f25a2308a23bc8350c92165460781f517fe308c3c8854108ed11be962850b0a22014c23786a704bd15ce30585731d5200b227dc4fb1cd515ce30588831d523ada2b5cb1117da2f2407184fc8a530cf41fe828a8a431e9427dc4fb03c5145e35486b70efd1436b0883e707c200a435b8a30805300a417244f98a264b145f044e5801219343278dc0873f00246df8dd51b7221646e342f58cc600246c38841288207b4517818b0c921e1ca02839e85cf15cc17a82e71a6d134e11d80a70b065d7a267cdd507fe36fc6dc94ef1b8d132e0029096896b060c5ef8d4d2d3607b41758d5e893b21046f08a2f12590f360f680010c0206f4013818300fa4e644859295093a0f3403688b11abd0f3632883cc893b242c94a80010c0206f40138653079a01b42568d812edd0f36000848b0c06078c73583cd0a6a12721c6c07d0c024a549b0838c84eb16540fe82750c3d0d76327876101ca0d721e6c707079912be0c5859503da193c7598a1d144e258448789ab0416136c0fe44ad8b2a193c483890b122225844d38a29098607f4aa5885c89233e0433181ad105626bc0e1849f10ea1bcc03c82c8878f51041fd83c688cf182c23344778cc626d44cb8a2f0b9e1472238c7a50c0619448f244678366240222fc0470e9603d21d5c50f0a1a18d41d5445781c62db222ac6e10755114e1798d5c888f25e4a8841198ace132408c93c8888b15c4815952d2479064e3b3819288831d94074c0e3067a03a221fc43f184a1d9c601443f8ec61d94603443988721d8c3b28dc08873375c3b38dbc885b002407180eb16c9109e3b39034884b079c082874911ce23a4a8387870c1e5cc220bc43520923f320c8c76703210f8e024822887b30f64a5243df8352079c51692eb0c22510a1edc3ff2fb90f4602a8dc68783334c7e143bb8c2e1e44ab384270ba6266c51994c8873f19242ca8719136a07f42619548872f0e5c59e808116c50e5e03e807b1a290e566e3879108490e4e03e8db8871b52e424f437d8316111a1b7c835107636b21b3c5410c290d860048dd286bb) (q (ReplayFast.packedGroup 6 0x18e06e80070d42018a06ec0070006037437c83718012315461d83f3035e0b7a1aac30718610b8e00186f881bb0b8c329800710ae105400188a5006e1be41aa884f081e07e447b916b092600245948c5517661d8c0d683a7084625944b389691bfa4d845018629273e202464083710c1215d41838c9b0bf60374620847f192a15243ea87070b310d5620a88c1000d0b8e0038857082a000c45286f905c6124c0048b2918aa322c61d876f0c962b2c46942fd80122ca4632861118750bb66458eb318c90b8e37c8009006e0b6c0fc887f1766124c4df800912ca2634170cb2918aa322c34d8c9485b700241708c6500120b6c59442e1801231944b28dfd00123acc64542df8ec60cecbcd92dd0c265a0213ec5e904f90b46675838f284d0a963b087631abd0a7632397c0853301f40004291835a4f949cf42838f221524315427d8ec218120f7c0091959001e0f78037001230ec02f889310d607bc3058009082a000c003969b04765064645868b0e1632b46408571073a3252003c05f07ca00244498027000632b40048007067609e6c298c64800f002420a8c63000e1baa128c5492fad07c66ca8d8f26e236320f7c0091766017c44983e5001202f665688bb18c9028e0d4800904fa0cec62a405f801232aa01ac3a707ee06a40048a7914ee3c4c382841d0b86209c41486130c3618740f781f112c625944b386f116fa5f9c91f898d26c25f5464b87890f16071c080805f006a4a24297947d19061134646407f8aaa1d9425b40039136228444a80031bb6377463a807f006e028a03fcddb18ea193c6ee8835017a36fc1288d510ece03ac0c895df144e264413c89c316da0a1434d887d00fe0b446e3427998ea5e2466d42519b7e2fdc63a8ddd106a37340f1c18b0df63542088cdbf106a079cbb58d50817b2fdc6ee8ab7156615ec126830703c636e412889c316da01f413a80bd0222371a13acc751bb609ae0a08d8684a302fc6ed424d8ca615ec63a8ddd0cc6376c41a8dcd03f6336c1f486a11aa231d441a85fb0c9e062c2d0880b101a165426a8ab116da038c1018907121624449b089a7145207f442e875b092107ee0c5864f03ce081c4858911134e28a4973827482ff05fc6a841b9921624444d3827482ff21f40c887d082fb40dc6a84177870e0e04ab693ca821b488c9bb869a810319140864003810200dc0408009113622546568003187605dc59485872d3608ec13c8c9b294e32542ca8cab1cce32042fc897282ef22540048cad1136054e0048cab18aa0ce4c00412f801222f46554081801201ee5d9889b1956225445e8cac800f0ce4c294003912a228444d87ed0fe2000c08080071bb6377441a807b010200dc63a8cdb03ce0ffc7b081af24e902065fb835b03c63734080833116da31d404080e31aa101ee00388a1112a377444d8ddb00061fc43f6807b046202fe63a80a39402336a03dc1531bb6377441a8bf718ea2db46ed81010662354407180811b9a06e4474813d00f60d5468e40818316080c485890d134e23b40fe813d089201f425d8db8806f08c43058e7707025422001c3550005003605b81f68007000c003c89b112a00241988cab300232b2001c8a1000e1fc400187df06b6003403f9593006e2db203fcb6d1b72153c6df40379b72150c6e3400d9142226c1f480070fe2000c3ef87e90fda0d6c33392890976182425f92cb0bde003433f8037030207ec34a8240806f12fc2418481097635440018e6f00fe020405180bf18de2c7c532853d006e31b205fc42d01c6144422d8a3d26ad028e7938f2f05de3ca2040c4bf0bc2096417082e307ae0f543eb95e480ff12fc24084bb1cde03ec7ae803788b209ac05187d6801b354499180fb1e4a10b46378b1f0a7a31b2003c7f10fda0cc444a889b001a001c1ad8037025d0186030807b00fe2ffa030cb7b01022c4201bd2cb09760024640807f1651001e00687f10fda1fa419888951142226c003835b025e0fa41dc806120ee491c8d2817d006e0a6417e922523da0e041ba80bf05de42fc0bb921a80c300241988061004e600462c406180120cc40308135165a6004595413980123152003c00d0662225444d8007025f002462298011885001e00680090fe21fb43ef829d06b604e424a812f1c96419409a8007164104e6450829d054a003400487f10fda05f48cc830523420e041db83f31cee30ea003c609000e12fa097c35b053a0a4400680090fe21fb43ef8895092a04bc09c9055060a41741fa8c84827304d45bd412fa512182425f812f000e4152097c009026a146c591400d8fe21fb4450800d259612ec1ad8b6d1a3a01fc6dc400d86b61cac4508d510fe21fb43f487df112a226c3dd812f001a04e468f817f20ee491c12687671a2d05fe450889b112a1f7c3f487ed0fe21cac0068139167a2a2c3dd8d51025e05fc830907d20960bbc34280fb20e2564c6c080c71a321f5c2a18d1482733544030817f248e46940be82ef05fa47b2030d06120fa0a0c177906b05fa41c2006c7bb1136228444a87df0fd21fb43f88d510e5604bc377800d02721b2c12882df20f20bbc83782fd20d2018436742df8d9600dc24a871310de2782128c0fb049b2cf45458e6f2b2634640828cb3057a0e5c25d8609097e014c2f7848307d2360497888ce8273228444d88950fd21fb43f8872b0f76) (ReplayFast.packedGroup 6 0x31546618d7f1a9a2f7c0c5892a81972ecc2b58c288123182c75480911956387c5ce8d011c8a185ca3140918c160e8c0f085e503b20dec1c386530d160f8432386530cce03443b1809129824124063918907223512048c1830196024428b874509e63952068cc5500022d4c6bf83c71a9902461b7885d144e243c06880911651034689e962906d5032ec1580cb01a204c459b8b5301da237a23fc47f0992167ca5d4497a58a0b9428986a72a4904de8858fd3026e3d2a22ac59b08a9116e22d8bc8892b32b46458c81192a19dcbf544838ef61f121efd2c525c609921aec2d31cd50c06111830306021b6a17fc05111010b4e16982cb094e1bfc5bc41cb80a205f20dcc7830a420e2c27d417dac22397a074c1a903ce4bea03fcc7703ce05f202bc057000e000c0748ddb0e1631d4435889307ca37746c3884100fe06e40e58cdb0a4a371cc0e83671b71072e1fe8e5107bd06e62268bf70c165a6c11d94190d1615c4267407f800e03a402b8ddb112637741f28d87108231d40f686631aa221ac43480030e162db407182b30396336c17f86870f8236e40dc8dbf01f601fa0dcc307043619240dc42ff98ea2db46a880e30e160cf424183812efe086c0c5835d2116132c0d2830105fe08a2241cc7516da35440718f491fa201f407d93231b71072e1fe81cb07bf0f7c138c27104350ace6a880e307ca361c0f6844d17ee334c9c189070436192410440e980ae000c21583e707c210dc21a8431113232ac57a8af31c7e36ac0138e4501d22e74007806d0566309c0c58e511a02043c2408e0b0f061d942dd90b4890315f4c0742b3804e38fcb4d80371c161e0c680876528d503a6730802680af03a424082b308560f8421b84351132015c2c7800f2d3615f40b9806d02e203cc32381010532120c5398cad18ca315408797c1187628740d481f307fa4afa241c64701ae072c0c58dd1078707d46818cc304164f0c18a42999766297c6148bed17be043c18a8bc9143a2df410c405780ae0acc21b889908620f84215848130062a940d1864f053200dc0ec81f50306081c4888a2906d60cf418a8b9e86d7330c1ff8d7e85332c4419e8bde8347315419e8b2880af12041598435086203a421b932306d622641f0842b0ca6215c0019803154a3d241e1912d0d02158c016805700c203b419e829880c3338403e8b3680af3d240de80612fc2579cb08805700a2397a02bcf49037a0184bf083e100da062c847838703465dbc16982cb00ae3f4437f872909f204dc5a943c38f921f2c8989761225d0dae62a8c8116520cf49ce42b3890203a442b80070006120c45282b32d362fdc1b58db90c0215f45598ab70ca606b4460884f0e76336c24a821b039e371c2a0831d1a3a05de06a835302ee4cc41c1838929ed0daeb4d8bf70afa194cc0e830719b6125410d42b390ae000c45284830c9e1204074800716da12dc22681e7035e12ec6dc855b0342361c6a897311786241c30c8b7d2a0e08446e381010af106862ad81af03ce1994558864f0ca6135441d950107f20a5c48a891716fa1e1c4ae8dfd252a3f0c10382090786217410d85a50b56035c06c836b0eae1d743ac8595056626d46e381a1092e3b6a25dc1af03ce193c6a89731120e2df4ab397b31b8d12de0038b6d0906000c24080e9000e12dc6dc855b00fa06b49cf890311da354419e9340896f0c1c10d8d5101c606b41ae4495835219940fd818b27be4bbc9fa4491831658f49ef4483800e31d2240c0e90ca6001c0018ca51baa2bac576842b07c210dc21a8431113236a46d28d77264639046fb866309022e5c007969b0afa01b4611817303f603cc0878cfc8903000c07184fd19fa00dc9d18c22872f280467e435d831659b49ef41b983724f52074c857000603a41ae839708560f8421b843111321e0ca288e0d1b1e357c1fe8763243d116e61483fd17d90e5e074835d10ae001c0018dbf18ea22941a0864b107a079c5b6839717ee182c11d8d5107d203ac22983b307060e04998952f1dd2086c22d84eb1b7257fca0c85830f32219a22dcd511a3a0cdc4c689ff0c7e51546e387891d8d114e11d81d908a6060c94d44538476182c6df81d90306067c0cd821b09a63aec6dc439783ce001c0018d5101d603240e5821a86bb03a442b800700063754703842b07c210c444c8da50f0635dc72083fd0ece487a074c00700060e5c074844d07c210dc218889906ba003c03695d30b2a102c6818ce516ee333a205c0370a4a2ecc6028bed124e303a1aec8570f06102c229803703b22cdc672818306b9114e5888c050aaa531a226ccdb006e2fda074c39710ae000c0de80e9089a10ac1f08437086a10c444c800f0f0601b4ae9845303160e746818cc30b6217021cec45b1abe1d8c1ce445b8a4a003c0368761288a16ec00088591acd114e3c18c3b0ba60e7462a444d800e336c35088c081d3215c003800307ae10dc21a84310f0603ec205844d1702357c3b180e8889b1d849ca9445240240745a9838708a5102e3c18b291916174c2aa8f0687af36fc63a883d16d90f5633184ae872f215c003800319fa00dc6118397046a3754703842b086a10c43c18d770ece0e762dd9444872f000c0038ca51baa381c5cb843708625d2a171c33b174903760d48c5500c70fcc16f40078012018c61d81af07e60b8c00382df18a9))) (q (ReplayFast.packedGroup 6 0x19940f3806b040e0fac1cc89072a7226bc3db84751b8d06e602c80290122050444983e88283001c00188a510d221ac1f28d51028206e46ee85251aa24ae46c381ed288228bc3c3839f04365dfc0c196671b7d06e66c38cdb1bba36fc669827282833774ba182f504350246014805900ae0e8c0038091046a05045fb40918052016402b80070006024444983a31bb62fdc3278d512d36336c6df81e701d6114a048c02900b2015c1d180070006229442b886910c621ac1f28027012208ec5fb41b583720822048c66717ee182cb4d81b103b207847328387033617940da97a308260aca014c05900ae0e8c001842b086e10d444f800f0b1e02440de82050056043c2408783005235f41ce8d7680531204007806d03160f842dd85c90052132a015c6ad0d7e208c0154205812206f444c83e100b2003c036889f086a10dc2158057000603340c5864903f608143c1818b037a0a641388d031b5a0dbc7068665095d09c63c180d10b6209c214cc1bd0916160c00081730ec6013c9fd420583161924329857d02e6035c0d281fb9a0256846d541a5831619241b783c30cca07ea048c0591132000c44f8435086e10ac02b83a3012205046118141001e01b41f081a5184e19242ca840a834b05042c7848112da043c080829914c5024644c83e100b2003c036889f086a10dc21580570746000c04881a5019a1e0c1f081d903060e1c1028e3f0c92170472042a3984e30a45ff8bdf087e0c545138991180a03ac27541a5800601642158437086a22641f08091001e01b43248595113e06940b98171295a04ac02982a309165b8c00082c91796301c5f78c2b1822079c24e42c985922fc4604892718250b2641a8315143a3e04968937917810a8e09583e1001e529c15141a580ae0e8c00186810ae2160c0d282a3984e30a43c184770c362f7c3b185b11cb216120d2c78303b207840c18387034a08141388e451bf220ac70584f71c3d09c632485c11bf607d41758e0c840b12d40004091801e01b444c858f113e15f4b4d848102e204040668299184d016602c8007012231d203cc38d12150166048800700b2081403c8b6c840b0f946ed407980b2024400380790323224c6ed407983220244003800300f222920dcc2030c9209c203ccd5101c6083c2268d871bba07b4478820504e2080a02cc091000e2db4048800310ae22940c8820f00ae001c6ea80590d0e1a1433f81b9081e07e4427916b0cd2354419e80e30c9e0e843338ab1089a36fc3e083a91b723474183847f0436371c2fd836d03161524406880b0dfa32f4101861d0c3220e403c8907142e0b244ca878f08f614720dcc0911181016601b83a30372103c4de961f061e0c6c190822306f20b2c02c8b428373375410781b90436180c32783a115660bfc6df41b98c9e0e842268d871b7e06b4991839305850646003809118ea02440038b6d032206e404880070006376c66d889307ca37746c38d511ca2334c071821b120e0a8a0dcc091000e2db4048800719b6064404880070006079c0d481b91aa205bc4838b7d294a559c08088570e1622946e3857907ad06e60c88091037a0904003800303710b0e2fd818b05724e620dcc70b1b0e0f5c99181a11b710646048800703722db400380031bb6224c0c841b98122001c5b680910c9e215c02b800700061c2c5588ab519b622941d081e71b7e12ec6dc855b1aa22f0c0dc82c3106e20e436387090e1a4bcc4ac83ac85670f7c5e841b982de5c243ea4191856637720a0c60b2a1104c65398a7511062eca048c89f026232ac0018437086a22640488131194a00dc5d983e1165232b463281a318aa1d8cae482ed2f8218a499186471012320403684fb00fa3e12098c3e1012200dc44f8899086a10dc215805700060e5c0a0864f026235fc5cf8dad1c825f049e18ad88283009c71f8b9d0f9a0cf47a28fcd00fa03ec9918df882630f841d1864f06de0f3430181b9026235dc6d28b9701c62b6448881911452381c42e805100460012098c131149229145a987630ebe4fea098c3e1028204c46a643cd8c9e198c1f080372c2201b41e68d771b4a2e5c0f68ad912225dac5148e0710ba194c25680052ede133e014850c879b062c32785fb0b42202433183e1079a2d4c1b58b5e879b0f8437e80011a9a01f479c838707990e5e6118c2917da2f7c613836bab920c52048c89f113210ac00183e10122032e0138e3f1b562e7468085291c890246001809107c210ac065426583da2fea098c763067a34a2065c899019632941e381a30515032e44c80cb1c8203b66d283c119f9032e1b780cb01da0f046bf84b7173d03b66a684b716bd032e59b84b719850246001809107c2032a066c899194a39046d28c231ca233f2065c89f1132032c7218cff2aa6369a065c899194a0e5c720409180da227c44c8435086e10ac02b800307c202443c180cb01f60f841d1860b036207640f0819b070e0dec0d281b506d6009c3f08265019a04c45958b39170616d407696e920410dae1d181d9030603ec1b587630ede406c1c8902086d731545a98cc306d6238c6af409187c201b444f8899086a10dc215805700060244065c0cb184e32ac6d58d011ca23912065c64706de03443b180cb10ba287425384b70be632b225bc1f51785129e5948b9f166e39445af43c7995a31941fe8c3a81a3) (q (ReplayFast.packedGroup 6 0x1e0c39880cb00120a9464d8c41190202d464540cb8f761cc46df83411a3a36e46e680b58e1a393a04ec23b2d36029c32881d301950136026934f06e2017601488570f762294001807518ea35445b68cdb07ae0cf4071816f097624346dc88ed00b90136026865122ea067c1c184670139013604e88570f7600a400188a5009a00245948c6519360d141f680b519160bb45138a2913564ea4a0a841b18820e8c05584670f3a320205ac345001208c430581bd00ea194c9918ea90d16320464a85350bf202d42088130816b00241d183b30836131c6204065a6721472026c02910ae1eec452809d000631d46e68b6d0c9e01341d08dbe809b2db411893231b7217e4208860b04623aa46e393231b72194c5598ab7036601d411480ff044a220cb088065005e18d41d98047009a347428983430e1a1d5c268409d90ae1eec01488a505fa31d45b68cdb07ae12ec3dd8c751b722db466d81a11b0d019e66b8009186d01665988009162d00a601488a100b2329200cd3330b3602d405791d500ce006202cc3e10052228444f88990856390471f8da51aee0dbc02c809d1c0e5724aef409d801e01b4450969b1ba2033202cc02907c222846d281ed113e38fc327889906de2bac5768d771c8210c421a84370856000c5cb80e309fa33f44418ad92ed624447038a290ca64c8cbf1801d00b21d5c00281c9092e133a014c899013a32b404e83e10052003c0368899113e04ca0b9c18b040a425a099ce4506de36b46bf8ea703da1d8c513890f132205cc70680eb2cce13ac0c58dfb026630a20b9d69b283e30a204ec3e10052227c04e80d1801e01b40dc8caa813b0f84014800f00da2264450858f113e10d421b842b000605cc06880270f062bcc705809d0346043c04d8812813b02940538d410e6202746fc40d19142227c001842b086e10c444c802907c205cc3c1800f00da19242c78435034a00ac0f880d103c21d8c2d880a90b82062c22d936517ad07c6087804710050786151818b04e10696450889f000610ac21b8431113200a41f081730f06003c0368435014a0264053846b03c2149423385bb03490786398883503ea070c0f081f107fa330c1c792b70ec6490a0f8cd8f2ed635320f0c73103c21d8c91992370f9648320f0c731257a44ea0e1c6490a6a15c40d28763062a28745138995132207c466982d119c906960008d67306a357a0b9c00f00da194c2be969b1ba205cc0d1cdab184e39446804173906a1924331859503ea034418a8a1d144e3e044b089ab098605cca208bec82e707f4ac281a481232ca461d8677192a18ac08294fb13f900a644c8029195a00a4450889f113202440138ba102e61e0c07d84411c1d05ce04880271132227c0148ba101c60cf421a843700064c8c0b9801d03923f320b9c6530122009c44c889f00522e84071833d114210d421b80030c161a2c0b9963e812300a41f088a1113e226421b80910f0603ec0d1876311963f6a0d1cd4f16ae2af46b1409180520f844508899086210d421b842b00064c8c048805900da35fc5cf8c2906de062c37e40918ae635fc5cf836f096d00a644f8091005232aa048c0291142227c21a81a3085610dc21a84311132227c45083e100520244001932300b201b40dccc55106a191c3b1885d2b923192048c09103471e0c2e78c55028303ec0d1876f2025024630585731d5231543b181a316520f1c39e8c948053228444f8435086e02443c180fb0052009c2da963f17065ba47ed40298122228444f843702821d8c07d87830051050604883e11a9a2d4c55e8d5e8197182c328819f157211c2048c3e11142227c2188435086e000c99180cb003a01640e48091004e2e743e6963e812301b4450889f113220d499186530cc60e5c0c58141062a1bf45138b7b135602440fe85630992560a0a0c18b1a9a07b42569398819710dc1f088a1113e22642188435085615cc0a080ca82e7105c10f859c828310dc3058ea9086a10c444c842b114215cc1f0800783ea050418a8a1d000e0c545128a03144e243c0b7828319d505066618b530776359a048c83506ce2e2a02cc0b50cce166c301807100a202bc03395ed23aa0e241c3933080af357c41e8b52809f07cc07740298ede3f6a003cb3719a62d7a001c007005231d4014805900ae000c2158437086a226444f800f00da02445d983e10282174c3c193fb0306013c0b985710b0612520a0c58f09020e8c015810f1956329465683c718aa191c3b184472fc50246007806d0746182ca84969b0266042c1f0878319560f1c62a8c812baa322a014c059000e00a40a082350122224c66d83e51bba554c6c341779bba39446c3409180b2050411a86850d0e02440148057000e000c0dc8ddb02ee336c0f38d510872070c10d80c91b7d070e2fd818b283e1c2c6df890d01d65dac175898f142e3c3c6dc84490a765b8c6e341778d72376c66d81c3043606f41d48b43060e2acc0bb41c38352079c332864f0b2a17ec0c5806b040e241c4859361134e070c0fe80f7089211cc24684b91b7106e601483e882830244014805900ae001c0018141112606e40f0873b03f2103c4de961f1aa21e0c18d843927f60dec64841e19bb6193c6a881e10f0610e49fd8d51037a336c6df81e701d60324102c04f1fb507869b39743264617742fa821b0316165466d8db9035a) (ReplayFast.packedGroup 6 0x14e01f865300061e5c3bc857b2b9a176c1ee80a3057615949588053024603d2051c003007e15ec3cb86030ca64a04051800d18ea03745fb8779031604c44d68911283e080c0f680d71b063614287844916b211d403e8543096104c63bc81fd0baa11243df40dd801a1de44248d5127ce20245fb818b0baa26b448880af88ae080a051c003007e4a040048c8116522ecc64a854307ca0e9c0048b291766000c9408c81007e01f400187970c0615ec3bc88570ca64a04013846f0672028c59f850b01ae11240a28b4711d5028e31984cd00863e3c0e48482807f000c05180dd015e000c940803f048208340068bf718ea062c5b68db91b8e02e466d403f815e2fdc00180a3026202bc63a802d2502376c5598b6d1b0e36e403e81ad058600fc038800c8263028c32980030262090434685dd124504c6051884f000602bc32992810cce534c0fc87cf13d217742f188250c720404344831b098614d4111808d001a2fdc2ca85fb1b72371c3308475296a06b4b1840dd8f6e1b4a057c0af0012000c9408c810e162ca45d98345074e0a42057c0a300065c7496d96610481028e3298003015e028c6ee80dd0146000c9408ddb106a31d45b68dd51b72371c2ad87911b9e3542087c6b718e5037605180030af64bb41268bf6815f158c74c868f0bb6141c12040a38012017c656809d906a0076004801c80ff51046e1407b999e0a74679405d90820f12026c49306722e5a01ac2f9231900a65878c030d363032001c0030012028c03d80030012028c44d8cab112a32b4014969b191620d40048f7b145e37f4b818c548053000c00480a31652226c6558895195a007e7bd8a3727520fd4004973318a900763998bb2800700d401480030e16226c6ed4003805231d4014803500ba193c026807f17ee028c6ee8835000636fc00e80b713862db4072817e803b20d401481e2800700a401a805d01462adc559807f17ee013442b80030ca6093430189c326660c1c00e80af292e007c1978029006a017442b80a300fe2fdc126826b1bb901fe014803500ba013404e807f1bba37346df80dd1b0e09a41f58d512a2218c451740ddac0e07b441a86630c9e1e1c6fe84dd14d5028e01480350e1501fe026885700520af2026c02918ea00a401a804d00bb2254385404d99b628046ee403580ba002401a804d014601fc4498bb3187632b445d86a118c902f60048525192a0f9435e8c6480ff028c02e8009006a30ec350805d001201fc0518035187608d45398131000631941f680bd05da28a49d494151882026c44040bd88223742051c05d00120134051889307ca02f45d940a380ba0024026800300ea01fc0988bb3165231543b183a7035a055478b406399020c1c64d405d805231d4031805d006a0134014819119b614945fb80a310d60f94c0e8ddd1b8e361c35e8db8814700a402e8dda80c7017401481910f7600a40018075114a2db41f28d871aa207b419e80e3036a24344768145027a156c2a48555020236e46e3928b1b7d01760148c7510ae00d43dd80290006037402e80631aa22acc66d8ab7046a07e4207873b137a043c13082270f060c6c02580470fc1017601480dd1aa21d8c02e8857006a01343dd800300ea199c051884f19b62db41eb81f9067a038c32981ad026602dc04683010c0659a422a90128267062c0a0861d0df9037601488c080bb01340148bf6806b0174004803502620374099415592ca259c6fe93610c52071c0e088090bf6060c9988c9a814700a4031c7bb10ae229201ac13300c60174099800901460f9401a8cae814704cc02e800901463192031c1a900ba002445e806318b104ce02e8009009a2eca07cc00916460d1407c405d809a00a4001807500ba224c63a8bf71bba079c0d483e50282361c05b8f2119a65dfc2e188fd279901760148c75005204cc6a8820f009a1eec00180750cce079c03f884f03222fdc55b8ab30ec606a402e8141016e166c0b28651019225fc6df857d060e01c4ba181cf1b7205546e38601075611d42a097b482cb193c131405d805201740c841418bf6507c0c582b8826700a463a80030052013403a807f03222fdc6c381a9058602dcaba8fc281f300243548c5e819b0d141f9841e80ff00a434b406581c61dca026c04d0c16000c03f800900ca0294053969b047604c43dd80290006229462087311902322c434886b0e1a1a2c01381651cf50196026807f001204c4066809d036608c430587bb0052000c03a88a5195a29cc53a8b29193621a443583e50d16319401380c510820fc40328c8b03ba1d941b2814080cb1a2c29a87bb1d524c8c33b8c95190221e407c84750bf228cc4be8499133611240324131912632aa066c07f005200243dd88a5195a30ec59480b587ca0d1413c407f809a1eec0148003032203342d18c7500fe0294053969b29621eec4528d1d0e6236e46df8869038a1c342258765248501fe014804d18ea1eec03f934f0f7601340148c7500fe06cc11880cd0c92064400188a51bba2db46c38869108207b46a880c501c651041fd8a2f0f0e257410583c503060b54233837f07660a5203fc029019a064432480b507ca377c5b7807f19b903360c888a501974e0c6e640b5805206440148ddd1b0e336c0fa884107b502760d982310ca2056a026c0290006013405280a72d360274a5887bb10ae))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1415a8101016a0e8438540b58b0215bc6dc8dc70896030495996ca80f3005c0048cad00f2000c004942f18760fdc0038c8b002202d43854011987604b479582e91902325423a801080f300240a98cac802f02dc6ee80171b0e21045fb80071b7e000c63a81ed2bde241c485890d1222269c47680cd1b7222c4006807904ea3772066cc750c9a198c5fb80cd001a4bb429a85810ad20e5438540cd81ca19342ca81fd0c3e1f9c22484d71b8e1c548d796e280f3000c9768535025a001c6a8842d2efe207c0c18e6b0406112403c40b980fa112c79894b1204d02de0048cad002e319400ec8410039005e00b800700060f946ee8ddb106a36fc63a8bf71aa202463b380e52bbe0a145138535121e4bb4101818b0019005e1f28016803f206c5b94017801232b400f8070800f005c00486530006001c242983b16da005c0048003000e182c74c84851b8e005c05b80090ca6000c003860b0d1214d42428091084a354205bc0170012194c0018007133e121466d40178006001c2428c750006001c329983b1652005c05b8003000e182c74c92db0172317c3088c92817302dc04880171e0a3192048c003000e182c96d84850e15005e3298003000e60ec5948003000e182c74c8c950006005c05b8653000e182c344853525b61214385809112c6033200bc0b70ca6000c003860b0d1214d474c92db090a60ec940801718d631bc31d8c79021e11d4291899d123a0ffc10a4017816e000c00386533076005c05c8b2d2aa62c7205cc0030ca6001cc1d84850c164b6c74c80b7002e1c2c07c8003000e121430592db016e005c38583450cde094496b401787ca02dc00180070c163a6496d8653090a60ec00b86eb16462cb43c884930d3d005e05b86530006001c30586890a6a3a6496d8017068a02e464b9801193102e600b91550199005e6548c93002e329a05bc003000e194c4cf8c3a81235f5cb278eca807f1bac6318c9306725c7a003c003000e57c411f803f068e2eca01fc003000e15f497680910146165400186990bba57c411a823f07ca227405b80090c92062c66d8177007e28b205bc6990bba57c411a823f18ea319461d92e907de06a45be891d12c602dc656945d0e160cec1d38418816f57c411a8699187619949408c810bea176ca2f8c9508ea20ac4d940918006001caf8823f0afa4bb4051809107d1028e05b8c9a8123000c34c85dd1246000caf88235047e024463a8ddd2b5e336a048c009025e32b2038ccab00a700246ed403f87d63c0200bc835020a3a8200ac1ad0585001e001803f000e3a642ee957700063a642ed92b10ca6158c34783e7046e175c97684c90da64a041f08053002a005c0ff87ab0f6235ac42a95950a2e1d02029c1492a45001e01f8091000e303c588805307ce3a4c5e48c2707c22fb45ef8061ab5205ba029c05307ce309a029cc29106a193c001928117fe150c1f08bdf00a657344f58c2280a72fb411b8ad91792116c3c381052909001e048802d007e000c94080071d2601845c58b3700e2000c1068429148a014a038c1a903ce2dec23a86010cc201b42ca80e900d6507c07b890680c300fc00380910146000c749820d07ce10a405c864f25da15ec29a802d25020f8403881f500c201949e78ac905f50196327891516fa1e1cb988fc31a99018667e8061199e019466140b9805a4a0405c8af303061e9423082fa814700fc0038e93012201b40c5800325020f840fa941f12164d840518deb19d606a424f40a387c207d4a0f890716fa1924001928101464f3c6708cfd00c2333c661854300c902e66fc8e1f01723402069c0e3067a1d8c80b90491a51001e01f83e7012200fc00180071c42387c5c5883501a64bb4106857b046e387467581e717860f04add40d38122001c5c58003250237ac03e803f0ca601b40c5807b19d608dcae6868d0bbe4dbc069407b83ce06a40a04007812200fc001928100f64bb4106857b046e001c5cf8b9d166e0f041f08b5e800f000c106823701ba0f840fa80071a0635fc0b78385279d001e00380ec81bb37e46808e3f1c8a079c0d4819880f7024401f8653000601b4324807b173e2e7406e82372b9a1a3c3468b970a6a177c9b7955916be2874be08b5281bb01b41f084a680f7024401f806d00064a04051806d0316000c1f0807b01a74274b4192ab1eb201f46fc8df700020dbc37e407b882a08dc5ee81f5283e241c4888b7d14524f3c67e807b1a01028e0019281168208dc0c583e103ea507c483890b16fa4d849e789f319c102465d9803f00064a046408b29192a180403e86610a8611d40488e93187606a408280b91332060c94a849908921e9403685950b4e16ac4d883e7104a0f8465594fd18ca31544738a1d10760abc09f82f710bd024659480032502325401f80a307ce32946568b29190232542a180031956034c036820d046e024462a40d3995a32ac65283e10371028e0019281190211d42a18b410af608dc2198c3b035204140bc87070ff60f843c483c718ca07ccaf1405380e20bea01fc0a300122fdc051800916da028c029803f0012000c9408db900fa37542ad80dd00fa156c324800907ca034c6c340dd801a5dfc6a88183067a203a069cd5100cb0cf403240a398ea2ecc59480530146037438580d318c903d61d381ad07da05d206ec3e5007d028e00192811901) (q (ReplayFast.packedGroup 6 0xe9c385803390ae009c3b28339002e000c208947f0f1200cc211401f8c06207c00f40ad8216040c00b8007000632ac056810f185e2c5c07d8c2d01ce01e4364810d1869043e00b8e9318e902b6655810b187610540818017000e000c1188b2917660b6c38584a1035a0e9c5398a750d924eac64a8c8100fa02b4225803d1935042e1f08c75020a30ec00380fb0006005c08182312c2e27a41118375165231545d9876701ce0ce41d3901d20161f6c3c1410587c201c2081c007191503e60f382c481ef13142ca83e1163a2c6c76f869c81db03ec3c19535004d013e61c8c93009e318a06ec1e707b1032e41d80ca81a310fc81a40cb83da2582064c5830105030626284750a6e26bc4c584e6817b1e0c2e99164815b180414d977280df35443c184392db100de0738426802f02b41f380cb019203040038037015a005c007830900da08fc00186b307c202f41b7806f00da112c18480d10762099a068c44b10fa2f7a037c58f001e01b411f86b31bf62afc5ff8df70c16020c03781c2817b16547228c271bf236ac01383d3089607b442080eb017a387a065c0c90182001c01b80ad002e003c184806d00061acc1f080cb1afa35346bf8d7706de0f52065c0eb0316032c22580b71d76186c0f689a91b56263c3b384ee8197062c2ca8df91bf6363441a81ed1ca2599c67089070a4a03e2064c0ad002e4e1c3118103018200dc007806d0b2a001c18480030d660f840648c29184e2fb45ff8bdf106a07b422580eb017a4a8460740c9801e01b40c580c91d76268c7c080cb1a9a0336a208d7e8197062c75d89a7144602dc30e81ed2bbe36aa064cdf91ab2363491180eb03da551a060c0ad07ce001c70580071c1a02b400b803700060f846c78d5f01820dac70340c1801e01b411f81030b0e30143488e510bbe580c6724017815a0f9c00b8b9d002e2e7c41a8007170202b401b83e116be28445a940ad806e002400b800700062db46df8ddd015a1954c1e8db901823734976820d0b0e15c411a870b1b8e336c9b881e7132e1e1cb9f8d5081830024c1e8db930762fdc6df818b01960334b02839e815b00dc0048ddd000e36fc00b8b6d0006376c0568dcd25da160c2c38571019102b601b80090006005c5b680071b7e37746ed80ad01822fda065c18b001216bc06540cd801208d4065c2eb03ce336a056c009047602b41e995f501931c2c6e398351b71030601b80091bba001c00b8b6d0006044466d8525308216bc1cf40bd8a6e1f9c4c59292816f112c0c58cb703f902cea7b835c812311d47424065846a30ea01bc017000e000c01b83e707c202d45948c8b18ca3154359800f0c961d9c6408c9b0896019461d81f3001e326c2ca864b06de31546328cad01a2488c6528a1d270e1f9c31192a1192901966568525192a14dc23a8e850b5e19da01bc017165232b401b8c3b00ca01c441a8c7507ee001c645800318aa5c0c50e8f8110f202445d980ad07a619da048c12f18e901961f28c65002e2ca40018655307632b400e8c74806f001c6458cad002e2ca463a8003308208d42928c81192a14dc01b827d12661c2a01bcb29000661046408c75195600dc9f58bb3017a1c2a01bc003285e3b1415a8151006d005e05b8017000602cc106842907ce10cc11b92ed0ca23a1c20a812d000e0f842cb81f501f603041b780650196024402a864f074203246bb856f1acd02465e480911985032e7068c0519ca53b46c740c18ca2180c6808e450f9a36ac01383fd11be34bc370957e816f005c00180b3041a08dc61d8cad1d0e2ecc21484330ca204b400383e10b2e31941e380fb18aa03340f988df122a0b544ae805c8167032c07680e5002e037411e806d025a001c00183b101f603dc08580b327420002059c01701ba0ec4003823d01ee042c09680cb01f602dc1f0836f01da182c03695d310ae1d9c06081f5020a13fc059410581ca1654af78fd5120e112c07cc7e71bd503de00380cb002e03b406e823d016e215c2458e9b00021e0c0c940ed802e037406580b7000e3834096800707c2363c6af876f018213f467240dd802e032c003812d00060f8407d80dd01ca3f8405b80170196000c00383e101ba10545ee836f046e07d4bb540dd825a03ec0368e0d180a363c6af8e510ede339411b8fe08197001c05b95d3002e032c0368cad0b2a20d411e80030c161a440038c8b025a0f8463280fb18aa1dbc0608c3b03e603742b78c9505c21f9c4c540dd90ae01e2065c0cb1765033611b94ed1875032e00b8007016e215c00180cb017304b462a876f01f6322c03680791d3602e464040cb816e001c645801718aa1d9c096876f01f60f846328cad106a574c42b8003046e10a461d83c703e603bc8108c950f061eac2b79599203e153c64040b7802e02d405b8c5d1c8a001c62e8e0b07c236ac0f680c102963402060c0030d9902de00b80b500da001c1848595002e001c00183e707c2309c7228e0b034636ac0138403046e21040f688b1120e37e43f384011c3d02d61f38caa80f31e0c2e99034802f04b40038003002e182c03c8dbf18ea039405a942f118a336c02a81e71b8e57bc1748569121a1c2c6dc898f019613ac3b28d50816b31d46df812d1bb602d4976820d0462336c02a8dc70ade02da05acddd18ea36fc6e680b505b2336a05bc3d70e1502d66ed8c750c9a) (ReplayFast.packedGroup 6 0x17e404081ed00ea02dc226804d12ae013e00483d116d901361a380108087004400b8007009a3a4c1f0804f00da01e40428043180a255c5c04043809a0f84044801700223a4c03c8061008502260038d8e810b079ca0f890716fa54046c74079800e3392027c04d0043005c74986c9005a000c10686030ca2003c21987a92b36278c4eb80212cb90136021885708ca005a021c00700660f9c705403f847a283a019c0110012001c6df4025867a485a008c103002e001c0018033041e0044106802510ae19541f385e70442572c347802709521e2429a97190ae232943b28c81192a326c22586450121009601f80030022009410680330206005c02183e100da013402785890109013e32285950c423292026c0b50087004401f8cab0e16040c3b080070006204201fc0030022009400b858728ad009600380250006004405e40258022005c0128c75141e001c0818033002e1b240088003004a08340fb8c75195600fc05c8bb2807f191407b8b22804b005c36480330206019407a8caa8023013c1f38c750006005c0278655002260f40038033041e0f9c1f2823b0952210c00f8857004e040c01285710e161d9401f878928ca20943328c9b1766325464085950c8a17ec0d4844b018100fe5d98c65192a320446892e8804b1954c1e8857004e210c1078667118a175c2ed85dd28ca3c04191830d1d9e00fc012925103fe1d342ec403f82da52c4385833b2426484427090168023013c42b802707ca0f9c019820f0206000c47282412706004401f8535163e31cc62d81f701ce0cf43b281f307f254045c489150c7626342b484eb18d500fe0278033041e0f9c120800701f6000c4728011002e199c1f286551086022442b8027007e21c41c4838b00861edca32947f0bda20bc02687e1061660b45398816809b4b1418b85328087210c32a8871103a010c42b802700f2199c2c6804d0f8a1f8403797bb0be251941868f00809b083c421808904b24b1418c82fb0c5e51941f586390be20794bdd806f277d00fe0278857004e004403c8033041e0f9c1208007000623949c180170a6a1954081803f0ad21edc3ee846928ca51fc2f6804d06ca0c1418583b3305a14ccbe984c3059e01d464d870b16521dbc32282012b9d0136008804f0066083c1f3824110ae009c03c800701f64e0c026810280f30cec19c8b26809b326c3b786dd190100fe0278033041e0f9c12080070006239400880170a6a215c01386550cce163401f833106ca02ac1d9804d0c5e51fc1f583051ea61e043a281e516521dbc03c404d861a53e478086e317a900fe00380110006013c019820f07ce23942c6954f2a5621b407d8683002e14d433383e50caa210c0448857004e00fc77c83c90e3e18bca3f874507d60794594876f009a01e60938c94807f163410782412706210c01f862f28ca17b403c80a91a3601bc90340a986ee498203cc24103aa01e425e8781261223343a2403f841e0904a7c86e300f200fc2498c9b0ede0fcc805900d0ed201bc18f81d080f31b9437183b303aa346c25e85e122f235ea008c1030066005c02783e7041e4e2c1f58011165101be1d28c40809f02b4027823f047601bc0198cab020631d4385860f176501be027823b047e02b400380030f06174c03792ed0ca2165c156816702c6160c059807880df001c0568003002e013c08185d30f0608fc31f840d25061e24655806f19361c2c64088bf192901be31f802d081a248c427823b047e60f42c1862722d61cd403783b700f331d4127922c80df17b42ee80a90e4a12fa027c0ad000e01bc3c180fb085210cc217823d00f2000c333804f02164bb430186510b2e00640598731002e000cabb87b7105e583453e977101de0b72085c06f009e001c05684330f0603ec214842f047a10540158bdd01df0f8400b800309da55dc3db884d0bda20bcb06812505ca1f84193977104de29d4b2f406f80de02b40198c75041e0bf4385408d881a591a03cc0170006042c4f2804f8206001c0568433021e192c2e9878301f610a411e83e10066083c001804f022219442cb808d243a34a403c923b1a562d6c1df83bd163631340778ba48223192c20a806d17ba1654a9a8b230c2a2c72027c64b1762318c593883b009d043e59580ed194d042e00b800313ca02b40378c75006632ac107810305fa318c64985cb164d01be05680330206005c003840d01f6001c001810b00de2c7a085c0070ba61e0c00183f3247502b6056823f047600cc00b96e518ca31d428a8bb2815b005c3d48065015a1b240168033041e000c085867d0d06043c20a823d086610a44f180210f3620944eb81f718ca2ecc6408b29192a07cc0d785fb1475043e0328cab18ea005c364803301ea040a085c0170f521b24016800325da0fa411e842f086610a401587fb0ff21b643cd40ad80ca02b207acc651652172c64a404180064eac31280171372160430486c9005a08f42178433085200ac444879b0bda1c8402040ad80064eac31280172b360fa2032d6e5002d00ce0198c3b0006005c20886ab04b61a32019c065015a30ec1f38c750462001c07d8b290006005c08183e510ae009ca2980e700662e9c1f68411204500ce42b80270672040c1f2810b074e00cc07a410d88221edca3f40338aaa00ca07acc6301ea31fa085c10307ce000c30488c50a6a))) (q (ReplayFast.packedGroup 6 0x2fba00fcb9d07c200642ae89a11b5500660008e3a802f000412184370006006400b8c230eae193c1f08001003e2d745c98d5510765f1200fc3e1000238dc6d289a10a8e010470e40178002090c2148433085e10dc00b8b11067a10cc21b800101a6484c2ad85490aba2ff4bd98c0a802f145c1f08001002e0f8419e801f1b02140449b80210aba484a010c33d07c200046d180411c360dcc2a491f52cde0e44904401f867a35a200cc0191846000c00c800104860f8400f80d700422d74bb18b9280433604000843307c238dc6d289a10a8e156470e8df70ac24a2c183967101860114bb7959f03160b9a00fcb9707c2000471b8da5134214d42a386d710fe387200cc433086e00640128b1080330004219843707c2009400bcb9516be0046bf88d54801f1d8c2148433085e10dc91d9217245a34ac1bc83912439000e1f0800101f61e0c0018011002e10d46af800f1c0d005e00080030f0603ec6af849b130e2dfa001c0031af900467038d5f08661e0c07d800f8ec611b45c040078626006a001ce051706382445b8d908003007c1f3801f00220064007806d00061acc11f80171d26008400383e1004e041c0008029000203ac3c1803302e6308a000ccc317be03e4000403383ea0c2407581730b2a2ffc03c844b0a9a1112013c01f00220064007806d000608fc00b8e93000e339401381071809009e03580e907d60e8ca574019803e0f9c00f80190006005cc19862509da009a014c7670eca38fa013c0070022007c07d80210f06006411e80030c161a4429a80171d26163424580010ede009c7ed87670eca021467f40278066339200cc01f0006009c10684290866194400b8e930042004400383e10b2e1e0c07d8019007e039401b8cfd1aee00a46d2403f966e2d7c5a983f901d634ba01bc0fb0f0654d402b80ec8033001c00f80fb00421e0c01386510b2e000c1068433085e180c97680171d26199c01f80370ad2006405987311c0e357c6f28d2d0ede12ac3869030807f1e0c5998ce719c632ec012c763004900de01080070006009c9768535002200ce5c08e071bfe10946af402987f234ba013c01f002201b400b8e93000e000c0138029007e062c01b803306fa0da40758b2e807f000c0038011004203ec3c1803f17bd00de184806b031603741f580868053009c0038011003e03ec010878300da005c7498003005200dc67e803306fa216459a403797962c0401b8bb88067009c0038011003e03ec0108783002e3a4c67e8033000203acb7f40338022008400b801f1d2633f4013800701f61e0c004843317ba54d459b4029804e0084003801f0f060f84008806d061200a40198bdf03ce165407580788067001c010858d0022079c07d801f00da000ca0f890b134e137c0fe40298022079c0138007003e03ec01087830012000c2458033008601342198bdd0cfa03acb9f843f121a40ac027898f00523092027d5350a762c22026c783000203ac21f8fda80871e0c00495cb17ba00fe07580d080671824245801103ce001c00f80fb00da008400b800300d603a40c5807b283e0fac1d18075120e242c4d381fd089200cc444888b0bc617b441784b9097a00fc33e843b00022c341818b3a807f007c1f080110012000c33395cb23b610cc5ee87e101d60e1c01f40338022079c332801f00da16540038309000620cc4b084d909b640d2013c01f002201b40038309002e3a4c0018ce5180a01ac0c580dd07d60404ba2801f002201b40038021002e3a4c7038ce5180a079ca0f890716fa01ec184818b01ba013401381351701009e5c084251bfd007e01080110012005c00380030066215c32a884307ca009c6df8d87008607b4c1d983d17ee007c6dc80b70435010e0198857004e0f9400b80210022002400380031baa36fc5b6804f1b0e1d942aa8cdb03da27dc262810d1b8d00ce0108011002e001c0018043006608ecc1d83d30192020c10686250a6a13940048dd51b7e01c41a08dc71b72086c2628475089617e445f834913ba1e240c1870d110e06ac68e404f83ce00246df8b6d009e57bc4838b7d011a54046c340438066010c02a80110042002400380031baa2fdc10d81a925da08343288597055a14d42c1857102ce058c6dc8dc70166180468e83a90639015600880430066001c00b800303ce00246df8bf700d603e403d941f07d636e403a890b0c1260f42c189a70c4a07f444484492591010e01980110012005c00181bb19b500ce008800916da010c0198071000e004427283a080870084385404188221edc094960c8043008402180171d261b240088007000601046b38d5f1986356429b805516a6161c11f9156809b32ec6ad8b4b279e2f62021c011001200846a8403f8fde3efa010c0110102079c032804d004201b42ca83e707c2010c075864d002e1b24020803f00f1021670f8055173901e65f68c0f184e01e45ff4081809a0044010806d0b2a0f9c1f080171d26010c075864d0d92333c0fa8d01008233ac670807990761d9c29b874680cb0134008802100da16541f383e10086193400b86c9031601940f380f92cce241c0208df91b1a5d9c6f54065809a0044010806d07c2005c749804303ea010405b8ce080430084026404187ce010474d404d8022010c07580170d920024003800300ca0fa44218f2b003e36e46c38dcd1b8e) (q (ReplayFast.packedGroup 6 0x6a471f8dab1c3e15141fc828c801f000c1f0800f00420d8c25188970f7617fc32f864f025a094cacd84072b1e00cc0fa81ad1066209403685950c5a507c4068141120e242c3c389af12c2269c4e481fd284200e424684d70a321142019c7a9080e29f401540218c9e0f843358021085610dc21a8d5513921e1c6fe8631006636946c787631d4e18a430e883327ea20245208209030601b42cd8657267e005c2ee888f23b64c3cc3640339aaa27246fe8787086210d421b842b0c9e20ecae3885d05ee00cc1458391300500862ff864f07c2101c021802d007a36546d28aa90a8a1d8c17d86730ea6272430e87870c62290410380211b1d00f620380430bfe07b40088aeb1c3a00f436189711c0e0e8c01381ad092201b201ec011080e010c1198cfd03da00b420385ff0c9e2bac5338e1d05f601b4361803d1c0d010e08f9744807b005c0c195a08067035c3ab82f7190e0de4883400f87c200040078da28057225c3d4959b080e563c17d86250e2d003e0bd8003001e0d8c0008e030afe009620382170f5229f2007c3e10002368c0bd83e10002368c00180011c06000471b883b001e3a9c50e8a2716fa243cae380d7086a10dc215800115ca2ba4a808cfb100605f2007c0011c6e20ec0f68ea7144e243cae3941f00da003c0124027880e25c40138381002d00961ab897122320dfc17990d8801f0c1c41d8001085e10cc214800f1d4e289c48793990306005c0128027af8e00b417d402584ae095435a95e702ae2a3a007c00115be2b8432b8429001e24543c3939905f6060cb9d400f800208cca808cf880070f8400184d501f6003c6be8bdf004a007c2ff8b53112e1054072867b0da23f840c18a97152a10a43738bdc804b000401285ff1aaa27246fe802716a23acc5a440278c9a0e843688d4a804b2d3c6a48abd1ae5003e001864d07c20004075800f17da307c6138b110da207b441d865f0aa61d9c01285bf0bfa5cfc3a38bff120e00f4607402580061354007800106a20f840128c1d2d6a2faa012c033001f000c1f08001001e00945ce8e3b032e36aa012c64d09aa00040128b95148a29245af85ff03da100c361878717162724a10870f06b24b1a012c0eb000200942a9925513921e1c4c695ef0c360e6a012c8971b46100c483890d16fa263c34d8e1b2a02010467d400f80060f84000800f173a38fc71d8dab0aaa2682007c00307c200040078b97172a2d7c2ff8a38801f000c3b384d50f0603ec1f08001272a003c71b81971b49005694b8402800700545ef801516a600546be864f00060f8400080251aea35346aa81ed107627243c38dfd1482571c9cc947510ba01b406b818310121d5c18386570b7a15946ac84490e3a359a012cd5f002b0054588801500060f8400080e3180a2fb460f81ed0c865cc43c389c910b62ffc18397ad008a303c2a3892e802b000c1f080151702009c5ce8b5f080e07b45248a450bfe190c44b802b0f362e2c021802516f5010e3bb8577031e1164390835e804b14fc33989c90f0e00949cc403f93921e1c1038025948200860c1806d002f195cb9d401580060f8407180150c86005c0108025007e363442d89c90f0e082405d81f4807f268429a8559157e085a012c0e3060e01140c585d08043038c44b83e1000210bc2198429048600ac0168025007e156442d89a113a63654477802130ad00fe6f584211b1900ae3d389392af50096183818f00561e6a00bc00301f6005c012403d8196130c50a402581c6225c7f04017802a000c1f084331b1e2b1c56289a10a8e15646ff92c71bc900560718003112e0f840008017004a38ec6d18ae915ca571c48688ed007e37d403e8015007a195c0008df500fa1ddcb4b882108c23d6470d85bd08be057c1c381d71fb500560008e3b002a389201fc00115ca0ed201ec4070f35009644b83e1000210cc21482431b462ba457281ed0f36063c6fa807d035a050401e806c8043040436040178002380a001c003002e35f46bb8bdf16a6193c1f08001003e197c2ff855d24ae271c4e489cb0f0e4a545508a9d1a9a07b441d89ed2b8e4e6452087570eb2035c06c80e1030a01b418386571ab25f2403e8449090e12642e384791186258200bc003002e308c5cb83e1004236944d085470ab23874bd98df68043000471b4017802e000c0128b1107c200040198021184100ce3278033006f29544e487871bfa20c2019c00107c209945f44025804a2e741f0864f004e35544e48dfd2f822d7a013c00117290096071833d004a10c4c018027003215746aa8b0513a606fc7ba4029a67e01b2013c025067a038c21a80010ec634a420b910f0ab615242ae8df52f66386a012c33d01c6009432185ff0aba19cc4e988ef04ba2c140a281bf3005009600c80e30ec600942ae91651fc214048ab40258c9e0f840008025012604046d18ad9121a23b43a485490dbe386a012c3e1000233ec0308da2802f000c20a8001086e10a4121801717ba35dc5ef8b531afa0f8400080250eae35d42ff855d13da3532012c64f0cae0c1c1f08001003e35544e487871bfa2a8c54f8d4d1ab2571c9cc947500fa035c0c188092f924cf422484610bba121cb2f95fb1ace1ecc9a4401f800235d200bc017003e005c00083e1173230946d38e3901c607b432195a30411007e1f08001003e30845898021916e) (ReplayFast.packedGroup 6 0x5294ab3885b0202371c04f8db88007000c0158d7d18aa0ec41f080010c9e003c6ba8aa3153e353466181ed10761024505822f0366122411486270c6e01240ad8d770bba17d4306806d1472223c6ac8d5f0ce2155c4e389c9132a37f442e8757004a00cc5a940258f120404c26892f1ace035c29386d6801f0ec40178897004a003c5a94025800235d41f08d4d03ce1a4c0128d5e805f00046ba803907c2353432783b11aee00bc5a9823927263b740ec8d590e624af403a85fd0ce2155c8a78a391396357c94a856711c2359a017c3e11a9a00046ba946114a900ae00183b107c200040158cab1c7636ac5798af5005e34042448e3f116e2e74019c12b096500be0158cab07c236ac0008e3b0c86000ca8081af07f224545be82130f0e271c0c18ad9173a4e4c41f8df88057000c1d883e1000200cc5398a7518ca32840178ca5112e122461d800f18ca07cc44b8a7514e62ca43d4959b080e0d64ac7802b0c6617b403681af07f22184b5b85350a563252017c64114ea29cc1d88eed144e4ca43388c810c1a56b4594812b0472029c04a81b11a2600bc03681132afa151464a403380060ec41f08033112e00fc020800f16bd010600083e11b462aa41d88aab0912333c0fa88970c9e5cc4483878716fa272442d8d8d035e559c6ca835924dd00fe019889700060ec4000803f001e07b444b864f0efa010459b8a81150a5cc43c389c910b63384203835905f600ac0c7806d036e3392020c27703da10cc0308a4514920fe4015925900d900fe44b83b115d22b942448cfb00c2003c5ca403380060ec41f0800100662aa45558da51b4600dc5af812b047212cc6678971086a00e49c98edd1b1a343c3988337229100e60c1819f24f2284c03640378c9e00da019c003006600e4095803d007e2bac57684b319f900fe11c812b0c9e0ec47768a272652243c338803f081206cc7ce82292c2218f408a8abf158200ba01fc239025607b45408a8519c2183405393930362060c1ab97a8807b20ec0f6976b007a381c012c1af07f20a5c1099259004900e6019864f00060ec4020803f00722e5c5228a49166e3bb42048a0b036608a45138049265218343388b7a807322dc01c8aeb15da33f43068409141606cc1f14041845e00fc67e88b7166d00fe0308b97007b5bc47764039916e5fb4b5a4033907607b432780030762000471b8ae915ca00cc5ca812b047212cc67d83f91d4e28745138b7d12b6243c203835704320f1408082d5064a0cac38080391dba398c0ec403983060e1c10580d711bd00ce00082651c6d009e32087391dd900964048183277201b2007c23912e1000e0018c55000602d40018bb3001e000c0128c3b112e094c0008ca1165229d444b8a7308121e6c35286410f520d6436080410242325436a8547064e5084bb889c90e462634149877705c10096001802507c23192012c00f000600045398a75194a30ec6508eed0bfe19045138a392652322c92b86730ce22ca42a28c810966142464a402186aa30ca007c0031766000c00780b4803f0c1c036400f80060f84632800f03521994001800103e620ec00f889709460d8c65085ff0c82101cac78033008620940368c9507f23e8ca80401f800232946508eed0c8222d4b11400f841e000c1f080010486003c6338b2b003e329c53d835904ee00cc1d183af07f201b44f88c42803f000465185ff0a59003e00183e118ca083c000824300060f8400789db041e2c945388359006609dc03683a3075e0fe44f88d08801f00040018ca519422ca43b1855d0bfe27b2001c00f17be000c0078d7d003e0f840008d751aaa27243c38d4d1986571c11980d70099007e0078d7d07c2007c4ed8d4c801f003c613800f00060084012889704a62f22012c03907c2101c1b184a3112e0004019804300da2abc5f681e7181e06bc1fc86c310c2301429a80248043003c00183e1004210dc21a803d007e0004027802714b629745f58bc7096607b441d86df2c061e8c0268c0d0bbe189cb1980f300da300c2ca834c809f17d45578a6114be2f2447c8812804f193c0278a4b149a2eec25986df009a2f94079854517c619cc5b08026809f3bb451c8a27265219cc29a8545009e1f944a58880809f2efcbe38bc0807f193c0008be9183a2f14be08a271322295c52c84b30dbe013460580f3004e300201ec00f000600f40f383e117da308c41d8eed2ed6289c60293292f8e0584bf9403d801e00e60008c1e804f03ac29d84c50735008600780030042009c4b883af10262f22013c00107c2000c0078021007a101c1ab804312e200b41bf8039004e01b45f681e707f2496201ecbe9183a101c1ab8971075e2f4c19b920e8043003c00182331792003c1f08bed0006003c01084290086308c6078eed0a8a22ba010c3e100022fa45068c1c801f000c1f0800f003200841b184a3112e190c129803300da062c0fd40218032190c1f08021086e35544e48787007a00fc10480d71a0201361ab84070fca200c440403f83ca07b43d18cd0807b00646aa89c716fa0f84a808daa80430d5c20383e1008600b4010897107020dfc01c80272be601b2013c78312e20e0401380170d7500e672b8c8704b2097c35382fa8043101c021802d003217fc32183e1046600846688a8719da07b417d86c31aaa00fc6734021880e010c00c85ff07c2)))) (q (q (ReplayFast.packedGroup 6 0x2eac20280110f8e2bfc5d685472d2655f400f8ba880c7003ca26840500222c44017806280230d6411987e50022046c409814d09822ed404d826d0fd634ca034d67b15b1018e5888c050f8e018a032c7ab16164a82031d6b50a8e303a02bc6411aaa001403b404d8c8255bc5d1400f8002003c71d80030002003c71e8001009a003c379405580020d82026c00f000238dc1f0800f0002368c00780011aea0004007836b1941003e026800f00e1013600780031c8a013400783e100aa36aa026c04d001e35f41f0800300ae32bc7218daf116e60445d04057809a06cc117800f1afa0f8402b8ca715e22bbc6d38405302257e40be81291732066c4a28de92d69015e1d881b3045e21ec03683e100ae57e4094810100d2365a02bc1b3045e35f402b8405045204a40808069192d015e0d9822f116e1014114810100d213a40948b8c809b003c0268ca7184a0f846d38003289a390a026c00f07c2000c0268057195e30ac6d785b31a09015e00783e11b56003c0268055816a511c680404d80060004451800f07c236ac05a8d7d116e00445ce403b8dd22fd2007c00f00761bb437c403b801e00240018cac80670bc4ae34027b02e5c8a008c03b1025003e0078011004e000c1f08033007b31945008cce804f003c00180bf1bb900460078003004e004401b9441145e28d46fe88051dda3294a318cfc806f330ca238c54802332b46bf8e411a06004401e8c28804f0ee4001800f1cca3774a888a35100a31d4a318cda801f000c007802707c236941f0804d17da31946a6803730222d7a026c3e1006631946a68d55116a0c52019c3e11b59009e3858027001e000c3208033106a0fa46a887632fc628747c092d100872fdc37a8dc6806731e45fc8d891aa200dc2528b70804f000c38585ff0c8237746a887631d3a5f8a007c00f000600044518027008600cc7209441145e1e1c026404f836622a2026c813009d00ce0199441145e28d46fe93291dda204c02640338c82350c6bf8c2900660cdc3b183b10c7a348c6fd404380863904a208a2f0f0e00ec0274051836621ea027c6411aee329456c8b968087010ca208a2f146a37f49948eed0076013662a8a5516a5010e01d8033995a35fc01b8b9e804f1c2c007883b000619046ee83fb10565104b448a35265200cc0138bf7007236e2019d57d1b9a31d40198bf6804f15745b6400f8006010c00788130bfe009cb9189c713963e049b094411a7e037c5cd40278bfe19040268eed004e004450e9449165901366839563163651345ab400f8c82013400795630aba25ec690404d9bb2513463940438bfe0ee400180011146010c1f4864100765c8c4e389c91f021e1c6fe8eed28822e6c56c8ca88087000c2ff9723138e3e04066403b86a60ebc20282a6801f17fc00797232c2631e40218dd8801f0fec6ee4003800600240078c548007000c01d40498bee5b0a021c1ed107617ac4e340338002374c3208ab71566181c0cf803316da0e8452a8dbf1392211c99f40418c8222e201fc04503da290201dc00f1aa100e69da83810c7900ce11681b30c0e067c43d832d0399009611382290bbe1d0a007c00300e2003c01280030002236c1f4402b907654041fc8d57122a0b5456e400f804a003c001800107d231d46508c3b007200ec5948dc5176606040158c9b011601bc019403b8002328401d9733191625ac994804080730fcc63a40258072003c001800107d231d4650840f007e06cc11694bd165200ec645804113a64ea401240418002328492e968f00c500fe001803907d20004388403bb01222d4c04855313922634b8d4039801e000c00083e918ea091c1228ca1187606040158c9b033e00cc19f806e806706bc1f98a732b565a742fe8c8b08ba3202015cc7500020fcc0d782df0e1632843208a7514e60fa42fb8f9724ba49644fc806f138e272430e8331014a2df46fe978b2e0629bc0808c8b0bda01cc5364025805607e443f802d004900ae0378f1708460ccc58c400f80060004004864f07d2003c0158cdb1d922db43c680e302023b245b68ab71ba61bd40128dc71a3a151c19a402f8c6232e2015c00900060fa40078ab7156600046e98181109e193c0d7802f16da00ac0198dbf007237342cd819f0c0e0c1c00b80510cae4cfc6dc85b7023220642248dc70076121a01cc1af03ce002455b8ab30bee4974a5089c902021e1c104835b01aa04ea019c009035e00bc5b681e701d61d9cb9f81890a72152c6e3856d1b7100ae00180090002374c1f4800f035e00bc5b68ab7156622b46ea80330072086c0cf802a80731d8c0d781e70cbe002455a8ab10c9e16542fb925d24b252844e389c913960fac08087871bfa53442bc927904123a9c3148cc5104a371c0c6818701b620dc40689b1021258b2019c0091baa1d8c3c18dbf22ca513c075815d206900be0f38009006e05bc349870b120e36fc5be82112ace0404be78dc6804b213c0fc840f22d606cc0c08a6f05ae547a007c00307d2002400080250012000c00083e917ee00bc0078dd303ce35544e487870c6229046df8a6f01461774067402f8002000c0048dd317ee2adc55983e9115a37546aa89c90f0e37f43188ea71b7e18749fa8a410306086c015c0170e69003e0048dd317ee2db40d6800f004b1c4466d400f806e1c2c00481e702de241c3c38b7d1392) (q (ReplayFast.packedGroup 6 0x5104517878712ba37f4af795c700ba496c42e80d925810016001800503de000c002800707c23772003c007000b002c1f0800502723542002c00b07c21904007800300020014006800907ee173463d80332e660cccbf18757114e2ca462082892d7e3202006c00b07c231d45008005800a0034004883507ea00ccb0997030bee17f40108c36801b0034005c005001600f2006c3e119b60016002800303de00341f080050025003600280078016000c6d64005800a001c00481531651001e00384a5013a0012003c0050012002c6324005801a0f8463a8005001a0f846a880030002229c003801b030206cc0fc8ab715662db40178dbf033a233a00dc19f0c0e06cc04b822d2cf239d47ce821d02b65a340ed83cb0cae03f40a78076800f000c000800d07c2229c002800b003e31d400083e10496354400380570796006c8a1400780020f8412587b5000d007e00683e118ea000400683e11aa200140078bf71aaa272431884430bbe0a046df401b87d60f846a880572c3e0f3c1899814801b002c6c38005001a08bc027400d801631940058011000a003c00d8d4d0c8235544e48dfd2fc6274c4778787106a17fc0208809080a18c4b398d8f001a080c32b85df0b71006e0058bec801b19045af8d8f2e620c1c3e381e51b1a3654115810100c5001e1f08d511606293c528802f17e60afc0e54005803600141f08dcd07c2354400381bd106a190400085f724ba01044e389c918ea203440589951f021e1c6fe8ab1156a2db4bf180e32e621d6c101861b03d207ac0c6951110560fac43a8043087a1e542a3810128fa11f428f4007801a49744e48bf718ea1e1c0c580ae800b006c0058d8700161904036801f045e49744e487871bfa31946a696732fc6080c0028183000e57e200fd25d13921e1c5f68c651a9a59cc163401b8c82003c00f83e11aa2006c01c96790dee01241f59511146a4ca43398db90a7e371a00dc641001a49744e48bf718ea1e1c38c8dfd0c625f8c6df87570035007e00580111b0d006e0c581fd040611243d7400b801651ca009c0031bb9002e00580030036004c6bf822f006d006e0058003003600dc6bf401b8026002c0018d7f0762014403685f71a15004e00580031afe002c00940118022003a009cc55289a2f7a008c4050021002e1dc83e9003e000c0058013047208bc6818b9f00c232b2009c00b0c82000c009801a804f1d3c2788c868027004c00f83b10552003a009c00b0c82000c00d8013086a10ac00f83b10772003c0d980ff1d2e08a40378129005a008c0cd9747009a0764003804b0fc21f643578d528027002c00f86410006004c00dc02b1a05004e21584e88017007c41d86410036002c11c956f07f62cdc0348c3a8017003c1ac801b003e0ee43208001006a10ac03c802700160e241c383790582004c0559441145e28d46fe93292fc61d5c3fe87f50a6a1eac339957d0b1617d4014401385820d641d88d092596392466486e500da1fd40188ee7063e020a005c00f003600d41ac842b07d6002c03980768017003c00f801b006a0ee41ac842b004e01e41f583b10c82000400980fb008e07240a380c700f601f416683290f12002c2d48a2f1bfa5f8c0328e4d05de464a03ec359063e0adc3fd85010fe901ee68480b10aee01ea013c3b11a2601b42fb802680f310ac1ac83b10772000403c80a5011e342403e808107120e1c1bc92cb1c920b0466486a500da09ec0188ee701070a8414391d6810303c4188807680fb056403d82c104921ff203dc0f104fe0a7a03cc3591dd600b4041403580360fec01a807385aa0196a208a2f12ba01740f6807a806b0ee400f801b001e0d640328073076210ec03c83fb006a0e1c778807d05560c9c3ec8be080fb0b041bc838707120ec40078003000234249658e4919921a9caca86e51e1601b403e82e5187a5f0c9f9865c80fb34ec3f182a123be5ca43b4407987f601e2039c3b106b210ec009807303b2051c0e480c7064a0cacb7a82ab010101ce1ac819b070e5304a9d80c707f60cac3ec8d4480cb003c00f83b106b2006c1dc8003000201940168083014a023c0538d0900fa0fec01a8389070e0de49658e4905823bc466486a50d4e56543728f0b04f65cf432e8c3d00e500d63209449143a5f8c3ab8d2f05ee00d203ec14702b201f4b38872e810704ac1d8883b0c82344c0ec806d032a17dc41583fb2882570c51a8535100a05c4080811704322a02040c7d91cad01f619589372eee097a03dc1f31875009e1d8864103b2060cab78027187501e609b8b291d022cda03bcd7b1c8e3582039c7e31a760a3c15091b88037007c1d883b90c82003c0d9822f00a201b492e89c91bfa5f8c00282592bf210140a681690626066c00d402382fa008c12a8a7d0fb21f82026c6350c4e066c026853103b101be0d980c529820762026c6350c4e06cc0cd81d9018a516a00fc01f0006013403785ff2e46271c5be95011a0501be001801f185101ae2278dc880c75db417b9856809b51cc00f8003001e10140088641009a17fcb9189c90f0e2e7c56c8cac809b20ec5db8b1503da5dacb5a8c090a8e1f1c609401f8772007c1f44033943a2054513401f803e01ac02681ed0c820feca208a2f0f0e25746fe805d00665f8a00fc00f00c6007c035c5ff1a15007e3209441145e28d46fe93292446) (ReplayFast.packedGroup 5 0x540466d400580060f941f380051b0d001e00183e72706190c6a8842d04121e1c4e4800710ae2da451e8a3f16ca17dc49786c30a6a2d9c2c987a703be20b43ba871b0fe5001e3218049000e19cc7b2854b16c5001e5b2885b1b610016005800307ce001c9c18039009208b400281ed0c8635441f2867513921e1c2018209040e035c0c18edd1b7e196c3bc857f2e7a11bc9658b3a800b0014005c1ed000e000c9c1864307ce3544459925d13921e1c56c800307ce2db2002c00307ce001c9c18039009207b43218d510cea27243c384030412249406b800307ce4e0c01c80490cea271c7c0807f045a000400183e711564e0c01c80490cea271c7c0865b0016455c2b38005288236ea005c22d0a6a36cc08e84c902d60264a91400780060f9c1f28d870016190c00183e71aa207b4003800f1aaa27243c38ad908060824103803f01ae060c40f8011085a5dd45b840118006207c72984490cb24cf42ed850307ce514c08d835b140a370c6dd806b2b71003e003800b00060f9ca298bf88017000c1f383e51b0e003c321800307ce354400081ed0022092c0058d5513921e1c56c84030412081c51e8a3f16e22d9401f80d70306141436f88810cb6207c28187030b22594c23194c500b500460f6864300060f9c6a88bf71aaa27243c384030412081c01f80d71baa190c0078d5513921e1c0c180110006207c72984490cb24cf42ef85dd02360f9c00085571bba2acc6df8411136e4b8400b80250f860d2c6e38703269a24c424386d71a3a201c03a816706f20dd416940118006196440f933d0bbe1774281859b023619b41f38d5107ca00046dd8aad1b62210c20892e1002e00943e1834b0e06476c49886d7100e059c0a1400f80060f9400383e71b0d003600183e707ca361a005cb03116e00ea003c643001617f4003400b83da190c00183e71aa22fdc6aa89c90f0e100c103803f0306140c6dc400589d20fac00183e7270600e402483e51b8e361c6ee853f2c41000e00180050031000e005800500063912005c00b000a017a005c00500e20014655800b000a0f8400694471b5500360028d008017001408280050016014c63b400b801606cc002800f2bf208bc1ac83b1080a580c15480111afa0484016806f0046066c0ec804b004d002e0028071000a32ac005800507c251346d5400b800a309a003cf8b2881001600380030002001471e400780020014650800500aa003c002800b07c21eec000800d1a922d3c0038c50801b0f840008da30002003465040118f560d3a006c64f0002378c5ca400b80220f840028001001631845008ccc8017554c0008cfa800f07b432783fb106a))) (q (q (ReplayFast.packedGroup 4 0x1712009c005001230ea006c2b1000a000400680050012000c5d98c810bfe5e842e2400d856249740048aaf001a31f44fc8129251660a2008c00925d22eca005c00f00160012007c3ed0009003692e8aaf0cf1002e20f841d074e001e00482e31761001600183e718ea003400580050c86000c1f38d51000207b40088247001e4e0c0098891002a10b40038209120e2df4a808cd50142019a00ac0031122210cbba93e907163bbca2e40138006003c9c1801103da001432183e71aa222cc92e89c90f0e2b6402c944716e1004600183e71aa2004c00893831b7e100c3c389c924ba3732008c01303da002c002800307ce354400894471bba50e45fb8dbf1b8e17fc361401199aa00445de401383da002c002864300060f9c32f84d50ef2004c9c180450b2a17dc92e89c713922df43c387190412035c8e8973d098611244b085ad10822024bba950119bd004e00580030ef207b4002864307ce35441f28001048a004c4e487870412035c8e892c506b661b2005c00d0016000c007938307ce354400a8dbd1b96284c201401580060f9c6a8800503da003c9c1800b002a55c40d3401599b2335403385511191002e001800f27061354022925d138e2df4002800a802735545fb4011802a3552007c003000a0f9c5fb8d55138e2df4001800b87ce) (ReplayFast.packedGroup 2 0x24001800b270632b43588c9a80170014004801d1959001e001800500120f946328003000e4e0c0028009001e3294002800900165e6c62a400b800a00244b5932924ba326a003c0050012000c1f28c65000a00246528003000a003c005896316fa00444b5932924ba00241588013001a001c19d85ff091e)) (q (ReplayFast.packedGroup 1 0x2400183e518ca001c001800b000a003c9c180091936247c006400f800e000c005800500122ecc6e2800da8a630ea005c0050012000c1f28c65000a) (ReplayFast.packedGroup 0 0x1000a3284000800500060f9c1b04005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42660 : (runProg 6 (evenMask 217) (s42660,get4 s42660 0) p42660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h60 h64 h78 h86 h87 h90 h91 h94 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u49 Z2902 49),Z6963,(R u1 Z3 1)⟩,⟨Z676,Z3828,Z7648,Z676⟩,⟨Z1601,Z5031,Z1601,Z1601⟩,⟨(R u43 Z2251 43),(R (R Z5825 u60 60) u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z161,Z3239,Z7167,Z161⟩,⟨Z991,(R (R Z4242 u60 60) u124 124),Z991,Z991⟩,⟨(R u107 Z1818 107),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2478,Z6096,Z2478,Z2478⟩⟩,⟨⟨Z300,Z3434,(R Z7329 u16 16),Z300⟩,⟨(R u87 Z1177 87),Z4734,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1985,(R (R Z5310 u60 60) u124 124),Z1985,Z1985⟩,⟨(R u113 Z2614 113),Z6540,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z3654,Z7417,Z455⟩,⟨(R u94 (R u90 Z1345 90) 94),(R (R Z4880 u60 60) u124 124),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨Z2092,(R Z5508 u86 86),Z2092,Z2092⟩,⟨(R Z2783 u86 86),Z6823,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u90 Z2992 90),Z7012,(R u65 Z26 65)⟩,⟨Z767,Z3875,(R Z7747 u64 64),Z767⟩,⟨(R (R Z1650 u16 16) u64 64),Z5049,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2313 109),(R (R Z5851 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z182,Z3310,Z7190,Z182⟩,⟨Z1007,(R (R (R Z4359 u60 60) u86 86) u124 124),Z1007,Z1007⟩,⟨Z1867,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1867,Z1867⟩,⟨(R u49 Z2502 49),(R Z6232 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3489,(R Z7348 u16 16),(R u87 Z340 87)⟩,⟨(R u87 Z1193 87),(R Z4759 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2020,Z5381,Z2020,Z2020⟩,⟨Z2666,(R Z6700 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u90 Z505 90),Z3691,Z7462,(R u90 Z505 90)⟩,⟨(R u27 Z1385 27),Z4903,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5742,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2818,Z6872,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u45 Z3121 45),(R Z7055 u16 16),(R u1 Z43 1)⟩,⟨(R Z824 u78 78),Z4016,(R Z7822 u64 64),(R Z824 u78 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5085 u60 60) u78 78) u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2332 45),(R (R Z5870 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3326,(R Z7293 u16 16),(R u1 Z213 1)⟩,⟨Z1031,(R (R Z4612 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1889,(R Z5218 u86 86),Z1889,Z1889⟩,⟨(R u113 Z2521 113),(R Z6276 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3531,(R Z7375 u16 16),(R Z377 u16 16)⟩,⟨Z1219,Z4793,Z1219,Z1219⟩,⟨Z2055,(R (R Z5415 u60 60) u124 124),Z2055,Z2055⟩,⟨(R u49 Z2700 49),(R Z6765 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z586 u16 16),Z3739,(R Z7511 u64 64),(R Z586 u16 16)⟩,⟨Z1483,Z4930,Z1483,Z1483⟩,⟨(R u43 Z2212 43),Z5766,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2844,Z6905,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3184 u30 30) u64 64),Z7077,(R u1 Z91 1)⟩,⟨Z896,(R (R Z4112 u60 60) u124 124),Z896,Z896⟩,⟨Z1774,(R Z5143 u78 78),Z1774,Z1774⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6028 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z258,Z3385,(R Z7310 u16 16),Z258⟩,⟨(R u87 Z1082 87),Z4696,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1956,(R (R Z5282 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u113 Z2553 113),Z6352,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z396,Z3613,(R Z7392 u16 16),Z396⟩,⟨Z1246,Z4858,Z1246,Z1246⟩,⟨Z2076,(R Z5486 u86 86),Z2076,Z2076⟩,⟨Z2748,Z6787,Z2748,Z2748⟩⟩,⟨⟨Z616,Z3794,Z7574,Z616⟩,⟨(R u94 (R u90 Z1546 90) 94),Z5002,(R u94 (R u90 Z1546 90) 94),(R u94 (R u90 Z1546 90) 94)⟩,⟨(R u107 Z2232 107),Z5789,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2877,(R (R Z6931 u16 16) u64 64),Z2877,Z2877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2946,(R Z6970 u64 64),(R u1 Z8 1)⟩,⟨(R (R Z695 u16 16) u30 30),Z3842,Z7661,(R (R Z695 u16 16) u30 30)⟩,⟨Z1608,Z5035,Z1608,Z1608⟩,⟨(R u107 Z2273 107),Z5833,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z165,Z3260,(R Z7175 u16 16),Z165⟩,⟨Z995,Z4273,Z995,Z995⟩,⟨Z1833,(R Z5168 u78 78),Z1833,Z1833⟩,⟨Z2482,Z6110,Z2482,Z2482⟩⟩,⟨⟨Z318,Z3452,(R Z7333 u16 16),Z318⟩,⟨(R u87 Z1181 87),Z4744,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1989,Z5363,Z1989,Z1989⟩,⟨Z2634,Z6608,Z2634,Z2634⟩⟩,⟨⟨Z470,Z3670,Z7423,Z470⟩,⟨(R u94 (R u90 Z1351 90) 94),Z4885,(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨Z2096,Z5716,Z2096,Z2096⟩,⟨Z2787,(R Z6828 u64 64),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u43 Z3016 43),Z7022,(R u65 Z30 65)⟩,⟨Z775,Z3879,Z7756,Z775⟩,⟨(R u94 Z1654 94),(R (R Z5055 u60 60) u124 124),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u109 Z2319 109),Z5856,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z186,Z3314,Z7203,Z186⟩,⟨Z1017,(R (R Z4542 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1876,(R Z5189 u78 78),Z1876,Z1876⟩,⟨(R u113 Z2508 113),(R Z6240 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3496,(R Z7354 u16 16),(R u87 Z346 87)⟩,⟨(R u87 Z1197 87),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2038,Z5392,Z2038,Z2038⟩,⟨(R Z2675 u124 124),Z6718,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u43 Z519 43),Z3712,Z7476,(R u43 Z519 43)⟩,⟨(R u27 Z1421 27),(R Z4912 u78 78),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨Z2174,Z5749,Z2174,Z2174⟩,⟨(R u87 Z2822 87),(R Z6882 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z3141 109),(R Z7061 u16 16),(R u65 Z63 65)⟩,⟨Z828,(R (R Z4040 u60 60) u124 124),Z7834,Z828⟩,⟨Z1731,(R (R Z5093 u78 78) u86 86),Z1731,Z1731⟩,⟨(R u45 Z2336 45),Z5956,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3351,(R Z7297 u16 16),(R u65 Z227 65)⟩,⟨Z1035,(R (R Z4662 u60 60) u124 124),Z1035,Z1035⟩,⟨(R u109 Z1918 109),Z5258,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2525 49),(R Z6286 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z381,Z3553,(R Z7380 u16 16),Z381⟩,⟨(R Z1223 u23 23),(R Z4802 u86 86),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2059,(R Z5459 u86 86),Z2059,Z2059⟩,⟨(R u113 Z2714 113),(R Z6769 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3759,Z7527,(R Z591 u16 16)⟩,⟨(R u94 Z1493 94),(R (R Z4934 u60 60) u124 124),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u43 Z2217 43),Z5773,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2856,(R Z6918 u16 16),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u94 Z3199 94),Z7089,(R u65 Z117 65)⟩,⟨(R Z907 u26 26),(R Z4165 u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1778,(R Z5147 u78 78),Z1778,Z1778⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6040 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z265,Z3393,(R Z7316 u16 16),Z265⟩,⟨Z1098,(R (R Z4700 u60 60) u124 124),Z1098,Z1098⟩,⟨Z1965,Z5292,Z1965,Z1965⟩,⟨(R u113 Z2557 113),(R Z6400 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z400,Z3617,(R (R Z7396 u16 16) u64 64),Z400⟩,⟨(R u27 Z1266 27),Z4862,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2080,(R Z5492 u86 86),Z2080,Z2080⟩,⟨Z2755,Z6794,Z2755,Z2755⟩⟩,⟨⟨(R u45 Z625 45),Z3800,Z7607,(R u45 Z625 45)⟩,⟨(R u94 (R (R Z1569 u78 78) u86 86) 94),Z5007,(R u94 (R (R Z1569 u78 78) u86 86) 94),(R u94 (R (R Z1569 u78 78) u86 86) 94)⟩,⟨(R u107 Z2236 107),Z5798,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2881,Z6936,Z2881,Z2881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z2970 u26 26) u60 60),Z6976,(R u1 Z18 1)⟩,⟨(R Z746 u16 16),Z3848,(R Z7672 u64 64),(R Z746 u16 16)⟩,⟨(R u87 Z1618 87),Z5040,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2300 45),Z5838,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z173,Z3292,(R Z7181 u16 16),Z173⟩,⟨Z999,(R (R Z4302 u60 60) u124 124),Z999,Z999⟩,⟨Z1850,(R Z5173 u78 78),Z1850,Z1850⟩,⟨Z2486,Z6124,Z2486,Z2486⟩⟩,⟨⟨(R u87 Z329 87),Z3458,(R Z7338 u16 16),(R u87 Z329 87)⟩,⟨(R u87 Z1185 87),(R (R Z4748 u60 60) u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1993,Z5371,Z1993,Z1993⟩,⟨(R Z2650 u60 60),Z6624,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z483 u26 26),Z3677,Z7430,(R Z483 u26 26)⟩,⟨(R u27 Z1361 27),(R (R Z4891 u60 60) u124 124),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2100,Z5730,Z2100,Z2100⟩,⟨Z2795,Z6843,Z2795,Z2795⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3047 u91 91) u124 124),Z7027,Z35⟩,⟨Z810,Z3883,Z7799,Z810⟩,⟨(R u94 Z1664 94),(R Z5064 u78 78),(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u109 Z2324 109),(R (R Z5860 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z190,Z3318,Z7234,Z190⟩,⟨Z1021,(R (R Z4577 u60 60) u124 124),Z1021,Z1021⟩,⟨Z1880,Z5197,Z1880,Z1880⟩,⟨(R u113 Z2512 113),(R Z6248 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z356,Z3505,(R Z7358 u16 16),Z356⟩,⟨Z1201,Z4774,Z1201,Z1201⟩,⟨Z2047,Z5397,Z2047,Z2047⟩,⟨(R Z2679 u124 124),(R Z6730 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u107 Z542 107),Z3718,Z7483,(R u107 Z542 107)⟩,⟨(R u90 Z1451 90),(R Z4917 u78 78),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2178,Z5753,Z2178,Z2178⟩,⟨(R u87 Z2829 87),Z6888,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 Z3150 109),(R Z7066 u16 16),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4084,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,(R (R Z5097 u78 78) u86 86),Z1754,Z1754⟩,⟨(R u109 Z2356 109),Z5976,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3359,(R Z7302 u16 16),(R u65 Z237 65)⟩,⟨Z1040,(R (R Z4683 u60 60) u124 124),Z1040,Z1040⟩,⟨(R u109 Z1931 109),Z5266,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2529 49),Z6296,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z386,Z3561,(R Z7384 u16 16),Z386⟩,⟨(R u87 Z1232 87),(R Z4809 u86 86),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2063,(R (R (R Z5470 u60 60) u86 86) u124 124),Z2063,Z2063⟩,⟨(R u113 Z2725 113),(R Z6774 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z603,Z3763,Z7552,Z603⟩,⟨(R u94 Z1498 94),Z4946,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u43 Z2223 43),Z5778,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2864 u64 64),(R Z6922 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3205,Z7102,(R u65 Z130 65)⟩,⟨(R u90 Z929 90),(R Z4172 u78 78),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1782,(R Z5151 u78 78),Z1782,Z1782⟩,⟨(R Z2456 u64 64),Z6064,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z277,Z3412,(R Z7320 u16 16),Z277⟩,⟨Z1105,Z4716,Z1105,Z1105⟩,⟨Z1969,Z5299,Z1969,Z1969⟩,⟨(R u49 Z2579 49),(R Z6448 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z404,Z3632,Z7405,Z404⟩,⟨(R u90 Z1287 90),Z4867,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2084,(R Z5498 u86 86),Z2084,Z2084⟩,⟨Z2763,Z6800,Z2763,Z2763⟩⟩,⟨⟨(R u45 Z633 45),Z3816,Z7627,(R u45 Z633 45)⟩,⟨Z1576,Z5011,Z1576,Z1576⟩,⟨(R u107 Z2240 107),Z5805,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2886,Z6941,Z2886,Z2886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u90 Z2982 90),Z6986,(R u65 Z22 65)⟩,⟨Z750,Z3866,(R Z7687 u64 64),Z750⟩,⟨(R (R Z1646 u16 16) u30 30),Z5045,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2309 45),Z5842,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z178,Z3300,(R Z7185 u16 16),Z178⟩,⟨Z1003,(R Z4350 u86 86),Z1003,Z1003⟩,⟨Z1859,(R Z5177 u78 78),Z1859,Z1859⟩,⟨(R u49 Z2493 49),(R Z6168 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z333,Z3464,(R (R Z7342 u16 16) u64 64),Z333⟩,⟨(R u87 Z1189 87),(R Z4752 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1997,Z5375,Z1997,Z1997⟩,⟨(R Z2654 u60 60),(R Z6649 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u90 Z495 90),Z3683,Z7447,(R u90 Z495 90)⟩,⟨(R u27 Z1367 27),Z4899,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5738,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2810 u23 23),(R Z6868 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u45 Z3113 45),Z7038,(R u1 Z39 1)⟩,⟨Z820,(R (R Z3962 u60 60) u124 124),Z7813,Z820⟩,⟨Z1669,(R Z5069 u78 78),Z1669,Z1669⟩,⟨(R u109 Z2328 109),Z5864,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z194,Z3322,(R Z7271 u64 64),Z194⟩,⟨Z1026,Z4592,Z1026,Z1026⟩,⟨Z1885,(R Z5211 u86 86),Z1885,Z1885⟩,⟨(R u113 Z2516 113),(R Z6261 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z366,Z3521,(R Z7371 u16 16),Z366⟩,⟨Z1215,Z4782,Z1215,Z1215⟩,⟨Z2051,(R (R Z5409 u60 60) u124 124),Z2051,Z2051⟩,⟨(R u49 Z2687 49),(R Z6748 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3724,Z7504,(R u107 Z556 107)⟩,⟨Z1466,(R Z4922 u86 86),Z1466,Z1466⟩,⟨Z2204,(R (R Z5758 u60 60) u124 124),Z2204,Z2204⟩,⟨Z2834,Z6898,Z2834,Z2834⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3180 u30 30) u64 64),Z7071,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4104,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1769,(R (R Z5101 u78 78) u86 86),Z1769,Z1769⟩,⟨(R u109 Z2361 109),Z6000,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z249,Z3378,(R (R Z7306 u16 16) u64 64),Z249⟩,⟨(R Z1064 u23 23),Z4690,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1949,Z5273,Z1949,Z1949⟩,⟨(R u113 Z2549 113),Z6320,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z392,Z3587,(R Z7388 u16 16),Z392⟩,⟨(R u87 Z1236 87),Z4849,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2067,(R (R (R Z5478 u60 60) u86 86) u124 124),Z2067,Z2067⟩,⟨Z2736,(R (R Z6778 u16 16) u64 64),Z2736,Z2736⟩⟩,⟨⟨Z612,Z3769,(R Z7563 u64 64),Z612⟩,⟨Z1503,(R Z4958 u86 86),Z1503,Z1503⟩,⟨(R u107 Z2227 107),Z5785,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2868,(R Z6927 u16 16),Z2868,Z2868⟩⟩⟩,⟨⟨⟨Z152,(R Z3235 u64 64),Z7159,Z152⟩,⟨(R u87 Z968 87),(R Z4183 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u43 Z1793 43),(R Z5156 u78 78),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6076,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z296 u86 86),Z3418,(R Z7325 u16 16),(R Z296 u86 86)⟩,⟨Z1114,(R (R Z4726 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1979,Z5303,Z1979,Z1979⟩,⟨(R u113 Z2602 113),Z6484,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3639,Z7411,(R u1 Z423 1)⟩,⟨(R u94 (R u90 Z1338 90) 94),Z4872,(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨Z2088,(R Z5504 u86 86),Z2088,Z2088⟩,⟨Z2774,(R Z6805 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u109 Z660 109),Z3823,Z7644,(R u109 Z660 109)⟩,⟨(R u27 Z1584 27),Z5020,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u43 Z2244 43),(R (R Z5814 u60 60) u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2890,Z6953,Z2890,Z2890⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2934 113),Z6965,(R u1 Z4 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z3829,Z7649,(R (R Z692 u16 16) u30 30)⟩,⟨Z1602,Z5032,Z1602,Z1602⟩,⟨(R u107 Z2269 107),(R (R Z5829 u60 60) u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z162,Z3244,Z7170,Z162⟩,⟨Z992,(R (R Z4243 u60 60) u124 124),Z992,Z992⟩,⟨(R u107 Z1819 107),(R Z5163 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2479,(R Z6097 u64 64),Z2479,Z2479⟩⟩,⟨⟨Z304,Z3436,(R Z7330 u16 16),Z304⟩,⟨(R u87 Z1178 87),Z4741,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1986,(R (R Z5311 u60 60) u124 124),Z1986,Z1986⟩,⟨(R u113 Z2616 113),Z6552,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,Z3660,Z7419,Z459⟩,⟨(R u94 (R u90 Z1346 90) 94),Z4881,(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨Z2093,Z5708,Z2093,Z2093⟩,⟨(R Z2784 u86 86),Z6824,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2993 u124 124),(R Z7015 u64 64),(R u65 Z27 65)⟩,⟨Z772,Z3876,(R Z7753 u64 64),Z772⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5051 u60 60) u124 124),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2315 109),Z5853,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z183,(R Z3311 u124 124),Z7195,Z183⟩,⟨Z1008,(R (R (R Z4360 u60 60) u86 86) u124 124),Z1008,Z1008⟩,⟨Z1869,(R Z5185 u78 78),Z1869,Z1869⟩,⟨(R u49 Z2505 49),(R Z6234 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z341,Z3491,(R Z7349 u16 16),Z341⟩,⟨(R u87 Z1194 87),(R Z4761 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2021,Z5384,Z2021,Z2021⟩,⟨Z2667,(R Z6712 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R Z507 u78 78),Z3707,Z7464,(R Z507 u78 78)⟩,⟨Z1413,(R Z4904 u78 78),Z1413,Z1413⟩,⟨Z2155,(R (R Z5744 u60 60) u124 124),Z2155,Z2155⟩,⟨Z2819,(R Z6873 u64 64),Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 Z3134 109),(R Z7056 u16 16),(R u1 Z44 1)⟩,⟨(R Z825 u78 78),(R (R Z4037 u60 60) u124 124),Z7823,(R Z825 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5086 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2333 45),Z5871,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3327,(R Z7294 u16 16),(R u65 Z221 65)⟩,⟨Z1032,Z4624,Z1032,Z1032⟩,⟨Z1890,(R (R (R Z5219 u60 60) u86 86) u124 124),Z1890,Z1890⟩,⟨Z2522,(R Z6278 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R Z378 u16 16),Z3545,(R (R Z7376 u16 16) u64 64),(R Z378 u16 16)⟩,⟨Z1220,Z4795,Z1220,Z1220⟩,⟨Z2056,(R (R Z5416 u60 60) u124 124),Z2056,Z2056⟩,⟨(R u113 Z2708 113),(R Z6766 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3741,Z7512,(R Z587 u16 16)⟩,⟨(R Z1489 u30 30),Z4931,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2213 43),Z5767,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2847,Z6910,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u94 Z3188 94),Z7078,(R u1 Z100 1)⟩,⟨(R Z904 u26 26),Z4114,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1775,(R Z5144 u78 78),Z1775,Z1775⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6032,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z261,Z3388,(R Z7313 u16 16),Z261⟩,⟨(R u87 Z1083 87),(R (R Z4697 u60 60) u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1959,Z5288,Z1959,Z1959⟩,⟨(R u113 Z2554 113),Z6356,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z397,Z3614,(R Z7393 u16 16),Z397⟩,⟨Z1247,Z4859,Z1247,Z1247⟩,⟨Z2077,(R Z5487 u86 86),Z2077,Z2077⟩,⟨Z2749,Z6788,Z2749,Z2749⟩⟩,⟨⟨Z617,Z3795,(R Z7577 u64 64),Z617⟩,⟨(R u94 Z1549 94),Z5004,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u107 Z2233 107),Z5792,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2878,Z6933,Z2878,Z2878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2952,Z6972,(R u1 Z9 1)⟩,⟨(R Z696 u30 30),Z3843,Z7662,(R Z696 u30 30)⟩,⟨(R u87 Z1612 87),Z5037,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u107 Z2275 107),(R (R Z5835 u60 60) u124 124),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z166,Z3261,(R Z7176 u16 16),Z166⟩,⟨Z996,Z4274,Z996,Z996⟩,⟨Z1837,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1837,Z1837⟩,⟨Z2483,Z6112,Z2483,Z2483⟩⟩,⟨⟨(R Z321 u23 23),Z3454,(R Z7335 u16 16),(R Z321 u23 23)⟩,⟨(R u87 Z1182 87),Z4745,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1990,Z5365,Z1990,Z1990⟩,⟨Z2640,Z6612,Z2640,Z2640⟩⟩,⟨⟨Z472,Z3671,Z7424,Z472⟩,⟨(R u94 (R u90 Z1352 90) 94),(R (R Z4886 u60 60) u124 124),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨Z2097,Z5719,Z2097,Z2097⟩,⟨Z2789,Z6833,Z2789,Z2789⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u43 (R u27 Z3018 27) 43),Z7023,(R u65 Z31 65)⟩,⟨Z776,Z3880,(R Z7758 u64 64),Z776⟩,⟨(R u94 Z1655 94),Z5056,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u109 Z2320 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z187,(R Z3315 u124 124),Z7205,Z187⟩,⟨Z1018,(R (R Z4544 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1877,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1877,Z1877⟩,⟨(R u113 Z2509 113),(R Z6242 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z348,Z3498,(R Z7355 u16 16),Z348⟩,⟨(R u87 Z1198 87),(R Z4766 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2043,Z5393,Z2043,Z2043⟩,⟨(R Z2676 u124 124),Z6721,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u43 Z521 43),Z3713,Z7477,(R u43 Z521 43)⟩,⟨Z1430,(R Z4913 u78 78),Z1430,Z1430⟩,⟨Z2175,(R (R Z5750 u60 60) u124 124),Z2175,Z2175⟩,⟨(R u87 Z2823 87),(R Z6885 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u109 Z3143 109),(R Z7063 u16 16),(R u65 Z64 65)⟩,⟨(R Z829 u78 78),Z4078,Z7837,(R Z829 u78 78)⟩,⟨Z1742,(R (R Z5094 u78 78) u86 86),Z1742,Z1742⟩,⟨(R u45 Z2337 45),Z5960,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3352,(R Z7299 u16 16),(R u65 Z231 65)⟩,⟨Z1036,(R (R Z4664 u60 60) u124 124),Z1036,Z1036⟩,⟨(R u109 Z1924 109),Z5262,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2526 49),(R Z6288 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z382,Z3555,(R Z7381 u16 16),Z382⟩,⟨(R Z1224 u23 23),(R Z4805 u86 86),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2060,(R Z5460 u86 86),Z2060,Z2060⟩,⟨(R u113 Z2718 113),(R Z6771 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z593,Z3760,Z7529,Z593⟩,⟨(R u94 Z1494 94),Z4935,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u43 Z2218 43),Z5775,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2859,(R Z6919 u16 16),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u94 Z3200 94),Z7090,(R u65 Z118 65)⟩,⟨(R Z908 u26 26),(R Z4166 u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1779,(R Z5148 u78 78),Z1779,Z1779⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6044,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z267,Z3394,(R Z7317 u16 16),Z267⟩,⟨Z1099,(R (R Z4710 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1966,(R (R Z5295 u60 60) u124 124),Z1966,Z1966⟩,⟨(R u113 Z2558 113),Z6404,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z401,Z3618,Z7398,Z401⟩,⟨(R u27 Z1267 27),Z4864,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2081,(R Z5494 u86 86),Z2081,Z2081⟩,⟨Z2756,Z6795,Z2756,Z2756⟩⟩,⟨⟨(R u45 Z627 45),Z3810,Z7608,(R u45 Z627 45)⟩,⟨Z1572,Z5008,Z1572,Z1572⟩,⟨(R u107 Z2237 107),(R (R Z5799 u60 60) u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2883,Z6938,Z2883,Z2883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2971 u26 26),Z6978,(R u65 Z19 65)⟩,⟨(R Z747 u16 16),Z3849,(R Z7677 u64 64),(R Z747 u16 16)⟩,⟨(R Z1621 u91 91),Z5041,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u45 Z2301 45),Z5839,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z175,Z3293,(R Z7182 u16 16),Z175⟩,⟨Z1000,(R (R Z4304 u60 60) u124 124),Z1000,Z1000⟩,⟨Z1853,(R Z5174 u78 78),Z1853,Z1853⟩,⟨(R u49 Z2490 49),Z6140,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z330,Z3460,(R Z7339 u16 16),Z330⟩,⟨(R u87 Z1186 87),Z4749,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1994,Z5372,Z1994,Z1994⟩,⟨Z2651,(R Z6628 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R Z484 u26 26),Z3679,(R Z7433 u64 64),(R Z484 u26 26)⟩,⟨(R u27 Z1362 27),Z4894,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2101,Z5732,Z2101,Z2101⟩,⟨Z2801,(R Z6847 u64 64),Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3105,Z7032,(R u1 Z36 1)⟩,⟨Z811,Z3884,Z7804,Z811⟩,⟨(R u94 Z1665 94),(R Z5065 u78 78),(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u109 Z2325 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z191,Z3319,(R Z7237 u64 64),Z191⟩,⟨Z1022,(R (R Z4578 u60 60) u124 124),Z1022,Z1022⟩,⟨Z1882,Z5198,Z1882,Z1882⟩,⟨(R u113 Z2513 113),(R Z6252 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z359,Z3506,(R Z7360 u16 16),Z359⟩,⟨Z1212,Z4776,Z1212,Z1212⟩,⟨Z2048,Z5399,Z2048,Z2048⟩,⟨(R Z2680 u124 124),(R Z6732 u16 16),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u107 Z545 107),Z3719,(R Z7485 u64 64),(R u107 Z545 107)⟩,⟨(R u90 Z1453 90),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2201,Z5754,Z2201,Z2201⟩,⟨Z2830,Z6895,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u109 Z3151 109),(R (R Z7067 u16 16) u64 64),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4098,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,(R (R Z5098 u78 78) u86 86),Z1755,Z1755⟩,⟨(R u109 Z2357 109),Z5980,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3372,(R Z7303 u16 16),(R u65 Z239 65)⟩,⟨Z1041,(R (R Z4684 u60 60) u124 124),Z1041,Z1041⟩,⟨Z1939,Z5267,Z1939,Z1939⟩,⟨(R u49 Z2530 49),Z6300,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z387,Z3572,(R Z7385 u16 16),Z387⟩,⟨(R u87 Z1233 87),(R (R (R Z4810 u60 60) u86 86) u124 124),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2064,(R Z5473 u86 86),Z2064,Z2064⟩,⟨(R u113 Z2726 113),(R Z6775 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z605,Z3764,(R Z7556 u64 64),Z605⟩,⟨(R u94 Z1499 94),Z4947,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u43 Z2224 43),(R (R Z5780 u60 60) u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2865 u64 64),(R Z6924 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3211,Z7104,Z139⟩,⟨(R Z932 u86 86),(R (R (R Z4178 u60 60) u78 78) u124 124),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1784,(R Z5153 u78 78),Z1784,Z1784⟩,⟨(R Z2457 u16 16),Z6070,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z286,Z3413,(R Z7321 u16 16),Z286⟩,⟨Z1107,(R (R Z4722 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1972,(R (R Z5300 u60 60) u124 124),Z1972,Z1972⟩,⟨(R u49 Z2587 49),Z6456,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z405,Z3633,Z7406,Z405⟩,⟨(R Z1306 u91 91),Z4868,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2085,(R Z5499 u86 86),Z2085,Z2085⟩,⟨Z2768,Z6801,Z2768,Z2768⟩⟩,⟨⟨(R u45 Z634 45),Z3817,Z7633,(R u45 Z634 45)⟩,⟨(R u27 Z1578 27),Z5013,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u107 Z2241 107),Z5806,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2887,Z6942,Z2887,Z2887⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2989,Z6988,(R u65 Z23 65)⟩,⟨Z752,Z3868,Z7718,Z752⟩,⟨(R (R Z1647 u30 30) u64 64),Z5046,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 Z2310 45),(R (R Z5844 u60 60) u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z179,Z3304,(R Z7186 u16 16),Z179⟩,⟨Z1004,(R Z4352 u86 86),Z1004,Z1004⟩,⟨Z1862,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1862,Z1862⟩,⟨(R u49 Z2495 49),(R Z6170 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3465,(R Z7343 u16 16),(R u87 Z334 87)⟩,⟨(R u87 Z1190 87),(R (R Z4753 u78 78) u86 86),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2006,Z5378,Z2006,Z2006⟩,⟨Z2660,Z6657,Z2660,Z2660⟩⟩,⟨⟨(R u90 Z499 90),Z3684,Z7448,(R u90 Z499 90)⟩,⟨(R u27 Z1371 27),Z4900,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5739,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2815,Z6869,Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u45 Z3115 45),Z7050,(R u1 Z40 1)⟩,⟨Z821,(R Z3980 u78 78),(R Z7814 u64 64),Z821⟩,⟨Z1676,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1676,Z1676⟩,⟨Z2329,(R (R Z5866 u60 60) u124 124),Z2329,Z2329⟩⟩,⟨⟨(R u1 Z195 1),Z3323,Z7272,(R u1 Z195 1)⟩,⟨Z1027,Z4596,Z1027,Z1027⟩,⟨Z1886,(R Z5214 u86 86),Z1886,Z1886⟩,⟨(R u113 Z2517 113),(R Z6264 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z369,Z3522,(R Z7372 u16 16),Z369⟩,⟨Z1216,Z4788,Z1216,Z1216⟩,⟨Z2052,Z5410,Z2052,Z2052⟩,⟨(R u49 Z2688 49),Z6750,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z559 u91 91),Z3733,Z7505,(R Z559 u91 91)⟩,⟨Z1477,Z4926,Z1477,Z1477⟩,⟨Z2205,Z5760,Z2205,Z2205⟩,⟨Z2840,(R Z6901 u16 16),Z2840,Z2840⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3181 u30 30) u64 64),Z7072,Z87⟩,⟨(R u113 (R u65 Z876 65) 113),Z4106,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,(R Z5138 u78 78),Z1770,Z1770⟩,⟨(R u109 Z2363 109),Z6006,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z255,Z3380,(R Z7307 u16 16),Z255⟩,⟨(R Z1065 u23 23),Z4691,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1950,(R (R Z5274 u60 60) u124 124),Z1950,Z1950⟩,⟨(R u113 Z2550 113),Z6332,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z393,Z3589,(R Z7389 u16 16),Z393⟩,⟨(R u87 Z1237 87),Z4851,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2068,(R Z5481 u86 86),Z2068,Z2068⟩,⟨Z2743,Z6779,Z2743,Z2743⟩⟩,⟨⟨Z613,Z3773,Z7567,Z613⟩,⟨Z1506,(R Z4960 u86 86),Z1506,Z1506⟩,⟨(R u107 Z2228 107),(R (R Z5786 u60 60) u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2870,(R Z6928 u16 16),Z2870,Z2870⟩⟩⟩,⟨⟨⟨Z158,(R Z3236 u64 64),Z7160,Z158⟩,⟨(R Z986 u91 91),(R Z4184 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u43 Z1801 43),(R Z5158 u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2475,Z6084,Z2475,Z2475⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3420,(R Z7326 u16 16),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1121 u30 30),(R (R Z4727 u60 60) u124 124),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1981,(R (R Z5304 u60 60) u124 124),Z1981,Z1981⟩,⟨(R u113 Z2603 113),(R Z6492 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3641,Z7412,(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R (R Z4873 u60 60) u124 124),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨Z2089,(R Z5505 u86 86),Z2089,Z2089⟩,⟨Z2777,Z6812,Z2777,Z2777⟩⟩,⟨⟨(R u109 Z663 109),Z3825,Z7645,(R u109 Z663 109)⟩,⟨(R u27 Z1585 27),Z5023,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u43 Z2246 43),(R (R Z5815 u60 60) u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2891,Z6959,Z2891,Z2891⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u113 Z2937 113),Z6967,(R u1 Z5 1)⟩,⟨(R Z693 u16 16),Z3830,Z7650,(R Z693 u16 16)⟩,⟨(R u87 Z1606 87),(R (R Z5033 u60 60) u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u107 Z2270 107),Z5830,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z163,Z3246,(R Z7173 u16 16),Z163⟩,⟨Z993,(R (R Z4244 u60 60) u124 124),Z993,Z993⟩,⟨(R u107 Z1827 107),(R Z5164 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2480,(R Z6100 u64 64),Z2480,Z2480⟩⟩,⟨⟨Z309,Z3439,(R (R Z7331 u16 16) u64 64),Z309⟩,⟨(R u87 Z1179 87),Z4742,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1987,Z5312,Z1987,Z1987⟩,⟨(R u113 Z2617 113),Z6556,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z460,Z3665,Z7420,Z460⟩,⟨(R u90 Z1349 90),Z4882,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2094,Z5710,Z2094,Z2094⟩,⟨(R Z2785 u86 86),Z6825,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2999,Z7018,(R u65 Z28 65)⟩,⟨Z773,Z3877,Z7754,Z773⟩,⟨(R u94 Z1652 94),Z5052,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u109 Z2316 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z184,(R Z3312 u124 124),Z7196,Z184⟩,⟨Z1009,(R Z4366 u86 86),Z1009,Z1009⟩,⟨Z1873,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1873,Z1873⟩,⟨(R u113 Z2506 113),(R Z6236 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3493,(R Z7351 u16 16),(R u87 Z342 87)⟩,⟨(R u87 Z1195 87),(R Z4763 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2022,(R (R Z5387 u60 60) u124 124),Z2022,Z2022⟩,⟨Z2670,(R Z6715 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z512,Z3708,Z7474,Z512⟩,⟨(R u27 Z1418 27),(R (R Z4906 u78 78) u86 86),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨Z2171,(R (R Z5747 u60 60) u124 124),Z2171,Z2171⟩,⟨(R u87 Z2820 87),Z6875,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 Z3137 109),(R Z7057 u16 16),(R u1 Z45 1)⟩,⟨(R Z826 u78 78),(R (R Z4038 u60 60) u124 124),(R Z7831 u64 64),(R Z826 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5087 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2334 45),(R (R Z5872 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3328,(R Z7295 u16 16),(R u65 Z225 65)⟩,⟨Z1033,(R (R Z4638 u60 60) u124 124),Z1033,Z1033⟩,⟨(R u45 Z1892 45),(R Z5220 u86 86),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2523 49),(R Z6280 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3546,(R Z7377 u16 16),(R Z379 u16 16)⟩,⟨Z1221,(R (R Z4796 u60 60) u124 124),Z1221,Z1221⟩,⟨Z2057,(R Z5456 u86 86),Z2057,Z2057⟩,⟨(R u113 Z2712 113),(R Z6767 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3756,Z7524,(R Z588 u16 16)⟩,⟨(R Z1490 u30 30),Z4932,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2214 43),Z5770,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2852,Z6913,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u94 Z3193 94),Z7079,(R u65 Z115 65)⟩,⟨(R Z905 u26 26),(R Z4150 u78 78),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1776,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1776,Z1776⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6036,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z262,Z3390,(R Z7314 u16 16),Z262⟩,⟨(R Z1093 u86 86),(R (R Z4698 u60 60) u124 124),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1962,(R (R Z5289 u60 60) u124 124),Z1962,Z1962⟩,⟨(R u113 Z2555 113),Z6364,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z398,Z3615,(R (R Z7394 u16 16) u64 64),Z398⟩,⟨(R Z1253 u86 86),Z4860,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2078,(R Z5490 u86 86),Z2078,Z2078⟩,⟨Z2750,Z6790,Z2750,Z2750⟩⟩,⟨⟨Z618,Z3797,Z7584,Z618⟩,⟨(R u94 (R u90 Z1552 90) 94),Z5005,(R u94 (R u90 Z1552 90) 94),(R u94 (R u90 Z1552 90) 94)⟩,⟨(R u107 Z2234 107),(R (R Z5793 u60 60) u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2879,Z6934,Z2879,Z2879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2963,Z6974,(R u1 Z14 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z3845,Z7663,(R (R Z697 u16 16) u30 30)⟩,⟨(R u87 Z1613 87),Z5038,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u107 Z2277 107),(R (R Z5836 u60 60) u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z167,Z3262,(R Z7177 u16 16),Z167⟩,⟨Z997,Z4275,Z997,Z997⟩,⟨Z1841,(R Z5170 u78 78),Z1841,Z1841⟩,⟨Z2484,Z6116,Z2484,Z2484⟩⟩,⟨⟨(R Z323 u23 23),Z3455,(R Z7336 u16 16),(R Z323 u23 23)⟩,⟨(R u87 Z1183 87),Z4746,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1991,Z5369,Z1991,Z1991⟩,⟨Z2647,Z6616,Z2647,Z2647⟩⟩,⟨⟨Z477,Z3672,Z7426,Z477⟩,⟨(R u90 Z1353 90),Z4887,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2098,(R (R Z5722 u60 60) u124 124),Z2098,Z2098⟩,⟨Z2790,Z6840,Z2790,Z2790⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u107 Z3037 107),Z7024,(R u65 Z32 65)⟩,⟨Z808,Z3881,(R Z7765 u64 64),Z808⟩,⟨(R u94 Z1662 94),(R (R Z5058 u78 78) u86 86),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u109 Z2321 109),Z5858,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z188,(R Z3316 u124 124),Z7215,Z188⟩,⟨Z1019,Z4554,Z1019,Z1019⟩,⟨Z1878,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1878,Z1878⟩,⟨(R u113 Z2510 113),(R Z6244 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z353,Z3500,(R Z7356 u16 16),Z353⟩,⟨(R u87 Z1199 87),(R Z4767 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2044,(R (R Z5394 u60 60) u124 124),Z2044,Z2044⟩,⟨Z2677,Z6725,Z2677,Z2677⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z3715,Z7479,(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R Z1439 u26 26) u60 60),(R Z4914 u78 78),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨Z2176,(R (R Z5751 u60 60) u124 124),Z2176,Z2176⟩,⟨Z2827,Z6886,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 Z3145 109),(R Z7064 u16 16),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4080,(R Z7839 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1743,(R (R Z5095 u78 78) u86 86),Z1743,Z1743⟩,⟨(R u45 Z2338 45),(R Z5968 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3353,(R Z7300 u16 16),(R u65 Z232 65)⟩,⟨Z1037,(R (R Z4681 u60 60) u124 124),Z1037,Z1037⟩,⟨(R u109 Z1925 109),Z5263,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2527 49),(R (R Z6289 u16 16) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z384,Z3557,(R (R Z7382 u16 16) u64 64),Z384⟩,⟨(R Z1225 u23 23),(R Z4806 u86 86),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2061,(R (R (R Z5461 u60 60) u86 86) u124 124),Z2061,Z2061⟩,⟨(R u113 Z2719 113),(R Z6772 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z599,Z3761,(R Z7530 u64 64),Z599⟩,⟨(R u94 Z1496 94),Z4942,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u43 Z2221 43),(R (R Z5776 u60 60) u124 124),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2861 u64 64),(R Z6920 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u94 Z3202 94),Z7092,(R u65 Z126 65)⟩,⟨(R u90 Z923 90),(R Z4167 u78 78),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1780,(R Z5149 u78 78),Z1780,Z1780⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6052,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z268,Z3395,(R Z7318 u16 16),Z268⟩,⟨Z1101,(R (R Z4712 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1967,Z5296,Z1967,Z1967⟩,⟨Z2575,Z6420,Z2575,Z2575⟩⟩,⟨⟨Z402,Z3619,Z7399,Z402⟩,⟨(R Z1279 u26 26),(R (R Z4865 u60 60) u124 124),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2082,(R Z5495 u86 86),Z2082,Z2082⟩,⟨Z2757,Z6796,Z2757,Z2757⟩⟩,⟨⟨(R u45 Z628 45),Z3811,Z7618,(R u45 Z628 45)⟩,⟨(R u27 Z1573 27),(R (R Z5009 u60 60) u124 124),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u107 Z2238 107),Z5803,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2884,Z6939,Z2884,Z2884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z2972 u26 26) u60 60),Z6980,(R u65 Z20 65)⟩,⟨(R Z748 u16 16),Z3854,Z7678,(R Z748 u16 16)⟩,⟨Z1625,Z5043,Z1625,Z1625⟩,⟨(R u45 Z2306 45),(R (R Z5840 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z176,Z3298,(R Z7183 u16 16),Z176⟩,⟨Z1001,(R Z4326 u86 86),Z1001,Z1001⟩,⟨Z1856,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1856,Z1856⟩,⟨(R u49 Z2491 49),Z6152,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z331,Z3462,(R Z7340 u16 16),Z331⟩,⟨(R u87 Z1187 87),Z4750,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1995,Z5373,Z1995,Z1995⟩,⟨(R Z2652 u60 60),Z6629,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u90 Z488 90),Z3680,Z7438,(R u90 Z488 90)⟩,⟨(R u27 Z1363 27),(R (R Z4895 u60 60) u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5735 u60 60) u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2804,Z6857,Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u45 Z3108 45),(R Z7033 u64 64),(R u1 Z37 1)⟩,⟨Z812,Z3885,(R Z7807 u64 64),Z812⟩,⟨(R u94 Z1666 94),(R Z5066 u78 78),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u109 Z2326 109),Z5862,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z192,Z3320,Z7253,Z192⟩,⟨Z1024,(R (R Z4579 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1883,(R (R Z5205 u60 60) u124 124),Z1883,Z1883⟩,⟨(R u113 Z2514 113),(R Z6253 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z360,Z3517,(R (R Z7361 u16 16) u64 64),Z360⟩,⟨Z1213,Z4777,Z1213,Z1213⟩,⟨Z2049,(R (R Z5405 u60 60) u124 124),Z2049,Z2049⟩,⟨Z2681,Z6742,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z547 107),Z3721,Z7501,(R u107 Z547 107)⟩,⟨Z1456,(R Z4919 u78 78),Z1456,Z1456⟩,⟨Z2202,Z5755,Z2202,Z2202⟩,⟨(R u87 Z2831 87),Z6896,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3153,Z7068,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4100,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R (R (R (R Z5099 u60 60) u78 78) u86 86) u124 124),Z1756,Z1756⟩,⟨(R u109 Z2358 109),Z5984,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z244,Z3373,(R Z7304 u16 16),Z244⟩,⟨Z1042,Z4686,Z1042,Z1042⟩,⟨Z1943,Z5269,Z1943,Z1943⟩,⟨(R u49 Z2531 49),Z6304,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z390,Z3575,(R Z7386 u16 16),Z390⟩,⟨(R u87 Z1234 87),(R Z4811 u86 86),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2065,(R Z5476 u86 86),Z2065,Z2065⟩,⟨Z2731,(R Z6776 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z608,Z3765,Z7558,Z608⟩,⟨(R u94 Z1500 94),Z4948,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u43 Z2225 43),(R (R Z5783 u60 60) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2866 u64 64),(R Z6925 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨Z141,(R Z3232 u64 64),Z7155,Z141⟩,⟨Z936,(R (R (R Z4180 u60 60) u78 78) u124 124),Z936,Z936⟩,⟨(R u43 Z1789 43),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6072,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3415,(R Z7322 u16 16),(R (R Z294 u78 78) u86 86)⟩,⟨Z1108,(R (R Z4724 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1975,Z5301,Z1975,Z1975⟩,⟨(R u49 Z2588 49),Z6464,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z406,Z3635,Z7408,Z406⟩,⟨(R u94 (R u90 Z1334 90) 94),Z4869,(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨Z2086,(R (R (R Z5500 u60 60) u86 86) u124 124),Z2086,Z2086⟩,⟨Z2771,Z6803,Z2771,Z2771⟩⟩,⟨⟨(R u109 Z657 109),Z3818,Z7637,(R u109 Z657 109)⟩,⟨(R u27 Z1579 27),Z5017,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨Z2242,(R (R Z5808 u60 60) u124 124),Z2242,Z2242⟩,⟨Z2888,Z6943,Z2888,Z2888⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 Z2990 90),Z6997,(R u65 Z24 65)⟩,⟨Z755,Z3873,(R Z7729 u64 64),Z755⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5047,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2311 45),(R (R Z5847 u60 60) u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z180,Z3305,(R (R Z7187 u16 16) u64 64),Z180⟩,⟨Z1005,(R (R (R Z4357 u60 60) u86 86) u124 124),Z1005,Z1005⟩,⟨Z1863,(R Z5181 u78 78),Z1863,Z1863⟩,⟨(R u49 Z2496 49),(R Z6172 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z335,Z3467,(R Z7346 u16 16),Z335⟩,⟨(R u87 Z1191 87),(R Z4757 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2017,(R (R Z5379 u60 60) u124 124),Z2017,Z2017⟩,⟨Z2661,(R Z6688 u64 64),Z2661,Z2661⟩⟩,⟨⟨Z500,Z3688,Z7449,Z500⟩,⟨(R u27 Z1383 27),(R (R Z4901 u60 60) u124 124),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5740 u60 60) u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2816,Z6870,Z2816,Z2816⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u45 Z3117 45),(R Z7053 u16 16),(R u1 Z41 1)⟩,⟨Z822,Z4010,Z7819,Z822⟩,⟨Z1678,(R Z5080 u78 78),Z1678,Z1678⟩,⟨(R u45 Z2330 45),(R (R Z5867 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3324,(R Z7277 u64 64),(R u1 Z200 1)⟩,⟨Z1028,Z4600,Z1028,Z1028⟩,⟨Z1887,(R Z5216 u86 86),Z1887,Z1887⟩,⟨(R u113 Z2518 113),(R Z6265 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3524,(R Z7373 u16 16),(R Z374 u16 16)⟩,⟨Z1217,Z4789,Z1217,Z1217⟩,⟨Z2053,(R (R Z5412 u60 60) u124 124),Z2053,Z2053⟩,⟨(R u49 Z2693 49),Z6758,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z565,Z3735,Z7507,Z565⟩,⟨Z1478,Z4927,Z1478,Z1478⟩,⟨Z2206,Z5764,Z2206,Z2206⟩,⟨Z2841,Z6902,Z2841,Z2841⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3182 u30 30) u64 64),Z7074,Z88⟩,⟨Z883,Z4108,Z883,Z883⟩,⟨Z1772,(R Z5140 u78 78),Z1772,Z1772⟩,⟨(R Z2381 u78 78),Z6008,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z256,Z3382,(R Z7308 u16 16),Z256⟩,⟨Z1067,Z4692,Z1067,Z1067⟩,⟨Z1953,Z5275,Z1953,Z1953⟩,⟨(R u113 Z2551 113),Z6340,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z394,Z3591,(R Z7390 u16 16),Z394⟩,⟨Z1244,Z4855,Z1244,Z1244⟩,⟨Z2069,(R Z5484 u86 86),Z2069,Z2069⟩,⟨Z2745,Z6781,Z2745,Z2745⟩⟩,⟨⟨Z614,Z3774,Z7568,Z614⟩,⟨Z1507,(R Z4961 u86 86),Z1507,Z1507⟩,⟨(R u107 Z2229 107),(R (R Z5787 u60 60) u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2873,(R Z6929 u16 16),Z2873,Z2873⟩⟩⟩,⟨⟨⟨Z159,Z3237,Z7163,Z159⟩,⟨Z989,Z4239,Z989,Z989⟩,⟨(R u43 Z1802 43),(R Z5159 u78 78),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2476,Z6085,Z2476,Z2476⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3432,(R Z7327 u16 16),(R (R Z298 u78 78) u86 86)⟩,⟨(R u87 Z1175 87),(R (R Z4728 u60 60) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1982,(R (R Z5307 u60 60) u124 124),Z1982,Z1982⟩,⟨(R u113 Z2604 113),Z6504,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3652,Z7413,(R u65 Z437 65)⟩,⟨(R u94 (R u90 Z1340 90) 94),Z4876,(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨Z2090,(R (R (R Z5506 u60 60) u86 86) u124 124),Z2090,Z2090⟩,⟨Z2781,Z6818,Z2781,Z2781⟩⟩,⟨⟨(R u109 Z664 109),Z3826,Z7646,(R u109 Z664 109)⟩,⟨Z1588,Z5024,Z1588,Z1588⟩,⟨(R u43 Z2247 43),Z5819,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2892,Z6960,Z2892,Z2892⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2942,Z6968,(R u1 Z7 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z3831,(R Z7651 u64 64),(R (R Z694 u16 16) u30 30)⟩,⟨(R u87 Z1607 87),Z5034,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u107 Z2272 107),(R (R Z5832 u60 60) u124 124),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z164,Z3258,(R Z7174 u16 16),Z164⟩,⟨Z994,Z4246,Z994,Z994⟩,⟨(R u107 Z1828 107),(R Z5166 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2481,(R Z6108 u16 16),Z2481,Z2481⟩⟩,⟨⟨Z315,Z3451,(R Z7332 u16 16),Z315⟩,⟨(R u87 Z1180 87),Z4743,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1988,(R (R (R Z5324 u60 60) u86 86) u124 124),Z1988,Z1988⟩,⟨Z2628,(R Z6568 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z466,Z3668,(R Z7422 u64 64),Z466⟩,⟨(R u94 (R u90 Z1350 90) 94),Z4884,(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨Z2095,(R (R Z5714 u60 60) u124 124),Z2095,Z2095⟩,⟨(R Z2786 u86 86),Z6827,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u43 Z3011 43),(R Z7021 u64 64),(R u65 Z29 65)⟩,⟨Z774,Z3878,Z7755,Z774⟩,⟨(R u94 Z1653 94),(R (R Z5054 u60 60) u124 124),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u109 Z2317 109),Z5855,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z185,(R Z3313 u124 124),Z7198,Z185⟩,⟨Z1016,(R Z4368 u86 86),Z1016,Z1016⟩,⟨Z1875,(R Z5188 u78 78),Z1875,Z1875⟩,⟨(R u113 Z2507 113),(R Z6238 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3495,(R (R Z7352 u16 16) u64 64),(R u87 Z343 87)⟩,⟨(R u87 Z1196 87),(R Z4764 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2032,Z5390,Z2032,Z2032⟩,⟨Z2673,Z6716,Z2673,Z2673⟩⟩,⟨⟨(R u43 Z516 43),Z3710,Z7475,(R u43 Z516 43)⟩,⟨(R u27 Z1419 27),(R Z4910 u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨Z2173,Z5748,Z2173,Z2173⟩,⟨Z2821,(R Z6880 u64 64),Z2821,Z2821⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 Z3139 109),(R Z7060 u16 16),(R u65 Z62 65)⟩,⟨(R Z827 u78 78),(R (R Z4039 u60 60) u124 124),Z7833,(R Z827 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5091 u78 78) u86 86),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2335 45),Z5953,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3339,(R Z7296 u16 16),(R u65 Z226 65)⟩,⟨Z1034,(R (R Z4640 u60 60) u124 124),Z1034,Z1034⟩,⟨Z1913,(R Z5221 u86 86),Z1913,Z1913⟩,⟨(R u49 Z2524 49),(R Z6284 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z380,Z3547,(R Z7379 u16 16),Z380⟩,⟨(R Z1222 u23 23),Z4797,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2058,(R Z5458 u86 86),Z2058,Z2058⟩,⟨(R u113 Z2713 113),(R Z6768 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3758,Z7526,(R Z590 u16 16)⟩,⟨Z1492,Z4933,Z1492,Z1492⟩,⟨(R u43 Z2216 43),(R (R Z5771 u60 60) u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2853,(R Z6917 u16 16),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u94 Z3197 94),Z7080,(R u65 Z116 65)⟩,⟨Z906,(R Z4156 u78 78),Z906,Z906⟩,⟨Z1777,(R Z5146 u78 78),Z1777,Z1777⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6037 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z263,Z3392,(R Z7315 u16 16),Z263⟩,⟨Z1096,(R (R Z4699 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1964,Z5290,Z1964,Z1964⟩,⟨(R u113 Z2556 113),Z6372,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z399,Z3616,(R Z7395 u16 16),Z399⟩,⟨Z1254,Z4861,Z1254,Z1254⟩,⟨Z2079,(R (R (R Z5491 u60 60) u86 86) u124 124),Z2079,Z2079⟩,⟨Z2754,(R Z6792 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u45 Z622 45),Z3799,Z7593,(R u45 Z622 45)⟩,⟨(R u94 (R u90 Z1558 90) 94),Z5006,(R u94 (R u90 Z1558 90) 94),(R u94 (R u90 Z1558 90) 94)⟩,⟨(R u107 Z2235 107),Z5796,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2880,Z6935,Z2880,Z2880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2968 u26 26) u60 60),Z6975,(R u1 Z16 1)⟩,⟨Z724,Z3847,(R Z7666 u64 64),Z724⟩,⟨Z1614,(R (R Z5039 u60 60) u124 124),Z1614,Z1614⟩,⟨(R u45 Z2299 45),Z5837,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z172,Z3263,(R Z7178 u16 16),Z172⟩,⟨Z998,Z4294,Z998,Z998⟩,⟨Z1849,(R Z5172 u78 78),Z1849,Z1849⟩,⟨Z2485,Z6120,Z2485,Z2485⟩⟩,⟨⟨Z328,Z3456,(R Z7337 u16 16),Z328⟩,⟨(R u87 Z1184 87),Z4747,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1992,(R (R Z5370 u60 60) u124 124),Z1992,Z1992⟩,⟨(R Z2649 u60 60),Z6620,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z480 u26 26),Z3675,Z7429,(R Z480 u26 26)⟩,⟨(R u90 Z1357 90),Z4888,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2099,(R (R Z5729 u60 60) u124 124),Z2099,Z2099⟩,⟨Z2793,Z6842,Z2793,Z2793⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u107 Z3042 107),(R Z7026 u64 64),(R u65 Z34 65)⟩,⟨Z809,Z3882,(R Z7768 u64 64),Z809⟩,⟨(R u94 Z1663 94),(R Z5062 u78 78),(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u109 Z2323 109),Z5859,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z189,Z3317,Z7223,Z189⟩,⟨Z1020,Z4575,Z1020,Z1020⟩,⟨Z1879,(R Z5192 u78 78),Z1879,Z1879⟩,⟨(R u113 Z2511 113),(R Z6246 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z354,Z3501,(R Z7357 u16 16),Z354⟩,⟨(R u87 Z1200 87),(R Z4769 u86 86),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2046,Z5395,Z2046,Z2046⟩,⟨(R Z2678 u124 124),Z6727,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z3716,Z7480,(R u43 (R u27 Z531 27) 43)⟩,⟨(R u90 Z1450 90),(R Z4916 u78 78),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨Z2177,Z5752,Z2177,Z2177⟩,⟨(R u87 Z2828 87),Z6887,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 Z3147 109),(R Z7065 u16 16),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4082,(R Z7847 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1744,(R (R Z5096 u78 78) u86 86),Z1744,Z1744⟩,⟨(R u45 Z2339 45),Z5972,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3357,(R Z7301 u16 16),(R u65 Z233 65)⟩,⟨Z1039,(R (R Z4682 u60 60) u124 124),Z1039,Z1039⟩,⟨(R u109 Z1930 109),(R (R Z5265 u60 60) u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2528 49),(R (R Z6292 u16 16) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z385,Z3559,(R Z7383 u16 16),Z385⟩,⟨(R Z1226 u23 23),(R Z4808 u86 86),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2062,(R Z5463 u86 86),Z2062,Z2062⟩,⟨(R u113 Z2720 113),(R Z6773 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z602,Z3762,Z7549,Z602⟩,⟨(R u94 Z1497 94),Z4943,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u43 Z2222 43),Z5777,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2862 u64 64),(R Z6921 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u94 Z3204 94),Z7101,(R u65 Z128 65)⟩,⟨(R u90 Z924 90),(R Z4168 u78 78),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1781,(R Z5150 u78 78),Z1781,Z1781⟩,⟨Z2435,Z6056,Z2435,Z2435⟩⟩,⟨⟨Z270,Z3399,(R (R Z7319 u16 16) u64 64),Z270⟩,⟨Z1102,Z4714,Z1102,Z1102⟩,⟨Z1968,Z5298,Z1968,Z1968⟩,⟨(R u49 Z2576 49),Z6440,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z403,Z3620,Z7401,Z403⟩,⟨(R u90 Z1286 90),Z4866,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2083,(R (R (R Z5496 u60 60) u86 86) u124 124),Z2083,Z2083⟩,⟨Z2762,Z6799,Z2762,Z2762⟩⟩,⟨⟨(R u45 Z631 45),Z3813,Z7620,(R u45 Z631 45)⟩,⟨Z1575,Z5010,Z1575,Z1575⟩,⟨(R u107 Z2239 107),(R (R Z5804 u60 60) u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2885,Z6940,Z2885,Z2885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u90 Z2979 90),(R Z6981 u64 64),(R u65 Z21 65)⟩,⟨(R Z749 u16 16),Z3861,(R Z7684 u64 64),(R Z749 u16 16)⟩,⟨Z1630,(R (R Z5044 u60 60) u124 124),Z1630,Z1630⟩,⟨(R u45 Z2308 45),Z5841,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z177,Z3299,(R Z7184 u16 16),Z177⟩,⟨Z1002,(R Z4328 u86 86),Z1002,Z1002⟩,⟨Z1858,(R Z5176 u78 78),Z1858,Z1858⟩,⟨(R u49 Z2492 49),Z6156,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3463,(R Z7341 u16 16),(R u87 Z332 87)⟩,⟨(R u87 Z1188 87),(R Z4751 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1996,Z5374,Z1996,Z1996⟩,⟨(R Z2653 u60 60),Z6648,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z489,Z3682,Z7440,Z489⟩,⟨(R u27 Z1365 27),(R (R Z4898 u60 60) u124 124),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5736,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2809 u23 23),Z6863,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 Z3111 45),(R Z7037 u16 16),(R u1 Z38 1)⟩,⟨Z813,Z3886,Z7808,Z813⟩,⟨(R u94 Z1667 94),(R Z5067 u78 78),(R u94 Z1667 94),(R u94 Z1667 94)⟩,⟨(R u109 Z2327 109),(R (R Z5863 u60 60) u124 124),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z193,Z3321,(R Z7256 u64 64),Z193⟩,⟨Z1025,(R (R Z4580 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1884,Z5207,Z1884,Z1884⟩,⟨(R u113 Z2515 113),(R Z6256 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z365,Z3519,(R Z7370 u16 16),Z365⟩,⟨Z1214,(R (R Z4781 u60 60) u124 124),Z1214,Z1214⟩,⟨Z2050,Z5408,Z2050,Z2050⟩,⟨(R u49 Z2682 49),Z6745,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3722,Z7502,(R u107 Z551 107)⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z4920 u78 78),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨Z2203,Z5757,Z2203,Z2203⟩,⟨(R u87 Z2833 87),Z6897,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3158,Z7069,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4102,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,(R (R Z5100 u78 78) u86 86),Z1768,Z1768⟩,⟨(R u109 Z2360 109),Z5992,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z247,Z3375,(R Z7305 u16 16),Z247⟩,⟨(R Z1063 u23 23),Z4689,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1944,Z5271,Z1944,Z1944⟩,⟨(R u49 Z2532 49),Z6312,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z391,Z3585,(R (R Z7387 u16 16) u64 64),Z391⟩,⟨(R u87 Z1235 87),(R Z4812 u86 86),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2066,(R Z5477 u86 86),Z2066,Z2066⟩,⟨Z2734,(R Z6777 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z611,Z3767,(R Z7560 u64 64),Z611⟩,⟨(R u94 Z1501 94),(R (R Z4949 u60 60) u124 124),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u107 Z2226 107),Z5784,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2867,(R Z6926 u16 16),Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z146,(R Z3234 u64 64),Z7158,Z146⟩,⟨(R Z959 u23 23),(R Z4181 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u43 Z1792 43),(R Z5155 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6073,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z3417,(R Z7324 u16 16),(R Z295 u78 78)⟩,⟨Z1111,(R (R Z4725 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1976,Z5302,Z1976,Z1976⟩,⟨(R u49 Z2591 49),Z6480,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3637,(R Z7410 u64 64),(R u1 Z414 1)⟩,⟨(R u90 Z1337 90),Z4870,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2087,(R (R (R Z5503 u60 60) u86 86) u124 124),Z2087,Z2087⟩,⟨Z2772,Z6804,Z2772,Z2772⟩⟩,⟨⟨(R u109 Z659 109),Z3820,Z7639,(R u109 Z659 109)⟩,⟨Z1582,(R (R Z5018 u60 60) u124 124),Z1582,Z1582⟩,⟨(R u43 Z2243 43),(R (R Z5811 u60 60) u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2889,(R Z6945 u64 64),Z2889,Z2889⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 Z2991 90),Z7010,(R u65 Z25 65)⟩,⟨Z761,Z3874,Z7744,Z761⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5048 u60 60) u124 124),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2312 45),(R (R Z5850 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z181,Z3306,Z7189,Z181⟩,⟨Z1006,(R (R (R Z4358 u60 60) u86 86) u124 124),Z1006,Z1006⟩,⟨Z1866,(R Z5182 u78 78),Z1866,Z1866⟩,⟨(R u49 Z2499 49),Z6204,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3488,(R Z7347 u16 16),(R u87 Z336 87)⟩,⟨(R u87 Z1192 87),(R Z4758 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2018,Z5380,Z2018,Z2018⟩,⟨Z2664,Z6696,Z2664,Z2664⟩⟩,⟨⟨(R u90 Z501 90),Z3690,(R Z7452 u64 64),(R u90 Z501 90)⟩,⟨(R u27 Z1384 27),(R (R Z4902 u60 60) u124 124),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5741,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2817 87),Z6871,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u45 Z3119 45),(R Z7054 u16 16),(R u1 Z42 1)⟩,⟨Z823,Z4012,Z7820,Z823⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5084 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2331 45),(R (R Z5869 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3325,Z7278,(R u1 Z206 1)⟩,⟨Z1030,(R (R Z4610 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1888,(R Z5217 u86 86),Z1888,Z1888⟩,⟨(R u113 Z2519 113),(R Z6269 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3525,(R Z7374 u16 16),(R Z375 u16 16)⟩,⟨Z1218,Z4791,Z1218,Z1218⟩,⟨Z2054,Z5414,Z2054,Z2054⟩,⟨(R u49 Z2694 49),(R Z6764 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z579,Z3737,Z7510,Z579⟩,⟨Z1479,Z4929,Z1479,Z1479⟩,⟨(R u43 Z2210 43),(R (R Z5765 u60 60) u124 124),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2843,Z6904,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3183 u30 30),Z7076,(R u1 Z89 1)⟩,⟨Z895,(R (R Z4110 u60 60) u124 124),Z895,Z895⟩,⟨Z1773,(R Z5141 u78 78),Z1773,Z1773⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6012,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z257,Z3384,(R Z7309 u16 16),Z257⟩,⟨(R Z1068 u23 23),Z4694,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1955,Z5276,Z1955,Z1955⟩,⟨(R u113 Z2552 113),(R Z6348 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z395,Z3595,(R (R Z7391 u16 16) u64 64),Z395⟩,⟨Z1245,(R (R Z4856 u60 60) u124 124),Z1245,Z1245⟩,⟨Z2072,(R (R (R Z5485 u60 60) u86 86) u124 124),Z2072,Z2072⟩,⟨Z2746,Z6783,Z2746,Z2746⟩⟩,⟨⟨Z615,Z3793,Z7570,Z615⟩,⟨Z1518,(R (R (R Z4963 u60 60) u86 86) u124 124),Z1518,Z1518⟩,⟨(R u107 Z2230 107),Z5788,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2875,(R Z6930 u16 16),Z2875,Z2875⟩⟩⟩,⟨⟨⟨Z160,Z3238,Z7164,Z160⟩,⟨Z990,(R (R Z4241 u60 60) u124 124),Z990,Z990⟩,⟨(R u107 Z1815 107),(R Z5161 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2477,Z6092,Z2477,Z2477⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3433,(R Z7328 u16 16),(R (R Z299 u78 78) u86 86)⟩,⟨(R u87 Z1176 87),(R Z4733 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1984,Z5308,Z1984,Z1984⟩,⟨(R u113 Z2605 113),(R Z6532 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3653,Z7415,(R u65 Z449 65)⟩,⟨(R u94 (R u90 Z1344 90) 94),Z4879,(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨Z2091,(R (R (R Z5507 u60 60) u86 86) u124 124),Z2091,Z2091⟩,⟨(R Z2782 u86 86),Z6819,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R Z665 u78 78),Z3827,Z7647,(R Z665 u78 78)⟩,⟨(R u27 Z1591 27),(R (R Z5026 u60 60) u124 124),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u43 Z2249 43),(R (R Z5820 u60 60) u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2893,Z6961,Z2893,Z2893⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42660 ok42660)
