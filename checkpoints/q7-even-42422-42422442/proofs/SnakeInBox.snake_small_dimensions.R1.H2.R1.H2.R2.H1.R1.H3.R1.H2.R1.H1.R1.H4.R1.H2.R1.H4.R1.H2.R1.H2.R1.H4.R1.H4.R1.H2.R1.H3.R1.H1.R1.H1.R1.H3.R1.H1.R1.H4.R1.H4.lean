import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s19593 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1080976068271767580) (lf 90119) (lf 90119)) (node (lf 8707709976289488486564) (lf 6494001588452941152268) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15101305045) (lf 3227941)) (node (node (lf 15944059559941) (lf 442408) (lf 15944059559941) (lf 15944059559941)) (node (lf 35738221912093) (lf 15839002732) (lf 35738221912093) (lf 35738221912093)) (lf 66528037642313) (lf 3342691)) (node (node (lf 1812127763) (lf 139646432968758) (lf 1812127763) (lf 1812127763)) (lf 15638143177) (lf 1080995317913796814) (lf 14228676692)) (node (node (lf 1368227) (lf 1008919572671742016) (lf 1368227) (lf 1368227)) (lf 102762974726248130400632900) (lf 14020088513050675347548) (lf 7527172381168909221904))) (node (node (node (lf 4630585349) (lf 1135039055815114780) (lf 4630585349) (lf 4630585349)) (node (lf 7449600039) (lf 134149814779916) (lf 7449600039) (lf 7449600039)) (lf 1585320401457348696) (lf 3408193)) (node (node (lf 918828891648401546) (lf 8053588008) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1564830) (lf 8707908128071660404772) (lf 1564830) (lf 1564830)) (lf 7315742763) (lf 3506545)) (node (node (lf 1237127) (lf 13825065024) (lf 1237127) (lf 1237127)) (lf 14832738501) (lf 132507192074417) (lf 918844280247222307)) (node (node (lf 26940786663433) (lf 8855392028460266979400) (lf 26940786663433) (lf 26940786663433)) (lf 103367511432038938879508502) (lf 14093884496544365527102) (lf 918821190502694940))) (node (node (node (lf 1006706695) (lf 109961766567966) (lf 1006706695) (lf 1006706695)) (node (lf 62126769446957) (lf 103364025614356) (lf 62126769446957) (lf 62126769446957)) (lf 1925283) (lf 3375437)) (node (node (lf 927828394321764490) (lf 112161729380396) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 46734412161093) (lf 8560136023695180660784) (lf 46734412161093) (lf 46734412161093)) (lf 110016382146554406048989228) (lf 3441021)) (node (node (lf 10671579283) (lf 123159127523406) (lf 10671579283) (lf 10671579283)) (lf 16174932173) (lf 16980549875) (lf 79168461406224)) (node (node (lf 26941055131661) (lf 12617244732) (lf 26941055131661) (lf 26941055131661)) (lf 1777877) (lf 3514795) (lf 1144008871808172060))) (node (node (node (lf 13490069641) (lf 7822320294045380313118) (lf 13490069641) (lf 13490069641)) (node (lf 133052920774802) (lf 1098971778305130538) (lf 133052920774802) (lf 133052920774802)) (lf 16443613413) (lf 3359063)) (node (node (lf 9731956873) (lf 13422362678) (lf 9731956873) (lf 9731956873)) (node (lf 6912811079) (lf 129754989428796) (lf 6912811079) (lf 6912811079)) (lf 9298240007368015970476) (lf 1335324)) (node (node (lf 105014032031887) (lf 17046683768) (lf 105014032031887) (lf 105014032031887)) (lf 16174882961) (lf 1693419988264583256) (lf 9664200720)) (node (node (lf 59926403915789) (lf 6936615359831718608908) (lf 59926403915789) (lf 59926403915789)) (lf 1810587) (lf 3293461) (lf 116553870213148)))) (node (node (node (node (lf 1204357) (lf 954876376337989660) (lf 1204357) (lf 1204357)) (node (lf 3288686631) (lf 93467883945996) (lf 3288686631) (lf 3288686631)) (lf 16980353237) (lf 3162411)) (node (node (lf 42334217805837) (lf 524328) (lf 42334217805837) (lf 42334217805837)) (node (lf 16912982188) (lf 6936741473815424745508) (lf 16912982188) (lf 16912982188)) (lf 108807751488355205487820872) (lf 3309929)) (node (node (lf 46731190509587) (lf 954875276826345526) (lf 46731190509587) (lf 46731190509587)) (lf 5302231115) (lf 62129856946281) (lf 1335416)) (node (node (lf 10773096719422698307588) (lf 1144027563506122816) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 9003002018649834406084) (lf 14020088509751603462204) (lf 9298086833846011674640))) (node (node (node (lf 4630683653) (lf 774706001621647390) (lf 4630683653) (lf 4630683653)) (node (lf 3288702993) (lf 6936741461720796839950) (lf 3288702993) (lf 3288702993)) (lf 843877) (lf 3522881)) (node (node (lf 2080514063) (lf 927851479636181032) (lf 2080514063) (lf 2080514063)) (node (lf 17047216286) (lf 103365233573926) (lf 17047216286) (lf 17047216286)) (lf 16040943787) (lf 3375481)) (node (node (lf 1237129) (lf 983104) (lf 1237129) (lf 1237129)) (lf 15906480269) (lf 16175177905) (lf 79169132396560)) (node (node (lf 57727649128485) (lf 9371900865823608832078) (lf 57727649128485) (lf 57727649128485)) (lf 2023635) (lf 1148555360443678942) (lf 1134993975837704220))) (node (node (node (lf 9597689991) (lf 123155906297886) (lf 9597689991) (lf 9597689991)) (node (lf 62125695639569) (lf 846766900637040676) (lf 62125695639569) (lf 62125695639569)) (lf 7315726437) (lf 3490125)) (node (node (lf 26939175854093) (lf 11543707692) (lf 26939175854093) (lf 26939175854093)) (node (lf 97926681115941660810297348) (lf 104465416306736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104127639757) (lf 3359103)) (node (node (lf 10478020865789331144716) (lf 131955623329876) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 13893181585) (lf 16980549845) (lf 79172890591248)) (node (node (lf 59926403964965) (lf 6936606350433440595976) (lf 59926403964965) (lf 59926403964965)) (lf 761931) (lf 3326217) (lf 13422362652))) (node (node (node (lf 1812045835) (lf 9298077834343338311710) (lf 1812045835) (lf 1812045835)) (node (lf 1548453) (lf 11812470832) (lf 1548453) (lf 1548453)) (lf 16443547813) (lf 3391835)) (node (node (lf 88520417976457) (lf 15033172022) (lf 88520417976457) (lf 88520417976457)) (node (lf 57729259987013) (lf 130854635290686) (lf 57729259987013) (lf 57729259987013)) (lf 62129856897103) (lf 13087522846)) (node (node (lf 8191210140627843072142) (lf 954873077803057216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1080987069697327248) (lf 2056315) (lf 116557896908816)) (node (node (lf 130304007577771) (lf 765699906978791436) (lf 130304007577771) (lf 130304007577771)) (lf 9224371956932425629850) (lf 3440925) (lf 138546787123228)))) (node (node (node (node (lf 1597575) (lf 1144027563506122780) (lf 1597575) (lf 1597575)) (node (lf 7449485351) (lf 8560136003903971360780) (lf 7449485351) (lf 7449485351)) (lf 1040479) (lf 3277107)) (node (node (lf 81000834017453136196747268) (lf 983080) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 69823350956087) (lf 6936768495413189017636) (lf 69823350956087) (lf 69823350956087)) (lf 131957033582820) (lf 3309933)) (node (node (lf 1220755) (lf 1080980466318344246) (lf 1220755) (lf 1220755)) (lf 59928551710733) (lf 1657386792662171752) (lf 113254932676643)) (node (node (lf 1026915284114751620) (lf 1144030862041055296) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 729159) (lf 1139548161054703804) (lf 9298239956233342550032))) (node (node (node (lf 11074084997) (lf 8855211861385427648542) (lf 11074084997) (lf 11074084997)) (node (lf 7583703081) (lf 127552879132686) (lf 7583703081) (lf 7583703081)) (lf 1925349) (lf 3227973)) (node (node (lf 43432789794823) (lf 1080987063388209192) (lf 43432789794823) (lf 43432789794823)) (node (lf 1441187619047702576) (lf 96768432144426) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1941613) (lf 3473785)) (node (node (lf 1319049) (lf 13422755912) (lf 1319049) (lf 1319049)) (lf 12322848423038629232654) (lf 9224480056519836713138) (lf 1080943082922541072)) (node (node (lf 94569476931722) (lf 1144037459111116896) (lf 94569476931722) (lf 94569476931722)) (lf 6510288981) (lf 9408965512754617893054) (lf 4295295004))) (node (node (node (lf 7305658333200028598407) (lf 139648580960286) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879678096) (lf 1062940782262845478) (lf 11879678096) (lf 11879678096)) (lf 7315693637) (lf 3457359)) (node (node (lf 1225005488064806920) (lf 8855337969871575646252) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 117111478853765) (lf 130853695766576) (lf 117111478853765) (lf 117111478853765)) (lf 139104396091565) (lf 3473791)) (node (node (lf 10478164998020038557708) (lf 131956428636256) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 15101173961) (lf 8523817079) (lf 774698308798349328)) (node (node (lf 33538393350181) (lf 10738532360) (lf 33538393350181) (lf 33538393350181)) (lf 1007699) (lf 3293453) (lf 15033171996))) (node (node (node (lf 10403029131) (lf 9371900839435329765406) (lf 10403029131) (lf 10403029131)) (node (lf 2007205) (lf 1044938478381236284) (lf 2007205) (lf 2007205)) (lf 16040927463) (lf 3440993)) (node (node (lf 10805715085) (lf 17046683702) (lf 10805715085) (lf 10805715085)) (lf 12101532535098123534404) (lf 8523735119) (lf 1008913530458210348)) (node (node (lf 123705863954577) (lf 927853678659469376) (lf 123705863954577) (lf 123705863954577)) (lf 942163) (lf 8523833451) (lf 138548129792016)) (node (node (lf 130303739125901) (lf 1062937482385784844) (lf 130303739125901) (lf 130303739125901)) (lf 8389402717) (lf 3359007) (lf 954873077803057180)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135023662652096540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000655) (lf 107761535320076) (lf 2886000655) (lf 2886000655)) (lf 2089183) (lf 3424567)) (node (node (lf 95117487743109) (lf 113254932676648) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228309023) (lf 8560136017098110894116) (lf 4228309023) (lf 4228309023)) (lf 131957033566408) (lf 3375473)) (node (node (lf 1745045) (lf 1135039055815114806) (lf 1745045) (lf 1745045)) (lf 12249124496039062568972) (lf 132507192107241) (lf 138549404860480)) (node (node (lf 126455045701766) (lf 1135039055815114816) (lf 126455045701766) (lf 126455045701766)) (lf 778263) (lf 1139544861982818492) (lf 86865042718748))) (node (node (node (lf 13221601413) (lf 954849988058726430) (lf 13221601413) (lf 13221601413)) (node (lf 35737416605737) (lf 765699907515662356) (lf 35737416605737) (lf 35737416605737)) (lf 1925351) (lf 3375433)) (node (node (lf 113810124972175) (lf 11543167020) (lf 113810124972175) (lf 113810124972175)) (node (lf 1614019) (lf 104465013653546) (lf 1614019) (lf 1614019)) (lf 62129722466349) (lf 3219847)) (node (node (lf 2080612379) (lf 13691191372) (lf 2080612379) (lf 2080612379)) (lf 16040714383) (lf 68727597867093) (lf 86871082516496)) (node (node (lf 128654337392778) (lf 950367286131720252) (lf 128654337392778) (lf 128654337392778)) (lf 8120967257) (lf 3293443) (lf 11543085084))) (node (node (node (lf 79791760605864921497911300) (lf 954849988058808350) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16107577488) (lf 846770199171924010) (lf 16107577488) (lf 16107577488)) (lf 15906709733) (lf 3391829)) (node (node (lf 97316511015053) (lf 8265096202707324796972) (lf 97316511015053) (lf 97316511015053)) (node (lf 8412634141899923931268) (lf 107764756545596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 139104127393965) (lf 9663963152)) (node (node (lf 10551960982613777399822) (lf 16107110512) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 15101173905) (lf 17114783975) (lf 927820693310455824)) (node (node (lf 59927477755949) (lf 96766150443016) (lf 59927477755949) (lf 59927477755949)) (lf 1007643) (lf 3440913) (lf 17046683676))) (node (node (node (lf 11476885643) (lf 1134993975838441502) (lf 11476885643) (lf 11476885643)) (node (lf 11437512784544503578646) (lf 13154648132) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16040911015) (lf 3539297)) (node (node (lf 11879456905) (lf 116553870213174) (lf 11879456905) (lf 11879456905)) (lf 13490512009) (lf 132507192058063) (lf 1597504)) (node (node (lf 319523) (lf 112158239719488) (lf 319523) (lf 319523)) (lf 1990867) (lf 17114816755) (lf 927820693310537744)) (node (node (lf 130304812916909) (lf 6936714439023520940044) (lf 130304812916909) (lf 130304812916909)) (lf 6241820701) (lf 3490079) (lf 1144024264971190300))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112158239719452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486540) (lf 6494019602851450667020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15101305037) (lf 3260709)) (node (node (lf 24740957921293) (lf 4295409704) (lf 24740957921293) (lf 24740957921293)) (node (lf 68723839311901) (lf 15973220462) (lf 68723839311901) (lf 68723839311901)) (lf 66528037642281) (lf 3178857)) (node (node (lf 3422740499) (lf 1080973869248479286) (lf 3422740499) (lf 3422740499)) (lf 15638012041) (lf 1144046262788374734) (lf 15033720928)) (node (node (lf 1400995) (lf 1080977167783411776) (lf 1400995) (lf 1400995)) (lf 102762089264516544363790356) (lf 14020088513050675347516) (lf 9298059812248247402512))) (node (node (node (lf 2483134469) (lf 138546787581980) (lf 2483134469) (lf 2483134469)) (node (lf 7449403407) (lf 81373390077966) (lf 7449403407) (lf 7449403407)) (lf 193520556818524) (lf 3440961)) (node (node (lf 918828891447050372) (lf 138546787123240) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2080959) (lf 127554355527716) (lf 2080959) (lf 2080959)) (lf 16040960235) (lf 3277173)) (node (node (lf 10671546515) (lf 14227767360) (lf 10671546515) (lf 10671546515)) (lf 15906480325) (lf 16175194289) (lf 711647907975233552)) (node (node (lf 57727649128487) (lf 9372026963314640552008) (lf 57727649128487) (lf 57727649128487)) (lf 1777875) (lf 14093884494345342271550) (lf 927828389891653660))) (node (node (node (lf 2617319431) (lf 112160789856286) (lf 2617319431) (lf 2617319431)) (node (lf 62125695672337) (lf 104463537258516) (lf 62125695672337) (lf 62125695672337)) (lf 1990851) (lf 3391821)) (node (node (lf 927828394321764486) (lf 116559775957036) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 55530505183301) (lf 8707709976285125509168) (lf 55530505183301) (lf 55530505183301)) (lf 110016824868412175078228012) (lf 3473789)) (node (node (lf 10671579275) (lf 13825409102) (lf 10671579275) (lf 10671579275)) (lf 13893214353) (lf 16443662549) (lf 79169132494864)) (node (node (lf 59926672416811) (lf 14966816828) (lf 59926672416811) (lf 59926672416811)) (lf 15101272265) (lf 3211529) (lf 442396))) (node (node (node (lf 900799099506311300) (lf 900806794946347038) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1548467) (lf 11409817642) (lf 1548467) (lf 1548467)) (lf 15906676933) (lf 3424599)) (node (node (lf 97317584773263) (lf 13690830902) (lf 97317584773263) (lf 97317584773263)) (node (lf 13893181639) (lf 130854501072956) (lf 13893181639) (lf 13893181639)) (lf 9298240007367613317292) (lf 1597468)) (node (node (lf 8191075032088930599054) (lf 139654889193596) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 16175079569) (lf 13872496543863466164312) (lf 109960827043856)) (node (node (lf 59927477723149) (lf 78074720927756) (lf 59927477723149) (lf 59927477723149)) (lf 1728667) (lf 3293467) (lf 123151745286172)))) (node (node (node (node (lf 1335429) (lf 1008919572671741980) (lf 1335429) (lf 1335429)) (node (lf 3288686607) (lf 6936768482219049484300) (lf 3288686607) (lf 3288686607)) (lf 16980353229) (lf 3211569)) (node (node (lf 80999653353768227677749252) (lf 13422362664) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1564735) (lf 8560054952304818077732) (lf 1564735) (lf 1564735)) (lf 108807751488355205487820840) (lf 3342697)) (node (node (lf 1243008891726479364) (lf 1135019264605519926) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 15772262603) (lf 62129856946225) (lf 1597560)) (node (node (lf 88255274378863047984037892) (lf 1080980466318344256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8117540287063797563540) (lf 139105067180221) (lf 9298113855443775946768))) (node (node (node (lf 4630814725) (lf 7379472335485979164702) (lf 4630814725) (lf 4630814725)) (node (lf 7583703085) (lf 96766553096206) (lf 7583703085) (lf 7583703085)) (lf 876647) (lf 3547567)) (node (node (lf 43432789811215) (lf 1080973869248479272) (lf 43432789811215) (lf 43432789811215)) (node (lf 1441187619047702576) (lf 6936768498711723900970) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16846250155) (lf 3408249)) (node (node (lf 10805747849) (lf 16912449600) (lf 10805747849) (lf 10805747849)) (lf 130305886822541) (lf 16175145137) (lf 900799095143366672)) (node (node (lf 57727112224777) (lf 1135020364117508174) (lf 57727112224777) (lf 57727112224777)) (lf 2023575) (lf 1148555360443547838) (lf 1144001175226662940))) (node (node (node (lf 11208302727) (lf 131951999451166) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446929) (lf 1062939682751217700) (lf 62126769446929) (lf 62126769446929)) (lf 7852597349) (lf 3359055)) (node (node (lf 26939175854089) (lf 138550008840236) (lf 26939175854089) (lf 26939175854089)) (node (lf 97926681115943859833552900) (lf 107763951239216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139104127639725) (lf 3383707)) (node (node (lf 10478164980977407000588) (lf 14228062292) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 16175079631) (lf 16443547861) (lf 774698304369164304)) (node (node (lf 33538124898317) (lf 76974940848136) (lf 33538124898317) (lf 33538124898317)) (lf 1007709) (lf 3178765) (lf 13690830876))) (node (node (node (lf 2885787659) (lf 7822347315643144585246) (lf 2885787659) (lf 2885787659)) (node (lf 1548437) (lf 846774597218435122) (lf 1548437) (lf 1548437)) (lf 15369543845) (lf 3318163)) (node (node (lf 97316510998665) (lf 16107044918) (lf 97316510998665) (lf 97316510998665)) (lf 40136939708425) (lf 69826572574799) (lf 89620801388574)) (node (node (lf 8191210140077751713934) (lf 1080973869248479296) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1080987069697294480) (lf 8523849851) (lf 123154966773776)) (node (node (lf 95119232770189) (lf 792721504743063564) (lf 95119232770189) (lf 95119232770189)) (lf 1810525) (lf 3473693) (lf 139646432968732)))) (node (node (node (node (lf 1335435) (lf 1008922871206674460) (lf 1335435) (lf 1335435)) (node (lf 7449600049) (lf 8707709956493916209164) (lf 7449600049) (lf 7449600049)) (lf 778271) (lf 3309875)) (node (node (lf 81000834017453136398098436) (lf 16912449576) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4362592287) (lf 8560081973902582349860) (lf 4362592287) (lf 4362592287)) (lf 1080992019110461640) (lf 3342701)) (node (node (lf 14295408787) (lf 1144030862041055286) (lf 14295408787) (lf 14295408787)) (lf 59928551661581) (lf 1657386792662171696) (lf 113254932701248)) (node (node (lf 3691323431) (lf 1080987063388209216) (lf 3691323431) (lf 3691323431)) (lf 974937) (lf 1139548161054572732) (lf 1134986279257047056))) (node (node (node (lf 13221568645) (lf 774706005379743774) (lf 13221568645) (lf 13221568645)) (node (lf 4362477585) (lf 129751902421006) (lf 4362477585) (lf 4362477585)) (lf 1990885) (lf 3260741)) (node (node (lf 5301854223) (lf 1135030259721961512) (lf 5301854223) (lf 5301854223)) (node (lf 175926223028272) (lf 8560136020396645777450) (lf 175926223028272) (lf 175926223028272)) (lf 62129722662989) (lf 3506553)) (node (node (lf 1777801) (lf 138551887888456) (lf 1777801) (lf 1777801)) (lf 12322920488879339945998) (lf 2007157) (lf 1134986279256293392)) (node (node (lf 128654404575394) (lf 1135039055815180400) (lf 128654404575394) (lf 128654404575394)) (lf 5973385289) (lf 3162371) (lf 109955994943516))) (node (node (node (lf 1122313) (lf 900806791725056030) (lf 1122313) (lf 1122313)) (node (lf 16107577516) (lf 11141382182) (lf 16107577516) (lf 16107577516)) (lf 7315693605) (lf 3490127)) (node (node (lf 1225005488064790536) (lf 7600977387255553949740) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 117111747289221) (lf 134152230699056) (lf 117111747289221) (lf 117111747289221)) (lf 132507057627309) (lf 3506559)) (node (node (lf 1302559) (lf 15033368672) (lf 1302559) (lf 1302559)) (lf 16174915785) (lf 8121147447) (lf 9664118800)) (node (node (lf 26941055082509) (lf 90169080578056) (lf 26941055082509) (lf 26941055082509)) (lf 679963) (lf 3326221) (lf 16107044892))) (node (node (node (lf 11476770955) (lf 1008893186003435550) (lf 11476770955) (lf 11476770955)) (node (lf 2007189) (lf 1062952876890751036) (lf 2007189) (lf 2007189)) (lf 16577798375) (lf 3473761)) (node (node (lf 11879456909) (lf 109955995140150) (lf 11879456909) (lf 11879456909)) (lf 12101460469257547055112) (lf 110621361578709332567834702) (lf 1335350)) (node (node (lf 15100813457) (lf 954875276826345536) (lf 15100813457) (lf 15100813457)) (lf 679955) (lf 17114833147) (lf 139647641436176)) (node (node (lf 97318390243469) (lf 10738565132) (lf 97318390243469) (lf 97318390243469)) (lf 6510321693) (lf 3408159) (lf 1080973869248479260)))) (node (node (node (node (lf 872488965) (lf 1144030862041055260) (lf 872488965) (lf 872488965)) (node (lf 7449436199) (lf 8707908114877520871436) (lf 7449436199) (lf 7449436199)) (lf 1826975) (lf 3506487)) (node (node (lf 774698310208405636) (lf 116553870213160) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8523341879) (lf 8707709969688055742500) (lf 8523341879) (lf 8523341879)) (lf 7449976939) (lf 3441009)) (node (node (lf 3691241495) (lf 138546787582006) (lf 3691241495) (lf 3691241495)) (lf 12249124504285601153036) (lf 16175194349) (lf 138551552344128)) (node (node (lf 26940786663461) (lf 1144046255204073536) (lf 26940786663461) (lf 26940786663461)) (lf 974919) (lf 2089087) (lf 10603446300))) (node (node (node (lf 11074183301) (lf 86869472100382) (lf 11074183301) (lf 11074183301)) (node (lf 26941055115281) (lf 846764700808478740) (lf 26941055115281) (lf 26941055115281)) (lf 1892547) (lf 3424585)) (node (node (lf 711647915559436422) (lf 927836086473244716) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1630403) (lf 107763548586026) (lf 1630403) (lf 1630403)) (lf 68726792233005) (lf 3375485)) (node (node (lf 2080595987) (lf 138552156323916) (lf 2080595987) (lf 2080595987)) (lf 8781650092016033906830) (lf 66528306045013) (lf 711647910256951312)) (node (node (lf 1417261) (lf 1044951124644003900) (lf 1417261) (lf 1417261)) (lf 8120901705) (lf 3318163) (lf 918828887084204060))) (node (node (node (lf 9740205152082650513412) (lf 86869472182302) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131953275011216) (lf 882798996190953514) (lf 131953275011216) (lf 131953275011216)) (lf 16443580645) (lf 3424597)) (node (node (lf 9731956877) (lf 1008900882584829996) (lf 9731956877) (lf 9731956877)) (node (lf 8412670170696942895236) (lf 8707908141265799938108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9298240007368016167116) (lf 10939924496)) (node (node (lf 10551960982613777367054) (lf 138554572243056) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 16174915729) (lf 139654554599654) (lf 954842291477331984)) (node (node (lf 59926672416781) (lf 103363220307976) (lf 59926672416781) (lf 59926672416781)) (lf 104576584825608356753915930) (lf 3457297) (lf 109955995140124))) (node (node (node (lf 13624500363) (lf 1144001175227400222) (lf 13624500363) (lf 13624500363)) (node (lf 11437512780695877238806) (lf 1062977066146562152) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 16577781927) (lf 3162467)) (node (node (lf 11879587985) (lf 123151745286198) (lf 11879587985) (lf 11879587985)) (lf 15638012101) (lf 140203907735759) (lf 13423370312)) (node (node (lf 352291) (lf 1135019264605519936) (lf 352291) (lf 352291)) (lf 1728659) (lf 17114816747) (lf 1080943082922835984)) (node (node (lf 130304007577741) (lf 8560027917512914272268) (lf 130304007577741) (lf 130304007577741)) (lf 8389369933) (lf 3522847) (lf 927853678659469340))))) (node (node (node (node (node (lf 1106053) (lf 1135019264605519900) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 6936741460621285212172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16980386013) (lf 3309861)) (node (node (lf 42333143965709) (lf 113254932594728) (lf 42333143965709) (lf 42333143965709)) (node (lf 68723570745373) (lf 16375873652) (lf 68723570745373) (lf 68723570745373)) (lf 62129453998121) (lf 3211625)) (node (node (lf 7748434236364146507923) (lf 1135017065582231606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 128107668906121) (lf 1144046262788341966) (lf 15033983072)) (node (node (lf 1466531) (lf 113257751363648) (lf 1466531) (lf 1466531)) (lf 102762974726248130400632852) (lf 14020088513050675216444) (lf 7600977371862391160848))) (node (node (node (lf 4630618117) (lf 10603528222) (lf 4630618117) (lf 4630618117)) (node (lf 1450033) (lf 6936714440123032567822) (lf 1450033) (lf 1450033)) (lf 193520556818520) (lf 3473729)) (node (node (lf 918828891648401540) (lf 139646432968744) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 17047216286) (lf 129753378816036) (lf 17047216286) (lf 17047216286)) (lf 16846266603) (lf 3309941)) (node (node (lf 10671546503) (lf 15033172032) (lf 10671546503) (lf 10671546503)) (lf 13758931085) (lf 16175177961) (lf 774698303697944592)) (node (node (lf 57727112241161) (lf 1135019264605880396) (lf 57727112241161) (lf 57727112241161)) (lf 1827033) (lf 115457101795695841518534718) (lf 954849988058529820))) (node (node (node (lf 4764852231) (lf 113260301500446) (lf 4764852231) (lf 4764852231)) (node (lf 35737416572945) (lf 765702107344224292) (lf 35737416572945) (lf 35737416572945)) (lf 8929278100447367282850) (lf 3440973)) (node (node (lf 1187857) (lf 123156845821996) (lf 1187857) (lf 1187857)) (node (lf 42336097181701) (lf 8781496952580097933360) (lf 42336097181701) (lf 42336097181701)) (lf 110016824881924623227781164) (lf 3506557)) (node (node (lf 86871821664394) (lf 138552290541646) (lf 86871821664394) (lf 86871821664394)) (lf 15101190345) (lf 139104664461525) (lf 1008885487810969616)) (node (node (lf 33538124898341) (lf 14161526846) (lf 33538124898341) (lf 33538124898341)) (lf 1843417) (lf 3227913) (lf 4295409692))) (node (node (node (lf 1138699) (lf 9298059819944828796958) (lf 1138699) (lf 1138699)) (node (lf 1466533) (lf 846773497706807344) (lf 1466533) (lf 1466533)) (lf 15906676901) (lf 3490135)) (node (node (lf 10805715087) (lf 13825065014) (lf 10805715087) (lf 10805715087)) (node (lf 13490512007) (lf 134153036005436) (lf 13490512007) (lf 13490512007)) (lf 1957999) (lf 112161125400604)) (node (node (lf 8191210140627843104918) (lf 918844280247222336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1080987069697327304) (lf 1693419988264484952) (lf 112159850332176)) (node (node (lf 97318390292645) (lf 81373255860236) (lf 97318390292645) (lf 97318390292645)) (lf 2056395) (lf 3375389) (lf 131948912050204)))) (node (node (node (node (lf 1597573) (lf 113257751363612) (lf 1597573) (lf 1597573)) (node (lf 7449485355) (lf 8707655913298387664908) (lf 7449485355) (lf 7449485355)) (lf 794719) (lf 3244337)) (node (node (lf 81000833945388945089052676) (lf 15033172008) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362592311) (lf 8707628904894762926116) (lf 4362592311) (lf 4362592311)) (lf 108807456308923179341512744) (lf 3195245)) (node (node (lf 1243039678052057092) (lf 113257751363638) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 15772278987) (lf 62129856913457) (lf 16913031292)) (node (node (lf 10773348921001831055364) (lf 116556286296128) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 9003002018649834406036) (lf 139104664527069) (lf 8855446040869469945872))) (node (node (node (lf 9463472261) (lf 7527046288075924013086) (lf 9463472261) (lf 9463472261)) (node (lf 4362477609) (lf 103363622961166) (lf 4362477609) (lf 4362477609)) (lf 106994141370981130044981282) (lf 3178821)) (node (node (lf 5301739535) (lf 109959216431144) (lf 5301739535) (lf 5301739535)) (node (lf 1441187619047702576) (lf 8560081977201117233194) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15772246187) (lf 3424633)) (node (node (lf 1319061) (lf 17046683712) (lf 1319061) (lf 1319061)) (lf 1695823) (lf 1085498367919587504) (lf 918813493921284112)) (node (node (lf 57727649128457) (lf 9372026969911710318676) (lf 57727649128457) (lf 57727649128457)) (lf 9076798002143725928598) (lf 1148555359906676926) (lf 3624206364))) (node (node (node (lf 11208351879) (lf 10604183582) (lf 11208351879) (lf 11208351879)) (node (lf 91882494649641645356941328) (lf 11007164452) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 7047258181) (lf 3408207)) (node (node (lf 26939175837705) (lf 139649520484396) (lf 26939175837705) (lf 26939175837705)) (node (lf 117111747322053) (lf 127555160834096) (lf 117111747322053) (lf 117111747322053)) (lf 139104396091621) (lf 3408255)) (node (node (lf 10478164998020038606868) (lf 138552693194836) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 15101190289) (lf 1135041812513980628) (lf 94567664025616)) (node (node (lf 59927477723179) (lf 765699906710355976) (lf 59927477723179) (lf 59927477723179)) (lf 761883) (lf 3195149) (lf 13825064988))) (node (node (node (lf 2885804043) (lf 927828392710619166) (lf 2885804043) (lf 2885804043)) (node (lf 2007229) (lf 11946688562) (lf 2007229) (lf 2007229)) (lf 7449944167) (lf 3375457)) (node (node (lf 9731940489) (lf 983094) (lf 9731940489) (lf 9731940489)) (lf 57729259986953) (lf 8523751535) (lf 1597480)) (node (node (lf 10805829777) (lf 109959216431168) (lf 10805829777) (lf 10805829777)) (lf 1080987069563076752) (lf 8389615723) (lf 131951059927056)) (node (node (lf 130303739125925) (lf 846764700271607820) (lf 130303739125925) (lf 130303739125925)) (lf 6510321749) (lf 3490077) (lf 918844280247222300)))) (node (node (node (node (lf 1597579) (lf 1080980466318344220) (lf 1597579) (lf 1597579)) (node (lf 7449485327) (lf 103363488743436) (lf 7449485327) (lf 7449485327)) (lf 1843423) (lf 3326259)) (node (node (lf 95117487743115) (lf 109955995140136) (lf 95117487743115) (lf 95117487743115)) (node (lf 8523358271) (lf 8707655926492527198244) (lf 8523358271) (lf 8523358271)) (lf 128108541542600) (lf 3162479)) (node (node (lf 1220741) (lf 123153356161078) (lf 1220741) (lf 1220741)) (lf 12249124504285601153092) (lf 1657386792662138928) (lf 131948912050211)) (node (node (lf 11208507526) (lf 1144037459110920256) (lf 11208507526) (lf 11208507526)) (lf 729111) (lf 1139548160517701820) (lf 9372080975723843518480))) (node (node (node (lf 10000375941) (lf 10603642910) (lf 10000375941) (lf 10000375941)) (node (lf 7583834161) (lf 130851414065166) (lf 7583834161) (lf 7583834161)) (lf 1876163) (lf 3293509)) (node (node (lf 87420906365067) (lf 131949449314344) (lf 87420906365067) (lf 87420906365067)) (node (lf 175926223011888) (lf 8707709972986590625834) (lf 175926223011888) (lf 175926223011888)) (lf 68727060930637) (lf 3539321)) (node (node (lf 972865490509791368) (lf 116561923440716) (lf 972865490509791368) (lf 972865490509791368)) (lf 12322920488879339913230) (lf 68727597867123) (lf 1143993478645252112)) (node (node (lf 1053936882281627786) (lf 1144052852273938552) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 8120901717) (lf 3260675) (lf 116553870016540))) (node (node (node (lf 40134926016521) (lf 918821190502973470) (lf 40134926016521) (lf 40134926016521)) (node (lf 131953275011216) (lf 792727003643379754) (lf 131953275011216) (lf 131953275011216)) (lf 7852564549) (lf 3539279)) (node (node (lf 79724190736521) (lf 8265060173910305767468) (lf 79724190736521) (lf 79724190736521)) (node (lf 8412670172896167502018) (lf 103366038880306) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 139104127590605) (lf 3539327)) (node (node (lf 10551960965571011592206) (lf 138553498501216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 13758963857) (lf 8523800631) (lf 900799095143579664)) (node (node (lf 59926672416805) (lf 6936768480020026228744) (lf 59926672416805) (lf 59926672416805)) (lf 1007691) (lf 3375377) (lf 983068))) (node (node (node (lf 13624254603) (lf 1080950780041494558) (lf 13624254603) (lf 13624254603)) (node (lf 16443220133) (lf 12617777212) (lf 16443220133) (lf 16443220133)) (lf 15638257863) (lf 3490145)) (node (node (lf 97317584773257) (lf 112155286831158) (lf 97317584773257) (lf 97317584773257)) (lf 12101532535098123534344) (lf 140203907735787) (lf 1597494)) (node (node (lf 123156108132496) (lf 1008918473160097856) (lf 123156108132496) (lf 123156108132496)) (lf 1745107) (lf 16980599027) (lf 900799095143661584)) (node (node (lf 130304007577765) (lf 6272631652368769122316) (lf 130304007577765) (lf 130304007577765)) (lf 6241820749) (lf 3440927) (lf 109959216431132)))) (node (node (node (node (lf 1409359877) (lf 1144037459110920220) (lf 1409359877) (lf 1409359877)) (node (lf 7449600043) (lf 127552744914956) (lf 7449600043) (lf 7449600043)) (lf 1843297) (lf 3350935)) (node (node (lf 918813498284261508) (lf 123151745286184) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 69823216672799) (lf 103365099356196) (lf 69823216672799) (lf 69823216672799)) (lf 8255283307) (lf 3457393)) (node (node (lf 1237139) (lf 13422362688) (lf 1237139) (lf 1237139)) (lf 12249124504285601103884) (lf 132507192107185) (lf 139646432968739)) (node (node (lf 22542605918217) (lf 138546787582016) (lf 22542605918217) (lf 22542605918217)) (lf 581655) (lf 14093884496544902529118) (lf 86865713807388))) (node (node (node (lf 13221666949) (lf 1134993975837900830) (lf 13221666949) (lf 13221666949)) (node (lf 62125695672361) (lf 10738630676) (lf 62125695672361) (lf 62125695672361)) (lf 1990891) (lf 3457353)) (node (node (lf 7600770206283894702214) (lf 11543248940) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1663171) (lf 127554758180906) (lf 1663171) (lf 1663171)) (lf 110016824881924623630630988) (lf 3391869)) (node (node (lf 2080595979) (lf 139651667968076) (lf 2080595979) (lf 2080595979)) (lf 13893214409) (lf 13724936101522781798484) (lf 711647914015047696)) (node (node (lf 26941055131685) (lf 12617146428) (lf 26941055131685) (lf 26941055131685)) (lf 15101272277) (lf 3326211) (lf 927836086473162780))) (node (node (node (lf 9731907719) (lf 1134993975837982750) (lf 9731907719) (lf 9731907719)) (node (lf 1378131176212152338) (lf 1044928582776586282) (lf 1378131176212152338) (lf 1378131176212152338)) (lf 15638241477) (lf 3473749)) (node (node (lf 88520417992841) (lf 1080958476622889004) (lf 88520417992841) (lf 88520417992841)) (node (lf 8412670172895966150788) (lf 8781695117560772362300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9298240007368016167084) (lf 9664225296)) (node (node (lf 86441664369572064459407374) (lf 139654083887216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 16175079625) (lf 13872496543863466164312) (lf 79172890705936)) (node (node (lf 33538124849165) (lf 6051171644292049518604) (lf 33538124849165) (lf 33538124849165)) (lf 1810635) (lf 3522833) (lf 112155286831132))) (node (node (node (lf 1155085) (lf 9372080983420424912926) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503480342) (lf 1099005863165591656) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15503777959) (lf 3260771)) (node (node (lf 1812111379) (lf 131948912050230) (lf 1812111379) (lf 1812111379)) (lf 13490495625) (lf 140203773485263) (lf 13691805772)) (node (node (lf 417827) (lf 1144026463994478656) (lf 417827) (lf 417827)) (lf 1744981) (lf 2072701) (lf 79172890787856)) (node (node (lf 130303739076749) (lf 8707601870102859120652) (lf 130303739076749) (lf 130303739076749)) (lf 6241755165) (lf 3178789) (lf 954875276826345500))))) (node (node (node (node (node (lf 1138821) (lf 1144026463994478620) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488437388) (lf 8707628891700623392780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14832804045) (lf 3326245)) (node (node (lf 42334217707533) (lf 123151745204264) (lf 42334217707533) (lf 42334217707533)) (node (lf 16980091053) (lf 6494019616045590200356) (lf 16980091053) (lf 16980091053)) (lf 66527500509225) (lf 3228009)) (node (node (lf 1220629) (lf 1144024264971190326) (lf 1220629) (lf 1220629)) (lf 8560262138234951729288) (lf 1974385) (lf 16107724912)) (node (node (lf 1351717) (lf 1135020364117164096) (lf 1351717) (lf 1351717)) (lf 134704470204565) (lf 14020088513050138345532) (lf 9298077826646756917264))) (node (node (node (lf 2483200005) (lf 94568603549726) (lf 2483200005) (lf 2483200005)) (node (lf 4362477613) (lf 90169483231246) (lf 4362477613) (lf 4362477613)) (lf 1013431976714764448) (lf 3506497)) (node (node (lf 1171471) (lf 918844280247222312) (lf 1171471) (lf 1171471)) (node (lf 17047216286) (lf 8560081975002093977638) (lf 17047216286) (lf 17047216286)) (lf 15906726059) (lf 3252619)) (node (node (lf 1319063) (lf 16107044928) (lf 1319063) (lf 1319063)) (lf 15906611405) (lf 132507057856689) (lf 9663905808)) (node (node (lf 26940786647049) (lf 8855392031758801862734) (lf 26940786647049) (lf 26940786647049)) (lf 2023641) (lf 140204578824383) (lf 86869471903772))) (node (node (node (lf 4765048839) (lf 116558836432926) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446953) (lf 792723705108496420) (lf 62126769446953) (lf 62126769446953)) (lf 1876069) (lf 3457357)) (node (node (lf 9346855575561) (lf 131952938975276) (lf 9346855575561) (lf 9346855575561)) (node (lf 97926681079912863791333380) (lf 103365904662576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104396091627) (lf 3539325)) (node (node (lf 33537050976269) (lf 123159530176596) (lf 33537050976269) (lf 33537050976269)) (lf 16174932169) (lf 16980549861) (lf 1080943082922639376)) (node (node (lf 24741897609229) (lf 14966833214) (lf 24741897609229) (lf 24741897609229)) (lf 1777865) (lf 3293449) (lf 524316))) (node (node (node (lf 1006739467) (lf 918821193455861790) (lf 1006739467) (lf 1006739467)) (node (lf 2007219) (lf 1062946279820984368) (lf 2007219) (lf 2007219)) (lf 16443547845) (lf 3359067)) (node (node (lf 11879456911) (lf 14227767350) (lf 11879456911) (lf 11879456911)) (node (lf 1646665) (lf 129755123646526) (lf 1646665) (lf 1646665)) (lf 62129856929871) (lf 10940039198)) (node (node (lf 8191210140627843104910) (lf 927851479636181056) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1008919579920498832) (lf 1693419988130267224) (lf 113259361976336)) (node (node (lf 97318390292621) (lf 738678309214519308) (lf 97318390292621) (lf 97318390292621)) (lf 2056347) (lf 3391773) (lf 8053587996)))) (node (node (node (node (lf 1138823) (lf 1135020364117164060) (lf 1138823) (lf 1138823)) (node (lf 3288653839) (lf 96766418878476) (lf 3288653839) (lf 3288653839)) (lf 778319) (lf 3162419)) (node (node (lf 81000834017453136398098442) (lf 16107044904) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35738356211743) (lf 93469494558756) (lf 35738356211743) (lf 35738356211743)) (lf 1080992019110461640) (lf 3244397)) (node (node (lf 10182981046450943836164) (lf 1135020364117164086) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1679437) (lf 62129722695729) (lf 112161125400640)) (node (node (lf 10773348923200854310916) (lf 1135023662652096576) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 9002984002601856041108) (lf 1139548161054703836) (lf 1080943083460100112))) (node (node (node (lf 10000343173) (lf 7600833264370896437278) (lf 10000343173) (lf 10000343173)) (node (lf 3288670225) (lf 104463134605326) (lf 3288670225) (lf 3288670225)) (lf 1892581) (lf 3195205)) (node (node (lf 43432789794827) (lf 1144024264971190312) (lf 43432789794827) (lf 43432789794827)) (node (lf 175926223028284) (lf 8707655929791062081578) (lf 175926223028284) (lf 175926223028284)) (lf 9224444023324234301610) (lf 3449251)) (node (node (lf 1220745) (lf 123158724870216) (lf 1220745) (lf 1220745)) (lf 12322920488879339946054) (lf 7852679219) (lf 927820693310242832)) (node (node (lf 10994736873683535806474) (lf 1135030259722158176) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 1777753) (lf 1148553160883421374) (lf 327708))) (node (node (node (lf 11208417415) (lf 138549069316126) (lf 11208417415) (lf 11208417415)) (node (lf 132503030833297) (lf 792724804620124198) (lf 132503030833297) (lf 132503030833297)) (lf 7047258149) (lf 3440975)) (node (node (lf 1225005488064806924) (lf 8265042159511796252716) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 125908377215173) (lf 129754184122416) (lf 125908377215173) (lf 125908377215173)) (lf 139104396091597) (lf 3441023)) (node (node (lf 10478164998020038606860) (lf 139652204838996) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 16174932113) (lf 2023543) (lf 8855211853688846254096)) (node (node (lf 59926403964941) (lf 846764700003172360) (lf 59926403964941) (lf 59926403964941)) (lf 680011) (lf 3244301) (lf 14227767324))) (node (node (node (lf 9597722763) (lf 9298086841542593069086) (lf 9597722763) (lf 9597722763)) (node (lf 1351829) (lf 882808891795603516) (lf 1351829) (lf 1351829)) (lf 7047274535) (lf 3408225)) (node (node (lf 97317584773261) (lf 16912449590) (lf 97317584773261) (lf 97317584773261)) (lf 57729259970569) (lf 7584211023) (lf 1008900885470511148)) (node (node (lf 15100813471) (lf 1144024264971190336) (lf 15100813471) (lf 15100813471)) (lf 696403) (lf 8523833459) (lf 9664659472)) (node (node (lf 103915460059277) (lf 882793497290637324) (lf 103915460059277) (lf 103915460059277)) (lf 6510321741) (lf 3522845) (lf 927851479636181020)))) (node (node (node (node (lf 1597587) (lf 116556286296092) (lf 1597587) (lf 1597587)) (node (lf 4228210727) (lf 104463000387596) (lf 4228210727) (lf 4228210727)) (lf 1827023) (lf 3359031)) (node (node (lf 112709673787531) (lf 112155286831144) (lf 112709673787531) (lf 112709673787531)) (node (lf 69823350956063) (lf 96768029491236) (lf 69823350956063) (lf 69823350956063)) (lf 131957033582792) (lf 3285391)) (node (node (lf 14295408773) (lf 1135030259721961526) (lf 14295408773) (lf 14295408773)) (lf 12249052438445024641036) (lf 1657386792527921200) (lf 131948912074816)) (node (node (lf 15436406946) (lf 131949449314368) (lf 15436406946) (lf 15436406946)) (lf 680007) (lf 9335178535360133824700) (lf 774706000279355420))) (node (node (node (lf 11074117765) (lf 86865714003998) (lf 11074117765) (lf 11074117765)) (node (lf 7583703057) (lf 134149948997646) (lf 7583703057) (lf 7583703057)) (lf 1876131) (lf 3342661)) (node (node (lf 87420906365063) (lf 138546787581992) (lf 87420906365063) (lf 87420906365063)) (node (lf 565315) (lf 103365502009386) (lf 565315) (lf 565315)) (lf 68727060930605) (lf 3187075)) (node (node (lf 1269787) (lf 123158993305676) (lf 1269787) (lf 1269787)) (lf 100949364644899552838074382) (lf 66528306159701) (lf 6346391609265000529936)) (node (node (lf 1053936882281627786) (lf 950362884595482632) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 6510288969) (lf 3285391) (lf 131948911853596))) (node (node (node (lf 9740061023700435124228) (lf 927828389891932190) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131953275011216) (lf 801734202898137130) (lf 131953275011216) (lf 131953275011216)) (lf 6778560549) (lf 3375445)) (node (node (lf 88520417992845) (lf 8265069181109560524844) (lf 88520417992845) (lf 88520417992845)) (node (lf 7822338331541218279556) (lf 104466221613116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 139104127590573) (lf 79169333723152)) (node (node (lf 10551960982613777399830) (lf 139653010145376) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 16175079629) (lf 17114783987) (lf 918813493921497104)) (node (node (lf 33538393350157) (lf 8560081958509419560968) (lf 33538393350157) (lf 33538393350157)) (lf 614427) (lf 3408145) (lf 16912449564))) (node (node (node (lf 11476787339) (lf 9298239963929923944478) (lf 11476787339) (lf 11476787339)) (node (lf 11437512784544503578662) (lf 12751994942) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15638257831) (lf 3514795)) (node (node (lf 10805715081) (lf 113254932676662) (lf 10805715081) (lf 10805715081)) (lf 12101532535098123517960) (lf 140203907735783) (lf 1335360)) (node (node (lf 303139) (lf 1080976068271767616) (lf 303139) (lf 303139)) (lf 1728707) (lf 16980599019) (lf 918813493921579024)) (node (node (lf 103915728511117) (lf 6493992581253686394892) (lf 103915728511117) (lf 103915728511117)) (lf 8389369941) (lf 3473695) (lf 1135017065582231580)))) (node (node (node (node (lf 2483101701) (lf 131949449314332) (lf 2483101701) (lf 2483101701)) (node (lf 7449436175) (lf 129751768203276) (lf 7449436175) (lf 7449436175)) (lf 1585320401457348696) (lf 3375425)) (node (node (lf 7527046280383705464964) (lf 131948912050216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8523341855) (lf 104464611000356) (lf 8523341855) (lf 8523341855)) (lf 7315742795) (lf 3482023)) (node (node (lf 1302679) (lf 13690830912) (lf 1302679) (lf 1302679)) (lf 13758980293) (lf 16175194345) (lf 139646432993344)) (node (node (lf 57727112241189) (lf 139646433427520) (lf 57727112241189) (lf 57727112241189)) (lf 974871) (lf 14093884496544902398014) (lf 900806791724777500))) (node (node (node (lf 13221798021) (lf 10603724830) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605713) (lf 96766955749396) (lf 35737416605713) (lf 35737416605713)) (lf 1925315) (lf 3539273)) (node (node (lf 927820697673220230) (lf 109962706092076) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1613893) (lf 129753781469226) (lf 1613893) (lf 1613893)) (lf 110016824881924623630630956) (lf 3416479)) (node (node (lf 10404098780955983101962) (lf 116562057658446) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 15101190349) (lf 139104664576213) (lf 9297870661063897497616)) (node (node (lf 33538393350187) (lf 14161510460) (lf 33538393350187) (lf 33538393350187)) (lf 14564368585) (lf 3350935) (lf 1080958476085461020))) (node (node (node (lf 9731907717) (lf 1144001175226941470) (lf 9731907717) (lf 9731907717)) (node (lf 1378164161560985618) (lf 1062942981286101034) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 15638241445) (lf 3490133)) (node (node (lf 97316511015049) (lf 524342) (lf 97316511015049) (lf 97316511015049)) (node (lf 5302198343) (lf 127555966140476) (lf 5302198343) (lf 5302198343)) (lf 8855504637150434525356) (lf 13087408144)) (node (node (lf 105014166282383) (lf 16912449656) (lf 105014166282383) (lf 105014166282383)) (lf 15101141137) (lf 1693419988264583272) (lf 1134986279256506384)) (node (node (lf 59927477723173) (lf 6272532573176966791180) (lf 59927477723173) (lf 59927477723173)) (lf 2056413) (lf 3277077) (lf 113254932676636))) (node (node (node (lf 15944059559947) (lf 11543085096) (lf 15944059559947) (lf 15944059559947)) (node (lf 1548349) (lf 15570567272) (lf 1548349) (lf 1548349)) (lf 1908841) (lf 3309923)) (node (node (lf 3422724115) (lf 138546787123254) (lf 3422724115) (lf 3422724115)) (lf 128106595131529) (lf 140203773452495) (lf 13826023502)) (node (node (lf 1351843) (lf 954876376337989696) (lf 1351843) (lf 1351843)) (lf 64327135043605) (lf 68727329366077) (lf 1134986279256588304)) (node (node (lf 6936768500368374268044) (lf 90169349013516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8389369885) (lf 3195173) (lf 1008918473160097820))))))
set_option maxRecDepth 524288 in
private def p19593 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f7c45f887f17c222f25f3c0ab00a92f8646488cd118a2f8424383bb052e2c3c1b18be5848a1d32364c6cb08221b242cf4be3882a2d2a5f0c8c517ae209a5efc8bf076e10344648b91090e19d433b86b317b622e25eec8bf076e103446488cd1722121c2a88bc79692159202ac055178d2f6e2a98564949f064c52742f7890e015416082f6979b0f041c646398c9618e21c1c36f07052f06042814e976b104c5da49d788260acc30f86230d961abc2f886ad02ae0e7c2b248d18bce188230cc5f50d5e18645e0474f90fe2f6424b8bcd11a21d3c24380550262275a5e6c48315992f1e5e680d10c761abc2ec48d380aa18e42ea8bcd01a602144694b938c9617520a5c3fd02952bc628b8a3f8d5a1abc34d4831848e0aca417c2c105e116e6001866b0b710e362a4838c89c7060c271482d88260a74578482988262e4a096c12d147d1cde2b284eb178e1ac232fc6770cbd18fe4198829082a21fc1e2842702e61cdc122863f1062096c2418acd092e0d44416882b81420214507463f86ba0d2c1ab882b105e20b402a8bcd010a18fc06985dd8c561772325c6cb0c952f6612382450e9d2f56208855117a918460c1861097af10145d7c41502de2eba5eac4ed0a2a168c5e9cb5f0d312f461ec83cb02992f3e1ca839304f90b361ba82cc967b0dd459e4bcd890e0eec02a82df05e92f2e33c8bc98c520ad2155c28d05552f1e28a869d8d3e1a725e2c40b099e163a5d0c25314d10e262068ba0859f0b3c1c44bc38cea19dc3138681845a0a5415946158c3e0aca1c6c37508120e32081c42d02061a0430e86149783064c13e4ba197422e425dfc22d05652ee61ba838c96af15442b5829516ad1af65dc86bc96f7104c11980a916f60ac25decb410c412eee5d4856096af10445ab414b810a052a13bc40d07e215ac13b4bb98d7e1aaa2f6c5ed0cee1b125cdc41917352ede1b7853907092ed60ab8b45968a0aca5d9c415175d2ec619c80c0975f0f142134bad96860ac25d5c293055d2ea632c86aa80bb017c02e8018974f15443664b03881a0ee41f88b028c2f1b2c30b4ba585be1986365866107412e8e2ab855908892e865b282b296b30f645ac46298c5618a25cfc23305652e7636886518d3e19425cdc5730b552e662a484090b252e5e14682ae972b02144f94b9385322bc25c8c3b907e6108213bc59f16c21082081c27704fa040c12f438d82320e325c7c3bb090215925c6c4770925107e1db841e96db187c31386cb0cee17c433a8b6d02ad2e2e276851496570dd459545fb8c5617ea5c4c3e70b252e1e2fa8279170b1abc30c4b5b8c3e189c36586770be219d40ab83cd08412d561488b5516b52d0e5a186c89707187c1564b6b96d617c25b1c3390a0114c62bd857908890de61bc85790a6117e62fc8b6305612e061ba840707192dfe1ba838c859b0b341c44b7d881a19b42114b7b8c4e2d340ac4b7986ea0e225bbc6770ce92dd61448a7496e710142c9468788e211643434b7184660aaa5b7c4130152056a5b6c395084113de11a82b289eb13d427b844496d71b2c3364b69828602d40b14b6795e60abc5b2c67516c719dc3134b618cda2d7e36586c896bb102c267859496b710442aa82910b3d2d662088555053a167a5abc59f16ab1b24365861f055d2d4e11a82b096831afc35e46cd882215ac5a0859f0d7a1afc3664b5188e216a2581c58508422c0c35e4b4f87b216125a6c6770bf1179e35f85e6969710142134b498cea19dc3594b47851e2be41578b458be22d0e365861e968315ac2c24b3f8be21b2c2f2418b8056062a59ec407059a0e2a23ec07309c511ee23e847b07592cee039809a967311642484b3788b2137a0dbc4a700e607c40db460b8c1617fa052c4610b250286050800701492cd625381b29667149c598c45908ee1242597c4770d252cb62ef86970c052cae200838c965301dc0da46358cd618d2261c4a109852c9e0f381b685cb0b9400c4b2580d60242164c2b706fe0b22352c0670192022a343c5190925183e35386868b9b1ae42e645b38b66000a2ddc6a70d1d0b7615c832b05b9115615b845506fe0b2a2c8c6b70c1d043e29e810f0b761a921efc59107be1662591c2b905b92c8623884908d471a5c3514693809a0662305c6b90c1516fe2df8692963b05fc5908191085e10c458e4b21800a001c0cc84390369184625381b484bb03fc12e45b78b6e184258fc2b9007e11ac16c45e1821a16ee2dd85e08c131adc3044b1d8332003c0da45d18cd6174258dc5cf16331a9c3184b1782fe00fc23581908c031a3c256c6a70c01009e2298027031d01ee256807b036d138e25481b489c3138421884e2962b1754589c6cb0be12c46231858e81870e842fa86af0cc50306060800f01852c3e2a88565161b0acc31ec6ad0d5e188a24cc69f0c79125e24c842f092d2c2e03981e701352c262548500895712ac0da4b078286006232dc66f0cb31afc32c45e98cb61abc2f44b058bce2c0e35f866e8ca70c2418b45c18b82194a1ccc39f0732167a282c4a90371140e28284390a052c062fc86770da5135603c81b68993132426a844495ff1f4414088c495fb092c57dc085019d2be6209813915e92bde26584d708892bd61478af095e710341d883ed08412bc608d815695df0fbc18b4aed80e201d41f44aeb82ee062a01ac0350139) (ReplayFast.packedGroup 6 0x186e30d8b85169a2d663678b58985f15442b04c2d886206d2331c6630c6a0b1a615c0ab02a913f631b8606888b13fc27e84449853118c16c46558b5216ac272828b0caa0cd2613c4810776154418482df09d60cbc359864e905b04e44164b5187ea194c5a8838093df0b044f74c258c9e1b3c5f046b38cd2159232ac6550bf605622dec5bd0d65308e2f28b130c96302e6058154984302a40ac4c1f8d6630765bb8420983701bc04d4c198cd21582594c5e716822ca260bc3d50635305633483af0d95160625a85810629304e5bb84228de3133437843ab874e0eac09a42db88ce0b6a608c2df0d5d2d2e1f683b105822d2a607c48717b530360568330964711ac5914c0b873a0cc2604c2e306d116b614584e50b59301e25184de882f0ef420b4c05857e14cc5bc4c03857e0c5a600cbbb07092ffe01c82d897fb0cbc5ce859c97f701bc04f4bf98cb20e125fbc31b0b030f542c04bf58636191c2f54bf38b5616a414584e502b60ccc5f8c6510bed2fb62ba83e897d715ac2ce4be7873e15825f2c3d7062d2f861978bdf87aa16725eecb1316be2d665ac882c8cd7126c224848d098219ac3424bd98ad62f0e2a8859c975301dc271467f8bea193c33f44118aa2104213bc55104ed2e4616f833096db00cc16b4b6980de028a32dcaf30cb60e025adcb9d065d2d46323865c96970e0c32c866f08412cd619785110b8317043504b2f8aa215ac2084b2997a21612593c4b50a250bae32c83a105d60e0a58ec46705b12bd65d4838091b70b7c19a460b95d6182c12648d986120cc246bc3d706610416091810491ab15cc13045b98b72198a469c4ed0b45209e22e82d88d9715741cd82f08d7f0e6c2b246b989f61ade2b985a88a7f14fc2d446af86120cba356c64b065d1a9e01e82d88d3f13b414d85a28d2f13ac19744178802105a017c02f00660e2a34ac107071d1a3625a8315065e1a2e32586408cff103c413440d881a2d6a33ec40d16d90bde1d982f6847308e45ec418b88ae062a33dc40d172106060c08b348cef060c59a459f83062c9a12ec17d04b9009e0bb802682b3104c0ac4425881a109212fc17d04bd06be0bd81ae858f0adc16342cb856e0b2a0c7c177031d0cc62078330870b0dbc1c2438186de0e02211c40d08451046208859e82bb104c0ae4155882605520adc41302b5168620885a08b3b10442ce45a58822169219bc40f066d0cd62078334865f103c1974333881e0cca0c6c177031906260bb81888b7b19dc2de45c58d4e1712317c6b90c5d17fe35c85fe8cd71ae434646478d3e191a2edc69f0bb50e8635783a08cd31abc35645e38d7e178a321c6bf0c850f6e36583da8c3b187434546378c3a18da09fc66b027d171e33585c68bbf1a5c2ef46658d6e19922d9c6b70b65199e35b8694885b19f421646658cf610b2331c67f08590f6e33383da8bc719a41ed43a18cc60e822dec665074104fe2f1813e800716f400145b58b6a000a20fc40d083d233e08d81578826055a166c3bf080e0b32466c11f02c9168e20885a29187104c57a42cf88120b3a3a7c4190e9d23061e388d28d2710645a54455805211522d8c183165114160c0869288fb060c23e44d588f22c22255c1830955109e0c1850485ab0ae416a42db85720b6a1bdc18309a904161bd8104832305fc0c841b1830606c220bc415084d06660c08198832f06040cb4195830206521c5c37507150e3e1ba838e85af0ae416b42d985720b620dcc183037106ce0c181b2836b060c0da433b882e0cea2d6c4190b6116a620c85a884c310642d64185830a09820b4c41b02d1058e20d816282cb106c0b241678836059a2d5c4190b5516be20c85ae86f3155c1bc41b7830606da45fc181165d01ee0c1807a9057079458e411d823a04d20b5c41b02d5209e0aa83d706610b3e1ba8545059d1d3e2ac8b508a7f151429f84f48de3131c5d14599899a151c2cc46ef853609da318c41b16d116ee26085bb0c61192636286770c9119d632f86c48c7f117c24940b5816a02dc00c4421881a108231dc139105115de2a9856087871af42c243a58d5615721c6c38d074a22f42bb83c507862312315c63d055917c624189d68aef22f41d2838d0786106443f88c9118e23141238b4b02e6096c3a6874f06a220ac46043c390fe10342b984191192231c1dc8b91048e120c33a83890cee0a2c35986a10aca153c28a84e50b610e361e1838d078a23121c6c3a5117a21fc46488c7119a091c241838d11860ed4587829111710f0e43f83c3078e2f722bac5770aea11121e1c8bd10fe23341c688c317862bca1d7c6af0c750e9645e887f0be20e941e188bf11890e9643f85f10c562f7c2b983a7074a16a427d84e5075e0f141e088cf11b61bbc37888d911ae121c20782df0c7e235418482c1065e18e4178463f8ae6102c5f5462b878e18fa2f7c62b0bdd18fe1e28bdd118917c645e863f17c217c41ae88c48be323242068b910cda1b2c2f8882715f222e25f0cbd7118a22f443f88bf917e2322469c11f02da018409a48bf881a2e4433a86770c4e22e445dc22d0e970a34159463f917e2f8420c88bd10fe2fb42028b4b17ae05cc1a583570c7e232409c841317ca1d2c57a85f10d96234c3a6474b91762f9c3a54bef8ae6106415085aa97db21fc5ef88c497d7133c2c78be98a82151c27a4be190fe)) (q (ReplayFast.packedGroup 6 0xfd41608536981302a411480ce860f3024183465b8582196a171c33b05c60db2687c3d902b1343634e86248d6712043594d0b851e23c2675c2350aa213b414a8cea9a1313bc60b85c1164d305e2778c68977b2ef41584b0f81520a4c5a2815a95eb0a5c3648395161d2bc611c823f10fd2ab657885648f6f091c120887e8e6f161c1e58c168d93154414b82b3176a187c1ec86c88d5b12d42c145b7952a315c557453b8aa6154448043ad85760ddc1d6411d8972144a04ccaad090e1eda04ac09501320062089c3c10226047229bc3b515e912ce024802d00c510b6275842d0a2a0e443568698885b154439b425f8a7614dc12f85b708590b0e25982c30629157e2af83930acd341e2a884eb0b4634165ce8c6895eb2bd42b346cd8aa20a5c3664b35896a120418482df1669340e1fd82c1177532c60f08cb097bb0fcc5ee4d018aa6322a5e0c3fd17812dee1498b7a99e3129c678469f8aaa1a7a62bc1bd18ad2ce62388b38994701cc651418b80ee06c20bbc177031533fe0f481808b1307a433b43bf877a1622167c3bf059d155e2758c350b4114c62fc81588a2f107c339869d0a2d09862ac85570a6213d4130432f85be0cba346c30907f61a3267ec30917212de61de840116f10ae615c8cfb878204641c54cf987ce165267bc2b905760f1c1834cf5873e055a0c3c187140a077c6504cf389a20a1c1ef4c9587da32545794cf183d2137a2cfc0730b3d1626200838a8b07160c1e5858899df0f143494ced88462dac0ac42dd8072118c16e4ce59142226c29c88a2836706c40d9800719c9043e297810e99d70acc5a185a299d3089c43f4ce78016028a64ec03719393396218819099c701cc0d84ce188be337e01b819099bb14bc12f4cdb88ee065a66cc0310321335e2e38604998310e426f49c78606018a154c2a91982271a66ac479032d334e02681949983330420c841b19a320fc14f892c999f126c2604ccd80960662665c04b0329332602584770331331e58085a4998b174404541af894201ac0d74cc3809611e40cc4cc18832106c65fc2950526214265ec32918d532ee2868cb988da12320c4c023031132de01282c71636023265ac01f15d532ce25381e90b6132c62298caf0c02130263bc46d089e31dc6574b63894611e428d8b62995f008c575442b85fa2c7a214c42908561302640c02d01aa3202656c0e106d92fb62058bec99570edc63e4ca9876e109208bc3bb0902305202fc3c100be045c09a4ac394162a440f08ac2994f00cc22e82ff05b13296253846503da137a651c1eb006e028a553c193154d3266005801301352ace231846707bd2ab63f984830f651ede3db84810f652a4e5498ac7152e07745074a9395262a740e98a14952707440eb89fe95172a2c5598a99037a2b02545ca93037e07445454a93952607145564b1196222a3c50481dd156d2c4658881cb038a27fa588cc9915392ad64f981dd1499281655a8b11140a07244fc4b11839e2c4255aca131536071c55a4ca19942072c0ee8a8c9943281c0e289fc983f0ee460f4c9f8de61bd45d14b398a322ce264ec4650321326e2ee867881a702140694c99942a071c55b4c978112020c3b24b1183c22a222a2c4090a8a2c445bc4c95960a053a649ca9713fe076c5524c9193e62a040e78a62991f01ec254837b86f60fa2646c4a90365322e1dc8483178f2f1c2104c8988f214120a8c8c501061daa0a4c149079a0542643c3b9084116be13085af0ab214c2642c3ef0841320e01c8c8180de0272166c533059931fe19c852c807700ec01f838a97bb2f7421041258b2a04942c9427b81e2283a0bcc17902fa09ea63ec3f108410f3e2fb86510bea104c05582df07420f3c1984be185be2f8261ac3d5065d2d6e3348b8e967b0a7461a882c800b001404e4b0788f6066229fc3bf1679059e21c848e824713c416f830916b6169205ac123016904962b986f10a7d02d605a812302d2059c0928b0698f72e8c2d74c7980de02fa63bc48d0c3a181a61dc2df05e20ebc61d4c7580ee109a61bcc37119d30ee3388c3a82470504091816498e713f416341058282041235ec5610d7a1622638c40b010313642ca40038102000a637c48d00b231b62e3868898d70ce41b44c6986120cca633c4d10b29306660c85f498cb02a411b80ce8d2f0c2416f869696a30b040428b50974b046c5d249a989de26a22dec5bd0ac92eee29c8bba98c70b0453c40c385be030a5ddcbbb0701318621e84de98bf12b42e74c5d8976161a62dc4d1040d315662a8c5d18b62aac0ee8a0298bb06f40e981d11409316e0e281c71415315662a8a9113ee072c5434c5598aa27d40eb8a8898b306f40ea81d11569315e0e281c9158531560e081bf13f1314e2408bd498a313441004b618796108223ac5a316c21082239c47508e60eb261fc45b187d313e0e281d115610aa620d8419055131361608382983f307c2b04c4b800e06d2624c2c116a130b60398c2c98030ed429c83f71801311e1778a78988b16ac13085570de213d4621c54707bd30c608d8c3080ff14e42b04003810a01fc16386370005310601b809a971708dc5c54c3f88b20f7a332c6650c592f765ee866c987b0af41f44b6f853e2dba61dc3ed084130e6589866d083d30de5b58af2986b2c042d14c33846e02a406846ef8aaa1bba618c29916dd) (q (ReplayFast.packedGroup 6 0x1fe43d987f301321fb421687ee8b070ed408d8b590c361b24334827d03462f6a28bc3b90c3e189c5af8b770b050dce1b98517005d16e631085e717a1145e3e8813911d234bc08d855315f209742fa8669170a2f3413e8947076a15940d1888c86e70dcc2dc83550f96145c47145b987720fbc21086790c5219c4334866d0c2e2c4c14982b306c216e408d855315f209f42b281a30f5d16e6440824711d5145e57c8b6b0cf513a614b8d0a89cf091c2418af4879b189c1e68c1c86e724bc3e48293071208b444543718a922caa178c53316550b1624182470a290b0e5e2826d16b908c614984f6816315cc5e240af98220cc41b8837305860bc427484e7015e02c4162402f8b7208c4017890906aa145c01782e08a2f125c4b58d29112910f614f8158846300bc2098517118608c44b9836f0a720ed41af896506c625dc24088f50236154c2ae86a90cc20b7c1a689708463145c0178909046214e41da835f087a1b2c47e85531a0510f61188909118600bc4b584b512d614e424b8895090629f421e8a7a84632424461802f11f2262c48889691136120425a855304621eb2488c35f0a2d243e3f284830f6124261b1851685e70b7c17948c3882e145a3dbc5390aa6356230ccd01111117b608d82990c3220a228bc517005e249409c83b918fa19b4589882911bd16e6017892a858b0b142dc45bd8bda161a29bc3091805145e01787c685c3125c53f82798902121c44f422b8456145a12fc3f5076a0dbc08d85530826121c29b875b0b7a1aa435582e10c2e2d7c32c8279082231342b8825e80ff0ed403f47b58a721b2a3d6c3bb155916061fd85808f170eec681475b8776303a309c3b50a7215da2f0c2b111a2053a2c2c78b0f060b043c3458396c2104211cc233046a1e420bcc3c9029d00be0bc8239005d0976147811b176908e609c800911de0a3c08d8bb51126091c122895b06c61dc20c2c3fd0112053a0bcc00912aa00bc33d866d162604e4149815915f200241c480b3015208d4487875f069e2462022cd3702b100be3eb800980120114017828302272d1c474402f805e01160898283008905561dc8c7d0cf218a408bc66d0c2e2c4c60b4113877231f433c86290cda185c5898c1705260acc11687ac808b0ee463e86790c522eaa017c0090fa1007640a82470f690026004801d008a1f0a00ec009082e1f3a004c283168e002400e83b50a720d8c1ae834b06ae1d4c47188e116a2239200ec00906ae0a0c5a3801d11cd00261418b4700120d6419f802f11d614e41418139168e1d4c0aa88e4805f0f141418b4711d6239c08c8b810a660cfc1ac835107fe0a0c5a3875311ce238447283bf0776120416f80ab057e161408b839f0cfd002600483b50a720a0c5a3802f007612d42c188810d82120c68d403b85062d1c471402f85062d1c475400985062d1c09c8009003a242448885ef0eb500761e2840102320efc5bf84670a863484089818504da0972004c283168e0d7c47383c5080204646918b7f092e0024017803b0a860614136801c808b14e41fb83b506de104c2a9828f023615dc5dd8c010d520adc0148b130c2e1984461815b02f20112086c23915e21edc3a3401d94d6273c51d8a4914e203fc00e844f03560434596818c84bb0a0c5a38a6b139e28ec12e80ff003a17843094b7b82720a0c5bd473789de2f22363c083029d16162ae86a90d56192c5a0833107aa16120abc5f902ad17be25a83ff010a053c2f585ef0c8e1b1c39b4531852602cc11a853097cf0ee463e4bb787ee2eda5a9c67d16a5055612580ab056a187c3118b130cd22f9c0aa4d5987e2307a6a3c11b1a8d2f2628a85c106691ad65e486b497cf0e545f34d578ace188a6aac29302b10c561fd858707aa0c52611c0ab0612308c0a7456789020eec334856707362e3a6a9c13916f535461168af497eb02145fa8bc09a9f0a0c5a34c1995f2154c60c4d4d848a0aca60bc553051e046c60b4d4b8aa62ab2216c309048e10b212fc0ff04bd35261608d449a8f0b7c2de46cb87ea0b0424086ca9a8b0ed41fa83809a870e740ab4d4183d6345a365c3bb0d951af62a986bc8d970e0432e865909321aac3654b0d961a158269fc24b056934f611980ce9a7708cc587c11b161d3016217850096570ef459542e585760b925fbc64316822fda2e6c5cd0b85159e33483af0ace301417840d18bb6034269cc08709720c6a69bcb15019d34d627a85a88b6b0afc2998b78827b06f454e413b8ad624b2022c045027604f42da85df0215123e22c848e916308b411a88b09a6714e42c24d31853e2cba60bc15b04fa083c1594bf18902145251fc57318cd157e059815d17e2305a288c55f147e1442697c28f11d134b621a843b091d34ae02480ba9a53120c53f4b23807e2c8a693c51b0b51349655982d497ab185c13e447b8606125a220c06f017510de21b844109bd06562408bd4809f06540cb804f08f5348e1de8b2b163a0efa690c2fd005e0b62630c6a916be1a7a219c43318c1347e0e88aa49a3b05fc0c181fe863b12e4540431986320f2418e4bd5846e2f52413c2fb104d2ede1da8bb69a3719a42b34d1988d207cc66f4d1583ea138226dc1e71a2d10f668a8433087a136a634c4f1015a31a268bc073013d3456230854c96b317d45ac4d13956e2ac40e88a8e9a2315cc2ca4537890e) (ReplayFast.packedGroup 6 0xfa21c9c3930841282e1dd853918912816054843c93f32f2c33d4141823e05b4318814100b927ae3f984228aaf268458a855693af04e40428c22934702bc2f249a1852630824cdc3251905264e19c850288e7117c23946d3889a1b4a38bc3090e2e0cc24c5c5510b4525ce5718ab712df086c554496987ee14e45d3437b80f6129c1bd425d827209724b2c28f11d91cde0568736847b08cc3c7410d821a22f411e889f04861d0a11ec23b047a1dea48cc293051a20d2488cb1b0121243e1778cb6920f241c5234909839e2a1a483ca55038e27aa481c90318b2315c555490395222a6c0e18a8891fb1334621459d88a6078465745998ae610143a785950b3215043788d34873713ac2b58b270d32192c5af86af0736167230cc3ff050a1862479c2850309178e243881c88b7154438a4277877209da1cbc45b05610cde2f985f70bc619441cb833691af04e41418156919f0a1c51f48c3846a314a457cae1153a072455b48ab97461ada34dc2970d362e0a2fcc5f9119d198e15b8662915306ec26f402783be009a453c00f000e018a452ca051942078c0e689f49137142c66748998602125a414c021105201620c6c44f0319125622e8494912b05cc5d9414181c205040b140af8c962c4c09c80ae824304840b680b702c5222e14b829f04661852261c1c90985220e4ed82ef15b10c36186833a905f04e461b45ed8aa617b2414ccd702ed20761dc8bc68ff304e467647f39936033a3d6c22d19d119f6020801b018e01620dcc07703710e563d6867c85eb0e541ce82f48fdf0f045dc47ed8c962d7c38942f1820e0bc23d9c00f03311ec60d48cae8f5b1eb43d881d103a6284a3d8c7ad141a077456147ad83be07840ea8a0a8cfb1eb433e89f703c62b0a33ec1d90cf91eb654a89fd03ae2a6a3a7c57316e51c7e2aa827c8133192c58980988e3b0fbc2114333861202b4199871797262bea38ac29511a505a6151816889ef0a3427b4713866a0ccc1cd8bde82b3056c0ac839d073e0f5c1ec8337173a16920b4c11f02de05a2388c01b08920c4c369c2ef058d1b26147811b0272055a35fc4a70b611ace49684eb124d12ce06a84b2895f0eec60a4399861612ba14fc29f16260e640548d0e8d63159c30f469b96262d7c2d085a307b233d21cccb5f16260a7c1cc8b6e8cfb076c4fc466196d6108a30cc4b70b0d159e3258b130156056c0ac839d11ad155e0548d3c89cf0a4c5df442d851e0aca206c34712410dde1bb8c3c87a3072c558411787720a3c08d840d022e10921e6c2bf0b010dce317868485c3090c08e415d8a721572057c309013302ac605402f813202bc1ac892502ba02641708099005e02bc216825f8ae60b0a0aec0af06aa19f2057c099005e19841b983bb015e25d4677836312fa25dc1a6855112e20b7c27586b3184902be2738373005e33bc1a6809906c602bc0ae869b0902097c613897f0e2223dc389861884bf14ec1dd8413132224044c4836f1a8d0576273802f069a0264677836306e60eec05784131316266c47e87170e2a0a7408d825f07a102be3308099005e10241e08373015e25d447a8cef06c625f44bb834d053a159c4b8864f0d9e0b7c2ab40af86e600bc04c86bf02ba33bc1a683cd07fa1b4c35486ab0d6219a45af8643093202bc3648c270d3e23da364cb5911f902be325853b07761c7c38e899b13121b2424082df061202ba369ccef0a762e3c49346c9882624045d289888d370eec209888302360f420aec6bf0cc20dcc0178099078210243f1899311f604e42b385f50d36154c1dd84810aca1aa430b811b0532057413e820f04462fc21b9c02f0132139c677836306be25bc4b5896511e60d3414e837312cd0f3604c83cd0fd6309c3ef46bf813219841b189248cc31074273447388e61242216c66108590de61bc84f48c330a7412f44e78132249430c83bb0d9204e41f984210cda2c4c41486c907e618641dd84210ce20ebc33482e7005e2f3404c88f51106121c35f84e68d9318641dd80990f8a1f7464286710cd21d6c3d846618772237c5ee892c8c33198433e809906c21864492469789062f6a30cc09907e6249c30c809911bd19f604c891c8cc300bc04c8661076a19f43ee87e3190a19c4334890f01322f6c3e24383820e0e0a33ec09906c21f6a330cbcd0fc116b62b98b5c8b5315cc0588be90b510f46452889f113215441e845ab850e22f2170c2e705c10f4634b84eb06120b7c3278bfd07a20e82130c2610b55160e2a785ac89cf23cc41788f8885b02643e343cd81320d8c3f2410f8cfa0ac204cc099021e0f34173849714fe1204447438b87162c745bf43cd86c6043c446810f079a19ec3368b1315f222021e6c7af021f043c09c8099090e0eec216410f81320b9c0878497090e29fa087c10f01320d8c24383cd1aa220721e6c293090e0eec11689d7079a0aca22dcc1d0c4d043e04c84870776139c0178099090e0b9c2b9857d14fe1d3c24a8447187e117422f845b14f22934542802b04d6098c51e8a6d01fe0dfc08744e7827210b6149822d13ad0dce0598d0681330dcc017842d06b233bc1b1835f069a026409c858306be0d8c67784e68b0722bc45488a71156154414b84eb0b461b443698651169a350c35744e78cc2139c14b85511342160c48146618272268c483824704b910b65e6802e8133)))) (q (q (ReplayFast.packedGroup 6 0x322c16285830711283605d8a95155e071c50643c387ee15ac2a88539078601fa594c3ff010a12d42bd8bc092cb25944264b278d6a159258ec91911be0a6441f4b1587fe2ca2353cb790d4e2caa587c0490672038403b4b058a12333a580c451004a0b1a335c5090cd501de03b80be95eb113c0d58aea885f10bc660464981b231e2248c45f092115ee1eb83d90c920c6a2a5c54b16fd15e62bc857b09ea31ea578cac7158728b427dc20f15510aee24b8ade80230aec00686ff002213ec19d4a5d87e6193e3278b7094b72ef42c34a4584462aa202ec05d0269059608f816f02c928c606680928333142c24d83130981003e23c8199001e109a503c449098127f631a86910d1210a424649f5889e067c237848c93cf147c63549e58a3a128c28041c38082032c02c40bb8176074c0ed81c1151902ee05d89fd037a281a05dc1c303aa27d2008c011002a02ea4cdc15f05411e3611982350f19241e4f3890683f307e412b47f98a72352217ac06f01b60ce417a47bd8a4631aa2d4c6fd0b511bee11b86fa8ddb0fdc37644438056110a3d8c0770f79130e22984c28e1b074c3d8465b87de196a165c4570595137625184dc8e17036c4cd470783e63382380c1fd19391bfe1a7800c8dfb0d040064003856e000a37dc0ad1a111bb61da8bba8dbf101463342cb80560b2a363cb9d11b51b0e59f8bc08b7b0ff436183d707aa16f45e046c387fa021418d8bf50c8e0f6436185868c9f304c31340b585021b1a02fc11f00be02d22adc02d18351536016807301da026a221c45718e605da21fc45315d510ee2298cb48287050c0d8443581c21cca1d6c85d10b214e442d43ab847e0a0415840d38166355205eca5b1602168a055c3a70d6d00361d5870501a61c2c53e80d307561c140a9870b0dfe005400880bd0dbe02ac006835706a21c1c37d8d2d090228c2006c6df001a005404e8a5d13c50eae37c80d30dfe1b8c1f980b305261fe2069c6e9023e034c20d870b087e110c21a8705078a05bc1d6854f0df210ec3498c9f0dc61c3415c83ff05061c042a68c010d7a0ed429c810717760eac5d783e10806058c37e8c810626288221dc43b023e106c1e283ad0886156a23fc64f0d9e2912122c37f13c9034e38586f90dc619ec33886690772034c2b285530de9034e33d86790bba1bb423f8483090e1c1c37d835319ee0d8437e80530dbe091406945a389e20a542d140998502026214ec29d0aaa331c4164aab8c522dc2530c2c914cd297637180850df91fb63f68b7c94b702cc21e4a5984960aca52bcab7158e070c57048a586120b7c606465b8762196a0c3c187114929566238a7e8573100415c471f87821c7a25fc49b08a612fc3008cb48fe71fcc21048cb87c233e2463c4ef13111a3616f82c10d191ef60af8d2a8c73079466c41ff8bca2f020aec3b30902057201ac26f006a07fa002c06f000a31e2198c2df05820c24179863906611e5e63086968e9b1b443288c10854f0a9c5eb88ca8c7b343428942a78f2e232c45e863d11720a9c1258b0e854f101445e828f018a08cc463834b0e9a02ac2b3861f056209fc0608a2b145e14a468882a68e9b22f412e87bc8c7b18f43a6479791960e343cb463d82e6232c1e28be2885b154c1258b8f0c7a10b2522c2df09d630d45e14a39815a278a461c29511850dde1bb871c93e3021438e8b0502911c7e08c838e8b830b7c11a84ef17e21704357461b8236186c38f49e9810a155a46bc28f0236235a4d1c29702b11b4e320831a8bb314cc3f7415989d6176405581588d7b0ed429c86bc8b4315542d143d3975a1682091c5550536048a1e7c3cf07420f4c615414b8272268c0a54559894630146034197827202a40cb4377960a2f0216bc0210da5065e11b8085008900f601e82d6828b065c66a85590d6d005e00a8017028a0dda4ebc3fd13ad049620485730249273611980ad05be1c5a413c0ad0e2d137622c851909b916ce251851d09bd14f6192882680db05ec03680410b650b2616482690a791a8e07580a08a7b27c452642c98592073453a42c993e212c40dd8a450a7a0b9c3518a5b139a27a452c81d914aa0b241378a38939b27c41348a44859300a416446a393e22914319c1bb162d14f64f88a45096206ec29e8a5d19c22b0a29ec9f1148a09bc55589cd13e229140dd8b1714b60bbc0108af1096228e456182c9962e296c2288d1914c20dfc16486330d4609a452c857f0a7a14bc1328a5695e327c45788a44955727c45228aab15e329540ec826914b12aae4f88a45037600c42588aab158709a44f44aab81d6229c04d4a9181fe33724f8c1c914c527a654889ed13d207344f845278a4e2cda019c03318512a6e53181c714991ff63fe80870ed12a465488a5f039629ca548c1e3039e29624f3ca9113d206f44f34a9183a607045224a89819e05e64f98a690382298a067c1bb014102660558139010608fc06785d50bae02642f3817894fb05cc017410f82720a0c1f9810e8e2705bc20b45d98bf61b542fb8651015613ac38944fd89fa05da17ac04d017d056e61980a90baa176458983af05ea056a53cc55114f129ee5c28bce8a2f08cc28b82b2850b0ffc1428c5c94f3107c278866d0c962d7c5f04a6d851a08cc1c44a6b844e0ad2324c6490b0d28f614182b48b4b13c42d24a3b87fa02143294a138812) (ReplayFast.packedGroup 6 0x14cc25a8587062a2f4415f869482430ecc19840b582ae031405a89a90e920a5c14f8614816b21344d48295024202d40b7839882af055c3b78121078a05cc5f188dc82af0a443b7812106c626a414b813904ce1b240ab82b1073e187c5af871511d50a463b7884d02420d8c4768121135202d41488169024226a413382b10c42179c1e98bd1020e038427e43d384ce2d5438483d2919714cc448c3e1171104864a98af30cf218a447688bb112102564658121012926a605a896092c714cc32d49438506258a49fc28d11e1236614a8b70916b155459e48618d3e2d0c15548339aa621420a1c8c902860a9a417c28d16e11d4622c8b8c8e1313b447545bd85be192c46c4267846a08b445a40b591da20bc05a8cef02de05cc2de82668bf30a1c15345bd8ae61064202801704fe23243a785950e1221343b78c710a8e1504258894912721b1c222894284cf20bc05a8cef02de0fe42de85f90ae615f43a882a704ce21323a8c28718e116f641780b519de05cc3b7423d90ea08f436445b981420a244f640b591ba23b441780b50b7216f43a845b986c616e45a388748b7308d441940b5816a20bc0b785b90b7a1dbc4ac823306ae29a453a893903ee2e522dec5b9105e269c3b7895f046a0ac431085e70c3e192c594893906a20cfc49885bd128516e6417836312b20d6411a895f134e0ac431083f9127221842dc48dd8506257a3a8c7510edd20ce364884c8ea325641ab85f9909a04e457c85f30bce2f0449c40d181a2189205ac8ed105e232405a834b06c60d5c3a880a10d9217e40b78b748bf3030439e883310da020c51c40b5905e0a2446480b5050b05bc53a40b5919202d446e85f910e902d646482850ea21b2441988790e7a0aac05a8620850b23241ac8b47106621e443382ab050a1882464c28105060a9a417c8c912ca23b44a9882f109917e609c82270bf1099e14781390502050a04ac24f050e099c1388273020a314462d8183012923264a988c907f224fc476876f152a224249fc16d127e093c534822d112124fe1d883f9084219e431488ed09ee256211ec235047923264a989a7127e0ec41fc8397044e23224d3c28d11d91d26119822d0e911d4611982270ea102d62f38b41016925364818ac692931adc2658ba2927f0a044644913835621fa098c13114e90af6150826080230af400846018506213a261c601098523ce141895491cf0a0c4ad488f845a223a1f1c3e302c5235e1f081628bf30a3c2fc48d185061dc22dcc28d05060aac2dc886a855708d41554871846a235a197c4ef065d195618480b30caa0e745f9486b846a12d452d48619682190c25a86ad06fe0c520b2cbaf07c205921d5c3ab0c3e18845af85e708220f641e5814e8c3313c430c4839830a2cfc57c46199a0a2f622f0c333129116f6277845b815a236a199c94b124623444d385bd0ed20ccc30c8169014e178419f893515fa17542ed8b5f0c4a116c27b89128bc305bc2f0461999d621c2199c92311a216f43b489a7078a0ccc41c816f067e1a4c30c48399072154c27b86230cd22e3c1a288608667248c46885bd0ed2269c1e2833302de1a4c4358619926a18644a6486b924623442de8769134e0ccc31ec403175d0cce125883910d60ccc27b45bd869a269c31e85030b7a08d4473816901ce2b42473c359126a21ac4388c2711e518f61a683c502e61a4c1ac89350e6e08d4473894d127e0a3425a84ef0c7a0ab24d3ca7d0ed2092c12e88e6866713bc4d383331269269e05684ef0c3e192c46d835110c123ce1af886091a3248c4a3867b0cf218a427b88e6816f064c5e7869680a302dc02847378506253230cc2831a7e234459440b587fe186405a46fd85062d5a369cb770e391986330863a8d8f02141fe8309015e1b4a2f0c503150616f62de84f109da269a2dec9a9135916a625a85bc850b2d042f388f307b20a122c9c33b07ba0f942c9457989e202b436344f599c62852130c57904c10ea624082df046e1cda1ccc2a314ed0c2e1f984228287020c11f85e0816316b414380b10a82151c2b984190dfa133c20585a904c213d41d48ba305420c2c1cc814307d1234e61c8a04872708d414a82b10c3e189c5af8b770726234a54ac28d0326353430f86270c2e2ddc5e78420951b0a5452e4a59952606dc09e410f852608d4087461987b2186250dc229141d10962128b6514b111fe5ad847e942313b411a869a93f7286c5088a9903c627ea508c1df03c2284250dca1b1542077456d4a8789de2cd227ec3c502de047c09a42cb89fa0b2a0d5c9db153a06ac56f48ab942a2b840e78ab686f30de44554a13808611bc63743d192062b1c1e88a0e9207284c55b81d7141104f66898903027a2b1a481cc4f037e2a5a2dbc9030b6e2a1c0df81d915192a1e54a81cd150d16de4818c5903be16da557c073036e12ac2ca4a5f98960642009c01319cd284e0e081bf142928361ba8a1294070b0418c49098592297a05dc0bb121106c60d8818b00f2058a0e9c1bd03a628224fbcaaf152d242650689f703c224224fbc9f70392280a557cab1038e283a416cacf03c2283a2c5c9ff152e0704547437b8b160dea2afc225192607540e98a1e815702ac5f143e78236157a040c3e707c202022fdc5fb0daa1a7a361c6c31059160e1a485008af712d42bd42c58cf619cc34e83f3048e)) (q (ReplayFast.packedGroup 6 0xe09080350286101409c8413007602d446782870bc223ac3a7836f076a0fe42a98af9051e053408d85330be617d40be86590cd22e141d083850702158c13e80470212113417480030aad050e09084e9027200d42be861507f2050c05a8615076a23c40908035047a14cc679895c847b306405a41f787f202d41da81391342354c2ab85f3028e2fe20abc22d149d048601a8405112a048201ecb6d007a13f2090c03517ae1ce401a8bd704660484150891904b22b22090c35d06960d5c4208845139a210a087c553161900d605a803514fa08f201ac1f70076055c05a83b507f200d4090823d06be0d341ac81f7021e02d2090c3630e7e0d2c1ab811f02de1e245d7878706ba0f8418487830b0a058c0538b91024219340298659070613f211ec1f7006a1dc20fbc157006a08f41b18359050602d41a681f711d602d429c88e511c613bc25a8511090622020fbc539076a0a340fb8235111d08f611e8283016a0f4c3a98539076a0a340fb82350ed90f4e0b7811f016a0d2c1ab8baf06ba0f840b180a70ea614e41da85770d521d943b385bd0ec507de315857683df17b44754035846600d409c8293168a268201ac15703de213c11980b5076a00d4477828d0566188c31286690bb607dc4738697112507de1a58357128a16e449d4035816a0ed401a88ef0aa62c9c2418892806b256c1ab893b010a00d20f7c15703ee0f4c0f7824b109507be0fb8283016a14e41da81ef10690f4e05a853907f20d2c1ab82330506210c1e985d7108a16e60568afa83ef0a0c05a853903ed07be2a981ee83ef05bc542826d14e907be35a856082af00ec2f0815706c61da20abc157027200ec2f0835713d224d20abc03b02ae1cdc01d8935010a211c01ac0c5023e05bc5d78a7513e616e41f081f703de058c640806f006a13f230ac03b129d17be46b8bae80772f3401d45b5846a1c5414a8bac8a6f14dc1df458784fe31c4464405f82da017a2bdc4491609156e07387bc8a7b29b405a453193f202d21c4c3890169145e00f8af488b70c4c58040d581aa156a06ec0dd0f610f9e227870c873300e429e43978cf602d21c9c0e7176100d61358034872315cc622435587ee1af219ac2950a2d08e6236866a821f256c4a2893b0b8224ca01dc4170472043c01d82ab11dd08e6087816f109d043e11c803b82de00ec1b1810f066a1e5443e89431aa50cd601d8363021e1dcc087816f050620ca155c29708b508e637e80b4821f00ec0b7811905420d2c006835d077a0d5c200854b0716002c130403b82de00ec087887702e61e444738d52821f00ec0b9816f0eda0a0c6a9884a807705bc0b9803b021e092c08c80b5047204e412e82ab0a7e27a448542ab82320efc15f84010fde14cc4828481095e17d44d042398496046420087ef0a6602d441e85530472219429f8869051a2c341c88827068a21ba11cc553049614cc1dd828d1619043e39f875f0472097201dc28307fe05bc0b984010fde04641df82bf047a0e7c087853f0076210a087c24b0a660a0c05a810f090212bc3118919056108f639c8d4f0ea5043e4208d4f11c102d608780b51295055e1ab85e0829b046c5c38af8821f2f341cb814d0732043c141887907262be4589861f1a9a22da087c14d0732055c15580c5047a354c087886706960d74119886d06aa209a155c24b0d920f9c43c4157821e0aac19a835702ad0cd61558399029a0314087835704790aae46e8399029a092c364810f0556187c325833f10da02b4277835106690f9e1ff839f10cd0e660a6883b16f6246a133c4f10e9a168a0a6c14d0ede0e64087414d979a043c0a683630edd05360a682670eba1e3c438879284cf0a4c09c810f06b20d34133828302ae246c4d283e71355099e087834d027214c413386c88a6323ac298890c829b043c39e887510f225941ac8283029a219a22dc61b04ba084445a437184d609b4595433590da0d5419a42f1820e0dc20a6c23507fe21ac15883d90c42179c5a0814d05e21ab21cbc713021f043c4a942cd89e2116a087c0b512962f3446e810f0ede0fcc16688ed134e08cc41783970c4e0edc5bb89310e3a14fc49c42cd92be2374087876f020e27c449c88ed07e6269c119882f072e18841db8b15059a24c2087c0b51296269c1f9810f179a2374157862716ee10841db83611261106627887ec87af082c55b405d823e05b4318805c8727246c147887886ab21b416f8862821f043c4ac4157816a17841418bcd1365043e0ab80b50bc20f5c1aa810f0af60fcc1c9410f90f6043c5e689b486ab26c4439835514210f5e0ab80b50bc20f5c15189a714ee05b44b084190af72f3446e441990c22a343ae43d793622454430835585062f344d7415792b20d540ab895286ab02d42f08bcd11ba269c20c80b50bc20f041ba811912a60fcc327876f118205b424b8a7514fe099c0278269072e294c52683b7033e22b20abc0b50bc22f340ab828310f2246c11a825c82af0fcc5e6815702720f5a0abc3f3078221e441d8157051a08d452e8867072e1cf41aa83b710c514562da86ac82af0fcc0ab442389de14521ebc29316a50f4e2f38b41169e2f021bbc0850e3a0ddc33783d70c862bba1d9c6790c5228f4477439f810a15ec2f7439982e2105a0abc4230cde179c3218b4102ad0cc610c8ab68523086455441578d5a) (q (ReplayFast.packedGroup 6 0x12fc63b85fd0c0a181c1f7831119560edc17686670c3a19b433884f309162d7c2a8856b1a620e841ed810100d204fa244c49b08da112400d831305de1c44390862d0c6a198c33386910d1213cc25e84890aa20fc429a8c1e873b01ac033839d156d150620e836c8a7f118c5ff453d841628b406b8a7481eb03d453a40e981d229d2298c4df094e04f2288c0f114e913fe07d8a7489ef09b455b40dd81ba084c56b44e980fa2b8410383130765139e54e81e11225133618984cb85fa2b6210ec21d15ad131e0fa81aa897725bc571447f93b62a740d5819d089711645c68aa8880f2b8c5878a2c87c3086451643d380ce031c04543b3963e2b621d5c29114590e766598a2c872f0ce45844391933629d21c6c09d00e60f5a142c211155105460a882850fa10e26554822315c50e1605687de87030e043e342958f8e0a543ec438391062b7a1c0c28d0f850de62028d1086eb07a41614333846e08d439442e9823e17ba162c2c5015202cc3bc42c58e7602b442b42c3843e2ada159c0a901661cba156c7a10f3e0b043d242ab843e28b2149c2c10f910a3e6618aa882a31e6c3e8815102e600bc3ea415194ea1c9c0a88b1d15ad05464cd8150850714e43e7428190aa12d442e427789da1cd2136c20d15c509a600183fd07fe25ea131c99d005e2172130c923125214e4495425d80061cec0428854847b0b2453942318376095a113c193140107de33a87f883df275c4bf417d82fa12dc25c897a82fb266425d897682af25ac160897682a302a4516414d800624720a2c0031241050e1b1877e8243082c516411389da13c44c1410f98ea2b8a084c39f123d040e0018bd7107d034e2a8847e8187000c49540b5800624a204cc0031259011e00189248077000c49340118a6614e43f785e0800700ec0088003072e19e4314866d16262be411888ea8077000c1cb86790c520044273866d162604e44d080d315f21d041a788848023000c1cb86790c52011c008884b09ee20d2008c003072e19e431480470dd21b9c4128bbf00761a04145827f0c020e4442840038022026400182ab11d1004606180990272040c141827f008e000c05a8109179a043c00888fd05421c0c130410f800602d41498139116217841da810f04ba221a087c5f103dd042645985ed122d040e04c8003022502660018047109102561bf85e0808f02540238295013202d41cb86710cd20ee461785330aa2159422586790c5219b45af861704ee0acc4c5850d08da02d4208856f0ae2262c15982af04fe15442cd85a304220424151810302da224446641038dba1b640818752821323444a2834f11cd026614a83970cf218a45cf4047812a011c0848295050202d400182270aa216d41568b430131042614081bb016a000c14a876b02a20eaa04cc5510b4625441a78940812b025404c83970cf218a41408a6a813302540618099023e05b40dd87ad174206ec3d6828103621bfc0848a6514c20a24136826304d2133426384cf120e004c1bc4109837606c4164828116ea051400188e9111a14a40c98a508133030c04a80b50212043c5e685e1076a02d400182810132188c33488e912a21a5c4464109837609441138109021e15cc16180a1141d043e0dd8251044e0a0409041098376000c0a8410584c6041204ac0470212043c0a18573072e19c433480b507720e3404a814d072e19e431484f7051a223c1c4409599e614cc2bb86f5012a1d4a0a1c3970cf218a40a1828311de22ec4494143872e19e43148b9700762202087c3970cf218a405a853d1172043c2b98143029b23ac162888082870a1c37986f507220a2c6a68880821f14f411983b3072d042602382a3127e04243b9816d14ed042629e88f0817b101c3f74047800623a40238003016a04244628705051a02544a884f70c3e188c30b86690179025614384d1012a33ca084c00311e602d42a9816d083623144aa8b970c3e188c30b8669021e01fc127894706ea0f04446804f02ad011e00188e9008e02d4001878d051a0acc30f86230c2e19a4084412185122b1a087c28d016a000c084c951017b02dc4464047808e000c47440478006231405e8cf3179a14cc00180b5051a011c08783b5128d02f6001876b000623cc05a8b970c4619a42a98955111a01fc0c9875b128e24bc08c853f126e02f41a389408187000c4ab40bd84660a3405a8553015a2bec38b85d5073a2f5204cc2b5008f08cc1168744807708b42984003816a048453e8002806b1aa42b24003800602d4090803b006a154409c80bd0ece0d144618762807700d405a80030aa2048409c80bd0eda0d2c3b340358242222c001401787f20ff449a4003824204e40a98035080a00ec20a80b50006141c19983b5008e02642b98017018609fc46485870e9e165436d87650a66151c2a084cb15ee08f44a48c9f09fe19543b340c382422d1c023875281331dcc023c0030a0e00ec1998121006a0264023827f0e9e14cc0fb40998242000c125825d11e1000e00180990eda04840a9803500761da4202857d06ba0d2c1ab8bef0a9e233c15388c90272030c3ac88390f09030e1fc80b5076a0dbc09c80c3030a022418485e50bd62c4c3238af9062e0b043aa40c388261d5c3c08af90236030a04cc0030ee5011e6a981208007048401a857d00060a9c464823f01321b24475834b11c9) (ReplayFast.packedGroup 6 0x1494268864316822b7c39982ef062901b64ed805b02a202840dd806d05ce2a74563841d026601be56f84db0a2d01b602d815113b6107409982c715bd01a60718a7480b704c403784ff0252016c50a89db003601bc5708069145a031c36b872d06262b6458b81bb03ca09bc13283d3156e290456a85cb01fe01b2034c9db024e2b7c03481a50a8d01a60378151083a156c571812715be2b84224806905ce04a402d8a150baa1a14317845b15b211ac01f81af043706ec0c841af80d2049c0378151083a156c571812915be2b8422482e70baa1a0c304887f00de016c50a8ae103ca06bc55b406980de016c50a8ae102a21074034836c824f04a40378151137e270c2958541060229d409384728253016c50a806f15c205440948069033313fc2a0412980b6285457082e70b46110c56c40f798ea2b0a064c20f145901be03780c901ee276a072c51f06c9032603780c500b628545708ac703b6032407282e7097e2b6417d8adf035a03a603b85b91459039602d8a1515c20cb41d940c9942a006c5708ac703b62a740d3859d013b18142e883d3145a01de0728a7480df01bc4ed8ac700b628545708151083a01dc103842b15b213e40cc836c80ef01bc4ed805b142a2b8456381db02a2107439287bb01920c4c2668a2d15b20db41b38ca718fd01be02d8a1515c22b1c0ed801b019a1cb4392831309d2080c56c82e705f62b7c2878449035a284c39885b915520d1c516804d00ed016e03780f300de2b840a8841d014207cc54e805b02520a4202dc0a103e62a740f38ab7037610744ed801f0bae10ec30285c7013a28b4020821f15c6148c1b682e700b5027605081bb03e62a7421d86070c3a114c0f38ab71906156c56c8ae30b7a086c1b68aa905ce22fc2ea8ade80df01bc074806f190228b4016838d158d01be5638511194600dc55b853d00de0272288c51113b62b845638a9d03aa069c21d86070c3a18142e3801f02a21074050820100e6027401c85f115c617f456f850f110627d40e18aa905ea28b22fec51f13ce0db451682e7038517c64ed81d5034e10ec303861d08a6084410a8aa9145a22fc56f88830ba917be1048aa8813f2b1c01680ed0bde345c04f8ab700df01bc09045ef883a03b40f88ab7041a2b8c28d8c6b024117b628d8c068aaf2a7422789db00822b1c0d3801f15b2220c0e188290b9204f430e8cbb0a6311f457144a788b2149426f8c07094e0b0c57144db889e069c00f86050c0e171c30e81c3197628b42ab8ae2858f2a7422789db158e069c00f836d0a362b8c29f8ad9110632ec34286890bfe171c0bb81c3037604f435f8a2c82672a7456384590a4a04cc0dd853082670e6456c8457083a14941b682e7034e007c65a86050b8e070c516855715c608340db8ab6825326fc4e182c715be067c5548129009604cc5834291805a03ac26d8ab70392114c1638adf05220b9c17e8ad9075605dc57186070c3a1752148c02d01d6136c55b84b300c628b40258290858f14ac181810080530b1c0148a4084db2b1c01680ed1a822adc13681208bcb00b407689c684db2b1c01b806f01b6027c0f58ab704122aa417a826c8baf2a744ed89bf138606ac0ce852b1552226402745d58a1232e22dec5070a56148c56f8ae305de32e22dcc01b07a617340e145b5953a28544ed801b08c60b9c293821d05f6113c56f4527953a276c0dd81c70b662adc57184a7196633c42938a2d0a0e2b7c0d5844f08da19f4636848c8b47276c00d82e7153a07842d18ac7019a069c21d86050ba200062e3808b000201622d1ca9d03c2276c00d82e702a2107417d8adf0356145c30285d107a628b42ad8ae30a1231da2c2cab70b0a28b407085878aae09b22c2c20f041a2aa46618ae28ae312f455b44f985ce1334228845b03b612fc31a853501921a440358a2d09f22ada2b7c46503ea33622b2c1e51751158e1f381a90c0a181c2e8861d0d4a32ec5168ae301c2155e28d8c6a8a9f086c2a3ccd315510eae2ad8cc3075514d60128911058d13e61818b0f15be15ec57144f3835a183c2e28cbb00b2070c5718043145a2d8c55444bd84122aa410584bc89cf141451644bf804a076c189845b1636024a25dca15158e03340128a9d1526069c0bb88290c0a0004662421d82a2107425d8adf0a2e18142e883d3145a156c6598a7515c62adc4cd821c897714a41ce8151083a11646788ab70976022c2e784ad196a06745998aa8897703140638369145a0ce445f84ba88872a744ed80250626116c0f084430c6e06ac0ce85d315520f4c25ec8bf14591226070806288972a7422b8025031d0e8650a8025158e054420e8a9d15260e8430285d10d4a32b451643a182ee0f9c0cd844b15bd06665708451158e076c0128151083a0d9c1d08a2d0d4a174c2df819915c613e466684fa874300c4024806281ef03dc53a436588e218fa196c01b019a054420e81db08a20c4c04985cf0ba62c642df82d703322b7c571851f06ca0ce4516820f0623336c55442ed83122a7209fc1ad041a2adc25382ef089a32ec34286890bfe171c1f3867d153a28b40f685b0820303e41b640698a0e276c0a8841d0a56148c56f8ae300d20cb41b380c5049e039c516806702022b6458f84e682031124189890e80d3126c56f846d0892276c0a889bd1382122456c8b1f153a06ac0f0843b1962))))) (q (q (q (ReplayFast.packedGroup 6 0x3240148a1501da2b1c0ed8adf061e15ec34885d1050a00c4000830f009603f40318a2d018a019c04740ed80662b1c27c84ca80530c3c1928029158e330c5548209156e07ac23e402995b22b7c5638ae3050a03b40188ae10096018c17380290376153452b4029889215ec3478b19025e00a2064cac70066010422f803100020c0c07b8aa9019203f6024848881ef0c0c025847700c60d6c24940e586060392020cae1158e2a740ea8001061e010450a8207004603dc55480fd15be143c0d483e71962181424d84a10ba22b8c55b809100ca138a07bc023158e0754229803300020c3c0cd843f0c0a181c2e885bf041203da07eccc9006503de352889b080e2ada020cae1158e2a740ea84530066000418789bd13820c9456c802b00822b7c28781a9087e0b2c30186070bbe16fc30e8429098a130424583f7093a127c69986bb0d8a0f6c32f8bb701fa042a020ca9d00562b8456381d508a60104554819b087e181c2df889b15c603a602d8093961e0322020c04b0bc900ce56389db0082024c019408d8036019c33e85cd0119024e0dd8001061e0c8c1948ad9142a240c01080cd01262b8c5d48a2d00ce02342e78b1905ae03a456f409380020ca450a832315b204fc56f828508ee1ecc3084033808200cc4ed8093158d03a628c847109461a1c052c33d0a01024e000830f06460ca456c8a150042033404985cf16320b5c56f80a51552084457180e90ae102962928b308083276c5638001061e2b840208a150036076c06680930ba616fc07b80a5156d03de0ed84a1097a2b7c2878a06814b0c3c0ed80a515c6335407b40ff841e31d451640e98a3e11c41cb8a2d09f611c422f84d5067a124a052c89b042215ec2288aa915be2b6423b82fb092901065708033158e01040dd80a514ad03760c58a2c814b0004192853115b211444ed8001061e338456f81ad013f220c16b83730ba90106570803313b62b1c000830f064a2b64228804119c22b7c28781ad110627f416b405b84122ada020c001064a2b64228803313b62b1c18781eb156e12840208adf0a1e16ec16b40418066000456389db00822b8c22f851f164101061928ad908a20c3c44d868f1632084416b8aa915be11dc67081eb156e082c273403393b62b1c000830f153a007c0d380330652285454980cd0126173c25681888067276c5638a9d034e007c000830f15c2075421f86050ba200cc5188a14806700041878ac715c22a7422981d513b6007c0d3843f0c0e16fc44d8ae300660104516820b08fa2ada020cac717520bd42f78ab6806700041878ac715c22a7422981d5003e069c21f86070b7e226c57186050c6a0c9456c82d715be11c401985c704020e5c51680cb0082015a019c5070a3e130424d8ae28003016c00080330ade2a7402d80010066027c50a822502a2107429480f902020da417c80dd09c20294398872d0e4a071c55b8cb319e21184167876915e619cc34e811d09ca164a052c03300b614a454e80dd09c200040a8841d02020bf456c809f142a02940e38087156e33c423082cf15ca24d453a837f02562902052c0dd0002054420e803300b614a408082f901f20da411284b10f7e1eec05284e50a261b4c35040a589c22b8c074833b061a0f741f280a509bd03a6659854f156d03760008151083a00cc02d81e9156e0eac06dcae30a9e0aaa04fc1fb0d4500ce00080330062016c2328191000200cc02d8ac702a210740f68584811707f407680a080672a74563800100b6054420e809f142a2a4c011803305ce0c0c56f844f0ac500ce54e81510002016c04f8a1500462a4c563803315b2112c1d086050a36174457186a5145a0834037cab701ba29d2000c05b0002022c23281f50a52345426f84a5013a13fc037409d97322c8a037c00100b614a4045846503ea16cc0a8841d00de3454217849115c60c1c1d386b7013a036c13b873081b7016c000808b0e02285423281f50b662b8c043880109da201a04ec0010116016c23281f50b662b8c3df84ed0f81022e4ed8a9d003e000402d806d142a01bc17385b515b2115c10e81c70a4e2adc22c8cb315be06ac516867d0b8617fc0c6406f8002016c294819902a101b607981fb014100064ed8ac700da2854000805b00de0b9c0458adf035a02741b08ca5129a03a204ec9db158e00040368a15019a01bc0458adf035a0b9c02d809d0e4a19dc481409d80b6054420e81bb03da16e455b85871459022e02d8ac70a4a32942b8406f93b62b1c0368a15019a006c02d800108ca2c7c56c806f15be220c22684f30b9e022c2f6813f15c5022e0dd81ed011601ac55b406f958e016c2928ca5156e08343438ae280db2b1c0008ca3156e016c0fe803716d20482000c9db00da01bc17380c5158e2a740d3801f00b6027450a8a9309762b6417d8adf089e0f9c27986050b9e000204ecac7153a069c00f80db145a070c2e185c90bfe187404e8adf089e145c65d81bb0a6204f204ecac7153a069c1cc84a715b206ec0bb406f80b601b40378a93142a276c5638a9d034e007c04e82ec80df03144ed8ac7153a069c29f80db15b228b4020806f15be220c2ab81bb105101be56384a703e20f5a036c9db158e2a7402d8151083a01b450a8a93019a1c9407f82e709762b6417382fb00dd03fe0a8872d07de016c258841d0e560edc210836d0cde) (ReplayFast.packedGroup 6 0x21444b8cb1098a15b42be8b030a6602f4672404b95520164025819d034a2a7456f845f14ea09640718a2d04462b8c076833080c703d44ed40599552012c0d28058809704c44ed402d805a01940258aa915c6018c0f3825480cb01945548ab701b20f82032c259005b01040258aa915c600b4031c0d900c500b60258ae315c201cc0f380a11882026c1878a9d007200b422989db033a027c02cc52b15bd01062918972802b0ccc00a4033806608b4117877a80671d1c119889e8057006c02c402582de0ba200ac73104661f92000c02b00020c8c000830f004a00cc015801503ea15bc28e802315be1c0450a839d15b2220c2268cb7018a095a011c4710921005601980250056000454e80150046276c6618aa9033e2ce456f40238946147402981ab08fe11c40524015953a00ac019802500020c3c00a89db00822adc0328a150046071c07485cf095a2bac0bb844f15b22b7c17f868680cb330c55483e103f60352020c02b0b12009200ac05300822aa400a8ab7043202345164015805600cc0128001137e270c0c181e9196606dc308807b145a285400a807900de11642388bed09b901060298025005600cc23c89e50a3a00041948b63067a2854516875100dd00ae01280330056276c29180f904b100ae0208aa9004a00cc032802b145a086455b81e5191900ae01280330a460004570802b15be019c50a801b00ca0c3c4df89c30726264c2b28ab700d6173c58c82d7042e2b6456b831f064205842d383e880cb00ac56f8033153a01940d5819f051d0196000802500662b840158adf00ce285401181e1061e167430285d101d2024455b8065084d019e224830f00962adc0bd84a100ce2a740f98d19162e2b9456c82b70192276c6618aa908de023a064cb1715b20b5c316826f04ca16445208a9115a9019e0258ab70392019c4ed8cc31552012c55b8219145a012419c864880cf0c3c28b86050c6a0b5c1928ad8805700ac012803308e21484248402b819200940198041155203742908a9d033a276c0158ab7040a086451680df04a900ae0208aa9153a0004012803301ba28540118ae103c211c4290830f16120e5c516833d00ce124c048845d0b9e00ac56c40c9804a00cc0208aa901ba2854238852115c2032454e845f0c7e03b455b80eb01ca276a075c001061e006c07585cf00d503b60f284a914bd01ae03581cf012103ae1738b1908b60bec56c40c98002009401980411552037450a84710a422b8418781e10046167430285d101d2024455b806716120ce4516402b8056032206ec04b156e0f840258ab7011b29d44cd821715ad012e254859e80833354019c04b15be009401980410ade07d4000830f0e022c5c50a8ad911060e742268cb7018a14a412a4041806600940008a9d008202345168cb301b902361c48a9d008200cc000808d01bb2adc0e38329142902360198cff004901be56f8001061e276c0d580c7011a0c8c441404b806600940258973004a00cc0258aa915c632cc031404b95c622fc5168cff0585010654e803300020c3c0208adf089e012c55b806f1552067c1948a1501d2317c657406f95c6087c6698a2c80972a74025803315c600946598a2d03022912020c06f156e25cc0208ae280df00940198ae3196628b40378cc9148903262568457031d01be0198a9d009600944ed887f033a33fc554404b80662b8c0128001061e06ec0fd81e909a6285455b80e90b9e12b410f8973145a22fc56f851713b6037c12c403395c60094000830f15c2126c02581bb006601bc55b817b039e072450a8a9d0e0e346466c8adf15ca2c5c223846d15b20adc047406f837601bc66c882b08622aa42d88062811f09bc132808f148101be5708a9d03c201bc50a4033809606ec5718ae109360094000830f13b603240198ab702f6073c50a870715be11242368b1715b2220c01086631a322b94132852f15a900ce012882b00650326570804b153a072455b81e1037613d204fc9db013e2b62025cae315c20094000830f00962b7c2bd868f1632032406e89db199625cc31c846908d62b9456c845504de290206ec0c915c60004187857b0d2217443478b19004a0b5c56c80dd1552088c4b98a2d03ca062a06ec02500020c3c4158b17156e07cc50a806b00360242064cae300020c3c2bd86910ba21a3c2568025153a145c4ed80c9156e087c51680e901ba2852074c023164903760248649067a12ca064c001061e15ec34784ad153a145c4ed802501922aa40cf859d0446285451681e701a9032654e85171996276a047cad508aa14bc332406f81d600b4585404b95c60c441118221145a0e4456b4041917e0aaa019caa904460372012c0410066009401884650436012a031c2231459012e0208025006600041948a1506462b641938ac7061e018c571851b01ca2b7c226804b156e01ac29a82e719862aa41078a2d01c20ce41b58baf1761012e019802500821194018804a80c701040128465006600c4563820d156e012e0f68190804b01040008329142a0c8c56c8a93004a173c256844a804b012c571804100020ca45498a1506462b640128033158e0c3c3528091145a01ac5878ab6809701040008329152628541918ad9004a00cc563830f089618142e886a5012228b4035806e80832b1c019804115c6330c0748aa880832b8400080330082)) (q (ReplayFast.packedGroup 6 0x6e04980530006006c3e78bd70afa000c062827f01d20d2c037879b052e02342fc40e997ae03a42be85f907ea000c043879b0f9a1f2414b83090ace0b04320831681d3000c068c09f0f95006e062809f04fe0484074801b000603443eb40e984fe000c0628165051603a407f881881d3000c4b487d680a7000c3ec805300cf0d741a28bd700de025414b815901d1014e001809f04fe04843e780c504fe014c03380d187ea000c29c86cd0f35014e13f8165004a018c1ae828b014e014c06883c3022504860018121100904ae04f891e825315143534127900a200c4038121878624d204fc1210006027c49441218faa027e201889501b2048404f8003067e0d4449083a9029904861ab803b013d032616f83bb0826046c2a983cf0cfd027e04f8403112a1ca41a887db06ae1f9419f80c8813f100c44a872708062ebc04f411d901e000c4c341139332000c410410f90ba000c3d4410d997e3342085c00311bd042600187c880b301643f3410180061f5a068c24b01a20ac200dc01b01b503fe59789690daa2aac3b440598fd615ac3f080590d762d7c14a8b2e81fb04ec49180f780b21b04334853b00fd03d600180eb82de1e6a074c0030f99039e3bf850708f6228c241824911fe09646658aa681cb247c25a835511bd037e00183ff0211037638780030dc9036e42c80030f4903660368760817b053c0a483f90179035e218816681ab044c46340c987521f7a05ec2f10bc102964bc87e70b521df204fc0030f3634ec3e1409b80061f5204ac0030f35023e037827f011e000c00a82b4811f000c13f862116821f543e586ad011e0a0a049c0030fb1023e25a8b410a2a023a048c4ef0d19023e3218b410629023612080030d360ac439384eb0c3e18843e68b5f0c8610441e583d5067e34e43e5407b80061f2a03cc5c1101d01de12b8a8880df000c3e9406d80061c9a017c02f04c6214c42c88550ad607dc02c401b80361da2035c56b16aa01a600187c280cf000c13f87a900361cca032c29f027207fa031c26b09f901661fb8d3280370a7c30f88d8801f1cd439983c30ed10006007800100d20962000c9db001e28b403180010006006c02c806504b6131c3a1405993b6003c00d8a2d00c60164571806506ea096a032c4ff001d016600780010006006c02c825b0e8607d42eb406380c6006a007c9db00362b1c00780c5019a032c0868a15145a07c465e84f6801f2b1c4ed80010006003c0328aa919122b8c0338adf035a143444f4067801e019445f8aa880cb276c56381a1001e000400180770e85003e56389db0002000c5168af100ca2b7c0d6889f0a1a2b8c00783d680cb336c5784063818e2854194806c80972bdc025405b9452071c5124059894611c42c1868680af265c001881e8097326426480a080831bc435b403189ae252200dc01b0082003c00d803100822b8c0258a2d0a0a10e40dc404b905608545634031953a2b840258ac703aa01040008003117a081c0398427009600040018a9d15c22b1c0ea88bd040e006c5718213042a2b5c516803114e9012e00d8041001e012a026c1e11429012e571801b00822a74570804d00ae1424025405795c22b8c24d80010006227c02b88bd03ce093c50a8743010a32c202bc1bb03c209440798a14809b006c66d8ccb0355012e66d8ade8087000c45e403181ae00c2020c01b19aa036c55b4031809a057c220402d837606d2014c07303d63102011c2c10ee900862b98c70803f1cc4001877a803700b45708aa9158e006c56f81a3003e0084018802310fe00a450a8203041e28b458780fd15c60b9c266823880532b1c56f81a310fe012c0104023805a2aa400d8adf003e2b1c5708021006206ec52b81db032230b450a4021958e068c5708a9d03aa21fc100820f0422043c516401f958e068c237801f005221fc1088ae30042068c0114029958e2b840dd8a5703b628546168cde803f2b84563850f00b5006e0168aa90036007a011c04b10fd007e00f847b13b5007e24b82e715c22b1c0208001005221fc00f802304222b8a00fcac715c22a74100801f087618142e3821103862b8c5168471072d00a60cd81a1153a276c138826f14822b9424b82ff060a2b641c78094804303fc101401b958e2b8402c8adf0a5a068c00d8021005228540ed887f0126080a014c02904d9008656381a315c22a740ea887f0126080200dcac700b22b7c0d18ae1089211bc28389db00b6006c062836106b62c7c56c88830041006e283805915be11bc56381a300b6276c0218ae10002000c0318a15019a006c0ed824d0c1a171402b4063806e2b1c1078a2d0096306a02dc9db15c21124563800100062a740ea801f0a2e21fc3058607040e032c30e8a2d091a1c2c4414059958e084428f8ae2809707ac02d40418376076c0ea8a1519c22a72010c021142500b6025802d142a2aa4570804100b2096403180c50002000c45080650056170c317845b15b22c5c0f28ab70432039c51640598082012c0008003005a28545548ae1153a167430285c700b20314450806500c600ae021802a80cb000400182e704f20aea02cc2590083012c0008003005a2854020824f117a02241ad889680832b840168a150096016454e8a150002000c3a1808310fe079402040598a0e000400181e10b3a114c43f8607049e16fc44e88a10e86) (q (ReplayFast.packedGroup 6 0x19c42f38669029e052409b83d9004a247c1bb837f125201262bb88de804b005406c86f712520094058892c804b00545e6892315e619b45af811f08220a2c0b580a7002a2f3449183b1050e22f43f9823b1111008e00a803b124e2f344918287117a09fc011891d07e62bcc33785e70c86009448f8089030a0b045f2402582da047c2678025150100ee00a8bcd12460ec408f83f3050e22f413f803b01b2020c1218c9508421fcc09b866d0ce2029c30b866902d60a2c49488df016e222201dc015023e0a1c45e802302da24744948481004a08aa019c7ab0006217a017c1bb005e19dc2af882d192500be4fb81d30b1500960dd81b10591007e01d87d2802b007c00180150fa9007e4948015803e002400a80030fa1007e00a80091249005600f80150201008e13588c0803f24ac00acbe70cf218a400a827f172e01a200ac7c7002a237c5f3866d1626006e31d883e802b1f1c46f8be70ce219a437c86f7077200543b0801b04c215da00dc3c10232041402e40158aa62f9c3388669077200541308560802b22245f386710cd219bc32183f1077234042bb875b124e14cc48e840d001f04641e0871f17020afc51d891e801b0fbc04387f280170b2454040098012000c494800b0012003c004800d0272002c001809f04fe0fe400a857d080a0a1c44a82a7192e02f42f585db0c8e006c00f84b914060c6c1848023068a30243ba402398121de200fcc09003d006e4bb8c650eed00560068a7d002a003400580090006027c13f801b0a72008c01287b50b521dd2012c1390006007c0ab8bc10bd23512011c009001a002c13f80230b520362011c003003e275c1a28982803704e400181130efe02145e085eb0bb6319200ac009001a002c001809f04fe25dc4bd8a7d01be1dda006c00b00120034007c3710bc100360048003001a20fc0468062801b0024001883f0016002404f827f17ae018c012805300b23204001800d002a334c007401580060392007c25911d6227c0198226801b039c089400b8012000c494809f0012003c1a5800d04fe01240a983c506c6005400d802f080204641ae854b1a46002c15e401b84fe00240248003004622f4143801500360d8c09c834b06ba01944b3877900d61fe2032c00313ae1d82024c0090006012441f405781660322011c0150376003c1a58009013e09fc144857306ba02ec0118bd706c600bc06d402383760024144835d002a02241fe834b000609fc081813906c6053c2f586471242275c0118652805f000c032401b8696000c08e89d7028500560178009801e005467787c7002a015c3eb80090fa900560b98015050e15f4153805702a6027c050807704ae0a8458e801a802b05cc02b8153078a01bc007809f002a01e420081190fde0ae41c5854b0a86002c22282a10b5d01e603c87d700de03440488079011d02463f287db0fce1ed43f0406f868a005603c80570fae034400a82b300de1f9468487de80df015c159801502a603043eb80d1145607e451984b500dd01e60b980778696015c0a980c105422c741598a2e80af003c075805700ee0d8c1a68287015615f415380d1013e156418e87d280ef03ac02b8be30746003c2b98287082a10140558c8f074e027c05080790afa01dc15340798afa0a1c153800f0ae610146938523014a163a02bc0eb01a202fc070835f082e015c3f387e90fc21f943da87da80af0d3403c80b5102e1fd402b8091101902d61a68079016a202440a85c10fe102d605a85530f8501e6411882100f21fda070c0bf01d6105c068808f0fce1fa439487e10fca1ed437d87db068a1f7a047c7d7013e023a05fc0eb082e034404f834b06ba01243d287a90f4e1e8c3cf82ad076a1fe450586570cba192c24c8cfd05e6031c1b1872280930d8c1ae834b004a018c02488a7017d02ee1de8549025102d614986ec814b09d405d408d81c20092035c5e9178101960f7876880b3000c0428760805f000c095401b880a10544e28a171592076c0e08ae706f62ae2007c00f016a00bc202801b00c9014e001891e805f00bc04c800e805f016413f800f005e014c0b9836300cf105c2f040538ad6000c07b402f80b2003c001802f00a6263a017c00f00061c6438d805904fe027c1be817306be00bc0a0806280b3006c3b9801b00b209fc1e1801b0ee101661b8876880a705cc20b400f8faa0164029801b013e09fc0078401112a1cb439187350e520fec2ec86cc801f003c02cc053003601642028065912a036202cc73314fa043a029c01b00b2105c0b8805280b30194007c57d0036027c13f8127001e01643ec834d06be15441e187f104ce2022032c01b17ae009421a806280a701b4394401b813e09fc00d805312f21f9c042806517ae216c4eb8139130a2f041a583450bd6015c4b6864700ce2f344c64067940612e42d540658fce25e4062899d00ca105c0b7885b13ae26141a5806a80cb267c3f38979131a019c032885a80d7029402b4067933a1f9c1fe8025014e019c1cf805680cf0d741a5896d130a0b0467e868b1475014e04d801b8036014c04c87ea80a7014c00d809f04fe2f5c3e3891f107e04e436188de80a70dc400d892b04fe03f200dc0030fb2006c20b840100060f1413f805300ce03d414b806b069601bc12582b11aae1f22035c29700060abc35887cc80a7000c13f806b0fad) (ReplayFast.packedGroup 6 0x71600a8382811300540444113802a044a05cc0150171022e00a808a80430054010409d802a02720e1c0150479070600a83d0837f00544fd41bd802a344206fc01501bd038600a80e08377005455941b9802a2a2a0dac015137506ce00a8ad88363005453741af802a26e20d6c0150b2d06ae00a85948353005456241a7802a2b720d1c01515c502c600a80b0816f005405b41a1802a26da0cfc0151581067600a89c8833700544f64199802a273a0c9c01513a9064600a8ade831f0054516418d83aa056209fc01514e902ce0ec80b2821b005409f88aa814b000c0078980804f00540138b110652005405280268003005400040b5802a2c42013c015016a00840c7818d061e06442be8027021a011c007829483230054010857d061e02d40c6818f004e102c5d7810c804f00545218a9f15722b5c0138ae6831f005401082a2804f130c013418d802a02d413983de8317005452c41299432072c55d406d80da1d82092c3810006003c0928128831300544ed4187802a2b1a0c2c0151551060e00a8a9c80cb00542d680cf017201920c0c2a9141905ee26780bd06c2033a0bbc01514e1024600a809081570054055416b802a0f7a09dc0150275059e00a80a4811f0054047404d802a013209fc13f157e078c504413f839604fa046c015011905965318a4d037a29a207bc0e901ed058e1af835905b102360ab808c82c30d6c393415f8fa6057c1dc809a82bf1f1c146842482bb205c001898c82af055c0ed81d702b300545704157943e07640a9c0151429054619480e481ab128c06a414b87fa02140a580af020e190429b414f992e053a090c0370241053e39480870fb900ae17786850d1218bc2e382d7010e00aa0a6c073014505260e58a62828703cc067400980120de2061c0c30fad0506001880480b71494652401d8bc200743f0402d80b6277c4ee81c513c1001e003802c827f073450f413d8652033a046cac7011a283a09dca751502077c526413797ce2d943a541338d321a843258b77065e0f2420f4131890e0b041dc8c3a80a715cc029412f926a202460887f080db0d8c03640e1872a0382095c9f31502076c534412991f6003c3e24127881e0cda092c28d124903d607a8924808f011c3e8408b8376022a090c1bb17f502260dd8088808706ec66c40218042010a018c0310085004e0dd8012823b06ec21741158376184202cc0590085044e51f8042822306ec33b410f837610ca082c1bb086d040e0dd8ce0820306ec0d940ff837611f207ec1bb095503de0fa804281eb06ec57f40eb83760942074c1bb04a5039e127804281cb06ec27040a38376028a070c207008502d626c8042811f023c5398a4903aa2992025c0b50095010605a8040806302d401840df816a0492032c0b500c9036e05a857481ab02d45d140d190aa000c3d040c99442091450c40bf943a2a8c0e38abc809b013454e89ff03c62a92026c0bf009a2b8205fc1df03ba287a05ec4d1008502ee00186e08103020402140b9830605fc68e8c55008502de10085b7008502d637180030df102ce0ef8a968123024411e40ab8156295c55881cd159d02c610281870087010c3dc40ab94ae06fc0ec8abe814b22bc0528aa5039a2a3a052c1c503be2afa037c06f0f5d02864ba80030ffd026e04d8928813f000c0078924812329840df8908811f023c0e881df14cd023e52381d9149502360f18ace81170e5459d85b680bf293454081e113e501462fd8c30809f13b45c58bd317d501260c9869f05361e5c53d86ce8033154c0ae400f800600645e68091125224ac5f386710cd2003c49088df11121d6c046400f800624a400c8bcd12560fcc048804f17ce19c4334866f0c860ee400785330091013e283808b123a237c02788888033024400a809f011e16b400186f700321be4491891f00a2248435c83470de224744b183de80a3021400183f300a2222200cc091002a027c001805f125a16b437b86f912461d8448f816d003224746928c62813f000c494892b17ce19c433483b904c2012204cc3a9123902460018929061619c433483b9124e24a446f86971111023e02f80988117249c1b0876080bf023c001805f12420d1c001892907e615444938c8b1111017e1f9808b00bd023e0488bcd00be000c48e892907e6321c339869d0ce20ebc491809f011e0d0448f82f71111023e00183f3011d027e494892709022e2a02fc003125215441dc86f70b361be41f98761013e017c14580a106920d8449086b308e902864948551123a01e4493834f011d027e00a809f023e0fcc00186f901b2248c0b68019123a023c05c81630686247c465865a813f000c4968091800624ac494800307721bbc46f408f9252247453c8920811b0d1c48e408b815a1062028c22f015a27aa027c5530bc5006603088c1078e047c0b68631022a0444027801905ca0142027c41b19a60f8c0274089827a2abc54940798902207203bc55505361692037c003111101ae28380d480cb00542cc40638892175202ec3290115016600486de80a700545cc403b865614fa012c0090e9d008e0048ad6803702b430c4015801200543e88009008e005600d8003002a09fc5e687cf07022d9a00dc7c7004600545e6892315e619b4589801b11bd008e00a8287117a008c06c80830076249c5e6892307620fcc13f8af30cde)))) (q (q (ReplayFast.packedGroup 6 0x1f7c01b82e2805b00fc013c02d004e102420581c1005e016c5918ca508ca287450c836102120bbc02189ca804f286c06c40138816004c06c80cf047e283c07580138026012c20580070306009c651858d0155009e00384090816060c0b58b2302f60424078805d0a4a009a009c04b000e02e400980410b1a0232009c40507d61024001804b0136004c02684210cda192c04d80070006102420583eb06c20d3c08480570076206c09784f11011015e001880714f21fea01dcb4b0cb6041c299803a808305ac28d8040809b1014023404b803e090402b403f844a015a01dc409081600bc59180c8807305cc06c4037814e0032015c3c70211009e52a89d0802b1e64001883680270ee41da8812800f03ec29480e7000e017c07780e6800f03cc29480e702023242000c01301d6004c0798001022200aa000c0270312001c0008015018e036400980fb1535001e01580131966009c00380010462038c54d4027800e004c01380c50461009e009802701b100ae0008007002600dc118402781f6066a003c00100760132000c013000214a400080f7002500060138001004e004c003810906be08c2003c0270072004c1188007002603ec0ae4027800e00e4009852302b2009c0c4814b029206cc0c88153030a068c015806280730434013801308be03ac07681850346088c09f818e804f004c41580eb004e03ec0e14027802614a40744007802603ac0138007011618cc01f8039029a059a01fc633004e0132003c01301e6009c003816b004e056400f84b9096e00fa003c02702b2007c25b84b9000e00fe0668140800f001c01f8549029e0b6a01bc0fb00bd001e0138467003e000404d80b1006e0d7c0b180d7000d00de0df84810205009e04184630076009c4548111009600dc00f807105a2042406b809b090202fa038c03b00e2009c0a78c288107020c231803b004e041408e80db0139009e04181110096118c169821b004d020e01d832301c9012e231804b06460b52025c03b029e012a03ac5390bc101c601d804b8462004a01dc529002500de009832b007614a4072811d021e04140a7804a8027020c05b803700720cac23182dd0026028c03880750196039408e80db0301032e04180b7006e00ec1958361019500de09d8037000104864c080031015040e1af8108806f00dc081813b003e02dc041832906be0474084809b091e12040db81b8806f105409d8103016e020c0bf803708ca0ca41af8151023a22a4051810902e2036c06b812115d904ee08180b7028a0d840844103816e04f404140b7816e03641148186816f02dc1ad808301ff060c65180aa816f02dc0ac801f0276020c07880ff012102de04180f102ee03340518073020602da0bbc083006e023a041c083011905060a0817c82e31014000408381060702090c1a1035e0bbc0da40838242020c0008359194a00ba090c08306c204840848183163e05120a7c35f000103361ac8000810703640668082810f102c07e81ac8107064c0ce814f047e090c041808702b21f743f28121864614940b840cb81b2061c0c48183019604840c7417186a60714084413b827606a428781a682bb06640bb82ef0361053e0c981db0339052e0c88189034a06120a4c2e7038a022c58f413f81c604fa0a2c525038904ee2858509033d04ce2408131868a0422089c85700061e8a070c35d002d0356004802508c22e6c06a88d481bf20440018988815f05244f9408b811618cc1ad832301d60382045c35b0c660cac01c808b065600e4585816681430284160865b0a6605ac25880bd029e0c6204cc7eb001e2652030c061021101b60a287cc80cb0d44084405780ae03ec13d405794d203cc4f9401780f220fc00b836300da0d5c3e38109015e052c4bc805711e9005e1a587c700f204241b18065124201b41ab80170132057402b88f8813301b41ab8099123d01961a5835700c902be1a5892080cb216c42a825d10ae21640328a0b10b9026604280af0582190432940798226000c04c81090fae01e406c8bd7008e08cc0018ca90cf218a40c640798226026c084809900061f5c09d80470dc201e43e681330fa6097c06f87cb0f9e04c40374133890208d4099842280f31f0c2a9834f0fa601e41f783430f9504ee0b88cee8227026449587c7001e2f5c0234099822604ec06c80470136071c3e3810902de02641ab834b123e248420b80851416248a04cc1090776249c240809912420cfc48f823711be12d46a541c78226011c04d80030276036408487c30aa605bc0b087d306ae1f2c20b878b0f9d05861198003077612041d48aad0f9a12d419f87ca8277044c0848047013604ec1b18927069a24841ac8a87123d04ee1b1834d00061f3404d87d309de2cd41ac87ca8227042400783b707e2044c3e9809b083e1204338866917b61f0a089c00f0f8e042404d800307e205843e6841f0cda19e43258629022604ec393835b0f9633f410a818d8e961f0a0b0c00302760d3c393413b800604dc3e1411387e204243e682df083e19b432586af11b61f2c05681608213042448e4065880a06f4089852900c904de1198136819b061c066815281431f7400780a081df03bc09d418b838204440464183831602ce0e380b3031a060a059c0b31a3d071e0c380b3159d055e08881c0805b055c5074015802a00b2040c0150101) (q (ReplayFast.packedGroup 6 0x26c1dc855300561f3c57986710cd215dc03f85330052030a015c09b00a604dc061400b808e000400c83350135000600080c3008e000c01e87cf0f6e026a000c0470082000c01e87cf008e00fc018811f005600b4299865b004a002c000402d800600f43e7802d008e2bcc33c8629005201bc418801e805700ac01a81348003000401d40418036045c04d403f800600f43e7804707da011c139809b00de00a4680801e807b2f3402380c3007a006c0aa809a807b04641e08031023e04d404d803500de2f9c5a4875a80770a8c46640378006057a01ac06101b100ce1a680d8806305b406c402f87f62fda006c29b001900b60928b1c805300a40b5400180020202014c0010179009603d891e804701a446f401b812a20fa00cc0931259005605d86f68027000401881bc8023026c0088074801f00bc084400786b20362002c003000e003c0708005000e003c1b180d906ae0f14001801302de2f8c061801511ea240400d809a802b003c002800706c603641ab8003002a25f400c80770da219441668016802b001c0078357078a004c0b78be304d200141b180d90006005420b89910046193404286430ca60b0400b4015803231a45ce807680270014003800f06ae004c00a803301a200641ae81230211004e0028007001e0d8c06c83570006004c61885f70ca2008c4be84f100320a72011c8a5002f0d740844013800a001c007836301b204e40568357000623d448083fd061213c400c81270879003627885a0800f004c00f40058026007c0028109068e001c0018121014a23dc0068112800f0d2c0364005802600140038017003e0d2c06f4017800e0b9c0098003002e249a003c0070776026a003c0470006237c1f9800505ce008c210866d162618ec0034023800601e404c4005800a008c04f80130b36007c1528025002a0a6c53b834f02e9009602381390026007c1f988d3069e0362011c0030242029447b83b717ba044a002c013003e0014010c36301b1001600180130b36007c1ab834b12e2021406282e7004205bc0b48005082e25fc01e89ee8043000c009801f06ae0d2c4b88085018a23dc14d855500320b1408981390c76046c14e80450bea08445c2827c803315a42b580c300020162009c09b005a141c2f0810b001e004c00c8021018629f41ac80d10f6a040a010c09b02e629f46778024803300b40858013001e006408482a101b2026c28385e10aa6008c14c81970c7617d4334802100fe030a010c003000200a406a802101b9008e04d8023004b00cc024806e8047000c375809b0a0e17841fc80d501860eb41a880d104ba0a045fb86ab0c25006600780d9021600b40098019163a008a00cc09b01b20ea4240802d0a0e17841da810b0aa6004c00782a5006a00dc31d85f50cd20064012855c806f044c19f80d0806b1ed43658025818614cc0124023813606541d484810a0e17841da85530006008c375803302260354061833f0f6a0342011c23707f20dbc2098139023602a431d815b004601142f985f5028e0baa017c35f01b100b60078401013633ec016802f057e0424009800f021600d45e680c2806b12042838011095e17d432286c10b0218ec068402f801e004c017835900060cfc191832501820b1451989e3031e051c511838702d628dc2bf80c2805f003c2008cfa80231004008402d80260a840098b1d001e004c1af802d068a0302016c34500060b1451740298a0e0d7c1a280c1058a01ac2818a348027003c009802797ae030a009c013001e141c0b780668027026c00980d9001e042c2a98539004e042403c86cb0902013c31e893c804f003c013834500d9009e00980d9001e1bec001863d123d004e007835f0136003c1a68359021201e4001810b002612041dd85530069004e035864b16be1a7c49e8c111311003e04f810b000e011c006c3f30cc1002e0008020800f000c41f40018016001c00080888017002c0068029000e062a006c0070382002c003813d0155002e00580f10026001c046800d000e02aa006c001001e025c006400f800e03fa005c007001e024400780270016001c651808e8017002c003800f004e02cc04b8271010d002e005800f804e003c0138701000e0592013c0070256001c08881788027001c0ab400f80e60452003c0e9000e03aa006c0fd03550006009800101f603aa000c00d0026009c00081e3001e2a02013c0f901d5004e006800f00fa0232007c00d00fa004c007802708ca010a013c02f0a5203e41184013801a01f4204840b164606ec01780b50a5233c2007c00d0002077403e800f005e02d44e98cb3144e031c06c80fb1569003e006800103ae01f42058013001e149408e8490802704a456585291949003e006800103ae163403e84090816003c0e08ad313b22b3465282ef02120d8464b87fd06fe04b4534400f88ca0034000807d081614a467880eb01f602ba006c00d001e102c0c18ca30e0202aa007c40b02850036202802d001a05d44f9400d880a003400780f502a50036013802d01b2089400984050812102c1f583dd0fc21f743f18af3076219bc33c86730c86177434e80370fca00fc01d8347070a003201fc0d918121e7201dc01307ba0fac2058405004e00b43f184090fc20ec4579866f0c8619cc34e80370fca028408440378fc61f7406c82250a0e0b8469c84e50612) (ReplayFast.packedGroup 3 0x360008047078a05bc34980c30136000c00280230f8e154c0b0400b8002011c032833f00da026c1d48002800f0004023800b00ca002c0008047004a005c098801f00da001400387c68017000402380230b36000c151829b001601b41a5801f00a213b400d8ae9132605a2005c5790019001e001824b0002011c4d1839b004e006a000c41d000a0002001c005000600063e380010045000e037800f0006001c012809b0042007c0058039078a1a4c00c80d3006601b2005c01f01360eec06184b50f6a008c3ad85530d562ab43218b41048e00743e38119077e00441e64003890a008400f4001808e000401b80030016))) (q (ReplayFast.packedGroup 2 0x12d4000804701360eec28380030aa610b43e38085002200bc1d2400f85420352004c001008e003400d800b004a001c00c80150006003c061840501aa0024009828b096213942b386c70d321f1c1258512801f000c00586fb004900360008047001600940038019078a000c0b786930186003409886fb00d9) (q (ReplayFast.packedGroup 1 0x11c003801f069601b404d8003000a1f1c11980ad002e015403740078002011c0058025000e006404d8015001a006c004806d026204cc00780c30046) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19593 : (runProg 6 (evenMask 217) (s19593,get4 s19593 0) p19593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h64 h76 h78 h87 h90 h92 h93 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u92 (R u90 (R u76 Z1442 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1451 76) 90) 92)
  have u84 := (R u92 (R u90 (R u76 Z1453 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1455 76) 90) 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19593 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5168 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1143,Z6947,Z1143,Z1143⟩,(R u109 Z2356 109),Z3491⟩,⟨⟨Z258,(R (R (R (R Z5352 u29 29) u84 84) u91 91) u93 93),Z258,Z258⟩,⟨Z1533,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1533,Z1533⟩,Z2645,Z3774⟩,⟨⟨(R u1 Z417 1),(R (R Z5671 u91 91) u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u104 Z1880 104),(R Z2836 u87 87),(R (R Z4532 u29 29) u93 93)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5769 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2176,(R Z3179 u64 64),Z4868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5188 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1166 23),(R (R Z7036 u64 64) u128 128),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R (R Z2458 u16 16) u64 64),Z3615⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5379 u84 84) u96 96) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R (R (R Z1619 u87 87) u91 91) u93 93) u96 96),Z7479,(R (R (R (R Z1619 u87 87) u91 91) u93 93) u96 96),(R (R (R (R Z1619 u87 87) u91 91) u93 93) u96 96)⟩,(R u49 Z2688 49),Z3831⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R (R Z5710 u29 29) u93 93) u96 96),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,(R u104 Z1980 104),Z2873,Z4589⟩,⟨⟨Z995,Z5803,Z995,Z995⟩,(R u43 Z2225 43),(R Z3235 u64 64),(R Z5065 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5259 u29 29) u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1216,(R (R Z7264 u64 64) u128 128),Z1216,Z1216⟩,(R u113 Z2517 113),Z3671⟩,⟨⟨(R Z350 u87 87),(R (R Z5456 u29 29) u93 93),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1742,Z7655,Z1742,Z1742⟩,Z2757,Z3876⟩,⟨⟨(R u109 Z657 109),(R (R Z5733 u29 29) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u104 Z2078 104),(R u90 Z2979 90),(R (R Z4787 u84 84) u91 91)⟩,⟨⟨Z1098,(R (R Z6599 u64 64) u128 128),Z1098,Z1098⟩,(R u107 (R u76 Z2272 76) 107),Z3337,(R Z5101 u78 78)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5279,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z7330 u16 16),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,(R u113 Z2553 113),Z3716⟩,⟨⟨(R u104 Z386 104),(R (R (R Z5654 u29 29) u91 91) u93 93),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u43 Z1792 43),(R (R Z7793 u64 64) u128 128),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2784,(R (R (R Z4146 u29 29) u78 78) u93 93)⟩,⟨⟨Z764,(R (R (R Z5751 u29 29) u93 93) u124 124),Z764,Z764⟩,(R u104 Z2094 104),(R (R Z3075 u28 28) u64 64),(R (R (R Z4849 u29 29) u93 93) u96 96)⟩,⟨⟨Z1114,Z6892,Z1114,Z1114⟩,(R u109 Z2317 109),Z3418,(R (R Z5151 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5172 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1149 23),(R (R Z6970 u64 64) u128 128),(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u109 Z2361 109),Z3517⟩,⟨⟨Z267,(R (R (R (R Z5363 u29 29) u84 84) u93 93) u96 96),Z267,Z267⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),Z7414,(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,Z2649,Z3799⟩,⟨⟨Z466,(R Z5681 u91 91),Z466,Z466⟩,(R u45 Z1892 45),Z2841,(R (R (R Z4542 u29 29) u93 93) u124 124)⟩,⟨⟨(R Z904 u26 26),(R Z5773 u96 96),(R Z904 u26 26),(R Z904 u26 26)⟩,Z2202,(R Z3184 u64 64),Z4887⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5212 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1204 23),Z7098,(R u23 Z1204 23),(R u23 Z1204 23)⟩,(R u49 Z2490 49),Z3619⟩,⟨⟨(R u23 Z308 23),(R Z5383 u84 84),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R (R (R Z1624 u87 87) u91 91) u93 93),(R (R Z7538 u64 64) u128 128),(R (R (R Z1624 u87 87) u91 91) u93 93),(R (R (R Z1624 u87 87) u91 91) u93 93)⟩,(R u113 Z2720 113),Z3858⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R (R (R (R Z5714 u29 29) u93 93) u96 96) u124 124),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R u104 Z1985 104),(R u104 Z2882 104),(R (R Z4758 u78 78) u96 96)⟩,⟨⟨Z1002,Z5842,Z1002,Z1002⟩,(R u107 Z2233 107),(R Z3258 u128 128),(R Z5071 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5263 u29 29) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1220,(R Z7298 u16 16),Z1220,Z1220⟩,(R u49 Z2523 49),Z3677⟩,⟨⟨Z356,(R (R (R Z5461 u29 29) u93 93) u124 124),Z356,Z356⟩,⟨Z1755,(R (R Z7666 u64 64) u128 128),Z1755,Z1755⟩,Z2768,Z3880⟩,⟨⟨(R Z692 u16 16),(R (R Z5739 u29 29) u93 93),(R Z692 u16 16),(R Z692 u16 16)⟩,(R u104 Z2082 104),(R u90 Z2991 90),(R (R Z4796 u84 84) u124 124)⟩,⟨⟨Z1102,Z6722,Z1102,Z1102⟩,(R u45 Z2299 45),Z3359,(R (R (R Z5139 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5290,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u92 (R u90 Z1344 90) 92),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,(R u113 Z2557 113),Z3735⟩,⟨⟨Z390,(R (R (R Z5658 u29 29) u91 91) u93 93),Z390,Z390⟩,⟨Z1840,(R (R Z7816 u64 64) u128 128),Z1840,Z1840⟩,Z2793,(R (R Z4212 u29 29) u93 93)⟩,⟨⟨Z775,(R Z5755 u96 96),Z775,Z775⟩,(R u104 Z2099 104),Z3105,(R (R Z4853 u29 29) u93 93)⟩,⟨⟨Z1125,(R Z6919 u16 16),Z1125,Z1125⟩,(R u109 Z2328 109),Z3454,(R (R Z5155 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5177 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1155 23),Z7004,(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u45 (R u43 Z2394 43) 45),Z3559⟩,⟨⟨Z272,(R (R (R (R Z5370 u29 29) u84 84) u93 93) u124 124),Z272,Z272⟩,⟨Z1579,Z7425,Z1579,Z1579⟩,(R (R Z2676 u84 84) u124 124),Z3816⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z5694 u91 91),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,Z1953,(R (R Z2861 u40 40) u64 64),(R Z4561 u96 96)⟩,⟨⟨(R Z932 u84 84),(R Z5778 u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u43 Z2212 43),(R Z3206 u128 128),Z4899⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5218,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1208 23),(R (R Z7166 u64 64) u128 128),(R u23 Z1208 23),(R u23 Z1208 23)⟩,(R u113 Z2507 113),Z3635⟩,⟨⟨Z318,(R Z5408 u84 84),Z318,Z318⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z7577 u64 64) u128 128),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,Z2734,Z3862⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R (R Z5722 u29 29) u93 93) u124 124),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,(R Z2018 u40 40),Z2942,(R Z4764 u78 78)⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R Z5867 u124 124),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,(R u43 Z2243 43),Z3263,(R (R (R Z5078 u78 78) u84 84) u96 96)⟩⟩,⟨⟨⟨Z139,(R (R Z5267 u29 29) u93 93),Z139,Z139⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R Z7316 u16 16),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,(R u49 Z2528 49),Z3684⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5477,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1772,(R (R Z7686 u64 64) u128 128),Z1772,Z1772⟩,Z2775,Z3884⟩,⟨⟨(R Z697 u16 16),(R (R Z5743 u29 29) u93 93),(R Z697 u16 16),(R Z697 u16 16)⟩,(R u104 Z2086 104),(R u43 Z3005 43),(R Z4810 u124 124)⟩,⟨⟨Z1106,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1106,Z1106⟩,(R u45 Z2307 45),Z3378,(R (R (R Z5143 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5302,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 (R u90 Z1348 90) 92),(R Z7365 u16 16),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,(R u113 Z2602 113),Z3760⟩,⟨⟨(R u104 Z394 104),(R (R (R Z5662 u29 29) u91 91) u93 93),(R u104 Z394 104),(R u104 Z394 104)⟩,(R Z1858 u40 40),(R u23 Z2807 23),Z4352⟩,⟨⟨Z812,(R Z5761 u96 96),Z812,Z812⟩,(R u45 (R u43 Z2114 43) 45),(R u45 Z3119 45),(R (R Z4857 u29 29) u93 93)⟩,⟨⟨Z1131,(R Z6928 u16 16),Z1131,Z1131⟩,(R u45 Z2332 45),Z3460,(R Z5159 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5181 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1160 23),(R (R Z7021 u64 64) u128 128),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u109 (R u107 Z2420 107) 109),Z3575⟩,⟨⟨Z285,(R (R Z5375 u84 84) u96 96),Z285,Z285⟩,⟨(R u23 Z1589 23),Z7456,(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R (R Z2680 u84 84) u124 124),Z3826⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R Z5703 u91 91),(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,(R Z1966 u40 40),Z2867,(R Z4582 u96 96)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5784 u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R u43 Z2221 43),(R Z3210 u128 128),(R (R Z5061 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5252 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1212,(R Z7175 u16 16),Z1212,Z1212⟩,(R u113 Z2511 113),Z3652⟩,⟨⟨Z335,(R (R (R Z5443 u29 29) u91 91) u93 93),Z335,Z335⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7611 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2750,Z3868⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5729 u29 29) u93 93) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u104 Z2032 104),Z2958,(R (R Z4773 u29 29) u93 93)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z6574,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,(R u43 Z2248 43),Z3325,(R (R (R Z5091 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨Z164,(R Z5271 u96 96),Z164,Z164⟩,⟨(R (R (R Z1252 u84 84) u87 87) u96 96),(R Z7323 u16 16),(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96)⟩,(R u113 Z2549 113),Z3708⟩,⟨⟨Z382,Z5494,Z382,Z382⟩,⟨Z1780,(R (R Z7781 u64 64) u128 128),Z1780,Z1780⟩,Z2780,(R (R Z4005 u29 29) u93 93)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5747 u29 29) u93 93) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u104 Z2090 104),(R u107 Z3042 107),(R Z4842 u91 91)⟩,⟨⟨Z1110,(R (R Z6828 u64 64) u128 128),Z1110,Z1110⟩,(R u45 Z2311 45),Z3394,(R (R (R Z5147 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5310 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1383 u28 28),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2614 113),Z3764⟩,⟨⟨(R u104 Z398 104),(R (R Z5666 u91 91) u96 96),(R u104 Z398 104),(R u104 Z398 104)⟩,(R u104 Z1870 104),Z2819,(R (R (R Z4516 u29 29) u93 93) u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5765 u96 96) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 (R u107 Z2140 107) 109),(R u109 Z3143 109),(R Z4861 u96 96)⟩,⟨⟨Z1136,Z6937,Z1136,Z1136⟩,(R u45 Z2336 45),Z3465,(R Z5164 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5169 u78 78) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1145,Z6959,Z1145,Z1145⟩,(R u109 Z2357 109),Z3493⟩,⟨⟨Z261,(R (R (R Z5353 u84 84) u91 91) u96 96),Z261,Z261⟩,⟨Z1535,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1535,Z1535⟩,Z2646,Z3793⟩,⟨⟨(R u1 Z420 1),(R Z5676 u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u104 Z1882 104),(R Z2837 u87 87),(R (R Z4534 u29 29) u93 93)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5770 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2177,(R Z3180 u64 64),Z4874⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5190 u78 78) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1167 23),(R (R Z7052 u64 64) u128 128),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3616⟩,⟨⟨(R Z298 u78 78),(R (R Z5380 u84 84) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R (R Z1620 u87 87) u91 91) u93 93) u96 96),(R (R Z7482 u64 64) u128 128),(R (R (R (R Z1620 u87 87) u91 91) u93 93) u96 96),(R (R (R (R Z1620 u87 87) u91 91) u93 93) u96 96)⟩,(R u113 Z2708 113),Z3847⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5711 u29 29) u93 93) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u104 Z1981 104),(R u104 Z2876 104),(R Z4751 u78 78)⟩,⟨⟨Z996,Z5813,Z996,Z996⟩,(R u107 Z2226 107),(R Z3236 u64 64),(R Z5066 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5260 u29 29) u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1217,(R (R Z7271 u64 64) u128 128),Z1217,Z1217⟩,(R u113 Z2518 113),Z3672⟩,⟨⟨(R Z351 u87 87),(R (R Z5458 u29 29) u93 93),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1743,Z7656,Z1743,Z1743⟩,Z2759,Z3877⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5735 u29 29) u93 93) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u104 Z2079 104),(R u90 Z2982 90),(R (R Z4789 u84 84) u96 96)⟩,⟨⟨Z1099,(R (R Z6600 u64 64) u128 128),Z1099,Z1099⟩,(R u107 Z2273 107),Z3352,(R (R (R (R Z5127 u29 29) u78 78) u91 91) u93 93)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5282 u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u92 (R u90 Z1334 90) 92),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,(R u113 Z2554 113),Z3719⟩,⟨⟨Z387,(R (R (R Z5655 u29 29) u91 91) u93 93),Z387,Z387⟩,⟨(R u107 Z1815 107),(R (R Z7795 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2786,(R (R (R Z4148 u29 29) u78 78) u93 93)⟩,⟨⟨Z772,(R (R Z5752 u29 29) u93 93),Z772,Z772⟩,(R u104 Z2095 104),(R Z3076 u28 28),(R (R Z4850 u29 29) u93 93)⟩,⟨⟨Z1115,(R (R Z6900 u64 64) u128 128),Z1115,Z1115⟩,(R u109 Z2324 109),Z3447,(R (R Z5152 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5173 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1151 23),Z6973,(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u109 Z2363 109),Z3546⟩,⟨⟨Z268,(R (R (R Z5364 u29 29) u84 84) u93 93),Z268,Z268⟩,⟨Z1572,Z7418,Z1572,Z1572⟩,Z2650,Z3800⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z5685 u91 91),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,(R u109 Z1924 109),Z2844,(R (R (R Z4544 u29 29) u93 93) u124 124)⟩,⟨⟨Z906,(R Z5775 u96 96),Z906,Z906⟩,Z2203,Z3193,Z4892⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5213,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1205 23),(R (R Z7117 u64 64) u128 128),(R u23 Z1205 23),(R u23 Z1205 23)⟩,(R u49 Z2495 49),Z3620⟩,⟨⟨Z309,(R Z5386 u84 84),Z309,Z309⟩,⟨(R (R Z1646 u16 16) u28 28),Z7569,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,(R u113 Z2725 113),Z3859⟩,⟨⟨(R u76 Z602 76),(R (R (R Z5715 u29 29) u93 93) u96 96),(R u76 Z602 76),(R u76 Z602 76)⟩,Z1988,(R u104 Z2885 104),(R Z4759 u78 78)⟩,⟨⟨Z1005,(R Z5850 u124 124),Z1005,Z1005⟩,(R u107 Z2240 107),(R Z3260 u128 128),(R Z5072 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5264 u29 29) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1221,(R Z7303 u16 16),Z1221,Z1221⟩,(R u49 Z2524 49),Z3680⟩,⟨⟨Z359,(R (R Z5462 u29 29) u93 93),Z359,Z359⟩,⟨Z1756,(R (R Z7672 u64 64) u128 128),Z1756,Z1756⟩,Z2769,Z3881⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5740 u29 29) u93 93) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u104 Z2083 104),(R u90 Z2992 90),(R Z4801 u91 91)⟩,⟨⟨Z1103,(R (R Z6730 u64 64) u128 128),Z1103,Z1103⟩,(R u45 Z2300 45),Z3372,(R (R (R Z5140 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5292,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 (R u90 Z1345 90) 92),(R Z7344 u16 16),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,(R u113 Z2558 113),Z3756⟩,⟨⟨Z391,(R (R (R Z5659 u29 29) u91 91) u93 93),Z391,Z391⟩,Z1841,Z2795,(R Z4214 u96 96)⟩,⟨⟨Z776,(R Z5757 u96 96),Z776,Z776⟩,(R u104 Z2100 104),(R u45 Z3108 45),(R (R Z4854 u29 29) u93 93)⟩,⟨⟨Z1127,(R Z6920 u16 16),Z1127,Z1127⟩,Z2329,Z3455,(R (R Z5156 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5178 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1157 23),Z7005,(R u23 Z1157 23),(R u23 Z1157 23)⟩,(R u45 (R u43 Z2395 43) 45),Z3560⟩,⟨⟨Z273,(R (R (R Z5371 u29 29) u84 84) u93 93),Z273,Z273⟩,⟨(R u23 Z1580 23),Z7429,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R Z2677 u84 84),Z3817⟩,⟨⟨(R u76 Z489 76),(R Z5697 u91 91),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1962,(R (R Z2864 u40 40) u64 64),(R Z4563 u96 96)⟩,⟨⟨(R u23 Z941 23),(R Z5779 u96 96),(R u23 Z941 23),(R u23 Z941 23)⟩,(R u43 Z2213 43),(R Z3207 u128 128),(R Z4901 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5219 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1209 23),(R (R Z7169 u64 64) u128 128),(R u23 Z1209 23),(R u23 Z1209 23)⟩,(R u113 Z2508 113),Z3637⟩,⟨⟨(R u23 Z320 23),(R Z5410 u84 84),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z7600,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,Z2746,Z3863⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R (R Z5723 u29 29) u93 93),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,(R Z2020 u40 40),Z2946,(R Z4766 u78 78)⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R Z5869 u124 124),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,(R u43 Z2244 43),Z3317,(R (R Z5079 u78 78) u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5268 u96 96),Z141,Z141⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,(R u49 Z2529 49),Z3686⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z5481,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1775,(R (R Z7687 u64 64) u128 128),Z1775,Z1775⟩,Z2776,Z3885⟩,⟨⟨Z724,(R (R (R Z5744 u29 29) u93 93) u124 124),Z724,Z724⟩,(R u104 Z2087 104),(R u43 Z3009 43),(R (R (R Z4838 u29 29) u91 91) u93 93)⟩,⟨⟨Z1107,(R (R Z6792 u64 64) u128 128),Z1107,Z1107⟩,(R u45 Z2308 45),Z3380,(R (R (R Z5144 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5304 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R Z7366 u16 16),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,(R u113 Z2603 113),Z3761⟩,⟨⟨(R u104 Z395 104),(R (R Z5663 u91 91) u96 96),(R u104 Z395 104),(R u104 Z395 104)⟩,(R Z1859 u40 40),Z2808,(R (R (R Z4470 u29 29) u91 91) u93 93)⟩,⟨⟨(R u76 Z821 76),(R Z5762 u96 96),(R u76 Z821 76),(R u76 Z821 76)⟩,(R u45 (R u43 Z2115 43) 45),(R u109 Z3134 109),(R (R Z4858 u29 29) u93 93)⟩,⟨⟨Z1133,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1133,Z1133⟩,(R u45 Z2333 45),Z3462,(R Z5161 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5182 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1161 23),Z7027,(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u109 (R u107 Z2421 107) 109),Z3578⟩,⟨⟨(R Z294 u78 78),(R (R Z5376 u84 84) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1590 23),Z7457,(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u49 Z2682 49),Z3828⟩,⟨⟨(R u43 Z531 43),(R (R Z5705 u91 91) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,(R Z1967 u40 40),(R u104 Z2869 104),(R Z4584 u96 96)⟩,⟨⟨Z990,(R Z5785 u96 96),Z990,Z990⟩,(R u43 Z2222 43),Z3211,(R (R (R Z5062 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5255 u91 91) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1213,(R Z7179 u16 16),Z1213,Z1213⟩,(R u113 Z2513 113),Z3654⟩,⟨⟨(R Z347 u87 87),(R Z5447 u91 91),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7617 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2754,Z3873⟩,⟨⟨(R u45 Z631 45),(R (R Z5730 u29 29) u93 93),(R u45 Z631 45),(R u45 Z631 45)⟩,Z2048,Z2960,(R Z4774 u96 96)⟩,⟨⟨Z1095,Z6582,Z1095,Z1095⟩,(R u43 Z2250 43),Z3326,(R Z5094 u78 78)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5274 u96 96) u124 124),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z7325 u16 16),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,(R u113 Z2550 113),Z3710⟩,⟨⟨(R u104 Z383 104),(R Z5500 u124 124),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1781,Z7787,Z1781,Z1781⟩,Z2781,(R (R Z4006 u29 29) u93 93)⟩,⟨⟨(R Z749 u16 16),(R (R Z5748 u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u104 Z2091 104),(R (R Z3047 u91 91) u124 124),(R Z4843 u91 91)⟩,⟨⟨Z1111,(R (R Z6855 u64 64) u128 128),Z1111,Z1111⟩,(R u45 Z2312 45),Z3395,(R (R Z5148 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5311 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1384 u28 28),(R Z7388 u16 16),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u113 Z2616 113),Z3765⟩,⟨⟨(R u104 Z399 104),(R (R Z5667 u91 91) u96 96),(R u104 Z399 104),(R u104 Z399 104)⟩,(R u104 Z1875 104),Z2821,(R (R Z4520 u29 29) u93 93)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5766 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u109 (R u107 Z2141 107) 109),(R u109 Z3145 109),(R Z4864 u96 96)⟩,⟨⟨Z1137,Z6941,Z1137,Z1137⟩,(R u45 Z2337 45),Z3467,(R Z5165 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5170 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1146,Z6962,Z1146,Z1146⟩,(R u109 Z2358 109),Z3495⟩,⟨⟨Z262,(R (R Z5356 u84 84) u91 91),Z262,Z262⟩,⟨Z1539,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1539,Z1539⟩,Z2647,Z3794⟩,⟨⟨Z455,(R Z5678 u91 91),Z455,Z455⟩,Z1883,(R Z2838 u87 87),(R (R Z4536 u29 29) u93 93)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5771 u96 96) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2178,(R Z3181 u64 64),Z4876⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5197 u29 29) u84 84) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1201,Z7073,Z1201,Z1201⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3617⟩,⟨⟨(R Z299 u78 78),(R (R Z5381 u84 84) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R (R Z1621 u91 91) u93 93) u96 96),(R (R Z7485 u64 64) u128 128),(R (R (R Z1621 u91 91) u93 93) u96 96),(R (R (R Z1621 u91 91) u93 93) u96 96)⟩,(R u113 Z2712 113),Z3848⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5712 u29 29) u93 93) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u104 Z1982 104),(R u104 Z2878 104),(R Z4753 u78 78)⟩,⟨⟨Z999,(R Z5835 u124 124),Z999,Z999⟩,(R u107 Z2227 107),Z3237,(R Z5067 u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5261 u29 29) u93 93),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1218,(R Z7294 u16 16),Z1218,Z1218⟩,(R u113 Z2521 113),Z3674⟩,⟨⟨Z353,(R (R Z5459 u29 29) u93 93),Z353,Z353⟩,⟨Z1744,Z7657,Z1744,Z1744⟩,Z2760,Z3878⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5736 u29 29) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,(R u104 Z2080 104),Z2989,(R Z4794 u84 84)⟩,⟨⟨Z1100,(R (R Z6626 u64 64) u128 128),Z1100,Z1100⟩,(R u107 (R u76 Z2275 76) 107),Z3353,(R (R (R Z5128 u78 78) u91 91) u96 96)⟩⟩,⟨⟨⟨Z194,Z5283,Z194,Z194⟩,⟨(R u92 (R u90 Z1335 90) 92),(R Z7334 u16 16),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,(R u113 Z2555 113),Z3722⟩,⟨⟨(R u104 Z388 104),(R (R (R Z5656 u29 29) u91 91) u93 93),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u107 Z1819 107),(R (R Z7796 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2787,(R Z4158 u78 78)⟩,⟨⟨Z773,(R Z5753 u96 96),Z773,Z773⟩,(R u104 Z2096 104),(R (R Z3077 u28 28) u64 64),(R (R Z4851 u29 29) u93 93)⟩,⟨⟨Z1122,(R (R Z6916 u64 64) u128 128),Z1122,Z1122⟩,(R u109 Z2325 109),Z3451,(R (R Z5153 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5175 u78 78) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1152 23),Z6978,(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u45 (R u43 Z2383 43) 45),Z3547⟩,⟨⟨Z269,(R (R (R Z5368 u29 29) u84 84) u93 93),Z269,Z269⟩,⟨(R u23 Z1577 23),Z7419,(R u23 Z1577 23),(R u23 Z1577 23)⟩,Z2651,Z3811⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z5690 u91 91) u124 124),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,(R u109 Z1930 109),Z2847,(R (R Z4548 u29 29) u93 93)⟩,⟨⟨(R Z907 u26 26),(R (R Z5776 u96 96) u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,Z2204,Z3201,Z4894⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5214,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1206 23),(R (R Z7144 u64 64) u128 128),(R u23 Z1206 23),(R u23 Z1206 23)⟩,(R u49 Z2505 49),Z3632⟩,⟨⟨(R u23 Z310 23),(R (R Z5387 u84 84) u124 124),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R (R Z1647 u28 28) u64 64),Z7573,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,(R u113 Z2726 113),Z3860⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R (R (R Z5716 u29 29) u93 93) u96 96),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1996,(R Z2888 u128 128),(R Z4760 u78 78)⟩,⟨⟨Z1008,Z5859,Z1008,Z1008⟩,(R u107 Z2241 107),(R Z3261 u128 128),(R (R (R Z5076 u78 78) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5265 u29 29) u93 93) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1227,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1227,Z1227⟩,(R u49 Z2525 49),Z3682⟩,⟨⟨Z365,(R (R Z5463 u29 29) u93 93),Z365,Z365⟩,⟨Z1768,(R (R Z7681 u64 64) u128 128),Z1768,Z1768⟩,Z2771,Z3882⟩,⟨⟨(R Z694 u16 16),(R (R Z5741 u29 29) u93 93),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u104 Z2084 104),(R Z2993 u124 124),(R (R Z4802 u29 29) u93 93)⟩,⟨⟨Z1104,(R Z6766 u16 16),Z1104,Z1104⟩,(R u45 Z2301 45),Z3373,(R (R (R Z5141 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5295 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 (R u90 Z1346 90) 92),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,(R u49 Z2576 49),Z3758⟩,⟨⟨(R u104 Z392 104),(R (R (R (R Z5660 u29 29) u91 91) u93 93) u124 124),(R u104 Z392 104),(R u104 Z392 104)⟩,Z1847,(R u23 Z2796 23),(R (R (R Z4272 u29 29) u84 84) u93 93)⟩,⟨⟨(R u76 Z808 76),(R (R Z5758 u96 96) u124 124),(R u76 Z808 76),(R u76 Z808 76)⟩,(R u104 Z2101 104),(R u45 Z3113 45),(R (R Z4855 u29 29) u93 93)⟩,⟨⟨Z1128,(R Z6923 u16 16),Z1128,Z1128⟩,(R u45 Z2330 45),Z3456,(R Z5157 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5179 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1158 23),(R (R Z7008 u64 64) u128 128),(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u109 (R u107 Z2409 107) 109),Z3561⟩,⟨⟨Z276,(R (R Z5373 u84 84) u96 96),Z276,Z276⟩,⟨(R u23 Z1581 23),Z7430,(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R (R Z2678 u84 84) u124 124),Z3818⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R (R Z5699 u91 91) u124 124),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,(R Z1964 u40 40),(R (R Z2865 u40 40) u64 64),(R Z4573 u96 96)⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),(R Z5782 u96 96),(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,(R u43 Z2214 43),(R Z3208 u128 128),Z4903⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5247 u29 29) u91 91) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1210 23),(R (R Z7171 u64 64) u128 128),(R u23 Z1210 23),(R u23 Z1210 23)⟩,(R u113 Z2509 113),Z3639⟩,⟨⟨Z328,(R (R Z5412 u84 84) u124 124),Z328,Z328⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z7601,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,Z2748,Z3864⟩,⟨⟨(R u76 Z613 76),(R (R Z5726 u29 29) u93 93),(R u76 Z613 76),(R u76 Z613 76)⟩,(R Z2021 u40 40),Z2947,(R Z4767 u78 78)⟩,⟨⟨(R Z1091 u87 87),(R Z5872 u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u43 Z2245 43),Z3323,(R (R Z5082 u78 78) u84 84)⟩⟩,⟨⟨⟨Z160,(R Z5269 u96 96),Z160,Z160⟩,⟨(R (R Z1250 u84 84) u87 87),(R Z7320 u16 16),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,(R u49 Z2530 49),Z3688⟩,⟨⟨Z380,Z5483,Z380,Z380⟩,⟨Z1778,(R (R Z7704 u64 64) u128 128),Z1778,Z1778⟩,Z2777,Z3886⟩,⟨⟨(R Z746 u16 16),(R (R Z5745 u29 29) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u104 Z2088 104),(R u43 Z3018 43),(R Z4840 u91 91)⟩,⟨⟨Z1108,Z6820,Z1108,Z1108⟩,(R u45 Z2309 45),Z3392,(R (R (R (R Z5145 u29 29) u78 78) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5307 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1351 90),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R u113 Z2604 113),Z3762⟩,⟨⟨Z396,(R (R Z5664 u91 91) u96 96),Z396,Z396⟩,(R Z1862 u40 40),Z2815,(R (R (R Z4472 u29 29) u91 91) u93 93)⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z5763 u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,(R u109 (R u107 Z2129 107) 109),(R u109 Z3137 109),(R Z4859 u96 96)⟩,⟨⟨Z1134,Z6933,Z1134,Z1134⟩,(R u45 Z2334 45),Z3463,(R (R Z5162 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5186 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1163 23),(R (R Z7030 u64 64) u128 128),(R u23 Z1163 23),(R u23 Z1163 23)⟩,Z2435,Z3613⟩,⟨⟨(R Z295 u78 78),(R (R Z5377 u84 84) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1591,(R (R Z7460 u64 64) u128 128),Z1591,Z1591⟩,(R u49 Z2686 49),Z3829⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R (R Z5708 u29 29) u93 93) u96 96),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,(R Z1969 u40 40),Z2870,(R Z4585 u96 96)⟩,⟨⟨Z992,(R (R Z5786 u96 96) u124 124),Z992,Z992⟩,(R u43 Z2223 43),(R Z3232 u64 64),(R (R Z5063 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5256 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1214,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1214,Z1214⟩,(R u113 Z2515 113),Z3656⟩,⟨⟨Z348,(R (R (R Z5454 u29 29) u93 93) u96 96),Z348,Z348⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7626 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2755,Z3874⟩,⟨⟨(R u45 Z633 45),(R (R Z5731 u29 29) u93 93),(R u45 Z633 45),(R u45 Z633 45)⟩,(R u104 Z2076 104),(R Z2971 u26 26),(R Z4781 u124 124)⟩,⟨⟨Z1096,(R (R Z6597 u64 64) u128 128),Z1096,Z1096⟩,(R u107 Z2269 107),Z3327,(R Z5095 u78 78)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5275 u96 96),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z7327 u16 16),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,(R u113 Z2551 113),Z3712⟩,⟨⟨Z384,(R Z5503 u124 124),Z384,Z384⟩,⟨Z1782,Z7788,Z1782,Z1782⟩,Z2782,(R (R Z4007 u29 29) u93 93)⟩,⟨⟨Z750,(R (R Z5749 u29 29) u93 93),Z750,Z750⟩,(R u104 Z2092 104),(R Z3073 u64 64),(R (R Z4846 u91 91) u124 124)⟩,⟨⟨Z1112,Z6886,Z1112,Z1112⟩,(R u109 Z2315 109),Z3399,(R (R Z5149 u78 78) u96 96)⟩⟩,⟨⟨⟨Z247,Z5312,Z247,Z247⟩,⟨(R Z1385 u28 28),(R Z7390 u16 16),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2617 113),Z3771⟩,⟨⟨(R u1 Z411 1),(R (R Z5668 u91 91) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u104 Z1876 104),Z2827,(R (R Z4524 u29 29) u93 93)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5767 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2155,Z3158,(R (R Z4865 u96 96) u124 124)⟩,⟨⟨Z1140,Z6942,Z1140,Z1140⟩,(R u45 Z2338 45),Z3488,(R Z5166 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5171 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1147,Z6967,Z1147,Z1147⟩,(R u109 Z2360 109),Z3496⟩,⟨⟨Z263,(R (R Z5358 u84 84) u91 91),Z263,Z263⟩,⟨(R u90 Z1563 90),Z7411,(R u90 Z1563 90),(R u90 Z1563 90)⟩,Z2648,Z3795⟩,⟨⟨Z459,(R Z5679 u91 91),Z459,Z459⟩,Z1887,Z2840,(R (R Z4540 u29 29) u93 93)⟩,⟨⟨Z883,(R Z5772 u96 96),Z883,Z883⟩,Z2201,(R Z3182 u64 64),Z4881⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5211 u29 29) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1203 23),(R (R Z7081 u64 64) u128 128),(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R Z2484 u128 128),Z3618⟩,⟨⟨Z300,(R Z5382 u84 84),Z300,Z300⟩,⟨(R (R (R Z1623 u87 87) u91 91) u96 96),Z7507,(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z1623 u87 87) u91 91) u96 96)⟩,(R u113 Z2714 113),Z3854⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R (R (R Z5713 u29 29) u93 93) u96 96),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u104 Z1983 104),Z2879,(R (R (R Z4757 u29 29) u78 78) u93 93)⟩,⟨⟨Z1001,Z5839,Z1001,Z1001⟩,(R u107 Z2229 107),Z3252,(R (R Z5070 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5262 u29 29) u93 93),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1219,(R Z7295 u16 16),Z1219,Z1219⟩,Z2522,Z3675⟩,⟨⟨Z354,(R (R Z5460 u29 29) u93 93),Z354,Z354⟩,⟨Z1754,(R (R Z7659 u64 64) u128 128),Z1754,Z1754⟩,Z2762,Z3879⟩,⟨⟨Z688,(R (R Z5738 u29 29) u93 93),Z688,Z688⟩,(R u104 Z2081 104),(R u90 Z2990 90),(R Z4795 u84 84)⟩,⟨⟨Z1101,(R (R Z6628 u64 64) u128 128),Z1101,Z1101⟩,(R u107 (R u76 Z2277 76) 107),Z3357,(R (R (R (R Z5138 u29 29) u78 78) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5289 u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z7339 u16 16),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,(R u113 Z2556 113),Z3733⟩,⟨⟨(R u104 Z389 104),(R (R (R Z5657 u29 29) u91 91) u93 93),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1837,(R (R Z7814 u64 64) u128 128),Z1837,Z1837⟩,Z2790,(R (R Z4210 u29 29) u93 93)⟩,⟨⟨Z774,(R Z5754 u96 96),Z774,Z774⟩,(R u104 Z2097 104),(R (R Z3078 u28 28) u64 64),(R (R Z4852 u29 29) u93 93)⟩,⟨⟨Z1124,(R Z6917 u16 16),Z1124,Z1124⟩,(R u109 Z2327 109),Z3452,(R (R (R Z5154 u78 78) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5176 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1154 23),(R (R Z6981 u64 64) u128 128),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u45 (R u43 Z2393 43) 45),Z3553⟩,⟨⟨Z271,(R (R (R Z5369 u29 29) u84 84) u93 93),Z271,Z271⟩,⟨Z1578,(R (R Z7422 u64 64) u128 128),Z1578,Z1578⟩,(R Z2675 u124 124),Z3813⟩,⟨⟨(R Z484 u26 26),(R Z5691 u91 91),(R Z484 u26 26),(R Z484 u26 26)⟩,Z1943,Z2853,(R Z4558 u96 96)⟩,⟨⟨(R Z908 u26 26),(R Z5777 u96 96),(R Z908 u26 26),(R Z908 u26 26)⟩,Z2205,(R Z3205 u128 128),(R Z4898 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5215,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1207 23),(R (R Z7151 u64 64) u128 128),(R u23 Z1207 23),(R u23 Z1207 23)⟩,(R u113 Z2506 113),Z3633⟩,⟨⟨Z315,(R Z5389 u84 84),Z315,Z315⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z7574,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,Z2731,Z3861⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (R Z5720 u29 29) u93 93),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R Z2017 u40 40),(R u49 Z2902 49),(R Z4761 u78 78)⟩,⟨⟨(R Z1067 u29 29),(R Z5866 u124 124),(R Z1067 u29 29),(R Z1067 u29 29)⟩,Z2242,(R Z3262 u128 128),(R (R (R (R Z5077 u29 29) u78 78) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5266 u29 29) u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1243,(R Z7308 u16 16),Z1243,Z1243⟩,(R u49 Z2526 49),Z3683⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5476,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1771,(R (R Z7684 u64 64) u128 128),Z1771,Z1771⟩,Z2774,Z3883⟩,⟨⟨(R Z695 u16 16),(R (R Z5742 u29 29) u93 93),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u104 Z2085 104),Z2999,Z4809⟩,⟨⟨Z1105,(R Z6770 u16 16),Z1105,Z1105⟩,(R u45 Z2306 45),Z3375,(R (R (R Z5142 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5296,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 (R u90 Z1347 90) 92),(R Z7363 u16 16),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,(R u49 Z2579 49),Z3759⟩,⟨⟨Z393,(R (R (R Z5661 u29 29) u91 91) u93 93),Z393,Z393⟩,Z1853,(R u23 Z2797 23),Z4350⟩,⟨⟨(R u76 Z810 76),(R Z5760 u96 96),(R u76 Z810 76),(R u76 Z810 76)⟩,(R u45 (R u43 Z2103 43) 45),(R u45 Z3117 45),(R (R (R Z4856 u29 29) u93 93) u124 124)⟩,⟨⟨Z1129,(R Z6925 u16 16),Z1129,Z1129⟩,(R u45 Z2331 45),Z3458,(R Z5158 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5180 u78 78) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1159 23),(R (R Z7015 u64 64) u128 128),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u109 (R u107 Z2419 107) 109),Z3572⟩,⟨⟨Z277,(R (R Z5374 u84 84) u96 96),Z277,Z277⟩,⟨Z1582,(R (R Z7433 u64 64) u128 128),Z1582,Z1582⟩,(R (R Z2679 u84 84) u124 124),Z3823⟩,⟨⟨(R u76 Z500 76),(R Z5700 u91 91),(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1965 u40 40),(R (R Z2866 u40 40) u64 64),(R Z4575 u96 96)⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),(R (R Z5783 u96 96) u124 124),(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,(R u43 Z2216 43),Z3209,(R Z5058 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5248 u91 91) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1211 23),(R (R Z7172 u64 64) u128 128),(R u23 Z1211 23),(R u23 Z1211 23)⟩,(R u113 Z2510 113),Z3641⟩,⟨⟨Z331,(R (R Z5415 u84 84) u124 124),Z331,Z331⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7604 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2749,Z3866⟩,⟨⟨Z618,(R (R Z5727 u29 29) u93 93),Z618,Z618⟩,Z2022,Z2949,Z4769⟩,⟨⟨(R Z1093 u93 93),Z5994,(R Z1093 u93 93),(R Z1093 u93 93)⟩,(R u43 Z2247 43),Z3324,(R (R Z5084 u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5270 u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z7321 u16 16),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,(R u49 Z2532 49),Z3707⟩,⟨⟨Z381,Z5489,Z381,Z381⟩,⟨Z1779,(R (R Z7775 u64 64) u128 128),Z1779,Z1779⟩,Z2778,(R Z3979 u78 78)⟩,⟨⟨(R Z747 u16 16),(R (R Z5746 u29 29) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u104 Z2089 104),(R u107 Z3037 107),(R Z4841 u91 91)⟩,⟨⟨Z1109,Z6824,Z1109,Z1109⟩,(R u45 Z2310 45),Z3393,(R (R (R Z5146 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5308,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1382 u28 28),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u113 Z2605 113),Z3763⟩,⟨⟨(R u104 Z397 104),(R (R Z5665 u91 91) u96 96),(R u104 Z397 104),(R u104 Z397 104)⟩,(R Z1863 u40 40),Z2818,(R (R (R Z4514 u29 29) u93 93) u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5764 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 (R u107 Z2139 107) 109),(R u109 Z3139 109),(R Z4860 u96 96)⟩,⟨⟨Z1135,Z6934,Z1135,Z1135⟩,(R u45 Z2335 45),Z3464,(R Z5163 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5187 u78 78) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1164 23),(R (R Z7033 u64 64) u128 128),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R (R Z2457 u16 16) u40 40),Z3614⟩,⟨⟨Z296,(R (R Z5378 u84 84) u96 96),Z296,Z296⟩,⟨(R u23 Z1592 23),(R (R Z7467 u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u49 Z2687 49),Z3830⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R (R Z5709 u29 29) u93 93) u96 96),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,(R u104 Z1970 104),(R u104 Z2872 104),(R Z4587 u96 96)⟩,⟨⟨Z993,(R (R Z5787 u96 96) u124 124),Z993,Z993⟩,(R u43 Z2224 43),(R Z3234 u64 64),(R Z5064 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5258 u29 29) u93 93) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1215,(R (R Z7237 u64 64) u128 128),Z1215,Z1215⟩,(R u113 Z2516 113),Z3660⟩,⟨⟨(R Z349 u87 87),(R (R Z5455 u29 29) u93 93),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1731,(R (R Z7629 u64 64) u128 128),Z1731,Z1731⟩,Z2756,Z3875⟩,⟨⟨(R Z639 u29 29),(R (R Z5732 u29 29) u93 93),(R Z639 u29 29),(R Z639 u29 29)⟩,(R u104 Z2077 104),Z2978,Z4782⟩,⟨⟨Z1097,(R (R Z6598 u64 64) u128 128),Z1097,Z1097⟩,(R u107 Z2270 107),Z3328,(R Z5098 u78 78)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5276 u96 96),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z7328 u16 16),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,(R u113 Z2552 113),Z3713⟩,⟨⟨Z385,(R (R (R (R Z5653 u29 29) u91 91) u93 93) u96 96),Z385,Z385⟩,⟨(R u43 Z1789 43),(R (R Z7790 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2783,(R (R Z4008 u29 29) u93 93)⟩,⟨⟨Z758,(R (R (R Z5750 u29 29) u93 93) u124 124),Z758,Z758⟩,(R u104 Z2093 104),(R (R Z3074 u28 28) u64 64),(R Z4847 u91 91)⟩,⟨⟨Z1113,Z6888,Z1113,Z1113⟩,(R u109 Z2316 109),Z3417,(R (R Z5150 u78 78) u96 96)⟩⟩,⟨⟨⟨Z249,(R (R (R Z5316 u29 29) u84 84) u93 93),Z249,Z249⟩,⟨Z1519,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1519,Z1519⟩,Z2628,Z3773⟩,⟨⟨(R u1 Z414 1),(R (R Z5670 u91 91) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1879,Z2830,(R (R Z4528 u29 29) u93 93)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5768 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2175,Z3176,(R Z4866 u96 96)⟩,⟨⟨Z1142,(R (R Z6945 u64 64) u128 128),Z1142,Z1142⟩,(R u45 Z2339 45),Z3489,(R Z5167 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19593 ok19593)
