import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s35169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 855787294299766820) (lf 57349)) (node (lf 125906229436549) (lf 837756396002066448) (lf 125906229436549) (lf 125906229436549)) (node (lf 7181295691) (lf 927840484519837748) (lf 7181295691) (lf 7181295691)) (node (lf 7449976939) (lf 8781289767206029213708) (lf 7449976939) (lf 7449976939))) (node (node (lf 79791760533807327459983364) (lf 3178869) (lf 8707718987882426777656) (lf 79791760533807327459983364)) (node (lf 64325255864371) (lf 711652308303462424) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085556937) (lf 7822347340931912024140) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846315699) (lf 7674728317161321299980) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 878300893987373086) (lf 12013707411) (lf 12013707411)) (node (lf 3825541145) (lf 837756396002181150) (lf 3825541145) (lf 3825541145)) (node (lf 761939) (lf 14161510560) (lf 761939) (lf 761939)) (node (lf 139105067245757) (lf 103364831641620) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 119309428007049) (lf 1144021520219095098) (lf 119309428007049) (lf 119309428007049)) (node (lf 55530505183301) (lf 1008908577555300392) (lf 55530505183301) (lf 55530505183301)) (node (lf 9445746397715736690848) (lf 8559919828922833928200) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3408153) (lf 828760198708920370) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204363) (lf 3457359) (lf 1153049058962374692) (lf 1204363)) (node (lf 57728185999397) (lf 4295327760) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947084) (lf 927843783054721082) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429720636300764741676) (lf 1044923083876270092) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13624254603) (lf 3416479) (lf 1062957276816310340) (lf 13624254603)) (node (lf 134702859460787) (lf 954846689523761176) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762974726248130400632852) (lf 950352988990685192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706483601589) (lf 765699907113009166) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516071190675) (lf 1134996726899245086) (lf 99516071190675) (lf 99516071190675)) (node (lf 138001394393267) (lf 9371756724247253647390) (lf 138001394393267) (lf 138001394393267)) (node (lf 1728715) (lf 950360687853895722) (lf 1728715) (lf 1728715)) (node (lf 1720444884832075870) (lf 6789167512429386874900) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 12550627475) (lf 138546787147840) (lf 12550627475) (lf 12550627475)) (node (lf 8412634141899923931268) (lf 98960341893164) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1071944681372106760) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 127555966599272) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 8707664936990316838954) (lf 4630814725)) (node (lf 1351104630041640972) (lf 918836583665713168) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854109071898132620) (lf 9298113878533520130106) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958123) (lf 846767998806310924) (lf 1958123) (lf 1958123))) (node (node (lf 112159649513604) (lf 13086556176) (lf 1153035866970128452) (lf 112159649513604)) (node (lf 9002857885867424759956) (lf 8264979098121896673304) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 581655) (lf 950357387305697292) (lf 581655) (lf 581655)) (node (lf 206715971502168) (lf 8707601871202370748430) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 1677910023) (lf 109964249595948) (lf 1677910023) (lf 1677910023)) (node (lf 16912982202) (lf 7527172388865490616350) (lf 16912982202) (lf 16912982202)) (node (lf 761933) (lf 103366441721912) (lf 761933) (lf 761933)) (node (lf 141304291885280) (lf 9003074038853966594068) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 88521357582479) (lf 1144026468625399884) (lf 88521357582479) (lf 88521357582479)) (node (lf 8486430125394151096454) (lf 116553870213164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 7674647250169005228040) (lf 15906709733) (lf 15906709733)) (node (lf 3309867) (lf 1062977066146562152) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 8707691962986127622194) (lf 9597689991)) (node (lf 1071961176328683662) (lf 927853678659469328) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750412365) (lf 954876376337989696) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248919761) (lf 7674674273965792755724) (lf 17248919761) (lf 17248919761))) (node (node (lf 13892706439) (lf 878304192119652376) (lf 13892706439) (lf 13892706439)) (node (lf 3825639465) (lf 9371873814539030609944) (lf 3825639465) (lf 3825639465)) (node (lf 6510288981) (lf 950350790772703252) (lf 6510288981) (lf 6510288981)) (node (lf 16980599019) (lf 7674728318260832927758) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330573028832560971784) (lf 102265520652346) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140200551866527) (lf 9371954882630858309662) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826975) (lf 950373883738456132) (lf 1826975) (lf 1826975)) (node (lf 3293449) (lf 828753601639153702) (lf 3293449) (lf 3293449))) (node (node (lf 319523) (lf 1144037461594194016) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 1008922871206674476) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 7674728314962298044424) (lf 6912794663) (lf 6912794663)) (node (lf 3440955) (lf 6789167521225479897124) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548875) (lf 3457353) (lf 1071960076413943844) (lf 548875)) (node (lf 1026919682161262724) (lf 927828389891653648) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15772278987) (lf 1144013269854847028) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 6789068428839538032652) (lf 15906726059) (lf 15906726059))) (node (node (lf 83572078723204) (lf 3252619) (lf 8781587028970692018232) (lf 83572078723204)) (node (lf 31339638464533) (lf 8264852997332330070040) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229322191048) (lf 9371900864724097204300) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7852679253) (lf 8707800028486463782924) (lf 7852679253) (lf 7852679253))) (node (node (lf 1220629) (lf 89620801388574) (lf 1220629) (lf 1220629)) (node (lf 1515672) (lf 927828389891768350) (lf 1515672) (lf 1515672)) (node (lf 680011) (lf 129757338665068) (lf 680011) (lf 680011)) (node (lf 141304224522429) (lf 1062937482922655764) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 7969822186296669536392) (lf 112161125400640) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97926681079912863791333380) (lf 116553870213160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827459) (lf 8559928836122088685576) (lf 827459) (lf 827459)) (node (lf 3522841) (lf 1098976176351641650) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597587) (lf 3391829) (lf 6789167522324991524902) (lf 1597587)) (node (lf 10994520700901422022666) (lf 138546786959376) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 112713566560397) (lf 1144016568389730362) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484325) (lf 6125057699778824273932) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476885643) (lf 3539325) (lf 1071971073140834384) (lf 11476885643)) (node (lf 103916265447589) (lf 6862999526919656341528) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206549) (lf 828737104602660872) (lf 134705007206549) (lf 134705007206549)) (node (lf 134705544077493) (lf 855771899660582926) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108257235077) (lf 1144021518340046878) (lf 117108257235077) (lf 117108257235077)) (node (lf 102816351084699) (lf 7600896314765679738910) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 950373881993625642) (lf 1663131) (lf 1663131)) (node (lf 141304358985919) (lf 8707664924895688933396) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1279072873453092876) (lf 918844288233209928) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 5302198343) (lf 1135006070465789996) (lf 5302198343) (lf 5302198343)) (node (lf 8929278100447367282850) (lf 7674584199774221926408) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 17181409440) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 8707691958588081111082) (lf 13221568645)) (node (lf 1958059) (lf 1144016568389681168) (lf 1958059) (lf 1958059)) (node (lf 100949364644900102929465414) (lf 9372080998813587701818) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718415) (lf 6789167508031340363788) (lf 17114718415) (lf 17114718415))) (node (node (lf 13691363460) (lf 4496818192) (lf 8781713142954398154832) (lf 13691363460)) (node (lf 4228325427) (lf 918817891968090136) (lf 4228325427) (lf 4228325427)) (node (lf 1777863) (lf 882782498349154316) (lf 1777863) (lf 1777863)) (node (lf 206715166064696) (lf 8560036925811680657422) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 10268893331) (lf 123151745310764) (lf 10268893331) (lf 10268893331)) (node (lf 4362592315) (lf 9371846796239801221150) (lf 4362592315) (lf 4362592315)) (node (lf 16980386013) (lf 1062965522885083192) (lf 16980386013) (lf 16980386013)) (node (lf 3252619) (lf 828752502127525924) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627843104918) (lf 1144027568137027662) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874309) (lf 918844280247222316) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 8707691939896383438856) (lf 16443613413) (lf 16443613413)) (node (lf 3195187) (lf 1099008062188847212) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 1098981675117740082) (lf 13355835527)) (node (lf 7718002739) (lf 1144026463994478608) (lf 7718002739) (lf 7718002739)) (node (lf 53331750412305) (lf 1008922871206674496) (lf 53331750412305) (lf 53331750412305)) (node (lf 2105577) (lf 9002839847275296391180) (lf 2105577) (lf 2105577))) (node (node (lf 44531361898509) (lf 107212584779800) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362543129) (lf 9298167903037351002136) (lf 4362543129) (lf 4362543129)) (node (lf 6510288969) (lf 950367283447365652) (lf 6510288969) (lf 6510288969)) (node (lf 17114816699) (lf 8781587005880947834894) (lf 17114816699) (lf 17114816699))) (node (node (lf 88520954929289) (lf 900827140340645946) (lf 88520954929289) (lf 88520954929289)) (node (lf 175926223028280) (lf 4295327784) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348696) (lf 1062965524495695952) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293455) (lf 1098969579281874982) (lf 3293455) (lf 3293455))) (node (node (lf 1368227) (lf 1144052856904466556) (lf 1368227) (lf 1368227)) (node (lf 128107132035209) (lf 1144037459110920236) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 9002947931467330224136) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 8781415881189735350308) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1153029267752779812) (lf 1138821)) (node (lf 126455045701766) (lf 1144001175226662928) (lf 126455045701766) (lf 126455045701766)) (node (lf 59928820162635) (lf 7600977391653600460852) (lf 59928820162635) (lf 59928820162635)) (node (lf 15772246187) (lf 738678309214519308) (lf 15772246187) (lf 15772246187))) (node (node (lf 109961364447364) (lf 3449251) (lf 1153055657374416952) (lf 109961364447364)) (node (lf 11363716797751741530132) (lf 810731499300388888) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1745107) (lf 8265096221399022469198) (lf 1745107) (lf 1745107)) (node (lf 8389566517) (lf 8707908114877520871436) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677893637) (lf 927848736225869854) (lf 1677893637) (lf 1677893637)) (node (lf 11585104751532957909018) (lf 6862999530218191224862) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 614427) (lf 950352990869733412) (lf 614427) (lf 614427)) (node (lf 9445872513900345131228) (lf 6567779561946705330196) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 253979) (lf 116553870213155) (lf 253979) (lf 253979)) (node (lf 125907840344261) (lf 927851479636181032) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 7674512142180183867400) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 882806692772347960) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 936852087726800934) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 900818886352863248) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306155323533) (lf 7822338323837052616762) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 7010501415318493364236) (lf 1957999) (lf 1957999))) (node (node (lf 3020005387) (lf 3441023) (lf 1071986466303623276) (lf 3020005387)) (node (lf 134702591025317) (lf 7822230218754297856024) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 950373879711924232) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1103514964915290292) (lf 1098966279539032078) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954846693886673028) (lf 13086752808) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029082) (lf 9371783745845017919518) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321749) (lf 1071972721200316458) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099733975230) (lf 9002839851673342902292) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 156136825323532) (lf 1135017070347386952) (lf 156136825323532) (lf 156136825323532)) (node (lf 5302181895) (lf 918836583665713196) (lf 5302181895) (lf 5302181895)) (node (lf 7047258181) (lf 846767998537875464) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 1062957274937262148) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 1098981674580869162) (lf 11074183301)) (node (lf 1564815) (lf 116553870213136) (lf 1564815) (lf 1564815)) (node (lf 131405532717199) (lf 1008916274136809536) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114718439) (lf 8781415867995595816972) (lf 17114718439) (lf 17114718439))) (node (node (lf 43432789811215) (lf 113262784528400) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228276263) (lf 1134990677303099416) (lf 4228276263) (lf 4228276263)) (node (lf 2023635) (lf 1062972117002059788) (lf 2023635) (lf 2023635)) (node (lf 8389615723) (lf 8560054940210190172174) (lf 8389615723) (lf 8389615723))) (node (node (lf 10671546503) (lf 138546787147820) (lf 10671546503) (lf 10671546503)) (node (lf 8523358271) (lf 9371864810638310735902) (lf 8523358271) (lf 8523358271)) (node (lf 1135030266232471756) (lf 127557510332520) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3318163) (lf 936838893184614436) (lf 3318163) (lf 3318163))) (node (node (lf 123705863954585) (lf 1135023667417153620) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135754527527676485877828) (lf 1144024264971190316) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 936852085713534984) (lf 16443547813) (lf 16443547813)) (node (lf 3506485) (lf 140753864228980) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122313) (lf 3162479) (lf 882808893406216248) (lf 1122313)) (node (lf 837768498751226002) (lf 1008922871206674448) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53331750363153) (lf 1144037459110920256) (lf 53331750363153) (lf 53331750363153)) (node (lf 1990771) (lf 936852085981970444) (lf 1990771) (lf 1990771))) (node (node (lf 10035389073414974177288) (lf 954870333587488792) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 466969) (lf 837756396002148382) (lf 466969) (lf 466969)) (node (lf 5973286937) (lf 116009483894820) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 8781713106670514438158) (lf 2072701) (lf 2072701))) (node (node (lf 101715631349909) (lf 1008908577555300387) (lf 101715631349909) (lf 101715631349909)) (node (lf 1597507) (lf 116553870049320) (lf 1597507) (lf 1597507)) (node (lf 141302345474209) (lf 140753327775852) (lf 141302345474209) (lf 141302345474209)) (node (lf 3440913) (lf 103365502828586) (lf 3440913) (lf 3440913))) (node (node (lf 29140078370853) (lf 83567178874896) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560226109437932765320) (lf 7527109350565335220276) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274537) (lf 6051171644292049518604) (lf 7047274537) (lf 7047274537)) (node (lf 3547567) (lf 8707664933691781955620) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 9002947946860493013028) (lf 1138823)) (node (lf 31338833174537) (lf 112155286634512) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162573) (lf 9298167918430513791028) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478765) (lf 828750301762093068) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2885804043) (lf 3187075) (lf 1098982775300456510) (lf 2885804043)) (node (lf 101716973740181) (lf 954846689523728408) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 9371954912317672259668) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 720657313769357326) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3556941829) (lf 1008893184392323102) (lf 3556941829) (lf 3556941829)) (node (lf 105016045559979) (lf 7600869293167915466782) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810643) (lf 1062972118612672548) (lf 1810643) (lf 1810643)) (node (lf 9335178535360133824700) (lf 7674584206371291693076) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3959676955) (lf 123156241842240) (lf 3959676955) (lf 3959676955)) (node (lf 117111747289221) (lf 1144026463994478632) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 103364831543304) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 140749837697080) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3539287) (lf 8560226090190170095654) (lf 2483134469)) (node (lf 24741897609229) (lf 1135006070465789968) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629901) (lf 7822347331036307374138) (lf 130306960629901) (lf 130306960629901)) (node (lf 1648386740300103782) (lf 8781388846397831544844) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 5167521805) (lf 139651063988259) (lf 140753864458356) (lf 5167521805)) (node (lf 134702859460757) (lf 7379535382582227583000) (lf 134702859460757) (lf 134702859460757)) (node (lf 729111) (lf 950349690724188172) (lf 729111) (lf 729111)) (node (lf 17114783975) (lf 6789140487533087719438) (lf 17114783975) (lf 17114783975))) (node (node (lf 954862087250813060) (lf 139651063988264) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 139100906021045) (lf 954849988058808350) (lf 139100906021045) (lf 139100906021045)) (node (lf 6241820749) (lf 116011094655026) (lf 6241820749) (lf 6241820749)) (node (lf 17249067261) (lf 1098981673104474132) (lf 17249067261) (lf 17249067261))) (node (node (lf 10551960982613777399822) (lf 954875284275494988) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503794375) (lf 1144016568389681196) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 6789167505832317108232) (lf 7315693605) (lf 7315693605)) (node (lf 3162411) (lf 1062963872007028816) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3260771) (lf 8781587021274110623786) (lf 1105927)) (node (lf 12819193999) (lf 918844280247222288) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125265038) (lf 954875276826345536) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958121) (lf 8707664920497642422284) (lf 1958121) (lf 1958121))) (node (node (lf 10671480971) (lf 123158389325840) (lf 10671480971) (lf 10671480971)) (node (lf 1396146674166186006) (lf 9371846792941266337816) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1630359) (lf 950349690858405902) (lf 1630359) (lf 1630359)) (node (lf 8523833403) (lf 855787292823371790) (lf 8523833403) (lf 8523833403))) (node (node (lf 10330573011789929414664) (lf 98966985769012) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705567) (lf 8265096195010743402526) (lf 69823216705567) (lf 69823216705567)) (node (lf 778271) (lf 17181409363) (lf 778271) (lf 778271)) (node (lf 3514795) (lf 1098968479770247204) (lf 3514795) (lf 3514795))) (node (node (lf 15033704606) (lf 1135030262339436640) (lf 15033704606) (lf 15033704606)) (node (lf 99135754527527676485861384) (lf 1144026463994478636) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 140750105935880) (lf 7449944167) (lf 7449944167)) (node (lf 3424567) (lf 8560036937906308562980) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852274697) (lf 3342703) (lf 1071960077756121144) (lf 40133852274697)) (node (lf 1089973376418857106) (lf 1144037459110920208) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14027448525) (lf 9371864833728054919240) (lf 14027448525) (lf 14027448525)) (node (lf 16846332147) (lf 1098981672567603212) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 107212987236382) (lf 1204243) (lf 1204243)) (node (lf 3825639465) (lf 954849988058611742) (lf 3825639465) (lf 3825639465)) (node (lf 14564368537) (lf 122606956314666) (lf 14564368537) (lf 14564368537)) (node (lf 1711436586065690716) (lf 747685509006147604) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 119309428007061) (lf 1135009369000722467) (lf 119309428007061) (lf 119309428007061)) (node (lf 1630403) (lf 98960341893160) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005191888) (lf 6272523563778688778248) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3277077) (lf 1062942981286101034) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414894044227608610) (lf 1134990677302771728) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663051) (lf 9297996781644673400884) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 846754804666581004) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260741) (lf 8560118002699601379364) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3375433) (lf 936852087592583204) (lf 155653)) (node (lf 98967120789636) (lf 86865713807376) (lf 98967120789636) (lf 98967120789636)) (node (lf 13893214411) (lf 954862082686713908) (lf 13893214411) (lf 13893214411)) (node (lf 7315742795) (lf 1152999579327774732) (lf 7315742795) (lf 7315742795))) (node (node (lf 79791760605864921497911300) (lf 3277173) (lf 8781505964177399201848) (lf 79791760605864921497911300)) (node (lf 29140480991253) (lf 7379409281792660979736) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 9298086866831360507980) (lf 14027432137) (lf 14027432137)) (node (lf 9224480056519836713138) (lf 8560172032700990390284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 837759151492251678) (lf 12013723795) (lf 12013723795)) (node (lf 12416614552) (lf 86865713922078) (lf 12416614552) (lf 12416614552)) (node (lf 761931) (lf 14966816928) (lf 761931) (lf 761931)) (node (lf 139105067180221) (lf 882793497827508244) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6789122479188201341064) (lf 109962102112320) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 42336097181701) (lf 109955995140136) (lf 42336097181701) (lf 42336097181701)) (node (lf 843877) (lf 8707493781512778776584) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 103366039699506) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3539279) (lf 8781713118765142343716) (lf 1335435)) (node (lf 57727112224777) (lf 109955994976272) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939107644646129676) (lf 954865381221597242) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110016824868412175078228012) (lf 1062937482385784844) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10403045515) (lf 3441021) (lf 1098986073835339844) (lf 10403045515)) (node (lf 99517816152213) (lf 1008889885857513496) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307415701) (lf 950357387037261832) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461525) (lf 801728704132038670) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108257235091) (lf 1135014319085289502) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916399583387) (lf 837756396404949022) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056403) (lf 116011094589482) (lf 2056403) (lf 2056403)) (node (lf 1720444884831944766) (lf 846770198366470164) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 12550627467) (lf 138551552344128) (lf 12550627467) (lf 12550627467)) (node (lf 8412670170696942895236) (lf 900818886352863276) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 1098966279136378888) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 129754989854828) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 846777896424374314) (lf 9463472261)) (node (lf 1400999) (lf 954865381221548048) (lf 1400999) (lf 1400999)) (node (lf 8707854107422429315212) (lf 9371900854828492554298) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 7674593209172499939340) (lf 17114718439) (lf 17114718439))) (node (node (lf 112159649513604) (lf 13086588944) (lf 1153051260133146692) (lf 112159649513604)) (node (lf 9002839869819446395028) (lf 9297996766251510611992) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12617996333166321254422) (lf 950360685840629772) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 206715971502136) (lf 8781388847497343172622) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 204823) (lf 113262784528428) (lf 204823) (lf 204823)) (node (lf 138551150198964) (lf 7600959365160463040542) (lf 138551150198964) (lf 138551150198964)) (node (lf 1024093) (lf 116011094704184) (lf 1024093) (lf 1024093)) (node (lf 3162371) (lf 747687708834709540) (lf 3162371) (lf 3162371))) (node (node (lf 105014166282391) (lf 954876383787122766) (lf 105014166282391) (lf 105014166282391)) (node (lf 1646665) (lf 123151745286188) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 846777894142672904) (lf 16443580645) (lf 16443580645)) (node (lf 3326251) (lf 1099005863165591656) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 9002839868166017318962) (lf 10134560903)) (node (lf 1466419) (lf 954875276826345488) (lf 1466419) (lf 1466419)) (node (lf 44535523155985) (lf 1008919572671742016) (lf 44535523155985) (lf 44535523155985)) (node (lf 2105581) (lf 8560117989505461846028) (lf 2105581) (lf 2105581))) (node (node (lf 13892837519) (lf 83567178965016) (lf 13892837519) (lf 13892837519)) (node (lf 3825639449) (lf 8265096191712208519192) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 950352989795991572) (lf 5973385289) (lf 5973385289)) (node (lf 16980598971) (lf 8781532962685419290638) (lf 16980598971) (lf 16980598971))) (node (node (lf 88520954929301) (lf 102259078201402) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114325151) (lf 9372080983420424912926) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 1062965523690389572) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 103365234393126) (lf 3326217) (lf 3326217))) (node (node (lf 352291) (lf 1144037459110920259) (lf 352291) (lf 352291)) (node (lf 128107668906181) (lf 1135023662652096556) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 8560226073697495678984) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 846770199440212004) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3490121) (lf 1098981674178215972) (lf 548883)) (node (lf 1026919682161262724) (lf 954849988058529808) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893197963) (lf 7527172400960118521908) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 846758103201513484) (lf 16846282987) (lf 16846282987))) (node (node (lf 900803497552822404) (lf 3375481) (lf 8707908139066776682552) (lf 900803497552822404)) (node (lf 64325255864357) (lf 9297870665461944008728) (lf 64325255864357) (lf 64325255864357)) (node (lf 696403) (lf 9298167931624653324364) (lf 696403) (lf 696403)) (node (lf 68727329415253) (lf 8781587004781436207116) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1677893651) (lf 107212987432990) (lf 1677893651) (lf 1677893651)) (node (lf 12416614552) (lf 1008893184392396830) (lf 12416614552) (lf 12416614552)) (node (lf 1007699) (lf 134154579869812) (lf 1007699) (lf 1007699)) (node (lf 139104664527037) (lf 1071944682177413140) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7969822190145161576584) (lf 112155286855744) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97926681115941660810297348) (lf 123151745286184) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 8781289765007005958152) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 140749435043890) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 846777896155938854) (lf 7158066364012550996100)) (node (lf 10994736881380184383522) (lf 139646432804880) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130305886871693) (lf 7822320309438543102010) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 6567779557548658819084) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624500363) (lf 3359103) (lf 1098992670905106512) (lf 13624500363)) (node (lf 103916265447573) (lf 810731500105793560) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470204565) (lf 103363220496392) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980628) (lf 882793497424855054) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117110136316053) (lf 4295295011) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001260109995) (lf 7822257243650597011486) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056347) (lf 1044951123436044330) (lf 2056347) (lf 2056347)) (node (lf 141304358953151) (lf 9002812830075578630164) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 156136825372692) (lf 927851487487967304) (lf 156136825372692) (lf 156136825372692)) (node (lf 6912811079) (lf 1144013269854748716) (lf 6912811079) (lf 6912811079)) (node (lf 1876069) (lf 8560027915313891016712) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 1098982773421408318) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 855787294702420010) (lf 10000375941)) (node (lf 1564839) (lf 109955995140112) (lf 1564839) (lf 1564839)) (node (lf 100948774286038799349235726) (lf 918844280247222336) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2089199) (lf 846770197829599244) (lf 2089199) (lf 2089199))) (node (node (lf 1171471) (lf 13086752784) (lf 1153051260938453072) (lf 1171471)) (node (lf 3825623079) (lf 927825091357048856) (lf 3825623079) (lf 3825623079)) (node (lf 2023641) (lf 950367282910494732) (lf 2023641) (lf 2023641)) (node (lf 2056315) (lf 6789167509130851991566) (lf 2056315) (lf 2056315))) (node (node (lf 10671562903) (lf 123158389325868) (lf 10671562903) (lf 10671562903)) (node (lf 35738356244511) (lf 7822338308443889827870) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832804045) (lf 140749837066296) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 103365100175396) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843104910) (lf 1008922871206674467) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 44535120437257) (lf 954873077803057196) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 9002839845076273135624) (lf 15906676933) (lf 15906676933)) (node (lf 3227955) (lf 140753327358060) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 140750106279986) (lf 11208417415)) (node (lf 92487031319405306755432466) (lf 954876376337989648) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750395977) (lf 1135023662652096576) (lf 53331750395977) (lf 53331750395977)) (node (lf 1908945) (lf 1153022669072302092) (lf 1908945) (lf 1908945))) (node (node (lf 44531361898505) (lf 900827138058944536) (lf 44531361898505) (lf 44531361898505)) (node (lf 532537) (lf 9371954879332323426328) (lf 532537) (lf 532537)) (node (lf 794713) (lf 1062965520469164052) (lf 794713) (lf 794713)) (node (lf 16846315707) (lf 9002947934765865107470) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715631349911) (lf 918841538850160698) (lf 101715631349911) (lf 101715631349911)) (node (lf 21475369022) (lf 109955994976296) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401457348688) (lf 140751447679056) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326223) (lf 140748629737510) (lf 3326223) (lf 3326223))) (node (node (lf 1400995) (lf 83565836697616) (lf 1400995) (lf 1400995)) (node (lf 128107668906121) (lf 1144052852273938476) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 1153035862943596552) (lf 15503777959) (lf 15503777959)) (node (lf 3473729) (lf 6789203550022498926628) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 8560226089090658467876) (lf 1204357)) (node (lf 31338833174565) (lf 2953117712) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710733) (lf 9371864822732938641460) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 747685508469276684) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 3473785) (lf 936853188714823742) (lf 1138699)) (node (lf 11363716797751741415444) (lf 837753097467265048) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1728707) (lf 9371954909019137376334) (lf 1728707) (lf 1728707)) (node (lf 7852564565) (lf 1153049057351761932) (lf 7852564565) (lf 7852564565))) (node (node (lf 3556974613) (lf 954849988058570782) (lf 3556974613) (lf 3556974613)) (node (lf 11585104751532957843482) (lf 810734798640676894) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1007643) (lf 1004396186398179364) (lf 1007643) (lf 1007643)) (node (lf 9445872513900345131196) (lf 6789140490831622602772) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 221203) (lf 116559171977280) (lf 221203) (lf 221203)) (node (lf 112713432342661) (lf 954873077803057192) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 738678308946083848) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 1044936279357980728) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 1044938478783889446) (lf 2483101701)) (node (lf 12550758539) (lf 918833285130780688) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629957) (lf 8265060181606887161914) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324303) (lf 7231862344203410636812) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5167489035) (lf 3506559) (lf 1099008064067895404) (lf 5167489035)) (node (lf 134702591025301) (lf 8264952076524132401176) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 1004417075240370184) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298262528114529304756) (lf 6125057700878335901710) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087250813074) (lf 112163272884264) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9224227824150619963546) (lf 900806791725056030) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321741) (lf 1098994318964588586) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099197104318) (lf 1153022669609173012) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1302559) (lf 1144024269602144328) (lf 1302559) (lf 1302559)) (node (lf 6912794631) (lf 954865381221548076) (lf 6912794631) (lf 6912794631)) (node (lf 7047258149) (lf 7674593206973476683784) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 1071964474192019524) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 140750106214442) (lf 13221666949)) (node (lf 1958079) (lf 123151745286160) (lf 1958079) (lf 1958079)) (node (lf 8781650092566125297862) (lf 1135017065582231616) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718415) (lf 1153014972490792972) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961376916589078724614) (lf 116553869975568) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 4228276247) (lf 1143997876692058136) (lf 4228276247) (lf 4228276247)) (node (lf 1728663) (lf 1098994316951322636) (lf 1728663) (lf 1728663)) (node (lf 8389615675) (lf 8781415869095107444750) (lf 8389615675) (lf 8389615675))) (node (node (lf 1253401) (lf 138551552344108) (lf 1253401) (lf 1253401)) (node (lf 69823350956063) (lf 7822347315643144585246) (lf 69823350956063) (lf 69823350956063)) (node (lf 794719) (lf 129756533588076) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 1044925284241702948) (lf 3326211) (lf 3326211))) (node (node (lf 10805821592) (lf 1144030862041055267) (lf 10805821592) (lf 10805821592)) (node (lf 99135164195684672269221896) (lf 954875276826345516) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 1044938476770623496) (lf 15369543845) (lf 15369543845)) (node (lf 3522869) (lf 6272640672762163413028) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13745036271623) (lf 3244399) (lf 936852088934760504) (lf 13745036271623)) (node (lf 1089973376486105250) (lf 1135023662652096528) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 12396644407632502292552) (lf 1144052852273938496) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7852679219) (lf 1044938477039058956) (lf 7852679219) (lf 7852679219))) (node (node (lf 1225023080250851340) (lf 1008913529116033048) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35737953542185) (lf 86865713889310) (lf 35737953542185) (lf 35737953542185)) (node (lf 729113) (lf 90170691674148) (lf 729113) (lf 729113)) (node (lf 14020088513050675347548) (lf 9003083042754686468110) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 119307817394325) (lf 1008908582051905594) (lf 119307817394325) (lf 119307817394325)) (node (lf 565315) (lf 123151745122344) (lf 565315) (lf 565315)) (node (lf 123709622460577) (lf 140753864646772) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457297) (lf 882798996190953514) (lf 3457297) (lf 3457297))) (node (node (lf 55528894308389) (lf 918817891967762448) (lf 55528894308389) (lf 55528894308389)) (node (lf 8560262138234951729288) (lf 7600896326860307644468) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047258185) (lf 6124958620587021942796) (lf 7047258185) (lf 7047258185)) (node (lf 3178821) (lf 9002812838871671652388) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1153035864822644772) (lf 1204359)) (node (lf 57728185999399) (lf 116553870016528) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 9371954894725486215220) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 103364831576076) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9597722763) (lf 3219847) (lf 140750240579646) (lf 9597722763)) (node (lf 134702591025331) (lf 837753097467297816) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135043605) (lf 9372081013107238862932) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676543674628493180980) (lf 6051198666989325418510) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5704425477) (lf 1008895937332641822) (lf 5704425477) (lf 5704425477)) (node (lf 138001528627387) (lf 7822230222052832739358) (lf 138001528627387) (lf 138001528627387)) (node (lf 1810635) (lf 950352991003951142) (lf 1810635) (lf 1810635)) (node (lf 9445872510601273245884) (lf 8707601874500905631764) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10671579283) (lf 123158389325888) (lf 10671579283) (lf 10671579283)) (node (lf 125907840311429) (lf 1144027563506122792) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990887) (lf 936836692550746120) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 104466222415934) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 8781695105466144456742) (lf 4630618117)) (node (lf 59926403964965) (lf 1144013269854748688) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132676) (lf 8265069188806141919290) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648378493627318350) (lf 9002749775282748817420) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 42334217707533) (lf 107212584452112) (lf 1153035866567475262) (lf 42334217707533)) (node (lf 134702322458773) (lf 7527109335172172431384) (lf 134702322458773) (lf 134702322458773)) (node (lf 680007) (lf 1004392886252634124) (lf 680007) (lf 680007)) (node (lf 139654554599654) (lf 846766899428884494) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 1237015) (lf 10939269164) (lf 1237015) (lf 1237015)) (node (lf 12685099188) (lf 1008893184392560670) (lf 12685099188) (lf 12685099188)) (node (lf 8389369941) (lf 950367285460631602) (lf 8389369941) (lf 8389369941)) (node (lf 141304359002337) (lf 140750106034196) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10551960982613777367054) (lf 1008918479804039244) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13490512007) (lf 109955995140140) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 846770197561163784) (lf 7852564549) (lf 7852564549)) (node (lf 3195179) (lf 1071971071261786192) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 8781695107665167712298) (lf 1006706695)) (node (lf 16040419471) (lf 954873077803057168) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092016033906830) (lf 1008918473160097856) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248936145) (lf 1153019370537369612) (lf 17248936145) (lf 17248936145))) (node (node (lf 113810124955787) (lf 138551552344080) (lf 113810124955787) (lf 113810124955787)) (node (lf 1396149973103722518) (lf 7822338305145354944536) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 2023575) (lf 950352989393338382) (lf 2023575) (lf 2023575)) (node (lf 8255266875) (lf 936852086116188174) (lf 8255266875) (lf 8255266875))) (node (node (lf 10330573028832560988180) (lf 900818886352863267) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8523341855) (lf 9298113863140357341214) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 17181597884) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 140748495519780) (lf 3547567) (lf 3547567))) (node (node (lf 123156108132504) (lf 1135030259721961539) (lf 123156108132504) (lf 123156108132504)) (node (lf 128106595147973) (lf 1008919572671741996) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 7674701293364533772296) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 8781397866791225835556) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 1098981675520393272) (lf 40134926016521)) (node (lf 1482805) (lf 1144052852273938448) (lf 1482805) (lf 1482805)) (node (lf 123709085573321) (lf 9371900862525073948744) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662515) (lf 140750105968652) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 89620801224734) (lf 3422724115) (lf 3422724115)) (node (lf 3825639449) (lf 1008893184392364062) (lf 3825639449) (lf 3825639449)) (node (lf 15101272265) (lf 116010423418930) (lf 15101272265) (lf 15101272265)) (node (lf 1711436585663037532) (lf 765699907515662356) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 101715631349897) (lf 1135009369000796218) (lf 101715631349897) (lf 101715631349897)) (node (lf 1663171) (lf 918833285130780712) (lf 1663171) (lf 1663171)) (node (lf 8302034753247350751392) (lf 6789032397843495747592) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293461) (lf 1071950180540858410) (lf 3293461) (lf 3293461))) (node (node (lf 88255274378863047984037892) (lf 1143997876691730448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 9371783757939645825076) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 7674485122781442850828) (lf 15638257865) (lf 15638257865)) (node (lf 3293509) (lf 8707691955289546227748) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 548869) (lf 3408201) (lf 1044938478649671716) (lf 548869)) (node (lf 125356406513826) (lf 900806791724777488) (lf 125356406513826) (lf 125356406513826)) (node (lf 15772262603) (lf 1008905279020466228) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 720657313635139596) (lf 7315742763) (lf 7315742763))) (node (node (lf 110511187370119) (lf 3309941) (lf 1153025970560024632) (lf 110511187370119)) (node (lf 64324987412517) (lf 7526983234382605828120) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206733) (lf 8265096220299510841420) (lf 15101206733) (lf 15101206733)) (node (lf 2007157) (lf 1153029266142167052) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 878304192522305566) (lf 12013756563) (lf 12013756563)) (node (lf 1515700) (lf 900806791724892190) (lf 1515700) (lf 1515700)) (node (lf 1007709) (lf 122608298491966) (lf 1007709) (lf 1007709)) (node (lf 141304224719037) (lf 936836693356052500) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7969714099905612644488) (lf 109964249595968) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 46734412128261) (lf 112155286831144) (lf 46734412128261) (lf 46734412128261)) (node (lf 876645) (lf 1152998479547695112) (lf 876645) (lf 876645)) (node (lf 3473689) (lf 1044932980823097394) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1597579) (lf 3244369) (lf 9003074047650059616292) (lf 1597579)) (node (lf 57728185999369) (lf 116553870049296) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114897932) (lf 1008908577555349562) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980484331) (lf 1098966279404814348) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476787339) (lf 3473789) (lf 140750643232836) (lf 11476787339)) (node (lf 134702322573477) (lf 1134990677302935576) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206597) (lf 828737103797354504) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461493) (lf 828750301896310798) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136283283) (lf 1144001175226703902) (lf 117110136283283) (lf 117110136283283)) (node (lf 138001394393259) (lf 7379535385880762466334) (lf 138001394393259) (lf 138001394393259)) (node (lf 1728667) (lf 950363986388828202) (lf 1728667) (lf 1728667)) (node (lf 1720444884026638398) (lf 6789203541226405904404) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 837756402512576650) (lf 139648916504640) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8412670172895966150788) (lf 918833285130780716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 140748226887688) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 130854501482606) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 7231952432688632627242) (lf 10000343173)) (node (lf 1564843) (lf 1008908577555300368) (lf 1564843) (lf 1564843)) (node (lf 8707854109071898083468) (lf 9298167921729048674362) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911055) (lf 8707610877302113878028) (lf 16040911055) (lf 16040911055))) (node (node (lf 13691363466) (lf 4295254032) (lf 8707908152260916215888) (lf 13691363466)) (node (lf 9002857884217955877012) (lf 9371783742546483036184) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777875) (lf 103363488931852) (lf 1777875) (lf 1777875)) (node (lf 206715971371064) (lf 9002749776382260445198) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 253975) (lf 123151745122339) (lf 253975) (lf 253975)) (node (lf 16912982196) (lf 7822320294045380313118) (lf 16912982196) (lf 16912982196)) (node (lf 15101305045) (lf 950367285863284792) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 765702107344224292) (lf 3187075) (lf 3187075))) (node (node (lf 105014166282383) (lf 1008919579315667022) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729259987013) (lf 138546787123244) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 7674674271766769500168) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 140753058922600) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 855787295239290930) (lf 11208302727)) (node (lf 3959857203) (lf 1008918473160097808) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412361) (lf 1135020364117164096) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941713) (lf 8707691942095406694412) (lf 1941713) (lf 1941713))) (node (node (lf 927828394254614662) (lf 89620398735384) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 466997) (lf 9298113859841822457880) (lf 466997) (lf 466997)) (node (lf 729173) (lf 950360686377500692) (lf 729173) (lf 729173)) (node (lf 17114816755) (lf 8560226076996030562318) (lf 17114816755) (lf 17114816755))) (node (node (lf 84122774184073) (lf 107214866481210) (lf 84122774184073) (lf 84122774184073)) (node (lf 139650796044446) (lf 98959536521256) (lf 139650796044446) (lf 139650796044446)) (node (lf 12986944728738600517712) (lf 1098994320709419076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211535) (lf 882796797167697958) (lf 3211535) (lf 3211535))) (node (node (lf 417827) (lf 1144037463741677664) (lf 417827) (lf 417827)) (node (lf 119310502109321) (lf 1144030862041055276) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 8707800026287440527368) (lf 15638257863) (lf 15638257863)) (node (lf 3375425) (lf 7010528450110397169700) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539273) (lf 140750106165284) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1008893184392282128) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 7822320306140008218676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 7231790286609372577804) (lf 16040943819) (lf 16040943819))) (node (node (lf 109960357789828) (lf 3408249) (lf 1153049060304551992) (lf 109960357789828)) (node (lf 64325255864341) (lf 9371657641756916432920) (lf 64325255864341) (lf 64325255864341)) (node (lf 942163) (lf 9371954907919625748556) (lf 942163) (lf 942163)) (node (lf 8389566565) (lf 9002947933666353479692) (lf 8389566565) (lf 8389566565))) (node (node (lf 3556941843) (lf 900827138461597726) (lf 3556941843) (lf 3556941843)) (node (lf 1531963) (lf 1134993975837818910) (lf 1531963) (lf 1531963)) (node (lf 679963) (lf 134155385176180) (lf 679963) (lf 679963)) (node (lf 139104664395965) (lf 1098966279941685268) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 7969822190145161560200) (lf 112163272884288) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97926681115943859833552900) (lf 138546787123240) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 720657313366704136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 103366442352696) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3473749) (lf 8560118003799113007142) (lf 1089541)) (node (lf 10994736873683535806474) (lf 837768490630152208) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912724033677) (lf 8265042167208377647162) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484301) (lf 6789140486433576091660) (lf 16980484301) (lf 16980484301))) (node (node (lf 1155085) (lf 3383707) (lf 140751448539216) (lf 1155085)) (node (lf 134702859493557) (lf 7379508360984463310872) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002018649834406084) (lf 116011094310920) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980596) (lf 1044923084010487822) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117110136283269) (lf 10939269160) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010609527555859234970) (lf 8264979101420431556638) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956932425629850) (lf 1062965521945559082) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204578889919) (lf 846777894947979284) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 156136825372684) (lf 954873085252239432) (lf 156136825372684) (lf 156136825372684)) (node (lf 4899528711) (lf 102258876825644) (lf 4899528711) (lf 4899528711)) (node (lf 7315726437) (lf 8781388844198808289288) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 140750240350270) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 936852087995236394) (lf 11074117765)) (node (lf 1368207) (lf 112155286831120) (lf 1368207) (lf 1368207)) (node (lf 100949364644900102929465358) (lf 927851479636181056) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958095) (lf 7010528436916257636364) (lf 1958095) (lf 1958095))) (node (node (lf 43431850270731) (lf 109964249595920) (lf 9003083079038570184784) (lf 43431850270731)) (node (lf 4228325415) (lf 954846689523925016) (lf 4228325415) (lf 4228325415)) (node (lf 1777815) (lf 950373879980359692) (lf 1777815) (lf 1777815)) (node (lf 8523849851) (lf 846770197963816974) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268893319) (lf 138546786959395) (lf 10268893319) (lf 10268893319)) (node (lf 69823350956091) (lf 8265060166213724373022) (lf 69823350956091) (lf 69823350956091)) (node (lf 16980353237) (lf 116011631607876) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 855774099891798052) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627843072142) (lf 1008922871206674499) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259970569) (lf 1008916274136809516) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 1153022668803866632) (lf 15906676901) (lf 15906676901)) (node (lf 3277107) (lf 1099009161700474990) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 9003074055346641010738) (lf 13356032135)) (node (lf 102816485367955) (lf 1008919572671741968) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535388905489) (lf 1144030862041055296) (lf 44535388905489) (lf 44535388905489)) (node (lf 2105553) (lf 855787292689154060) (lf 2105553) (lf 2105553))) (node (node (lf 44531361882121) (lf 918841536568459288) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825541145) (lf 9372080980121890029592) (lf 3825541145) (lf 3825541145)) (node (lf 6510288921) (lf 140751649538068) (lf 6510288921) (lf 6510288921)) (node (lf 16846250171) (lf 8707908115977032499214) (lf 16846250171) (lf 16846250171))) (node (node (lf 101715094462601) (lf 927848738104918074) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028280) (lf 112155286667304) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457315920) (lf 140753058463827) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375377) (lf 801734202898137130) (lf 3375377) (lf 3375377))) (node (node (lf 1466531) (lf 810731499300257808) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443769540) (lf 837768491032854580) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 8781695088973470040072) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506497) (lf 846774597486788644) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 8707800041680603316260) (lf 1335429)) (node (lf 22542605918217) (lf 4295294992) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 8265096207105371308084) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 765699906978791436) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 3506553) (lf 1062953978281427006) (lf 1006739467)) (node (lf 103916265447603) (lf 83567179005976) (lf 103916265447603) (lf 103916265447603)) (node (lf 1990867) (lf 9372081009808703979598) (lf 1990867) (lf 1990867)) (node (lf 7852433461) (lf 1153051256375050252) (lf 7852433461) (lf 7852433461))) (node (node (lf 5704458261) (lf 954849988058832926) (lf 5704458261) (lf 5704458261)) (node (lf 11585104749883086422042) (lf 7379508364282998194206) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608356753915930) (lf 103365099544612) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513900345000124) (lf 846766899831537684) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 221195) (lf 116553870237760) (lf 221195) (lf 221195)) (node (lf 117111478853765) (lf 1144024264971190312) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 765699906710355976) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 1062950677867495480) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 1062952877293404198) (lf 4630585349)) (node (lf 15772115115) (lf 954862082686615568) (lf 15772115115) (lf 15772115115)) (node (lf 121509793800333) (lf 9298077849736501100602) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291535) (lf 7674584201973245181964) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1140957189) (lf 3539327) (lf 140753327587436) (lf 1140957189)) (node (lf 103915996881045) (lf 9371756720948718764056) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 950340894631034892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041811574325428) (lf 6272631653468280750094) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7822230218758660702340) (lf 113262784528424) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9224218816401005428890) (lf 918821190502973470) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389402717) (lf 140751649718314) (lf 8389402717) (lf 8389402717)) (node (lf 9445881518900173848766) (lf 936852086518841364) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10551960965571011592206) (lf 927853686511222860) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 98531217785703672605851654) (lf 1008908577555300396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 8560036922513145774088) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 1098986071956291652) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3195235) (lf 8707718980185845383210) (lf 13221798021)) (node (lf 1958031) (lf 138546787123216) (lf 1958031) (lf 1958031)) (node (lf 8191291231262545068174) (lf 1144024264971190336) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17248936173) (lf 6789203536828359393292) (lf 17248936173) (lf 17248936173))) (node (node (lf 9961593089371192508422) (lf 116553870237712) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3422871575) (lf 7527172385566955733016) (lf 3422871575) (lf 3422871575)) (node (lf 2023647) (lf 140746884276236) (lf 2023647) (lf 2023647)) (node (lf 8523833459) (lf 846777894545326094) (lf 8523833459) (lf 8523833459))) (node (node (lf 31337759285257) (lf 837768490630152227) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228341791) (lf 9298086841542593069086) (lf 4228341791) (lf 4228341791)) (node (lf 778319) (lf 130854501072979) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 1062939682751217700) (lf 3350935) (lf 3350935))) (node (node (lf 123156108132504) (lf 1144030862041055299) (lf 123156108132504) (lf 123156108132504)) (node (lf 99135754527523827993837576) (lf 1008918473160097836) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9003074085041038983332) (lf 1062952875280138248) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359031) (lf 846768000416923684) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 1044938479991849016) (lf 13745036271621)) (node (lf 1089970077883973778) (lf 1144030862041055248) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 114912858317001) (lf 7822338331533634011208) (lf 114912858317001) (lf 114912858317001)) (node (lf 13651140117478999998514) (lf 1062952875548573708) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 1225023080250851336) (lf 1135014318682636312) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 35737953542169) (lf 900806791724859422) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272277) (lf 122606553661476) (lf 15101272277) (lf 15101272277)) (node (lf 1711436586065756268) (lf 1153055654555844622) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 101715094446217) (lf 1008908577555374138) (lf 101715094446217) (lf 101715094446217)) (node (lf 581699) (lf 138546786959400) (lf 581699) (lf 581699)) (node (lf 141302345441441) (lf 720652915320127496) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522833) (lf 936842191719497770) (lf 3522833) (lf 3522833))) (node (node (lf 55528088969221) (lf 954846689523597328) (lf 55528088969221) (lf 55528088969221)) (node (lf 8560262142083443769480) (lf 7822257255745224917044) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047258153) (lf 6272532573176966791180) (lf 7047258153) (lf 7047258153)) (node (lf 3195205) (lf 846777896021721124) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3408207) (lf 8707908128071660404772) (lf 1335431)) (node (lf 57727112241161) (lf 123151745089552) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947140) (lf 900822184887844922) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590604) (lf 882793497290637324) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10403029131) (lf 3375485) (lf 936856487249707076) (lf 10403029131)) (node (lf 103915996995749) (lf 83567179038744) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726248130400632900) (lf 9372081019704308629600) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576213) (lf 8781316789903305113614) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704687637) (lf 1008893184392585246) (lf 5704687637) (lf 5704687637)) (node (lf 103916399648939) (lf 8264952079822667284510) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056413) (lf 116011094556710) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 9002749779680795328532) (lf 2089087) (lf 2089087))) (node (node (lf 10671579275) (lf 138546787123235) (lf 10671579275) (lf 10671579275)) (node (lf 8412670172896167502018) (lf 1144030862041055272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 1044923083607834632) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 107764757299268) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 1153049059096592422) (lf 2483200005)) (node (lf 59926403964941) (lf 102258876825616) (lf 59926403964941) (lf 59926403964941)) (node (lf 8117504253868195217548) (lf 9298086856935755857978) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718443) (lf 1153011673955860492) (lf 17114718443) (lf 17114718443))) (node (node (lf 5167751181) (lf 89620801110032) (lf 8781587035567761784900) (lf 5167751181)) (node (lf 6936804533563976614036) (lf 7600896311467144855576) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 679959) (lf 950352989259120652) (lf 679959) (lf 679959)) (node (lf 7852597337) (lf 7674584203072756809742) (lf 7852597337) (lf 7852597337))) (node (node (lf 1677910035) (lf 13086752812) (lf 1677910035) (lf 1677910035)) (node (lf 138551150198964) (lf 1134993975837982750) (lf 138551150198964) (lf 138551150198964)) (node (lf 761941) (lf 1044951123972915250) (lf 761941) (lf 761941)) (node (lf 17249067233) (lf 1153029266679037972) (lf 17249067233) (lf 17249067233))) (node (node (lf 86441664369572064459407374) (lf 1135019269370642508) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503843527) (lf 112155286831148) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 7674611221371986198536) (lf 7852564517) (lf 7852564517)) (node (lf 3244331) (lf 1098992669026058320) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 8781713122063677227050) (lf 2617319431)) (node (lf 16040386703) (lf 1008916274136809488) (lf 16040386703) (lf 16040386703)) (node (lf 1712209) (lf 1135019264605519936) (lf 1712209) (lf 1712209)) (node (lf 2105583) (lf 846777894411108364) (lf 2105583) (lf 2105583))) (node (node (lf 10671480967) (lf 139651063988240) (lf 10671480967) (lf 10671480967)) (node (lf 1515577) (lf 9298077831044803428376) (lf 1515577) (lf 1515577)) (node (lf 9076798002143725928598) (lf 116011094360078) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114833147) (lf 1062952875682791438) (lf 17114833147) (lf 17114833147))) (node (node (lf 84628054252196339615170568) (lf 927848737702264884) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12819325087) (lf 9371900839435329765406) (lf 12819325087) (lf 12819325087)) (node (lf 1827023) (lf 17181409375) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 765703206855852070) (lf 3178761) (lf 3178761))) (node (node (lf 15033704600) (lf 1135030264486920288) (lf 15033704600) (lf 15033704600)) (node (lf 128106595147913) (lf 1135020364117164076) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 8560145008904202862600) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 1153012775078117412) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40134926082057) (lf 3359091) (lf 140750106329144) (lf 40134926082057)) (node (lf 31339638579237) (lf 6641539518842936737816) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448521) (lf 9298167929425630068808) (lf 14027448521) (lf 14027448521)) (node (lf 16846348531) (lf 8707718963693170966540) (lf 16846348531) (lf 16846348531))) (node (node (lf 10134659219) (lf 107212987269150) (lf 10134659219) (lf 10134659219)) (node (lf 4362543145) (lf 1144001175226744862) (lf 4362543145) (lf 4362543145)) (node (lf 15101272217) (lf 101165807951928) (lf 15101272217) (lf 15101272217)) (node (lf 141304224768245) (lf 801728704534691860) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 119307817394313) (lf 1135014320964337722) (lf 119307817394313) (lf 119307817394313)) (node (lf 1613893) (lf 954862082686615592) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191840) (lf 846753704886501384) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326229) (lf 1098971778305130538) (lf 3326229) (lf 3326229))) (node (node (lf 88255274414891845003001860) (lf 86864371630096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7181279307) (lf 900818886352961588) (lf 7181279307) (lf 7181279307)) (node (lf 15638241481) (lf 8559928838321111941132) (lf 15638241481) (lf 15638241481)) (node (lf 3342661) (lf 9002839860469435924516) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3424585) (lf 1062952877159186468) (lf 90119)) (node (lf 125355399856260) (lf 918821190502694928) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758980235) (lf 1135006070465888308) (lf 13758980235) (lf 13758980235)) (node (lf 7449960491) (lf 6051198665889813790732) (lf 7449960491) (lf 7449960491))) (node (node (lf 110511187370117) (lf 3342709) (lf 1153029269094957112) (lf 110511187370117)) (node (lf 64324987412501) (lf 7822131139562495524888) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101206729) (lf 9298113888429124780108) (lf 15101206729) (lf 15101206729)) (node (lf 8389566579) (lf 8560226075896518934540) (lf 8389566579) (lf 8389566579))) (node (node (lf 7748434236364146507923) (lf 86865713848350) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416614552) (lf 918821190502809630) (lf 12416614552) (lf 12416614552)) (node (lf 761883) (lf 129756533358700) (lf 761883) (lf 761883)) (node (lf 141304224653501) (lf 1044923084413141012) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7969822190145161576596) (lf 112155286831139) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97926681115943860034904130) (lf 113254932676648) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942181) (lf 7674485120582419595272) (lf 942181) (lf 942181)) (node (lf 3490073) (lf 1062947379332612146) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3375445) (lf 1153052357497307172) (lf 1335443)) (node (lf 1400875) (lf 123151745122320) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 1135009369000771642) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 140748226920460) (lf 15906726093) (lf 15906726093))) (node (node (lf 13624270987) (lf 3506557) (lf 1062963873886077008) (lf 13624270987)) (node (lf 134702322573461) (lf 1143997876691894296) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330671253) (lf 950360685572194312) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664330421) (lf 103364831592462) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516071190661) (lf 1144001175226966046) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911276715) (lf 7527109338470707314718) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056395) (lf 950367284923760682) (lf 2056395) (lf 2056395)) (node (lf 141304358985975) (lf 846774596413046804) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 156132396138508) (lf 139651063988288) (lf 156132396138508) (lf 156132396138508)) (node (lf 1630279) (lf 1008905279020367916) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 846766899026231304) (lf 1597603) (lf 1597603)) (node (lf 3227941) (lf 134153036365940) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 8560118005998136262698) (lf 11074084997)) (node (lf 1400975) (lf 1135009369000722448) (lf 1400975) (lf 1400975)) (node (lf 61028331806735) (lf 9371954898024021098554) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958119) (lf 6567806579146423091212) (lf 1958119) (lf 1958119))) (node (node (lf 112159649513604) (lf 10939269136) (lf 8781695128555888640080) (lf 112159649513604)) (node (lf 9002857885867424645268) (lf 900803493190172696) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827033) (lf 116011094343692) (lf 1827033) (lf 1827033)) (node (lf 1693417238545760312) (lf 7674593210272011567118) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 188423) (lf 123156241842220) (lf 188423) (lf 188423)) (node (lf 1564735) (lf 8265042151815214858270) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1044951124375568440) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 801730904363253796) (lf 3227907) (lf 3227907))) (node (node (lf 8191075032088930599054) (lf 1135020368882270286) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259986953) (lf 139646432968748) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 8560117987306438590472) (lf 15638241445) (lf 15638241445)) (node (lf 3162419) (lf 1071986464424575084) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355786375) (lf 3178861) (lf 936852088532107314) (lf 13355786375)) (node (lf 3557187603) (lf 1135019264605519888) (lf 3557187603) (lf 3557187603)) (node (lf 44535523123217) (lf 1144027563506122816) (lf 44535523123217) (lf 44535523123217)) (node (lf 17248886993) (lf 8781478918390379118604) (lf 17248886993) (lf 17248886993))) (node (node (lf 9346855575561) (lf 83567380529176) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543145) (lf 9371900836136794882072) (lf 4362543145) (lf 4362543145)) (node (lf 5973385241) (lf 116011094409236) (lf 5973385241) (lf 5973385241)) (node (lf 17114816747) (lf 8707800029585975410702) (lf 17114816747) (lf 17114816747))) (node (node (lf 101715094462613) (lf 900822184887795747) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926223028280) (lf 102258474057768) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 140751649931332) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244303) (lf 1062940782262845478) (lf 3244303) (lf 3244303))) (node (node (lf 1351843) (lf 1144052852273938467) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 1135030259721961516) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 8781587002582412951560) (lf 15638257831) (lf 15638257831)) (node (lf 3408193) (lf 7674611236765148987428) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 8707718976887310499876) (lf 1106053)) (node (lf 10847144904496058220550) (lf 1134993975837704208) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679437) (lf 9371846808334429126708) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 1153002877862707212) (lf 16846250155) (lf 16846250155))) (node (node (lf 109961364447366) (lf 3424633) (lf 9003074058645175894072) (lf 109961364447366)) (node (lf 64324987297813) (lf 83565836828696) (lf 64324987297813) (lf 64324987297813)) (node (lf 679955) (lf 9372081008709192351820) (lf 679955) (lf 679955)) (node (lf 8389566549) (lf 1153035863212032012) (lf 8389566549) (lf 8389566549))) (node (node (lf 5704425491) (lf 918841536971112478) (lf 5704425491) (lf 5704425491)) (node (lf 34638576115755) (lf 1144001175226777630) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 17181696160) (lf 1007691) (lf 1007691)) (node (lf 139104127525053) (lf 140748226986004) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1269787) (lf 113262784528448) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 139646432968744) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 846758102933078024) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 855785095008075832) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3490133) (lf 855787294433984550) (lf 872488965)) (node (lf 90068884532266470469812234) (lf 98960341893136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121510062301325) (lf 9298059835337991585850) (lf 121510062301325) (lf 121510062301325)) (node (lf 1135037413930598604) (lf 846766899294666764) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1140957195) (lf 3408255) (lf 140753059151976) (lf 1140957195)) (node (lf 101716973625493) (lf 7527082313574408159256) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 855758701561626632) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513849524) (lf 1062937482520002574) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 810731505810817156) (lf 4496818216) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150620029098) (lf 9297996769550045495326) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 1062972119015325738) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106334) (lf 8707691946493453205524) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1279072873453092876) (lf 1008916280780783688) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 6912860231) (lf 900822184887795756) (lf 6912860231) (lf 6912860231)) (node (lf 7852597349) (lf 1153011673687425032) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 1044942876427747396) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 1062952877561839658) (lf 13221601413)) (node (lf 1958055) (lf 113254932676624) (lf 1958055) (lf 1958055)) (node (lf 100949364644900102929432590) (lf 954873077803057216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718443) (lf 7674611223571009454092) (lf 17114718443) (lf 17114718443))) (node (node (lf 43431850270727) (lf 112163272884240) (lf 8781713156148537688168) (lf 43431850270727)) (node (lf 4228325399) (lf 1008889885857677336) (lf 4228325399) (lf 4228325399)) (node (lf 1728711) (lf 1062965519932293132) (lf 1728711) (lf 1728711)) (node (lf 8389615731) (lf 7674611224670521081870) (lf 8389615731) (lf 8389615731))) (node (node (lf 10671546515) (lf 138549404860460) (lf 10671546515) (lf 10671546515)) (node (lf 4362592287) (lf 9298077834343338311710) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 114361826435152) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 882795697656070180) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140077751713934) (lf 1008922877850550356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874249) (lf 1135017065582231596) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 882808890184990728) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 140753461575790) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 855787295641944120) (lf 7305658333200028598407)) (node (lf 133603213615283) (lf 1135020364117164048) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750395921) (lf 1135030259721961536) (lf 53331750395921) (lf 53331750395921)) (node (lf 1153052362330144976) (lf 882808890453426188) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1224988445433233416) (lf 927848735823216664) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 466985) (lf 86864371712030) (lf 466985) (lf 466985)) (node (lf 729161) (lf 90170691575844) (lf 729161) (lf 729161)) (node (lf 9372081034555501134010) (lf 8781695092272004923406) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 88520954912905) (lf 954870335869190202) (lf 88520954912905) (lf 88520954912905)) (node (lf 21475369016) (lf 113254932512808) (lf 21475369016) (lf 21475369016)) (node (lf 123709890896033) (lf 1099008065611399276) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408145) (lf 828755800662409258) (lf 3408145) (lf 3408145))) (node (node (lf 1351717) (lf 837753097467133968) (lf 1351717) (lf 1351717)) (node (lf 7969930299079227113608) (lf 7379535397975390371892) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 1153049057083326472) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 7674647265562168016932) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 8781587017975575740452) (lf 1597573)) (node (lf 57727112241189) (lf 109955994943504) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 9371900851529957670964) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478797) (lf 801728703997820940) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2885787659) (lf 3539321) (lf 1071961177536184382) (lf 2885787659)) (node (lf 101716973740197) (lf 900803493189976088) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728659) (lf 9298167936022699835476) (lf 1728659) (lf 1728659)) (node (lf 68727329300565) (lf 1153055654421626892) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 46732801155093) (lf 954870333990141982) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559987) (lf 7527082316872943042590) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827037) (lf 116011094540324) (lf 1827037) (lf 1827037)) (node (lf 9445872513899808129212) (lf 7231862348601457147924) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 483355) (lf 116561319460928) (lf 483355) (lf 483355)) (node (lf 125908377247941) (lf 954875276826345512) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 828750301493657608) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 1098979474886524984) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 140750106181670) (lf 1409392645)) (node (lf 1053944578863022218) (lf 1008905279020367888) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886822541) (lf 9371864826031473524794) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584176538450182222) (lf 8560027917512914272268) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 3020038157) (lf 13086752803) (lf 140753461805166) (lf 3020038157)) (node (lf 134702859460773) (lf 837753097870065688) (lf 134702859460773) (lf 134702859460773)) (node (lf 729159) (lf 87970326142988) (lf 729159) (lf 729159)) (node (lf 17114783987) (lf 6567779558648170446862) (lf 17114783987) (lf 17114783987))) (node (node (lf 954862087049461892) (lf 123158389325864) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227823600260169882) (lf 927828389891932190) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794717) (lf 103366039068722) (lf 794717) (lf 794717)) (node (lf 9408965512754617893054) (lf 1062952876085444628) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399830) (lf 954875282128011340) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893181639) (lf 1135009369000722476) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 8781397851398063046664) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 140750643003460) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7231862348606289805445) (lf 3228003) (lf 8560226092389193351210) (lf 7231862348606289805445)) (node (lf 11476983951) (lf 139646432968720) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125297806) (lf 927853678659469376) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958125) (lf 846774595876175884) (lf 1958125) (lf 1958125))) (node (node (lf 9961593097067773902854) (lf 123156241842192) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1396149973103820822) (lf 7822320290746845429784) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 2023623) (lf 140751649472524) (lf 2023623) (lf 2023623)) (node (lf 8523833451) (lf 1153022669206519822) (lf 8523833451) (lf 8523833451))) (node (node (lf 10330428896601853558792) (lf 837768497676632116) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8523341883) (lf 9371873817837565493278) (lf 8523341883) (lf 8523341883)) (node (lf 1040479) (lf 134154580099188) (lf 1040479) (lf 1040479)) (node (lf 3482023) (lf 1071946882005975076) (lf 3482023) (lf 3482023))) (node (node (lf 123156108132504) (lf 1144030866671910996) (lf 123156108132504) (lf 123156108132504)) (node (lf 99135754527527676485877768) (lf 1135019264605519916) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 1098981672299167752) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 7674593222366639472676) (lf 3408183) (lf 3408183)))) (node (node (node (lf 22541666230281) (lf 3309935) (lf 1062952878501363768) (lf 22541666230281)) (node (lf 8929061900174174208146) (lf 1135030259721961488) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573325) (lf 9298077857433082495048) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577896691) (lf 1071960074803331084) (lf 16577896691) (lf 16577896691))) (node (node (lf 1225023080250834952) (lf 1144021517937393688) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362543157) (lf 927828389891735582) (lf 4362543157) (lf 4362543157)) (node (lf 14564368585) (lf 116009886548010) (lf 14564368585) (lf 14564368585)) (node (lf 1711436586065756252) (lf 738678309751390228) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 119307280490633) (lf 1008913531397734458) (lf 119307280490633) (lf 119307280490633)) (node (lf 1614019) (lf 139646432804904) (lf 1614019) (lf 1614019)) (node (lf 141302345375905) (lf 6051162634893771505672) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178773) (lf 1044928582776586282) (lf 3178773) (lf 3178773))) (node (node (lf 88253503491431971867082756) (lf 1008889885857349648) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560262142083443753096) (lf 8264979113515059462196) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047028777) (lf 6789041407241773760524) (lf 7047028777) (lf 7047028777)) (node (lf 3227973) (lf 7674674287159932289060) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3440975) (lf 8781695104366632828964) (lf 1597575)) (node (lf 31338833158153) (lf 102258474057744) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344237589254090412032012) (lf 918836583665762362) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788191944845590572) (lf 936836692819181580) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476770955) (lf 3391869) (lf 1044942878306795588) (lf 11476770955)) (node (lf 103915996995733) (lf 900803493190008856) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762089264516544363790356) (lf 630578720192692232) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576181) (lf 738678309348737038) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83418980840614172431630340) (lf 1008913529518686238) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916399648923) (lf 9297969747952281223198) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810587) (lf 950357389318963242) (lf 1810587) (lf 1810587)) (node (lf 69827243663423) (lf 1153011674492731412) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 12550660251) (lf 138549404860480) (lf 12550660251) (lf 12550660251)) (node (lf 7822338331541218279556) (lf 1135030259721961512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 1062937482117349384) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 114361827065936) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 846774597889441834) (lf 4630683653)) (node (lf 59926403915789) (lf 900822184887795728) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 8265096210403906191418) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943823) (lf 6789149493632830849036) (lf 16040943823) (lf 16040943823))) (node (node (lf 9463480452) (lf 107212987154448) (lf 9002947964452679057476) (lf 9463480452)) (node (lf 9002857885867424759972) (lf 7822257240352062128152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778263) (lf 1004396184787566604) (lf 778263) (lf 778263)) (node (lf 7852597305) (lf 8560027918612425900046) (lf 7852597305) (lf 7852597305))) (node (node (lf 2080579607) (lf 109962102112300) (lf 2080579607) (lf 2080579607)) (node (lf 138551150198964) (lf 1144001175226941470) (lf 138551150198964) (lf 138551150198964)) (node (lf 8389369933) (lf 1062965522482430002) (lf 8389369933) (lf 8389369933)) (node (lf 17249050849) (lf 8707800032884510294036) (lf 17249050849) (lf 17249050849))) (node (node (lf 88521357615247) (lf 1144026466477916236) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893165191) (lf 113254932676652) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 846774595607740424) (lf 6778560549) (lf 6778560549)) (node (lf 3260715) (lf 140751448309840) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 846777896961245234) (lf 2617368583)) (node (lf 16040583311) (lf 1135017065582231568) (lf 16040583311) (lf 16040583311)) (node (lf 44535523156041) (lf 1144026463994478656) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941737) (lf 7231952416195958210572) (lf 1941737) (lf 1941737))) (node (node (lf 113810124955783) (lf 878288798956634136) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362543157) (lf 9371864807339775852568) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 116009215361044) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 140750105985038) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330573028832560988168) (lf 102258876825635) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114325179) (lf 9298167906335885885470) (lf 17114325179) (lf 17114325179)) (node (lf 2089183) (lf 140750239719486) (lf 2089183) (lf 2089183)) (node (lf 3211529) (lf 801732003874881574) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 1144037459110920227) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 1144027563506122796) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 1153025967338799112) (lf 7449927719) (lf 7449927719)) (node (lf 3391803) (lf 6567806592340562624548) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79790579942186610048679940) (lf 3424627) (lf 8560145035292481929272) (lf 79790579942186610048679940)) (node (lf 31339638579221) (lf 6862900447727854010392) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101206735) (lf 9371954905720602493000) (lf 15101206735) (lf 15101206735)) (node (lf 16577880243) (lf 1153025967607234572) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 810737553727979550) (lf 10403094675) (lf 10403094675)) (node (lf 4362543129) (lf 810734797835304990) (lf 4362543129) (lf 4362543129)) (node (lf 14564270233) (lf 12617777235) (lf 14564270233) (lf 14564270233)) (node (lf 141304224768189) (lf 828750302298963988) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 119309428072601) (lf 1144016568389681187) (lf 119309428072601) (lf 119309428072601)) (node (lf 46734412161093) (lf 102258876825640) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005126304) (lf 7674476113383164837896) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375385) (lf 140748898172970) (lf 3375385) (lf 3375385))) (node (node (lf 88255274414894044026257412) (lf 810734797835190288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5167996939) (lf 918833285130879028) (lf 5167996939) (lf 5167996939)) (node (lf 128108541542600) (lf 8707502790911056789516) (lf 128108541542600) (lf 128108541542600)) (node (lf 3227975) (lf 1153022670682914852) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p35169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5e46e281df1b220b1c01e831d03fe36f43d188990f7208a41758b68845305e46e2822f1b52077c1098db3049a361c04c8228a33b221c1508dd0910f05e46e281ed045e36a4443917397420b9c5b2488785120a2c6c888871bd1456e1178da903be456c8b98dbca31708bc6d481df05420a7c6f48d910b7a00f40fe51479ba2451c6f28deb22bb1c1c1a05147a28e08bc6d482a702f237140ef82131b6609346c3915d048636f43028099045a1ef444487a7229636448c4c29f067545761178da9047645728a3d147045e36a42dc82a71bb605e46e281df03f21e8c44c87b922b636f430282cd1b6609348bed0d31b0d456e0bc82991b89451e1178da902f2371411d82991b790a9e0bc8dc5045e36a4144828b1b2237a40f682a68f77173c35645858c0e434a2c1c05f03be161410785830b1607e48cd90d28b0b077c3d787b11132226c3d187bb03f2161486946238992132c3ab42a782020a9c31150d3813208b26cdc54509610a66121824522b636ca0bcd17d045e36a48a98de502f208ec8a34179845e36a48c591971bd216f48be830d02f235fc01c8dd1052a0c746de9189051e36446cd830282f3462c8be81ed045e36a46588cb302f200b4020803d1bc2364414c90d30d02374414c831f068a04dc2a691998a5a43548cf4179a316465c6f481ed045e36a46588cb32332467413d828f04ea37446c88681009604dc097834502f2153429690d5095a467e21480c6a33b08bc6d4918b232e37a42de917d03be07fc8a387a311321ee48a98de5045e36a48be830d03be45428ccd19922f9466e8aa87a2a3330c7c6e8519783da0a6c33d8274a32b210c3fd5193845e36a411c9146a32345843d1518f8f4622643dc822f1b52077c129916f045510ae21584390a5946361dc83f4a31745f41368304a31308bc6d481df03fe1e8c44c87b9045608a430380991bce09546c3518782e20c2a8c2c4290a5945f68be833b1ba1460e1dd802aa3030dcc24d838aa2ff07b486943a58b9208bc6d4802d008200f401c8de11b2235fc1bb84ab074945f614a8dd0a2e3379c2ef860722e1001e3dc87af045608a42c58007041d45ee27b84dca2f309ec182406d80da08428bbc0530c19221e33d90d28eab1d544435175834606840155173812e1814116517183c61ebc3dc820f000e08b23a4c7bd0e9244fa8b7c6071bcd1d0e3a1800ca2db0684198516b911221aa1d2c437074945a61b985bb09360e323e3c2d11b65082e0f38051056a082a219c4f70961109e21984270a591e2644c87c68eb71d6c3c448858a4e11023a8c7511109459e3e588890f79219e30085d90c3e1634433889910a51c4e389851d0e3545961bb83a4910721d4441474d81f61fe43a6877905e2047a8b1c1e7009a080a3a2c60503c6025c20d862110ce1d143dc822c90df1d54437516191321eba8afc1e700aa174c104515790ce18823a4c7490f6521762c6875510b9366e0b88d9aa28f451c6de51518c0a08aa8a1c1e70cf61744105801304e90d0e44d87ba845f450c8a88343229e37840f38205045e080a1a1c3431b8a0b248ab8dc0a2bb090c6de515b859a376a3e6c74d0f99454e3318deaa28736cc1a18dc522a637041668ddb1ba2079c14e9142a2b30ddc02a85d307411dee1bb80550ba60e8a3a8c7510ef5455e14e8dd0a2ab22643dc515386860b2c6e247c98f62226c3e451518496376a222c54d068910fe222851b087d188e33d82768687079c8a78de122a608bc8a88204845f01446c8804d1afe00b4009837303ce164c2d585c70b9a17441008de31bca37a420d849b071a1fcc3fb87450e921ee4429886b22aa36f40f18605012e08f41178623061a1bc41a18dd0a2ab09241218de71b6618042ec81e10b1a19cc13a8dc0a2a7079c1019151855237428a7c1e700aa174c103514d91121e9a8a5c5b9007a07fa8a4c611015608da8a3c31d1ba145163a488570b19450e18b827104e6004c2c9820aa283151427a857aa27f078c02f820ea27b22b43cb513b8b961c4289cc4c30f36224441b513780ba17741075135815614b2899c6c922630db43acc88f11221fa23abc55b0aea15cc397852708a5057644988950eae1d64404878707ae13040ae512f90f62022896c01f001e173c1d1512b8ab611dc2018454a25315748814fd383c2077c0f18fd2a24f027c05f512587c60f6c26e467d89ba14b433e85a90dce1aea891c6ed0dd616a2890d0eb039e0fde0ce802a87e30fdc26483f08c1b0ddc25585cf0749182e306860b0a59447e27f8188a23b13fc0c5511b908e44664508828a22f14f424f91158352444e415911191221e3a887c5370352159c886c78d22172284423510987f6107a25fc4bf0e45441e2ae83b7080611d422a51058ab611ec881c3b708b144063748732a1ff156c24085470af143f63718718a1f7100c21d50f986ba2ada87bc15f21eb1e5c456877ea1e715640cc86d9037243c639190ef8f3e213c459432f832e0c420c6c6110a59060e0c684cd03050cb6197852b065943b62ec86070c7543ae0a7819b039d43a617b8368a1cf15640c890dea1cb067c0e450e384ca0b5a148c2650521438627982f10d89437e1a790daa1bb154c27085310ad1436e0a281b6a1b314cc237841ea1af14cc2a9846f0acb13b42b250d5813a028429650d3820209d2868c1df03f5) (ReplayFast.packedGroup 6 0x2dc290ac1130355484e1ab8722a42318943708710a347171c10242a7854e468a907c2a7115543be36690ef21b5483627484710acd482e2a684b0a41322b4455916ea40f038c0e752058a6e456a901c5eb15dd48062488d9aa3ff456c09f8851036e1e863f887a0a3fb1e6c16b87d991221f628fdc53709da456c8fcc15b23ef21248fac8910f0547ce45691a2a1df43bc8ae51f18d9a479a8f7c6d923cd47b62a486e30e2947ae261877f115a20ca8f4c5d7036d479e1a89151a2a245ba215c42b115547962b091e4a38b0d448e251e586ba43928e2c5570a6e47128f1c56123c30d7414c51df8c92114a8d3c567234e1e5a8eec6e70dca16a28edc04b025e476601080c6a3af22b43cb90e6a3ab157c37483610e6d474e248854b0961474624884b0a39f0e3c25651cd828a37928e5c49109594726427884ca38f040413851c589da470e8ce8568a383050c0ad51bf832e06aa8dec1ab23771d243c043db832204fc1ed81b6a37343d40ad51b7868e0daa048c55f06c6192c39a408f811e003c04851b582e241f28d9c26520d546c6325872ea35f04543fdc48b0ff546b636986f6a0cb099483246438c7a190c2d451ab8aa6437442288ad0f2e436a8d4c5572349469e4568844a347155c8d151a58ad2211445691a391561c8a8d0c265065d32ce273848b1965467e86e919d86d2466e426884f0fd9464e422918f915a22aa8c5c8ad115645728c4c0e70351461e371917d8a9e18b438b51718d9a45be2ab83510e4535fe08e8d7ea2bb155c1ad87229b7b36f43c9515b89da15a28a9c72322a322ac8a3c8ad0fca0da28a0c1990da644962ac814504ca0d5418887df11421e640db510b86a2221a6f5c3b707e937a6450889e9bcb15641a58199036d376e451882b0941371642390dc9b8320bc6dec84f114e1bda6d9c0b900f235d26c8c8291b0f2284402482b912220aa6bfc53d09161384250911b21b932ce250815b196320a44508780910f155c36683e3113e2284457872290af21142b447fb894220ac448878f03551f1e37b85690f73442c44f47b38a261bda3d7c6850ded1e9e3f690df0f3f213c3cf474991421e3233ec6c50c1b213442788948bd70d3c87385d786d2160e3cb842b915a1f921f1c6cd0ded0f6e0d583a58f2e0a9e456878a8533052c872425f8ab64502114c19d039107ee2a5838f095d07de17f84f302bd03262f585e909b901b60f485eb00d9002e44a884f0f0d001e1559186800b171489285fe800707ac15340018002376c0648dc100060c3c0fd8dbc800703246e081f71bd219cc1178da90b7a0a140ef82291b7a00146d9824f049a097c6f38d87013208c43de88890f4e1f2c42b826b0006002c0ff858d0476176400341f7845e36a40fb85b90b66001e0038de484bf090c127916f1b7908a60648dc10002376c0fdc2430f8d07e60ef830f047645420fbcdeb03ee19a46f141f7a2a637940fc8dc51ba21c140fb41f98002376c0648dc1045e36a40ef827d053208846de830f047645448cd81f883ef0ab41a241f584f60d120f9c8730c71059e13d86ac800b00046ed80c905a23702000c22f1b5200041228dbd000a08ec6f2824b1b66085c003c65f1bc5001600288890f7a451a002c001019237041178da903be1e9c42b80070496094c6d98de70426181c2ef8dc5000a37a40b383051bca09ec1d281fe800b077c1428673000a07fa0b3c22f1b52077c182827b0566452c6c840078f961d1c00080c91b8208bc6d481df0b0e16e42de81f31bca37a40038d9101f609ac1868dd10e1600041178da9049636cc19e8213055a3712003c22f1b5216f46f485b91bca16fc6f0800103ea16240ef80530956183421b8d7f012e092c1288db31b0e084c02f8dc5001a0acc07c8136800308a40648dc1045e36a41228dbd04be379411d81f704f60a0c142827d1b2237a46e28265045e36a411d85b903be32c46599151000e1ef444c88890f461ecc0fd802d0002010401c820f1bc235fc2eb85dd06ee173c255860d086a378c1d18139085204dc1f183db02ce009c07f867c84bf37441228dbd045e36a40ef842b061a09441298d871bce026430385df0e9208c20fbc2451b7a08bc6d481f70b061e8c6c3889904be45c2215c2451b7a03246e0822f1b52077c12882531b0e379c30385df227e1ebc3d8889911361e8c42a842b0f7237a42de867303fa0016002858c8f731c2c1a0442b819237041178da904f60a1419e870b1bd107de1178da903be07dc0fc802d008200f401c85b90b7a37846c88d7f1bca37a421b860c864f1824153c09f046d05e638585c90c5d0326064817908560a9a0bcc22f1b521fec6bf803902f203240ef87b9061a0c9c8c98dbd231e07da3dccdd1231208bc6d487fb1afe077c6c88deb22ba379411f914b0f4622643dc915a8ff705e4064822f1b52221c15382451b7a45f411d8dd11bca0cec150918b053e37a43d58d91108600f43fd80c5081e10dc8b48de0a2fb032444382451b7a0a9c0bc822f1b52092c1288db30b06361a8a3c25322de08bc6d481df04a245f2443c0c908570c5c6e84179819205e46e2822f1b52084c114c24b1b6503268a38229232635fc1178da9196232cc6e8831d06420c7c6de823b1bca10ac062c0c500220322114c88704520a7c6e84229845e36a48ce8de90b7a221c13d9147061a)) (q (ReplayFast.packedGroup 6 0xfec842876d0ee622b443d881b1096112c25b8566a337122c272811d0d2a14f425051738922473a842c0b908c603ca841c49103f542062fb84ef00f60ea423383d6a0ff013c05f49498fde0dba4a2c5532446466c87445f58faa496419c85f522e64a045d345f58faa0ce418292590ac21b8c3788a1305e64a044a2894906ba17d491c8be88beb284c1a8908523ce19a4331865d0daa41fc84090830bea219a940c553250148e639c9238895b14dc2a984eb05f2495c2b48bc1108e2134248854d09f22284427878d112a1b2436285f70d0a2eec25684b1071e04245de80b9036149665e1855306722e8450982e106ba4a0c19c8ba114260b840cf85610296073c51080e301b203745df846924b14a362a7862d0e2149662a9893b127a13ac92b856d17822134248854d09f2213c44a86c50d0a4962941ca9d0226050c8fd48fb8a9e1c423eac7d525062c2c5098b030aa623f447d855f0dc60b9c1af84eb2446213442788950d8a1a1439c87330e621c4c31e862916e9470e2a991c2a5171fa41b752838dc60d840cf833306c2157c371928321ca136c39c8730a507067c1b0855f25054a260ad815f0212044c08a807d17422f045dd8433892215343538432a507052c0e7825b0e72440293ec84f112a1b22872c56103ba4392919c4e72465486e248854d24351f5650987d5178e2fa493cc55325051f56509855724f20bf493e87d525022c2a943c2fd250b0d441b647d58dc6067c198833304c61f52941c2fd2503488c93fc84d109e1fb41b747d586a2284c17e8557250249fc551814305ae451c3ea5281833e15840a58247039d49fe17e91c2a4fb0d1c50982fd0aae0d748e18b0aa4f711f489452798aae1b8c5e18b0309d6067c93c8a9d06024814422884d10920d74456884f11220cc43ea88950f06098c364814305b208740af5279833e158429b84eb0aae1b8c0a58569108a213442888ad109e1fc43ea881b112a1dd41ae8331039e098c51080cb09d6155c17786c90d8a1a1493c82d90982038c5df846908960fec5de862d0a9e1c6293cc0cb043a03d423480e3177d49de08a81aaa3d315648f452758922486a939c6c5249b493444f4583869604fc1b485831bc949c6874924924df37a43f3526d8a86044c90a91bb02b549ae1ac90f18aae43c2929c4f324a544462a080b90f0644440d4526989e6150c24581150d1e1284933d2030d8949963669260a47f122c08a923ea4c704b4092802aa4c31a448e6525f832e485292ec0b90351496e201852ca4b312c409481230055495e27590dd0d2a19f28d2c5530a6a1b348d252558f2e22ac0db85130e45494e0ad800b0d8949463c581aca49f047429e86950ff54936450888ca4971e4c42788a6a4931b4c923c6910ded43c687881b6a48b13e40c352438a3a147c1985241891648fe34784a0a47b150c279868f235d454e1a69152885710ac1b5523b821206aa91bc4f923a548d605c81aca407446444651cd8aa613ac29a87c68faf0b5c18887d70fbf22843ef50d9915a1f52327c64f16e9366e8c7888a99fb0ea45bbc8ad1066130a5bac6b70d7216a22ebc34f0bae47325b9c51322b92dc627c84b096df1a143624b6b91222daa5b6c55b090e13ec2bc4b6b909215a23f7c7f10fdd208643d882096d304543478cb296cf02e45b2d0d90a2206b2577c07902bd2a3e353854d0e29284e67e8b6905d62d945098aef16e615d427d84fd16d6023c547830900f23732577cb69246a2bbc26f82eb0aa6158c910922303ba2ddc42684f902fe213c5b888950d8a1a3c5ba873916cd2d965b482eb24062da41758cfd16ca2dcc0e88a8f0612050c5b68b7516de366c44887e906d20d4439e8b769b3713cc44787830d8a056c342868f1b3612445b84b6f96d21584175907d06820d74842835116ee1ba491c4b6d8e7e2d9e5b482eb16da2d9c1a491ef210a0d8c5bb4b6d96d20bac2b086e306ba42141a8923916ed2d962b08b6905d633f42a9856309d648849118b77108e2134450884f10221fb444a86c50d0a48dc5ba868f0d220da45b88b65068e0d242488b67033e192c8ea84db039e038c50981dd16de04ac8e984b316da0df405c83fb21b148de5b4922116ee1b7439c9236a463154c918523796d248845bb8561246e0d1c91cc64b0e6548de2a98b692463488c426884f0fda0bac1b44cfd99fa48c4577523589be05142ac82eb21ce1e5c456877f108a488c5b984fd09ea2a3c5b89233822a056a918d22716d148be06280b91c4d43be2ac835b21dd482e24886a72415438e17290e2a44f0bac2f5522389d614dc2b44cfda446137c9138b7309f613f427a8b6b151e2dc40a182f1091614f408a815b0f0222844148cfd093d484e2ab921299fb2a3c0a182f102b61e1c42788950efe22b4419830919fa130c1e286c8a44f137c913522b8aa61b641ab91a4a44f14dc2a98b6905d6489a911d22316ee15845b4922b16e648749128b67068248b61a483631f3548ae5b482eb0aa613ac29b92278ad2213442787ed244e2d9c914c34906d1489e9118b77244b487c26d864b23a9488e2b08b6905d60d448f78b67033e488c1ae81c8a4472da4175814b06120d747c7522185d60d442ab91c389d614dc8e1521f8ac20d84872521d8e7615242be521b825612c290cc4950a59485e2a384850af1366e08481151b36) (ReplayFast.packedGroup 6 0x2f1c1848a21011e050c6548ca52512365c3bf8785115a21ec419880909864aec84083a70af22efc26586490ead127e50982f307ae1c7c5e1873f0a922eb40cb85570db22a745098b6d177601f418084f31442023c24f92bb08fe12144018bbf177a0314456854107f602e441d8c9f0a29127e2ad857909ea2f04245853d022a055c3bf8781115a228441d878d105214540d4849f07f202b405c837d087a2ef238fca9d060213cc5d6871f234e2f1a8d4d27d1099469e36e85370aa6065c39c814325121e043c188a111221e34424925f0ace2e848d38bbd08de28828d3c54f0c5a1c4434286a7235e2f0238fca9d0a6e13cc9158bac87af1c7c1eb873f17850f5e38f83d716060bcc5d6853712761ce45e3471f87ae2c0c1798a130e3e2f0c2ad854909fa4afa7e7c07b23c11c7e5d681970a6e2eb4581893b178e1b7427585630ab20764510871f1776440c5df8469234e3f3a881c55f0c9211f4399825122053f3e36e8fce927713ac36c835923510f5e1eb8bc712762f0c91ac73b0ee924ee1eb8bc70e7224ea906c84d109e225494d493b87ae2f1c36e8a1305de13ac29b85530ac20bcc5d68197127624f451092a9241a2eec9638bbf08d2159c423884d1142213c3c68895246a2ef4316917d0e220cec342869f0d4a1b1c32185ef090619ba963c64908fa35b2906c4eb0aa61b7449d893d0bee48344268849109e224444a88070d8e42043428bbf24221c44324862916ea1cba954ca2109d614dc2a9819725510f662fb807b06fe0f6290dc4f924354b161b18732a4b3158428f83630391481e4f5880287af0bcc5d683d70e7e40f45e14d6d8ac235b281ec4eb0a6e48aa6b6c0e322052dae245849e87af1dd41eb8bc290af2dac44747758ac2152427e81d10af90f5e1798bad0db2155c0a58197142614dc275920710ae28842b48845108e21344248851115a228442788910fe220ec455878d112a201c3ba87230e420d1c318925908ba0f5c2fb8225177603dc24180b917790f5e332866b09d615843608d6d0d0a145438883d70a5608640e7824d2079496651084eb0a6e49642f7865f0d821a143888527035a02b405c84411779215e27585370db2155c0cb8857115a22ac3908631144215a4423884d1142213c3c688950d9217bc2fb8bbb24b2120c91a8bbca4b3288492c866e90af13ac29b855710ad0f5e1fc83d71776120c23e8bbd07f62efa92cc62d177a031405c846f1d1d0f5e275856108e242041eb8bbf074e038c22d52078a6e1b642ab8561032e147c2a7854d177a2f042458569108a22b441d88ab0a2a1c8c1fd8347240e2efa406d25906dd12b6406878285e7284c25682fd05e54a762ad81d30af90bce17985eb095932ce08a8cb2a5031d243f347a78f4e0db28f0d08101ea201c4488770895b12b41798a1323c22a7494084f306024a74961d27d0f0d4b0629e9276a57327ac3b651e1895a152495c84ef23c14ae650984ad09fa15242ad82f325722f1c39d92bf8af2206e40d8a20a573284c17984ad03224ae295ec4fd092212c40849173177a288492ec54124b9206e22e855916da11fc24292bb17762efc5de880301a20ea41fd88ad10354aee5b6847f177642045df52b9a5020bbc86d8797115a222c364529f83ce0afa92ac2bf253e0b023fdc11d0ff512b61798a13095a0bf42f5514786a60bf42ac813f228e49523a7c00d10861d3a959c6e325654ade29b819123ff15648ff521b8d4e486a5b8c4910a9a2dc295ac5592446475c42252b386be4a4291cc34724714ac603b815ea55b28ac05c8bd8895b0bcc0d981d90959436e2ac835b21b54aae1128daea54b440c5df44ad9786284c17984eb0a6e15649528569109222443c1929d153a213442788952556288437184ad255a1c6434292af85de1b12956ca210cc218b45de80c5017211bc70f52a585e6284c51084eb0a6e15643718569109222443c192a5253a45f42568a9ca54b28849178bbc895b0ce42568ba09f9f1564952471f9a1e13ac2ac85f700f648342388845109222b444887971076201c84083d7177e0e9c26084bb036a06dc0658347252219345e3845b07f23f3c38f8514a5572884275853705e606442ac92a98a9e2ef405c846f0ace4a9e42388a10f1a06b2952d0db25470d1c94852a18bee4a6a94fc051040d4a7609f830125114a6e17786c8a5330c140c151df876e477a3eac7490edd0bce179873f0fa92036448928a8fab0bcc3ea85490ab6284c94a81d313fa20342bf482f909e20ba94ac55b142613f42bc89fd101b11745b6847f090a2c145848b0700f6420405c880d01ee377e3f887749b6f47d43b84dad9bda36b410b8db69037206c22549eb915a206a3eac7d514260b9c3ea86e30bea0d7439f89eb0612284c2a48b6d011e4a546e649eb93d615242ad8a130e7e48e45b68a2b011e288c1a8807d1bbd4a5e39f857ca52b01dc03d8a9e82c3010c05f415782c212e40ab47d594264a042fa8a9d060213cc3ea83391742044c3648895109e1e1c0b0929380ee2882940c5490bee47865dd8aff8e7e2db23eac5f5153a0c0427986e30faa2254427878702864a223eac5490d8a1a1439f87148beb156c0e891e085e71f542fa8b0b06722bfc5098b0305e64a02948c55f24714a3e289850503554a0e241843ea4b3056c8e7d1f50fd1212e23485370aa6))) (q (q (ReplayFast.packedGroup 6 0x284c42488910f0613cc18084b110ae4a4c0af4857827604fc90f8b02903713cc2a1923e900f13cc180880690070bcc5e285431426200c26f84fd09fe2f0c5dd85f716cd200e42b84b105e62f142a18a130e7a206c28e85450a8e2f045de848b17420d045d681970da6200c51080c5017239c449e846322062efa401c47f090e28845df8bbb0aaa0fec8408515100622b441d4ba185e62f1442b8a1309621cf440d854517821a3c2728547177a146c2af82ef225a07442b78b03144203140c880b923522e8449e91df177e118c7468e6105360ab41af9242927b2ef45e0893d177617dc1bf846d1d0e3a042e2839ca353150c3fd512d977a2f045098581090e28840628bbb00f602e41bf8d751c4a3874024912d01192f1e0a5921e90af215c5e14b67a41a15a62a9856890af284c17982ef178a13ac2a185530ad2211c45088110f1a215c5e08491178e1a143488ba10256474c2598bbd06fa2d9c5104bc7978a13ac2a185530cfa15a2455c4d907e9215e27585530a861a3c2b4884d109e225495748098da64732258c2f3178a284c5e3855710ae2a7418084f324d22f0425884f509ee2f0c5dd91a9240912c65e38857096222aa3c3d1bd02ad12c61798bc5153a284c18092691782151424884f30a86288403b83d517761e1c3628685096245cc0848bbd02ae02e43c088a10f1a06c23c3c4910d9a150c44688951142213c44f878702ae042494a43d5892213cc18085f7254a1b242608893112a21ec42788090f0e0f540ab837d021212ba952c4f3060201f42fb92c302bd46c60ee8fa89157215c0ee8a1310ae2a7418082f30e820c247cc4857978e0bcc5e285570a86284c45584df09fa13e427f8bc317822eec34785f710ae1b02455cbc7115646c45e152958f5e12c2944c1d1030d4a1e2a38477087546c650982ef05e62f142ad86cd0a86482c5e08545236212e42778bbb090e15ec51081d11606064494388a10f1a227c3d792bca50f155c3cc88af036a1c8406580d10c624a928d8c54509220bcc5e286cd0a86484c5d0812b09621a148d852398ab6074414c52138d9a150c34891b09037156c2be857903a2206c581520b8d9a150c8f0c4e50d1e46c6362888d2347228444f86f6a28f223436048ab85e6158c3a08bc709d60bcc5e286cd0aae150c50992610ad22e844228847109a22b4450884f1156204444f889505de0bcc5e286cd0aae1c84318854314261b2436285ef0bee1a143478bbb1782124409591d309662ef41be86f90c2a19bc22e847d14422efc05c9108a26713cc3644ca58ab204fc0db4bdf8a7a04548df4bcd85fa0dba5dcc1e723452eae08491d0900f17dc36446e18dc21b7c2d447a78a3e14ac38c45d79122201a263c62925ad0f5e3f4836885e70f5c1798a130bae131c26587a70dba1ce48d84a9ba5020d9a3d3c4df0f4e13ec27f84f705fa2a6c5ef85530a6e4a245538be524460454580c851237e1e563f8879495370bf454d8bb51766045486e884911221e0c0ab8077143d1e9e3d392a916024b2c27a82fd23de2a9c5e88be500fa14f408a8157237646fa580d2a905fa137c54d8baf176a01f42fb84f50d922ecc44a8115109e1e1c0ab47a789be13f4899855324264a248f08bd08baf0f5c1798a130bae0bf45808aff17562ee45da819725921e9a5dcd23917572bfc17e8bab25292bfe2a48afe9757154c5d58bb92446213442787ed250d2eae17e85370aa6488c8f78847154e22843c691bf24be042408a8bab24162f92580ca1307ae175c17e82f3194a2c0439c9239228e2f345da8b0b154613c403e813f02be43d46f24b01a5524ab49548b012596451e2a4929c96032ee454d91471601329696483d705e6284c9548ca5255b1cfc899d1331799329650982f307ae175c954856105fa329496585490af2121404780c523de2a9c5e892ad00fa17dc3358d80a5974b2c5e64ca594264aa42b08a9b175e2ed403e85490af212140478a1f018a32945d85213a4262eba2ebc3d705e6284c2eb92cd0e724b3c91c92d1176a065c17e87a78e724b445da8b0b069615643d352d78c4a16a291cc55324714b3e17983d70bae4b24966ca13259a4b3a96ac19121b54b3617e873f25994b4e3268d6ca59f4b3c968c54916d94b3e17e92cda4f24a565da8bdfa3de2fa22ebcbdf0e720f5c50985d70a921dd494a81910ab20bf43d392a38dba4a8a962c7390dba4aea2ebcbdf14260bcc1eb92c5176a0bf496485d716154b2636e83632521454e155833a97bf284c17983d7258a2f7c5e88baf05fa47ba5efc3d705e6284c5ef873f22674b2c5da4bdf94260bcc1eb91332596156c2a485790eea117423f92950ab20bf45ef86d922a52f7e5158bdf01a23f3a899cbb925920bf42fb84ef06a644ca94bc55b0a924a5a965cbe90bee13bc17e86d9069a1b248f9888aa5932ed458092c78e7e1dd2962c553255248e62af86dd05fa488c426884f0fda48e41b452bf8abe192c96252bb8abe46c2954d21317a22ebc27592898a6e49f62a986d90ad2482442247cb91121f2a909c4e90aa6478617e9223235317dc8d451a78f1e47d40ab4ca992761dfa652c0b91b09327e2a99205108a24ee45688ab10671b6490947578a6e24ea38fc6d906ae468224fc0b91c3d0f5e50982f307ae1c7c5e185490ab62a7418084f30e7e2db45dd807d093e) (ReplayFast.packedGroup 6 0x484a6e0c6cd0a861a3c6e0881aa4270bec90952fb8d9a1c82005c15f00164bc297cc19f039d4a4e08a82f125254bde010812ea5eb010c21e489b8b361aaa40fc79b103e226a973c15f001643828aec35b25ce4572979c01901152eae36c87228c171a145d544518c16114420652f185e21b22970c37f25c14bbe203843c82bf050c178815ea5db0ea422552eb80920e7a974c4050a594b9e459879f03754b9609f819103694b8e3268456a5c314c434790dd25bf446c24e47038e0614b296ec5370ad20644422913d03690e961d281b4a5b7463c39052d9a232211c2b4482d902a20b296bd0d921c54b4e298869524454b465b59119259f211c2b352cd85e2056a965c14f00554b0e1a392bd8d9a1c8a956c52908b54aa694786f6a54b1a9c25a52958b9e0e8235ac40308a51abe35a85930d5d4a4e27392918d1e14ec942d267094149ae1d4925187f6112a91fc5110895488e2b3911b094148760a781069b2336441e95217868e073a879c541022a48cc1bf90f2a42b1d3c41e520d85e248ca1e3c3c716ed48162e283a0a267210489951fb8a8646b28efc4f3022a206c8e3ccb102b146be34290e0a3531a3c870517382be47d4424856ca2b719248a5c6dd0e5d2eee5dd872e88930fec22451378a6e456a890d1cb23a204b41d0511780a60e82887c3f90c2a1102879ccb116d5434e203802a97870edc1f642ed85da2f0a7e7c045009212ba5e2c06709b922b63428109096522862a28578913715545e2489988ce3f3a3fdc53d0ff522462a991fa87b715641ed488f8a7a46ba3a6c2810e990576278815c91131584890487f8916445a43ec553221d0f6627183d890f70bac942487989d648aa43ac54324291d1611e874490e30d64879486988fa477a432c5532445216e0f090d2909f087489b47f183be452a0dcc559037115b62a9856c84d70794135420f83c2083a116c1e3045908ae0f1822a8463078c118438986e60e221c5c37307150e1e1b98386871b0dcc1c641ff83be07fa225c5550895128624584a0893b122c24e456b8aa615aa391c5570e4506f62ac81bc836b15640da41bb8ab206ea390c5570e41113e2aa844e88931554224444d8aaa11320fec1df03f91f4e3f887d29073213c41c4793909e1e4a405c84f10150ed644483b48e8f22243a3483b913620ea3fac89b0fe91e9644d87a490b3226c434481590f620523b9c87b0ee519d644886749003224440048419122223a41ac8a11069204645088108f8b22843e24837915a21023f1c8ad106d1f7645687dc8ea71f8c3a948558fc621e2421c7e310c91ff63f187fc8ed3210c3b4476190861d823bcc8750ef120fe44c883e8e8722643a14853913221c233ac87f0ce9210643e86748b1b21642c6483f90a6163241ec85b0b1920ee42a858c8a2b210428a4839907e145241bc83b0a2920d641e8514898720e42614801906e130a3ffc83509850ed63ff83b48ea720041da400d8ea600323a5c74b00191d1e3a3800ca2d71b640cc926aa2d305140dbc559036d456e27685678aa6159a8a4c4f70a9645ca8a1c14b03911c962ab8724a1bf156486f512d88fa4b4a881c6dd252108a62b08228a20307b48e342998ac20a6287fc55f243943ae01f91688b0b078c2c24e81854a450a6d4c55f220108260f38208873b0ddc1ce43a386ee0e8a341c4950d05041e24b8106840b079c102420783ce081a101c1e7040508460f482108aff156c2bf457d8ab615f22bdc55b0af515e62ad8578896b124425a44af892212ba259c491096510361bd840c873f0ddc1cf43a186ee0e8222ac55d08a916062ad858087830de41e0423783d608da22bc55d08ad114e2ae845288b3157422c445b8aba116a39bc55f0e6d1cbe2af872e8e67157c399422f845e36a213bc1ed04ed09e60f6827884eb07b413a427183da09c2139c1ed04e507362b081cc838f15840e341c98ac207220e5c56103951cc62af87308e6b157c39a4b0389f62c0a193c1eb064d39860f591489bb713ec87f4d878ac243aa1ecc46d07b1073e2b081ce978b06d4288844a9787050c2b2c4ed0aa6057c8fb85649783100c2204bbf9b361b125dec04301112eee351869d0c8518963128b748e3718a4352871a975b0a341478ff497431f7c3cc4b6786fa185421f44138d32104a3cbc797115a4942581c55b0a8e12042bd47f7a2d61fda54ec543237d288634c91a8927b0644877489f914e205e42788168827122c2a1841290af20bc453484d8ab6485a414c3a922120f4c6c38810900f06440d548038d9a150c37b47c78aa61f1a3c6c5610296067c065835d039d104e37b811d1bb507ee1798bc50a86284c4018a9d03f6104c5e084f509ee2f0c5dd87838aa6456c426884f112a201a209c81b105222844238413177613ec5e184b18aa64812209c3010bee104a1eac07d07a907ee0fd84b10e7a284c4018a9d06020bcc5e2854302861e0c5b6854516d22f023c1c803061207ec258873d14262a74180855f05e62f145dd807d0bee104c5e085450af21214510808f018a2ef405c8d7a882713cc347881b24061b1a0fdc803178607741798bc510062a742a99205108e2284414881b17821244509884d109e22544038bbb113e1e3442288ad1076150c3c18341175a065c36981ab035a33fc37c85150212104c0fd8bbc8f07200c54e8553240a)) (q (ReplayFast.packedGroup 6 0x4524841868502125002a38c79d10421e6c2ac80d107522004284844aa8df13cc0ad546d89e64384305815aa8cf13d42a294670cf645fca34546b8b921ab2a32d1cb28ca4742a34c6ad0b9e12baa33d1d123960404a32c053025d518e28e851f066547ae32587350e66132c35c851d095e47442e791dc995f15540a184f3075201e499d8caf23d55186205802aa8bf116422b84d90a52073aa2ec4f72105516e025804f095d2eee36e862517750fdea2481cd039605441fb5413809a504a327c7310c9e1ccaa2cc4ed0ad1515e1bf85312212515640892cea3e71b648f954538a4e10eaa28c19f0395513e26684d907e5513621d852725191836870860d09611d963fa87648ea7176c3a9544b9f063c041418f4a84b7096c0e754498336053c0e452d98a624b6290ec19b2439511e362924d0df5511629e8c96a7d704fc9f5400d816a0032148d19b023a0a42a21c14327d5510602180c0889b0fec226543f8d0a494aa13c4e5249d1f6ea1387db267950f63718330a877149c3995439834209d2965c151259550de08a84e7286b06448dc5433823a14f434a92848e3f1c7c3ef88af10654a162729284a86313942778ad6a7db13cc9f64cfd8aaa33f2933c68f24cd4ffe2a393fe996714f40a18cb2a85f02e42a081aca85b13ec2438580a67713cc99d5267a4ce1272a13c145284d50ae206852c8fb71e7c3ed44258a720dfc21254298d222022a13c35521c5509611b825b0dce1cda3e8c61b0df10a463e88290a7f31a449fc54238a6a21e2a10c6910d1e3052a0fc051283b1744104541989d650628dcc13f23723292a0dc5050ad1506627284f315c517962f285e309b9505e2e886b0a82b18b406151f3a3e6159aa09c5cd041147e68fc90d6a82314e434a9284a81f0dfc5b5485790ae0f8a51cc69514712efe3668bbf0e455036362940b8c1a159a9ccc4f3273150261bf938aa80f11fc2bf54058a0e500e28290f0a523139494854018286494a3e8c82f0fa14ffe242857ea7fb43846cdcd9b10654fee49d889ca7f349cc9244ca9995248329fad3f5111a4fde34784e50d894fd66f4868f23f54fce0cb854303594fc61db847d07e94fbe2759376900f14dc40353998a6a1a449cc8568a7db47d40af53eb822622429f4c0b91cd54f9e3528712a7cb065c0d652b786b64ada9ddc11327754c5657f8549090a18b498a917ca7c702e41bf8e84a7c318b487d53dfa37a05628f9d1f31089446e88d919aa7bb0c0403b81569b8b1d246e241398a9e18b421d41338272004c099487d88de02e443e53db822a22429ecc14311214f0e29e93c321b94f5e34786f6a38f00440454e938d7e3a4a8c4c13f0322139c08a853d238e12844138831227a1e548c481b4a7ab1f8c3c553d3a37a48328d1c685234543d690690f525a94f4608982e31121003605c80af07121ff400653cf809a02fa9e6c0a500554f2e99a90dca793038c22d53c790ba01cc00653c5822a14f425893c3908e1d2440353c18cca15e29dfc51b0af14ef623782eca7770b8c0ad52b186024ac29cdc68527354ee686d8844a76f43643bf53b588f2115a9d9c06517794ec61bd852ca75f1a3c8e653ad8ba21aaa9d5c64b0e694e7e9cf8568a753192c6d453a7893a0df421e53a58cf219ec19853a38a62159a9d0c4db039d4e7e1aa8199108a44f48b4539d8fb61f643cf8b7391622dca3a9c75300194e6e42090e0a73318348705397907a46541c45395846a0cca9c9c0d103690bb603b82eca72347448e587110252172c1d0538fa55222320dbc191036d44be1e084dc91270f4489788930d814e360a2916a8de72274379482d81a24bb2212c49d105a10929c5c539221220b424e480f8fc6203a9c4c6d30fc54e1e2a384850af5208e41187a103714e163c5913d13d64d069a081b4a70720643ca81aca703435405f40e1877e0384895459b8b361ab29bfc5cf07394df624383f4a6f705140da53798f42225a9bbd10d0ad14dd68e48568a6e719e43565371813602fa9b7c8410d894db6325936b8dd21cda9b4c3b708a54d9e17286c4a5531d246f492a8a6cb143c2105363a39215aa312c6290c494d861fd87e2a6bf132c26d8184a6bb013c1cf535b89b6061a9acc3a908914b4629884e108d60dfc96852d9a5b212829abc3a30b9611029aac1cf26a7036406e802aa6a31afc7ca534f88f2100c97143fd87fe0ff490a52ff809e4bfa9a6c6e306721c6287dc47921f5455e41f9156a6971b348d146038c061f8a9a4c5f70d814d1e26484d903114d162e99164a687052c0c553418982112a99fc37d07e54cf61aa819922d1477e03c814323bd4cde99b8780a61313dc2a6862d0906420c1c79308a67701e40af533989ae116a99bc0b926194cd642491f5241b050c90653338c5a120c21d85270e314cc60688870a65f026c06151c7a38e1282996c37d021212ba995c04901154ca606581cea64f1084992c8150f214c8e045801b025d4c861b1931f8dd21cc298ec8210f391b86370852ca63713b408b92d2a6330bec36253178092010c21f53158a4e1104989c43b009e0e8a988c43b261f026c83f530d8a821d2440881a92617144420f5309887610fc2039307809602fa982c23306654c0e86a80c2a1b744f48c78b7396e6436a450c4f511414c0634291d0a5ff036c05f52fd915e37a48fd521389e6) (q (ReplayFast.packedGroup 6 0x19404652df88d60dfc96f8566aaa31744356554fa31e4af289ac55f0dd244d4199554d8c361bd2a08c2fb2821552e237947aaa93079c15e54598a665162aa3c5d10e3155167e78184aa8704fc8b5554186a20d24598553f86d247a43f385131bd2491a937d26f06d537ae27d847b1bd554f61fd80d1036a4c742255531aa623e32652d13d231e3292a9dd13121c154e63f7836ca317050c0ad91b90efe144c8c55537a6ca1be2a9ad5351f454d962829364994b0d4c3918513194954d685a8577214d54ce27982ff0d9154c6839857720f954bea9786910d1e300aa97cc070d2a31aaa96c2370b220822a95c37909261372a94c24f04961cdaa93c26d020f0524083535b89964d6a848c14d00dd421e8488f330936421aa92c3bb00dd548e030804301194db61af936caa43122c29c88348b1b1f342c6551f8c9a4da2a8ec53f2a371a44443538983324e22a8cc2c7057a19ec13c49219242248c0155517829a02140c2551586ba5142894c64d22511cc636e864f8e62193c2658ff0aa271adc13a54258d1e221aa08c4f3022e5042a07c557231e2ddc2858722a08314e4a074a1fa082287a892c199224902960529424a777050c9dd53158e7e4c52a83c4f325614b9e27992e6a5c313a4970400b89e6002a8aec14522b94cce2a79332a5a713ac969549389e6541a911c045292514c62989222a95f0a34a5752f189e64bc20afc4f302bd20de24688368ceb123433a43b586ea0ed2967c547259d54460238202a86313cca1848698abe21a2a74c4f529d1507e15d941eaa1f1b641a68722aa1b1b8c19c8a8e96d3150c5b4550b89ca54129e1c11d2785518622c8457077e5182a84c6b90d6e47743218732a2f712448bd44bd897a1f8a228c52d014e1142a71d4e3058d541e17886c6aa0b28842898412aa07067c2b086e30a9e14b2a80c19f038d53fe83b8e5d083641c2943c37706f64a1a81dc4f50a8a472a7edc0bd119d36b681d8dad043a088c7ed4f3186ee168c2ca84f9095e472c09586ac9e3b3c44798827d1e3940ee6f6903b042a407aa4ed49d209953f600b94fb804a02faa7cc1ef1fc553de371852ca9eb53d4230846b135553d64da8465135104e61bb837b027153ce1bb837b0a9e18b422153a38a624a9c9d154f1817a069aa77c98d06fe265aa76c9c113660dfc4eb54eb85fe51ba5e1c47d178553a62a284ae911f02dc05c8b068df7139c44746f58dea141437d54e789fa43fa9bdc0d126f547fe282851323fd366e2798d9b25e1539616385c929c70af433d86aa8c8f003c00c80c28c83191c32085a8a9c3269c4cd93b91215537e5c4868f1719537630985a8909f07844274d059a0a0cc2a66c295066d34be026948e9a33171c689c04d040d334693f90dc997f344c65f823b19a1344e11c823f1a5d32ee65d8d13047a3462115c6070455532e339826aa8af13bca2b54b98b8e343a681d4b91a05343e02382069a0b091419a4d039a1e340ca658339299a3412a65c55f0ab61d02682d4cb1a09536e2f38210a99f2ce41bf8b32a997157c2b094cf2993532ca648b3e8e8b16dc3a254d98bce535e0328210a9ab011404654d381ce016c03f5191a322530aa68c4e9189d533e1a8855f0ac20d241a78b30a99b157c2b08364a9970d6c1ab8b22a9930d5461454c78c0e08b2a62c5d90bf1530e02f94c18bbe083aa5fc5dd041d52f60c8853703514e8e27093a2a9774a9c2b554b98ab615840ec54b7841e52d62fc94b390861edaa58c4fd0af952be144900aa95b0afc25582bca1a300e486849b98752119422549b7937226dc01554ab8cf609d2a54c043265d191632283bd08a5529e2a5840308f218ac1cb843a8dc3153c37054a587ce171402483a2884b138c212502d89d211942b34ff981fe028c0154fd989d215b2433c5ad10cd371e29b919d0ad136d613c82c49b5736d47fc8fd9043236aa6dacdc70426087c6da4dc79b8e085481651658a9a153c8b254a3802a528601180bea93f172c2e78712a8af11aca2b503f9e8e3d7c10b8f849caf3fb481f82391cad44ee89d900ca93b400c11c8e70a09f0b1c08082789fc7413c7f18e4b047638ba7f1c23d1fc5413e73a90070472413aa4dc23d214d526600880210261525e007801b0261287e50f80b91761525684a904b047a39b2a49c16f01115246023948f8b9a081a706c03d008200e4706522389c2488aa46cddf10a1502e05c80f6a59f11dc2bc513b9cf608e482950638ba20812820c0bd016e2902149c69505253f8e11f8fe29fe743549834ff18a9a1a8c89d91ca9fd71e043a481a69fbf065c3fd47d38e924b3a149d19b023a20c43e982929e573f2c11e8f7e9cb3502c3644e4784763c22715ce471c5608ec11c8e589c573fc411e8e2a9c8f41047ef823f1c8d3c9686a945b017d3c467928f2b1fe60a347884f2b85160a247954f25a0c63c941478feaa91717341025489809604daa43c541017a06ba0d8c54509ea15f20d3c1a70a0e06c2a42c535290713ac2b454818a9a18a43518710a8ff132c048547d8e661cd435c91dca8f714cc2b34b65908e20443a4853716c947de276847100f215b48fb815ea8f3031473d547780a212d2a3ac05100aa12baa39c597002a169409786ad23a15016342860ca7730514275835b280a4ee42b44bbb8e2e2eec38a546d908247d4a36508389ee) (ReplayFast.packedGroup 6 0x10ea91fc9eb227a03440dd81b9098248fa44ac4eb11295a2e17b82ff155d5a2617b82ff156917ee2fe85faaabf0134aaf45fb8bf616a2b43c0cb13714ec624993b0a75b4eb415e568594965a0e2348c4cad0311c42328a4eacff16542d186b0a50718b4941567d8c5a120c21d554983da5522b3dca5524362942b3cc087223d59de2018456aceb43849b38aaaace71a549b354eb827e53aab38c7b90df159be3bc87f8acdb100c23c8440acd701c40c454a788f2529c1bc86b4a76b100c9da54a78922157420184790c8a529a92dc55d24b50e661cc84aeacd3157420184790c8a43ec3158627243145ce238807922e5599e084943eab571fd443054a7a94e56aa90cc5a9224648629a0c0d1268159962018868a4071a548cd92030d8540e66f19013042a40e288dd11b21b90be62fb82f90d91598e3429366acc30694a15565fa67a30a2982d175260a00aab2ec10916d545f636e873922f958ee30686852c75596e08a84a0acb31ce47cc565789964b12327c6dd0e72193ab2ac3551845594e8e884b509ee4562b28c3b12429593eb278a9505f22aaab27c2fb06022de2b26c23b1ee1592e01985b903f959268a8928f06d1591e0288136ac8b4584107541b8a9e58ea44ac88b28362252b21c3651f1d590642a87b6ac7f04248df5295895e4a548e85375a6ea1fb2b1ec051040558ee316934caafb55f455d563985ee0bf417f8a90ac6f1f9c1b755278242549ab1ac4ff0252015a91dd23b23a1506e8c791c9283558ce2829150ac63153424886e30e0a0c7c8c291caa51f1f9c3a4928eac5f06448f4562d8d4e4802b15c685240146f629e9233022a46f2b14c3071f19441e0659106ac4f07b40f5832cac4b4a34156917cac471ce436e928cac430ea422f83d2ac3f0d7c6d4561d8b9617248e5561b8212201ab0cc69126cd585e025813087070e0c90a56138a86584ab0ac54b0a59584e30d95f92c23492c37c560f8d0a12cab06c8952c174724a4250f7827e43dc0da56098d1e20225d0cba10625581e272853b0d1e563c92691aca54313bc950560589ca1a3c957560386d64a0694081acac0300cc0fe55998856543a617cc2f2b3230d2affca7314be0dfc533541ba8361c8aa93c1a12a4d4d5e9ab843cabfb140c0d655fb907e2202afcc541017a06b2afbc68f23590db6175834f06d957d6354839709692d9e5b386f4abe71394af8c68f2b1d49be93791faabdf02dc0d655eda8b6030202bc3951f9e516ca3a8056a88f13943479446abd7188c324847f0a36147422984d70e5d54de3c88795102a22a4a9b535988be4d62af4c3fb2bb34c9420f51ff89d60d4c09f8ca523fe2114aec90f0ab770bacadd52418a7649029d3c82f07f24e9aaf3c53b2359579617f91b8abc70cfc7cd55e189fa15eaa39c02728e5577e2d486272bbb101411a8612abb3141c2b453738d5e149c28e9373072e5762aedc33f1f4d57662e4843aabaf14d42b455d58c7221543d6540d89d65032ae9c7e910821b0aae8c73d2961573e39e93feaa7f1a4417b83690fd22104ae6953f0a0e47a2ae6c4b90d891eee25787bb23a1572e175836eab93492c0d655c786fa56829c2c0d107f64e140d6533f874e4cfa9b7c4b926dd5716940836eab871a447d355c189b64db2208c4110df11fee27286950ff556fe05c9327285d56f68de94eaab770d4c36691508ff706443fd525188c24942adcc66907e156ce1bf95b2ab6f0b9451755a787f6569aad9c4e50a721272a10d5b328423062adacc992436306a1cec5cb07391f4629f87d0ab6709eca108695192d0f46277853906fe127435f83d0ab631cfcad7c47f114120b617b91ee90470344411882ca26344c436251358dd244d4199840d8c221032ad6c463221156ae891852cab53227c21155a788c6112aac9d593084520b623683fb1059569639e93a986be4ea2900c4f52401460e1bc9182ab470df4a7455a1821253a2acfc4f528b60f82acec5cb0b820fb2acdc47f18cd56661bf8c408c2f185c90a54078e7a4eaa311c73d0c9211fca0386230af1565e321873d0e5d565639e8b6cab270df4342903aab231b343698c28ab1f0bac362552187f65482aadc53f2ab51f2617f884123ea1f6497890e129d607dc16b82db0ce603ec13587c9109d563632587368d471a8c8e8415b89e61f943f490d9108247d416b90e1050e056aac5d195071512ee1fd89eb0fc612ec22455898b2e1694356459b8b1e166aac3c5950b461ab2ac2c0c90421560e2ce85a30d7654aaac0c45b0cb61152abfca9900f627d29a2c055268955f61bf8abeaaf701e46d25579811e3692abbd49f0739413e82782beaaeb040413b55738cee1ab42c786ba87c313d4900929529d10e861f08fcf07414816304823687bf0f7c902524189ca4902ab8c5910b3e1ab2ab7c0d1089555b6030808895b32b9c1bf8ad8aacf559c7ca556b8b22167c35555698ba2344aab3cf0902aa367aab2c13f27251bce36993890de5558e2658736a71315649c4556188c251ea8c5c35b2315494e178814524a5557e04f80c28bc31724355458d85ae0b6c13585e10b192dce3cd8b72884b1854212555d89d614cc34a92deaa9f553c44e512988fa44a2a84d5092755556e36987d081eb089407a555986b22eaaaabc7170c2a4d92aaac61b01761082a8fc47d2a3d47e60a191f8aaa7))))) (q (q (q (ReplayFast.packedGroup 6 0x3f3c94a45e38a8a3f3c1f045c188c251ecb5288448b0b07740e444d586e64e5a129c493092a148429194dc845708ac50d807d00ee296a115d57f15ad07e620a83cb071100162f187f103f21614002825322f2179ca6c94db0496090c12783051a1a17fcb69866b0cd216ac2e184d51eb600f4115823b1ee20a547b6422b83fe07ec3d191551f5a0d241158f7e89ab3d5c7bd8da11f9a3ecc7dd823b079613522c0c4fd0b0113562dc803d0b821352002c5850fe23a8c12685e70cbe3d547c38d071a123abc01e8ea929b2536c33580051b3e090c127801b00b23ee47d88f791f8e465c1e580eb0b7e02642238fc901aa1d948c045858fe216120fcc7f103f2161677b8ef90b0a197c7844585849a3a64a6c94db1b1a090c12780591df63c2c335823b1e0a03ac223858483f3178c3f882530bce07e42e185ff29b63436a8b830883f33aac12685e701f607940fc8d0b1eb23ac46868ea9000a00f42dc8fb506e619ac7de841529b2368c02d83cb07121fcc3a1809904863df20fccf651d5619cc12680fb0496090c7af81f91e0719a47bf4ea9899a01aa0fccf030c0a08ec3d1915503f208b404c8ea89ebf3a7c7a68f450c0a3d7a7b2c283050e3d62187cf9b061e3dc27afc099061e08c48b3826a9d57197c3348fca9d47197c7b347f18b8e216c3f88f6290b70aa410247f18cbe090c2e38205229e34641548f9d1c363e8c3a28f7080d701b4108806b09b9178e12994d90996136c0c283088b831eac24d958a89ab0a3c3f842538cd23daa049c25104a6024a061d19103f9024ea6c84d5061205d40bd830504f60aa4156829502a617041e183e7010e091432f86691d56197c2f18f5b007e0dcc7e985bf1d46024c7e48f871ef23d9c7e38eaf0ce603ec02f85df0c0e026490a40939efe16fc01f823b0c0a3c0c3d187ab22aa465411683890126103c06145e39dee010474c8ef91df6197c42d8f088b8313541828295055a0aa413d830902f605d40a994d90bc617fcb69900b0b2616ac2e086bb0e3a1cac0b08f5e9e0708ec3f84eab9e9e3ec47558f031eca3dcc01e885b8476216a7afcea31c3a3d3c7d88f031f663d9411f87f10c02177caea4ea39c4e3834122866b1d463d7c07d96e5093659bc20b8fbeadcb3f247be8eb11eb23da411f885a9ebf3bec3a28f089d473e1c7158f6d1e8e3d7c42d8ea2adc738143a88e169433106c50c56e1817e5b7e04e81c6a9f73144a7cc46718c5402e00c80110119135632f84d49e4f3c9c78a900b050e3fb2793d4f91e4e0a1479c54f9851e0a0c8344a61888e2982a50c0190022022226ac3090bc605d426a85ff0b26171c2e186bb06be0c1416282791b6b006c009808c89ab0f9c0bd817509aa5364182827b048a52e47068f4b29f23dc47538f631f46216e2dc81ff0f464554302885a89ab5b74184830502ea1352396c03f2cdd19fe01e80411e79135602185e3297219fc35d835f0e5a1354a50808d0bfe006c2e18db4a94319fca5094fb0bf5135626a84d10c26146c20293028cff19dc33f82c4adbb010c89343eb83020fac047411f81f6047a3e0c5bd051e00f40fe45858132161406a87690f815b6e2d981fcadb3084c0fe56d78a56073ab6ac2e92451470617491c0ada717142ff4aef89e22bbab68c4ff230600ac04283eeaaf301e4abc55e98a82480481d810906fa57a40d3475181f6126c339811f0ea21a6ab37c11f2cde0e32b67cdd9079a4292b66c5c30d595b2e0a296c4ad931a647ef4e5989d63962a5ec537297a5b1e3a488470ad55b1627592dcad87151caca56c1ad4e5afea4680f28f5f1ebc900425b86c2067c98f8da909b6096ab5ecf8f1ede0c3c7c056bb810e00aa7fcc3af2ca1061e0c5818700c201147fc56b99ed60b447c5470f892e124409b47038e1e1c0aa2bc0bb28ad551627c81292a8906f60cc814506aa06f23e9c53f01721f4c9f9408380b600bc0738082ad6f16c442796b587121fd43d856b382f60222b49c4692d255ac68cd811d10621e540d3445188a24e8293ac4f924e9015e27b8056ad5f1e5445483e2ad5b183c11b56aba0d2402c13e907aad3313ac2b6562b89e60bfc362552d8a861d246f48a9d235a51a6084962a9e2f13e42a5946923a538ce14e831d2d3209dc010952c9c1b383478b8e07007e38ca78bc03700763c5a789cf13050e3ff2b54c6dd0a921cec38a534193d644f49a056a78a6611bc2b556a58aaa14cc9b052b9a5724212b51c54d0dba1c4256ccad915bd5a8607f812e8d67124424a86b2ad3f5a7c39188b1116620043cf850d03795a7e289850b227206f2b4ec845231e543c424814306a21f22b4dc14b03a20732b4cc01300220c7411b859f04ed5a5e01785ad08364eb61e6838888570d44215917085834eb41605695822a0f6ab49c5350ad55a3e5ba92c4a47f48fc42281b8aa830d3caa0504189c64102a8bc4ff2a2d51b6178946c9e4b1244792534989de4d2298cc4f326314e462a69390a1070bc4841547188ce51c2879c4e721e520a622f8828aadf4ce439a5559a31e556298ec0d11db5140e0a290f083730344234968f0ada141c28184b703724c74ab7569188e23f62b47c4690ad648fc422536b86be4daa9a5c6cd05be479a5c9d34b108d286e50d807917254d8e36686f8907b125c24a82748d2f4d8c459468b8d161a5c41e568d8b9e) (ReplayFast.packedGroup 6 0x1db60688191016e03cc3b6876f26821d24afe467d8cfa57124dfc0b71cd519f6b528b9915be52ec4df83470cfa323c0848113022a304c64486a70a9a4744266834921ca30dab52cb9915be52ec646955b90ca21248fa84f3238152ee5348bd90cfa323c5cc8adf29760bfc05b955a937f29a45cc8adf2d4a32344df8864ad4b2e6456f84f305fe19f464794bb2d370da4b3bc7e92a7347d48e054bb822a52ea0adc14302b52e665cc862319194e3e9a98888a66b1fbc8d7c2f706dd2e6633e92c7191d2d460e892968cfb19f45a88ade8cfb46bc17593350cf92d465a88c8d14d20bfc0a18b6919122e6417f807706de1fa442091f52a0e055ca3495cca66b1a14347938f191146be6468b5196a22e6263cd14f09652d4693c8c5e937f4cd464489bf23ee31e24dfc8491082317c2b1815303ba46bcae284f710a21fbc42491f509e60bfc4e089bf238248a40848c3709664794a8a839501b24b2a3acc7592b1d19f633e922716a2052ca9c91e5186d54e68fd83492a7222a233ec67d03a257169138b508cfb3234275867d10c94e3e2a29677240204242a1938f18be1514b3b927518264804ae28b5103a2097c2438c792d1b13bc9b355c58a8604240c895c5035559de342869124ea304ab2dc12b240152ee6448109022658b460950bd828651b26f3cde7079a42f26f2c537032e02dca5d447b89f611ec9df9368897f22bc3cc86d9097e37929e3c075278d51de02a9476ac1707740ec814b25f150de1a782e9286d580603c846701e155561fd9554977f13943478bbeabcf14dc05b939e8ecf04545b540d38e8e1d9c06955d58d1e4b6244fc89f0df1564e3c88795102a22a437c86f50a1e564aacbc2ff2339562eafc85130fa155fe2958584aadf14f4b2d555782260bd4aab955bab8a069aaabc0ed06de473c0ab55178a2606b2092c12d024950eea1d956eaa030644a1754dd8212069aa3dc53d022a06a2a12c46725d904960929352a813150405c95aca7f31534296524ba496200a9f3c14b06ba4be29d6d5c907c54e86277868f28114e7eb5f856aa36f032c8db81ce91a7052c0e888d290731b4c245868f1072229caf35385832202e42319384a72f21049fb43d7a3ea0f5a0c3c14b030d4dd62d893aca073067c374836106653f5e9ba8fd7043a40e29bac1ef044640e295cc3fb2572112a6c5ceef1dc60f346c5536f8a960e3c21d531586c6038c39b85270a56116c26c81cea5d314eca1252d78a861b4c0cb834924521f943f387dd0e920c4c11e81aca59b06c40b89200a4fb20f48bf86810a59496634a82fb250946768ce84b0a3db042490051d7867247b28b3c7b3035943468b390d0a32307b40f5833696372c541bf8b1a8a0f1b4c34882f704ca1f84283924727f2227425c92d68fc30c443eb936f0fc143468688b1ea2cf1a4434a8b5aa23b1ff43b18080a1a31a3c58d414d829a2f127f6c217018528e651c86169fa716f4b004a398d1e28e27e6c1432776044c3bf878116ee1d24286850103553f1e96a80b70f2d3ef683e900d042640da7dcc01304f13ece85c86bf215d3e1e10f82191fa92eb65d68f2c9e1741ec1438f2c9b1b3634140828b1fd936367fa828520bd2eb65d6907a9a1318a49f3463f8c7e4da253ac2df0bd529ce0e8858082d705fc0b584dc94e316e411f90d094c7052c0e895008e371d6c577469f8dba1524b5487170e361a7c312959694a3186c73a47b989d211acaad87b928f5290e2fb84651cb1185e30b8a50944b14dc9cf432f8da60cba505c4eb234927d617591e68c2f185c538862390ca21443f795ca83e745140f9461785d6185c2f58a0a8c2f185c5398d8d0c2e29cc39f877513ea0bac8f78a43144a298c9ff86230fd221ea512c61714e61cfc3ba82eb081e289468480c5017a0ce41838e6a8c2f185c4fa814b03a229d478591e5148529d630b89f511ab07440a5873d11a74964a5846178a860bac46988d509e6050c52d8a751f0e298c7d987e50fce1fa486c87491bd221048fa90e12a6647040af868d0d0e044408595a514860d2436993f305b61be4059805d0bba185a7d9ca5b14ea0bac91495a514853e1e52d8a750e7a51fc4264a5b8d9a296a7b5d2e90b513d9e23b9676830f074427e81872d353d9617a81131ebf0d44b244f0b85d647bc53a4f058fde3aa20c3c187039135ae6b58ea985d648a274cc53509da4dd4b6a4d6bac161fb2686c4eb24f902160a68085223929ae0a192cc94b70ba48f34a35a16a403411d90528e2b4e8439b4623a3ea210452884f302a607742a48aff0e7e296c38a8a750c4635ac535884d0af2050c9dd85550752298c22e8801146a0fec2868e991d511c5617f84f323de290c36286e30d0a4a3438a8a63067228946868a349ad7054c0ee857315fe296c39f854923ea2104279862314d6050c0af92f10aaa0ea440083cf1ad53be6242862d0e7e152438b8713262a149cb464eaf85fe47ba755d5f923ae1e2a754ca630e7e152451280c5017a331405e85412bf21e2c3c887e3102a1b2caab4e9994a2054c19c81d31d32290a751c7492bf13a6617f91ef1b1b4b2453a4d0d8a8202f4686878f23ea36345388da189da4eea6c6c15304f604cc05e840f018a044c39f8e0e9a1b06b40d381970226290c19c8a349a13289453180c5017a39ea50dc35d039d1fc631585a88ecb)) (q (ReplayFast.packedGroup 6 0xf746ca807f1e8a18548a78f73006a0f9c7bb85c7177234641038fbf1c2a014415b841b1df63df41f290ea87cf01fc7a283e700a2080c15a8f7087cf0f746ca807f1e8a453c7b983cd006a185477d83e71f7e385420d969707d2004c1f29063040a3df42c9849b085210be14382751ed910a66068c0b0a9651da1f2c2b707c90fa68a78f7304062b7c1f2cf7d09360f921f3d14f1ee616dc026956904063df424d91811ee20f9614e82a91eda1d347b743dd80fe3d147b8804715be3df4a5c8f7704060aa49a040ffa01602fa03fc6151f8216e411d823f19f2385403f8d95008603fc0b683dd011a023ca91805900ce01940ba818109ba3d74723803d01263edc10b85dd041e1ec43d2917903f9024e32c809287bb010c1ee80be82db018c0b6808887bb0f0c67c8fc10032026ca508ea102da05d40c080051f6e0c7c1f340058cb20f7400284dd041a024e0498260863f085c2ee805f296d03fe11d823f1c2a01fc6ca804319f218547e08f0903de3f2418f80ff008200f47d88efb05720a7c06280bf1eda0064010900b22920f94098816505960f9eac28f5c81ff0c7c13d81ef1f9208ec03f8d95047e38542dc861508521e8c3d6916110860f9c7db822107d20f0c07f43e98086023402c8065297e3d721f3c5b9047608fc70a807f1b2a07bc7e4831f04f610a43d5919500860f9c046952300ca3a847ae8213018619647bd43e7847601fc6ca85b903de18541e183e707d243947ba8415071110a60fe96d904423d74a6c8f76867b1c043869380863f07bc7e48615047608fc70a807f1b2a0c7c19e804319f23f0478480c5017e10a421a90d5068a1bfc7bf4429847608fc70a807f1b2a031402180bf080e1854784843b0a9e0d1219ece47007a010c67c8fc11e1207bc19e8fc5018a02fc207842d085e008486a90e5093643ac3a68f6d06422e6219ec04319f23f0478480c5017e10bc19e90d4863f08ec11f8e1500fe36540218cf90c2a3f0478480c5017e008409b812f0a9613e486a831f085a0cf48e5431f847608fc70a807f1b2a010c30a80bf018a101c9b7900a80ff08ec11f8e150b7218540f7803300fe439418f8fc9043e10a49a28efb0096129c7ba81f9232a1eac06280bf03fa0084203828b026e10ec2548f7c894f012c06280bf081e10bc0108137025e126427c838d239646543d594ab03fa09f47b6442983de0c7c7e4821f0c2a01fc8728033047608fc70a85b904f6592c3d5919503f23dd4ae293750cd63dda18fc61503de01fc872823b0b723c2418f827b055a0aac14a8fc51c8e5aa47b687c1093619cc3d487ab1106465434d861b21d50c7e11d8f030c2a07bc03f90e51f6e0c7c7e28429081e367a214c3cd044600cc2dc8389232a21b43d588631fa617e42c586910c390c7e30a823b08523c2207fc5f90bba17647ae824f1ef501fe30a8f091f8208ec11f8e1501fe01fc0a9831f1c8e05541848f6e894703eca654429a5320d1218fc6151e123f0411d823f1c2a03fc03f815319f207bc18f82f11f910c7e02782ab068a0cec09996a123b61b8c253918481ff013c1bb8cf90446087c10a96a91eee3dbc7ae85c5055607a42f38345067603fc89191650cd21c4203fc23b047e385402780330b72185418f8efb2c9a10a40fe87ab0ec257f403f44299e12013c67c8fc104f603fc7e282851eda04041a2833b026e153437184a30e224354b1880c681ff013c8bb84ab086a10a409b80ff0a5a0cf63808344863f08ec11f8e1519f216e430a8fc11e125a9413d8283051e3db47be85cf067a013c1a2833b22ca0c7c8cc433d8e020c8419e56a5809e00ccb5281fcad53088c10f82151eee00147b756a58f561d84afe807f2c9b013c0629371085a3a840758f74a68b07bc9a255fd80b64dc475055c5881e03129a2cfc902aa0a2410f810900e2060c54852998e0a3dfa872cfb11e9d3f267a4823b1edd3efe7df8e1a9f8b3df411d8fc89f8333dc11d8d069f633ec411d8f729c8f391c77d4fb79eee08ec7e04f09ac9a3e8a6cfc6ad1b3e08ec0628e230cc6389a6d2c1750615367e0628e148d5b1ab47db82391e111ab63568da51f7e367c02394b92a222b7c8724d9f9b3e08f46ca4da58d5a173468786631b493ede7a2823d1f891ab63568fb7047a08e47e2cf550cc63d6a7dbc6ad1e8a3c2611f8f790cc63dfa609c41701da2962356cf090cbe17347db93450d5a304c7ce8fb51f5e216c35f8f9098273c242e68fb718263cae0288206982717346098f0d1e02216c77f86bf0cbe3c1a609c5cd00e2304c7d3885b03063e5c0aa89f3817a02dc4f94f099f6e4d140388fbf1e563f1415a82a903064a6411e8fc92ace3ec4784849b0c2e02ec56d529980e2060c7bc8efb1efa3dbc7b981550836126c56d4fc59f6e3cac0388bb92b8a3f1494c830a9e573efc15b86af0e0a3caa7dbcfb70d5a3efc15b8f2b0e0a0d12356c5d10d5a198c7d44fb7ab8a02dc7db55c580a24d44a478fbea9771afc7d3535180a20ad41014fb7aca615347db8f2b0cd23efc1a290e585523f167e2823d21ca3df29a0c6bf1edd3f167e493511f813efe7d1823d1ee13ede8a784b309ee197c33186651f6e3f147df83cd082e2962872cf6f191f1afc7bb46ad8e161ab461bc59f0c5d304e24d80b70c2d1ab615b86ac97331a0413b4adf856e50720adc15b0f91) (q (ReplayFast.packedGroup 6 0x49a45e74aa187ae2f2454f81fb15421cfc511d22f14452a8652d8bce91070bfc93443d789f607eca168aff090e1cf412f857b0a5e0f5c5528aa715421a3c88543d785fe0f5c5f5926917c90f5e17f8a5b17c60d441eb920c910314f42788d910ecd21de342938a90e751c4400850d272521b6a3a941c8f2f150405c81910f2e437a431c2e919651fe60c886fa8feb00a400b812f07c11dae886942e894f064496a84a70f3106360c683368ed3153c9f04751856e418a0acd1bb02b11d3602293228e1b1a54148c2e505211c0617486ff82861af65ef863da37648ca2e2c63d0c2516e635396a28b17050c17483d715dd12a67c38db0894f1d24a17444586fe20a221ac04502690e7e029839e87d713b41f2c14325610f760128029034a4ec21dac47d26d10c6eb328bdc861f01dc0cc90f685ab14f4b4a429d8a824e1212dc34920c90606374819f04b6533481c416d8e2e0ab438840ff83a606c206bc4ef28e103562a686dd1775024e24388a080ff0c5c14a8272800b01fc1ee823d01aa38440028f4f009e024c7e48f4b19ea33c406280bf086a435406b829d0681035e190831b1e8e0b247a640d5812600141ee823d01aa453c70e8f91009a2b7c7da8d190d7e3eba06ac00501a9024e00283dd047a01fc0498f4b01ab453c7ce4093812603548a78e1c81ab0aa48b14093812638447a780d51ea210b406240d5809e33d467880d51b2605b406b8f4300ca4ecc0c0958481af10bc74f804f01ae0f0c07f40d78bba017c04c8cef19e60c1415682951eb23d1c35e82d505a23d6c32e8f57088e43b44398877076a1da440080d70f3606da06ac5ad079e035474f830f049a3d0c1f282551ead0f962ec83e4861f087425440d580e2032c04c805b01d60fac7ab844721da0c3c06a43eb9b263a7c1e783eb049e3d0a1f5c5dd043a17e4a59913e871b177c22380d50c760c3e42a876a81f3013c062833b068a02fc21a86e321a900161ee823d00fe0c3c07c80050127024c1548bb922c63882002c0f900fe001404941f980b600d42db83cb03f203ac88e429d8dfe3d6a0a6c1e30132016c3a14005800a03e418783dd047a0534710829d056a458a14ec04d15be3f0c7c9803500e20df4783818302aa0a3424d820b1f0a0a7455884450969082e24d85b7071905360028035061e16dc1ee823d0b8e082c68c8e191c0a2ee40aa827b056e0a747128e1709365b8c07d814c871b03ec3a8814d8c3659ba002c0f9061e0f7411e807f000a05341c68d751a3236721c6d4b9008e38847c98adf2a223f0c15a829d1e0e0e347c2414d81f201fc049cf530cd23d6a002c5b919e233d47088d931ea6010c0b683eb085e0014047808d00ca024c0a64005800a0aac6d240f9861e0f7411e807f01f20f0c1e684a70b1616e615491630406011c6ba458b9c22364c02180fe89bb13e48e544a7894e03e41e4807f1ea219b47ad44a781f20f34253906309ba544435f8d9689bb54446d144a781f20f341e1830f07ba08f415b84a71b460fa471244a781f20f341e183dd047a1afc6cb8e1907d3011c07f438d893600fc2db874d2b8a0e3207cc30f07ba078c07c84dd009a458cab48207056a0a74154858f0b1610bc1f4809929ae129c02f85b91f120b2c7cb45b98b6e0dcc2dc803f08521fcc35f874301f63e022c5c0f9061e13748b182a92ad2162c07c830f09ba458c15495690b8a0e1c25345c581f21374ab4830f22c60a74154824b0b8a3eac7c482c91f2d171607c84dd2ad20c3c8b1827b056a0a7415485c50b6e1afc21496bd1f021fcc3c484a28b8b3c342dcc6bf1dfd13761ee830f01f216dc11e84dd20c6080ca8882051c4a003c0288d750b1e381421487f322c2213c1088e1289bb0adc1548e250d7e3862253c4dd1ec10fa675886bf1d4903e61ee823d00fe3844062807f07ba08f470880f91e86093474f8cf519e216dc207824f1eae0fa41c4802d006a00fc6c98ef700ca4ecc046816509fe56121f4c7f310a643b47ad84470cda3d4207cc07f01f2364c1c3c21d07d103e61c385dd00fe0f7411e8e110bde0c3c2db86050086129c7a4842f1d3e031405f840f294203e40ba8ef681f3017c04c820d06e6078c26a83890ce21fcc8b08743227e03e407d903f052a09d2253c23d1c22010c2ee821b094e44fc9b88e9e870f177403f83dd047a384418785b7005a00d401f8d931dee031405f9371081e0084a508e9f02ea3f2410d913f0f621fd41c384990d7e04dc15c8f588b17365c35f8da289bb1afc7b444a9849a3d0a253c5b7296910be021937087d317741e685b707cb52d4427430f8c2a01fc7a58fbf009a0f742db83730c0a078c1018d192ad209ec7d08fa707ca3c04a5d8f8d052e3e0c33983e9078610a43f98789107e128c2ee830f04963d8a1f4c673093616dc1b98fa907d210a43f987f90f1220fc44184a30be21a6c96b8b8287d30f243368f9e87cb55a47d3804d1a323e8410182af0d7e3e321eecf7107ca3dbc1f48f7307ba01fc7a282a920c63df4154820322c60814007801300a2011c70a858f0b26171c77d8d9508363ddc24d842f094e08741088f5c894f2dec8a48b7c87cb3dc41f48f730b6e0f741e1807f1e8a0f948318bb9191e3df2214c03f23010f961f282b5007e3bea1f4c07f229e3d121f3d16111010f9615a82b71df63df41f2918087bb) (ReplayFast.packedGroup 6 0x2f3e5ee89c70a2e27145e789c9131e2f5c488835306ee53a490d8109037225725eecbd712222f3c4e495bb131d2f5e28b89c50ab613f40a59583179f145c4e284fd131e2eec0e8814b243e43fc4b689c7176e0bac9fa89c29777263c913891097630d448d24517931e219442887ef0a2e3aa44b64517931e2194424884109d60ddc28b89c72c322574175958f27ee2ec228bc98f10ca211489e86e30a2e24d45e74b7b89f212ba49ac561033e4ec228bc98f10ca212442084eb0a2e153c4da8b7b05d61b2449a85f7135613fc5dd952a979f439c4884bbb8b46167495986ba976f15147984bb193861a14511c4f914452ebe7888f1d04fe0a0c7fe4ba99e123d2a49dc93b0f152e662718a2096f7136c0a5891111a22e645bd835526da25b25d1c37702120454a7489c2973304ec0db879916fb1d24a804b7b86b627223fcc68f0ff12c3e7168e4904763992586d6bf0acd2c260c79328960f01e408982fb0f0d2c162a6921123960ddc2d44b018a9a472a56fc0bd016e29a2552cea3108d2a7e2a4857894571f54a05438d8c020e32214c5af079a10a2514c12b28b927f61fd87e30f1650ba4a8c3a906fe0fecb109207089521fe0cb84f106fe02e408a887e929f4af434792fc929b04ac92247f78db21c8c8c994828ea74a7c92a471b8d0a475a2edc1431d5e0d4443d815b8fd20bac0ad42f385e6002a2b2c73f0a131524b2b929c89870ce48c3449f87ea0fc41c9918288eb038c9a743ff822614f492c43d785fe59221e2c73f10990a66a17920f2a1d06e617b9648801728a40058b0d05322a940a182f107ae2edc8b5933d06aa2fac3cd81b923ea2bba005c299154a002c5d482e3078a2f9c0fd830714520d141e3d5572a610f1614c8aa500162ea4171944283030d840cf95c10b0901d617491c480e7050c97883c702bd002e14c8aa500162f9c27685531452050c4a8894d05e247dc5e7818117c6420c27b8bd70a66435c23791f9108a211c72c8565281a0424408807500e61a14259837d01725024085841f0a120ffc3a98b7683030a64552800b27962f9a005ca2903f60a6455282f108ea1fa49148bb7116213cc0a1800b0302127c1e284c30e362f3a24fc5570aaa2fac32d8bdc83030a6455282f10a1645bc5f5873d06c206046a543c588ea22c414c8aa509e6050c1e2877f16ee122c2858be322de1514aca8bea878b0a645528143078911d614c8aa505e2050c8fa8aef24662f3c5f184fb0a8a51b2005ca2905322a940a1800b116247d41e2d5071425002e5148299154a002c03b8a12801709ec51481fb078a2f3c24384fb074e0a6455282f109e6050c4a8894d03ee002c973878123ea17bc2d785db22321fa41f6922906fa2edc23a8beb0e7a0d84b618181093d0f1614c8aa505e213cc0a18951129a2bbc03c83a907561e0400592e717ba44642f983c508ea2fac32dc73d2bd511d68b785050daa1b5c3b395fb0d350a660fd82eb08ea0a646688be68c3f3c14428447585322f9c514847517ae5a9c4238749285e187c0c88b0c88eb2f8c23a865b176d11d630f8b0d17c627f45e7819105322f9c29b945d024604a4084854b071e28a44a9894f0fee15aca5e8845015a44f4515847526f62f723fbca2905322f9c4a9894f08ba11a4b688bdd034659a230fc29917ce28a45f1861f176e065c32d8bd70ed71dacb53465b85322f9c29b89fd179e51740848b010fed187e14c8be714522f8c4fe8bcf12a6253c32d861f021204a4091866717ae0e3c2a587f7108e1d240d380ad090628ae97796d08fef0a644328be68ccf02e4b53910d034d187e5f1866717520d1430f466785322f9c514814b13fa2f3c095945d223e2f5c038846f2d4e5234a05465b83f60a645f38a2917c614dc0a589fd179e0b7432d812b28ba470c5eb834708de02e497c80cb273d196e5d483450c3e05c48f1461f85322f9c5148be313fa2f3ca2e8bd7018a11bc05c96a71ce239ec705884708fa198432d8667023220445ee8e751cee39cca0486010b5a187c3fb838a93fb28a414c8be72d2227f45094a23825612ca14cc29903a2288c586457d89fa0c6e0e89386853313f49c38bd7053228a4236831b0cda13f42be43d783f628a45528b0d14560f5c17f813f2b4a2bbc5f58ca50efd28ae0fd813f14520bfc2798be723fe45cc5f5834f037127f64248841254115f6514857d0a8e48bc5eb449f94522f5c06293e8863728a42bd854717ae031424f41b9827e06e489e81b6837328a45e7884513fa2f9ca2c81b906362f5a4fec15303660f5e0e9829985320f5c5158a231606031427e8aff090e097c2bd851b0a3e27f40fd8a9f10f61f9c3a487e5231e4af43918bd70a2650ba54fc61725d228a24fec3472a3e450c4fe8b07161202e42318e1e94570f5c27e929705320f5ca168a9f0e7a28aa54fcb0314462a7c062873d161e02e470d91e306812a861a08e1a953f07ec5ec8b07178e0d049168bb09447489c0fd4941a5d2185a49fc34d2b310a661eb84fd270e2f2414c8bd10e7a288a14cc1fb07ae13f494b8bcf244e2c149c38bc9127e0d1c1a68299175d24fe29f951d25d2221c5d18bcb0d3f1a14b2d43d787ae2a8439e81b11796573c5e48a9f127e25040fd82ff11060454a088f99179e3c3c5d182ab0d3d2a861eb8bd1153e07ec17f8aa1090a4ffc12f873f1796)))) (q (q (ReplayFast.packedGroup 6 0x1352490c1092cd523be17493da91db1b34b3848c18a6e49da45dc4eb1449187e27b854d06ee005c014861f095d1bfe4eb868f13d115b628e873685db22ecafb40cd85da03340db8355032e23b4477853d0ada0bac1a488d906ce1f9c3a481ad016e252a2b6c8ed11de14f437f8377002e00a41bc8025003e121c57f83ed0bde23042b680cf0e7a29cc49888db137a4e14490493189ca1b4c478c68f0705230624c85a30b2a2bfc3558377002e00a446082eb061204c439e908691df24c447788c1126623c2477caff090e15b45db873d14e623ba498c19706ee0dec47989cf05d60d2446c83670fce1d24a1789bb0a9659f418748ed8dfe0ddc0a9870111da24c2499c5452b2924c60de89ce91df489c48b46ff89fe13ec27b835505d623cc37f89ce837b0ddc00b8379003e06f2460c377002e0de400f81bd13ca3abc47941bd89f6121c0de456d91de065c2b6950f115e1d240cb91ef05fa24dc460942f019e24ca2b6c8ef0aaa279457f80cf176e27a433e856d13ad23be29b8d0d24f224e2476c9111d5204243f4939b096522ee92693f68eb31d641b748b78692580a41cc7e71d51203e2a18a9d0f2a22a48d6461f8c3e472a3fac377002e00a4a74903b0c3f1a9c097448d8ab6203a1c0c14b2b050bb606681b705da0e04246456d8a720fec41c43818c3e1cf400b8025019e03042aa837709de0e041fd85410fea23b4a748bb7021246fc3c791f50ada470445d456d8a8246fc3c58197017222dc2b688f491db15041fd81970aaa23b405c942f0f161e442b6881513a20dfca0448ed8c2e20e446d47f58ab60c345d14381819e0c341bb8931137a0e0447688ef20761a9c3fa4931802e00a4012801f0da6150c75487e71bd254b437b868f136d187e067861f019e24c449f88dc926315040cb8377285e4e143c58791231e2054a879409125253b4a7484f5021222dc47b8b51176d22de17f80790f0d187e49f89c08b3b0fec22f85412bf202f499340cf86ee005c1bd8025019d123617680cd036e123449f89b2891b23340cb8555002e009439e8bb1135203041fd84630a8250bc05c93850f161e444868815084218542b689b10eea12322b6c6d319aa1f8a246c8eb0e7a250c2dc87f485db03341768355135d0bb60db80cd05da1194274861f0ad90d5630f886485db0bb44dd84ef019a23641aa8ea90fca1fa48c788412a1e2794175958f0d0a588c4ee830f27ee273a1aac8f300f20d549f687e886ab5b54479430f8a963cc2176c1b7081e122422f88d9002e16742ca801f0bfe24dc04685f700f6378a0dec08907dd0336066899b036e232c23489310a6e06f417688e8837b232c49881b7019a266c27584690a6e159c42485d721022614420884706ee0de427f929b255e17bc1f68483131a1a14408874906ee065c92e94090212126c4e140cd837a24c4066830f03a2539c4d18bb7132e0bbc9fa430f819a0c34474848d175e268a066c8cb036e269c18788e90db2065c24689a30e7e2bfc0668984861f232c0de81b7002e168c012859503a213f49c39297131a03044d18bb708c602e44cb86ab17761a3c2438e8c837b232c49881b71216034418788e906aa266c0de8871134d06f6186838113462edc0de82ef132e4e5c3cd430f89e60c04187480f829612ee27e9582891f53a4a0f903a891b1b4c1bb81970a8648f44cb94e9207604243428dbd15390e0e37b8de9228d0e062af85490dba1cec3ba83dc819f151c24280bf087903361d488b70aaa0ddc1b88017004a2ec44c680c107f6118c05c8541101e53a4084925d0f1627ac25d87e3089618d4319848d091e332406680cf07020e0a407c98d0a820fec2aa899729de122c40794089777263405c8463002e009406089a306ee007c4c293a1132e2edca74903b0fea23a404582b900f235f25d8c01706f600942a3884d1bb6121427a80bf26ad2ebe2af8ba38dba152496483dc95df065c29b9137139302dc95349c789c24b7a4e2cbaf1e220a041428f12938712cc4cb49ab9b1a5aaa4c7c21104c11a5e34b883286ab11a41aa923e85130a247c0496da9fa53ca4aec791102a50224a1c701135923be0a182e9032e005c0148025003e1af430b89b7285e46ec5774517aa721e3a0dbc1b712da250c28b88ef131e2e8c488c4f32cee3aa20dbc95d1222145c477898f05fe06dc4e489430dd224d42a48545138e49a44e1495d8a2e23bc279898f05fe250c1a78ba3286906de4a1851711de263c0db877f12ba24445d194ea92bb145c477895d138e250c2a489b512da06dc3c5888b06ee4384342903b135506de4a1895d138e15248c781b7122226d4419896c936b1b8c49a41b7a27a145c477898f027e0d4c0db495d8a2e23bc52d898e9287145c477898f138a13b44a189c912ba2ec44e3495d9286272428b88ef131e271427684b123fe21144248911231e47d44ae896d0dc624d42a689c3022a47024aed50f131d250e4e2851711de250c0a1895c9287145c47789c509da263c4e395d7108e37a43a48bbb05fe49a44e18bcf12da1ba449a854b136a562c4a14bcf8a2e23bc4e284ed131e271caeb88510fde5b524aec51711de263c17f837727b64f4444889c312ba04242a692a493572f7c4e148d1890a04e228bcbcf13862f744e38517138a234427e8377002e009439f8aff109a26ac4da80c127c5) (ReplayFast.packedGroup 6 0x4d2c1a891710f9222c237fc017003e236c4f48351037a022c65789b08d9f067c498837711d2268c1788b69132e1546a749667207512eead28139033e24c424685612b0613ec27a84bb119623a44d1899723be261225dc1390ac2560c27a84fb033e24c424680cd036e12ec2ba85730aa223d44e886cf13d115462468139033e24c40db859d06ba1bfc2a889ad110623aa37fc351217515464668467019e233a25dd1e50271123609c85610296154425d81d50aa2279409c848d1336052c0db837b0926236437f89dd2a0626ec23180b906ba4be406580f30ee61fac43d46ff83aa266c2a8842b13c9154609c848d03aa0d843749239126a266c4a592c913ba0bac1b787e70fd21d246f488412b164fdc4dd854b139d123609c814b03aa158406685a30b2a25dc27e81d12a56259424690ff12fa2edc175854312de1aac948944709ca1a3c084926726be154428f85470392071c4b594a90e56106c74b455183a25742297c14316ed0ebe8e582bb095d0e061bb8017005204bcac384b286e3045496c41d5827203340ea862312c907562b081d506e20e044d3852f11d2113c4d1819f09d6158c1bb84b1141621241a3884123ea1614266881a8703158c0ea8371033e0e0443288510fde154447b82ff06d20d1c1d784cd0b090ebe43288f7109247d442084eb06ee206a1c0c371089e07542b083af09ee0e0437f884510c91bfe8c785612b0604ec8b888f510ca4f44b4e45518ac214ba1d7c37103aa15841d7852f829613e4ac143af86e2113c1d789b114b623aa227c54d13690ebe0db84651fb221141d484eb0ac6067c1ae858502760d44a074371875e0dc449a86cb136a27d44cb93af13450ebe1b889350d9626d40ea89e90dfe47321b8c8ad0a5e07540cf8563036e0dc42a8840f075e219c266844f08562742227c865108e37a40cf88b906ba113a45cc68f1005219e0db819f03aa14bc1b885630aa2103c1d789971346107636693ae86e322b4266819f0ac606dc1bd84932a060dc44c6899706ba16140fd84ff1196515c4c24371915a14bc0ea81b724420dec24995030de213ac1b888b913ae27041fd84612ac22114423884913d6204442091f505d6563c90686c90d1223dc27f94ed1366107c20e9359017a219a456c1d509d615840db88ad1186275c4e09561109247d4ac1814b241a23da461c8ad03aa06dc91084eb0ac226344cb9561109247d4ac1814b241a23a2456c52f03aa067c0db837b0926103ca8188ad075e23744cb89a31186261246ec4eb0ac2155421589d11362219424583a9108a2ddc09d9582918740b43478b92875f269c45c89d713d21bfc2ce814b075e2372456c48303aa15841bb801706f2007c1f79583029602222cec9a713ae27a444188f683ab167437489350a5e13ac2b488510fde4acc0db88ad1186237c23081d491bf572c4c68997061e23a2461d2b306c2067c0db88f50296113e0e780cb089d075637489350a5e13ac2b4884513d6158c959840f0aa207544238811036e230c465955503f5230e37489350ac6103c2a8852f09d615a44248841108e37a43a483772b1e562c34284b30212199c46148ad8ac6054c0c0481ba1c222b453541d58dd224d42a58361033e132c26684f723aa073c31880cb03a9187e26d85848b3b1ba449a852f09d615a442491f5241a1ba449a852f09d615a44288ddf109221049598361033e06dc2ce88e91346052caea93f7039e232c08482dd01964db423481fb099602dc0c4807101e1167637489350a5e13ac2b4884910824acc2ce95f111e916763748935256614bc2758569109221041b0819f036e052c0e780cb2be6113e4a988db089b11a4af3433d8d1e1bd20eac1b729ea113422783a9135104e630f8929019a241409c92b3124504e60db833d123e04e40ea84eb0a6a159c424884112165864480837705d6563c9fb86850b39187e19e891f2442242a09cc33d123e033448281b711be04e4491853509d607542b388491082438434291a9122e050c17883771122042425a861f0a96243a30fc53509d607542b388472232206c48b8de9108a27ac1bb84b3099613dc48693590c62187c9b589288c3f1b343e888fc83ab11a445f4139923e075422e84610272243a0eac1d51216237c39c8929123e5a6400b802903ae23e4486861f122e04c498d811512020ce478048f991be13ac2aa83a91f9a5a720eac8df002e00a447c890d0c3e245c098811503aa3c3a47cc8df123e14dc3c188f88b3b288c48b433d92160bac06689051272248c19e83391262063c3718549036e234457f873f121e243438b88fd0c2a167219ec93912461cfc06689050ab624e44918377002e124c012801f12d259fca7487f5114206c40b8816f08ba54c46e688bf01ca0cf476b80e71cd525a6498818f06ee40ec8eb8917284e240249cc90b06ee005c01486f1127253a481d8bb7025e0ae434288df056613cc17f907d12861cf44944943a4e6200a49cc90b05d6245c06689052416569449448cd88c6117c466493792d20dfc4b549318ab60dec249854929ed1b3e0a182e90aaa122c27392330efe463c5bb9171075225a436789b0895b0ba425691c08d9f15244da45318d9a4572225d60b2a290ebe27084690ad621443f788471bd2446442289eb093a14c437b86f5007e143c36886cf0b6e46dc4dc844b075e)) (q (ReplayFast.packedGroup 6 0x19a469585bd03be148c24a849109a21d0432e871d1a621cdc30085d900fe347c33981f30d1e27322c4cd2d1a6a19a469589db005e3484691808d001608fc65e808318320a5468f85890e3a19cc69a85bd03be197469886010bb207ca2c4c7411a69120610a80c288e70f3447a43178a32131433193c0811b34cc0178d211a460ab44b48344810709ec147870f19c500be0178d22807b17e433683cf1a5100be18b8d1b129600bc14f8d1f04960b24692402f99ee338c01e802f107a0c5c68d82dd0a4a134c28c84c5018a103c1268cdb049e092c69881cf03a607640c4856300ca010c04683c309022db46948669088e34ac23982212db64534412402f907a0c5c68d8cbd0072170c650821f0b1234acb6d87ab0ec2020c6718155005e1d0a041cd2b1942020c3a1c24d19b5020e2488497010600bc1e681531a4e014c09845898b86328410f8cbd0072252c41e83171a3612441268cdb00b602542c4802f02a60554671949729b516260ef875d0ebe1e940fe8fd30b1234cc3a182a10572347c07d8ce28b870c5c68d85c30442536469545c3862e346c1278cbd03d21484248851919ee24dc671897d130234ac2f394a50cbe094c69384431a5a170c20d8977172d260618b8d1b049e34c401c883d0b665b6c3d6886f135234b411f8601017218824bec3171a36093c6988cbd0922185c4be8d2b130234b44d4c6631a69260601c883d2db61eb4421886f0bb216cc248823f0c0217e431083c30d7e103c1bf8d3326fe349a4beccbd0a42124428c94a50cbe349c6968443143125de24d8d329297252c65083171a361244a6c896f12d21aba4a5c94b19c620f416e84d3098a01c410f815503122a424b7cd3312d71afc69549698e0a34d24a5c491092e1c3c09b80531296349c41e8cbd0a4214646968443047e106c5d2494b868a1c1c69a470f80961c3a359c70b0d650c5e4a582cb1a3e125424b8279062e348a49bc491092e011449b4953805a24e6019803d1942338c49c8cf692970b34692483d84f609f441e8d1e9273124424b893782de04c249ac491092e585a498cce702aa32b231dc2150bbd017e074805e8bbf177ca6196410c7524a6a0f82b91fc5248e33e8c5e923f106c6b046b38b921aca48bc4191ac5243e1458317138924164828e8521821064861490d8796304a482c9052196105c74a4905882a106c74748fd88da3782145cbad295e3c541458f3891f3314c1bf8c6a871b07540ec405f80be02541c648f78d1e56ca1c5c3cd071523d601a96b68fa711bc3e948cd8a762332017c02f29a50dc6270837091e713cc53545518a7e15422e2c6e70b8914ce29993bc8ecf139c3b345e389ea178a475c533138d128e14384a291c3139cab7463f881218fa46fc6772d99103639c915a815702ac206458da50e007a260c4c10b192376ac7967491b7146c89a400d86e6003246cc4f32bc923462a594a6919f118ca9e48cd89ca499a461c4f927210be627782f891731394b3948adac72593a452c5452b3d219e23796c08ff315043fc85110a1e5844a1747f98a8202e421095bf102a144c45286f88feb02e429f87491bd250bc0d3851302121eba3e4c1912bdd1db608a8ab48e571d4463c471580a20abc10143998a960e6237fc2a9040a080c2c88011046d1b3e2348de48aa3118caaa428985060a22246cb3d036f1a3c59c41a98ca64c52067c3630ca6038ca1d93150e4e1c52066c65302960d8c0719315039e135c95640b58dba1ce439940298a7a02d408d81a8803f00a40a2801f005206dc0c88865108a44f49c992271195007e01480cd003e033c24689a311ea13cc17f819106ee0d3ca1b91b92b422742246c029003e033c1bb848d11d21544a74903b02121a14929455191d21fe44cb448da44e00a200fc029003e033e913899a803f06dc01480cd0366168c0128595003e2edc35580e5244e268c4cb88cb0d1e03447588ef50aee3bac23180cf13190ace342868f1446185a09cc6cd2c2503361598139019a00a44cd92b32772269a1c0caa52ac10ace01481b3027206dc012801f01ca53f437882f311a21cfc15988cb01a2380a09cc0cd0de200a40d981b702721cfc49888d1031e075422e82f30eda3aac46742b3816e3f6a0eac5490afe2a7c0e1c4fd03a506f617f90f2827300a495a90e70f321d244b68191137657e44a540cd819a00a491389648053070c24680cd037a23840ea897702721fd44b78115002e00a409883771e7a033c57f8936838703340de81d512ee1cfc09cc1bd019a1234470897d027225bc4418964827303340de8139091a07544bb81c313022384279837720761a144a180cd037a123417888e0838723841bb896505fe070c4be926912de13d4a74903b07020ae415984bb8e7a41f20e1c8e10ac20dec24985490fea1b744b7852d0a7a04540c793d2837b075424681bd0272070c479844f139e04541bd84932a0626ec2798a6b0f021d24a78894a838706f40ea848d027223cc4ee899b14b606044f241bd836e04e424684bb099a03340e18551270e06f42cec017003e022c01280c111d226344658db31309154609c819f126216740db80cd091a12ec09d835d0aa1167609c84bb09b60d8439e931e8387136c09d819f1262070c36785510dd24c7c2b889348aa3154447a842b11ed15461bb82ff0dfe1cac2a8859c8e57) (q (ReplayFast.packedGroup 6 0xd245888aa917ee150c17481430b0a12c49ed84cd029e211c5fa91a328c9097637486dd067e0bac18384ba812b0d241a78b10808b011404a86cb05ee0da43f38de90a86491a12dc6372065070634892471146210498c40fd89ea1eea064c4f90f7501161a386dd0dd20cfc372827304b60114305825d05be1ba43728273012a1b7419f85230a3a157c3dd81c123960ddc2559473060e51943af89ab01fa174c06491dc89570b7c2e1873d2599070628e86dd0dca182c12e87bb008a0d3c3748273012a0cfc29586cb0d0a166c0e08543248e228c420958f09de565459241c1868e0704106c14b03a207220e0c2df060e1d7c0e0801b04210706097800f04210116305825d069e1ba43728273068e1b7419f852b0a3a1d0c0e081cf1b0e052ca3287bb060e0b7c82f81e5021212ac022837320e1070616f825d0c161d0c3ae86e90dca09cc1a386dd067e14ac28e81c10e4e08343af87bb02e21612393c2df04ba182c3a1875d03820d1c36e86e90dca14ac28e855f0ec21c9ca9581c1067e1eec2c28171024604a481581e926a51d860e086dd0dd20cfc372852b0a3a1eec8da85848ebb1ba41a386dd0a5607240a5875c8ebf417c168902a8ebb0cfcb144743869e1ba404a86cb24c22cb2345c17123a1182e1a780950dd2182c59586cb09ca104a305c2df0dd21b9413983470dba0cfc295860b0392052c09983070d5e3c2c82f460b812a182ca8586e90d961d0a305c2df0dba1ba419f81d10266182c55f8113060e3cb2305c133012a1b74374833f0d3204743578f3884bb0b7c37486e504e60d1c36e833f0a56133434581c904ba0b4482f817f060d0976266852b068e1a2c0e481cf0dd21b7404a834f0c16132c19f86cb04ba15d426f95050e87498461f425d8e6a097481b468b8a561ba404a834f0c16137c36584131655182e266834709f213d42c28a7f27322cb22e1c69120f5099e2a186cb0a3a1d246f481ab0c161bda04ac0950dd21b74133834f06922cba133c6dd0dd20cfc04a85c303221b2c133868b224a2b0a345c9450dba1ba4365868b224a3112345c7fb0dba1ba4365868b224a3102345c68b09fa0bdc37286dd0a3a1eec0b880d28d1714747cd87292961170e36e82f70b8625145af868b151613f437286e90a3a2cbc13982650e1a3e0c1e38b5a8b871b743748b2f0dca09cc2e1468b8dba25145af82f70dd22cbc0cb86e50a3a054c279924f16b613d43dd95750cb30c1c2e143c782e21eea133c11311b1034e837872920f902561b186e90dca09cc36e833f04b61ba437282730cb21b7419f809503a2311452380d302fe05c416f85370dba1ba428e80cd187a11a492b940d26023102069c2df0a56052c0e7906f20be0b44126902a812b1b7437482df067e14ac5618095060e16141e38a46812b1b743748ac3022625ec4bc86e504e619640d9833f029e0704183804585be3b5482f8f2d04ce04bc016804b008a39746e1809501ce016c06946598dd21b7419f852b05be0d8c0e4814b2c5118e63ee87e48c6f088c7ea45e788ee100c9898bc08b87099482f458986ba4d520f9c1f3123e35a2232c41b1a9910d60bd808e84a72e6c1ad8af6845735446a186bf1aad030ea4880c283e7105c48b41df8c0e531c2ec87c310aa18e20aac7bd0f96128a061cca7055232b2046c2cb1a3901fe1658ce08063124424b84d3098a04dc0c4402f805e344401887511a4500c66998031005e34440288d330e2a081c69085c712d500c60178d1100fe34840188d2b0b8e216c691403199c600bc688807f1a42453c693849b011a32840188491099e13142f783cd07e62f2c061815302aa32f40268d2f040634b413d82970416347a0aac4911796148428c80ad017a31d421e86650885030e26784c5011a17bc1f98ca1092208aa03fc08d19c6134c26282dd031202346508155005e34440f38491229e349c24d8a990432089468d8d2b0b8e179c03f408d811a34840178d111a1e52e42e8896e811b00bc68895110552348a041c5b3042e17742fc407f8cbe1964129403d851e030a017cd3500fe00bc65082230e8500be4a9807f007a34d404685bd005e34840ef8519098a198c334873f0cda34ac2bd85c3042e05ec3458d1b009210d203fc07f1a6a02340178d210cc634b46918589068a0d043d182ab052a0c343c48ce30946347a03fc03d0e7e34d201ecd3500fe07cc5098637197a11946508033011a16f404181fd0f5a210c3348d2b0b8600f23a1c6691a5511960f9807f1a6a02342de8a130c6e32f4021842f0cba336c6988465010624e40618d1a8c6f08fc69687071a4507ce31b81f31a4518de3348d3483e701fc69a87071a5a02340178d210a42124428c8d2b042e088c68d8ca103e6338c2328043009232f46938443047e126c20d8bd288cb00bc690806508c910d6032808883e7124424b82ab02ea10d203fcd350cd234ac03f89a90e8634a40f9874088cb5acc67b41f39a5a34d432e8d310c02170c04685bd0e3a07cc69185890f461eb442988430c6e11942fc47438cda34d2345cd2706e634b469585210922133c28c84c51a520fb421d83c9082a31dc5e4838918ea18648ca868a80ff34d4331807e8b8717742ec8d1b049e34c22c4c02f1a421f045388ce3197a0aac38741f38a46134410b95291a3501fe696808d0b12348c0178d211a6a) (ReplayFast.packedGroup 6 0x3fea19ac51f066923d627c849128b64c0a46cc6e30669227e1bc837b08a6007a136c26d22d90c9e04f83272d5a1c5a44ac8950d89226e326801f0c8118f60c8813f0c7a51ea43ac5552a41031e0108013018d21be24893f890db444ca43485b823a14f488a919a90ab00147ca43f7a6a60fda0ccc6d90331214e021842f2dc1210e2a6915f10da2c0241ec54d09691f0e05b85370f8506661ac81988bff17942ff48258042004c05f47cbaab21e2a3e1d3ef035906660cc8ba126791eee0628e6a8f6b124429647ad816e5ac23d5c357129d1e1e2c7889a8efb0ac483146518ca21ae49b546e58d0a23ea33bc6e50cee1cda3a7c6e306724c122dac5b522ad18e61a491a10c7243a23a5c35723490b6630682f125e2042c0af805b0e961d3c3e687b50946213c16c47618fbe0cba3afc5dd24291d76310886f0ef91d0e08a911124651ca629b95ef06d6579c0c787288c071b4430186f88e53032c90b4727908e5a9a35ec5432b791aa637483368d4702e43c98817261650ba345ca9b2bdd196632c868b1fca08f4718468b847e08ec72646599cfa403c11c905485cf0b9c26f4637961e08f411f8fe088a31344228460b8a9a1a8a2e9c543255116de81d9117240114368899040807716dc01d838889bf0bc41758a94897b153c22044bb800a388c7bc82391ea9108629b96c7034d0a462888513113e1082139c6a923a1099e0cb85432b9247ea12dc25b1b61097608e81131599034e00892f6808b1b74374833f04ba14340cb80450a56034c394827309760a4427c82670f32211c305820d267a2c4a148c6dd0d961cf414844bb8e52150c37286dd0dd214ac28e84bb041a1a44924950b114e1e4c54e810901921abc59c9655213112ee0cb85430d9614742e9829084e7097428681970a860114365827309761a2c25e44bb84e6097428680450dca1b7428e85432492542c453879324be2a74566810901f909ce12e850d032e011437286dd0a3a2aac91e8c030976011412e850d032e2aac91e8c030a863014305884704ce13dc5fe878316f1034e36e86e9067e097428680450d96034c14882730cb2137c27b86370d162aac602860b17fa154c42288491ab221048fa80728d17044c9308ace8c6f011412e850d01a609cc0cb85430c6d196613986cb0dba011412e850d01a60a440cb85430dca14743dd81090c6f06ac3a488470c1609742a1850d032e06ac3c791f5008a1a4440488f3159d0a46a97829110123012148c29124c231a22c1c583135509ce28e86e90dba1b94022825d0a1a0cfc06982730c6e54bc357906910120994602463784e6065c2a180c9021206ac3a488472366182ea428c048ba7032408484bd83561e544549248897713d407e826702121e0447940d38dba1ba419f825d0a1a065c2a180450dca1b2c28e95950cb6174c30584bb109a034c5268a4b149e27c4277855507f60bec43a926d097a1e2a069c25d0a1a065c2a180450c6e034c5658b07189912ee26f84f514422b340998113097518de6258b071591034e2aa86dd0dd20cfc12e850d032e150c36580d28c17150c5558c0117fa48f42aa8c03114203f424281090e9a2ffc51781ab07f601e43c58cab0fc5174e32d85430a3a13f4255884d0ba62ffc6008a2f270a2c4a2e9c51d09fa15e422e884d296212ac32d9595032e150c37286dd0dd21b2c8a08b33166e2cd45018b990aaa0fec05c942f16721e2c06495e90fc655d40b895511a2a34dc13e8d408a1b09742a180450dd21b2c28e8bed24c2309439e865b1842143427e84ab109a2c8c51e9385183d143602286e90d962fb412e9261184a196c61085550a3a565460e83a909de150c55b811305f628f403c878702ae1434297877e8b8713ac348960d26cd160e0b88f2684bb174c1b1825d008a1b743748c270ba609943728273067e170c0a5852b0a3a07242c182e502e2417a2e9c6dd008a09742e986e9184e1b2c89245d38dba2cf22e1c5c304ba011436e86e9067e1b743748c270dca09cc17186588b87011436e8ad08b070324635811d09771abc25d455f85f651ba25dc33f05db54bc79c425d808a1b74603409589da0ba41a48dc6808b1b74022809504ba0d8c9138b1e84bb097436e8095008a0bb439e8c1885db1b7402280950dd20d545fc425d8dba011404a86e917f20cfc25d40d387f650bc6ac93d4812b160c6b5809504ba14ac2af87292286074402286e90dba0cfc2a1819706920bac75482ed01a61f9c60a817f04cd160e2958095019e007c12e814b0abe1ca48a181d10a3a011437486e50dba1b2c4ab8bf7145a2fcc2a19693108e37a437b868f17ea0324094812326a9157e37486dd067e011404a851d04ba12ac2af86e504e641ac29586cb01220d8c265914321360d2416491cd0d1e41f4342868b17e9157e5fb836309770d2484d44ab83a252c204ad2270dba1ba419f8045012a12ac3948d5d1ab209743658b110a86065c25d84fd13fe196c4268b1913fa2c5a25dc0450dd202542af44ab895612ec0ec455fa4622c7225dc6e90dba0cfc39e909a89571b7437495e284bb0bac374804504ba1474365852b095612ec2af8ab3032e371c914919f09be1f9c1338ab08abf1ba4022825d0a3a1b2c29584ab09763a640a18583163a1af40cb83630b0a305491484cd04ce1f9a25dcaa92b2e2fda255c347069e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b922d7c9d108da28aa2c5c0f705fe14cc085861715fe50c4378858b05e602dc1b787e70fd21fac3a488410ee6069c0898b6f0dc62bfc39f91d7251a3034439807908da502a2c5c0f70a66042c30b8aff0b16310c63d82ff2676473c914458b81ee14cc085861715fe3abc2c58c2a821703dc2d780f70216186464d82ff061a1c6e0a189c28c33185c52d84f305fe0dbc3f491f507ca2e72085c10b01ed07062a181c083ef0bfc27989430d1a1a1c2a1836f016e1f9c3f489490e9237a442091f5035a069c9b195330326065408886190bb207da085c10b0b5f2b9c2158ae48217042c4e989d51886025c64d410b9d5e296c62040f7959a14cc3af810b05e216bc30b80f70e7e2bfc3718c4f03f601e405b92e70d0a475c94683070f7503de566875f18da31ac0fd861701ee21cc4eb861b0f0222bc3fc933b25f611742318c4f0c6235b463040f78c2e02dc279847518c22e241f280770efe1e148c7877301ee4bea2d7c2f1028631b46118833138a4ff436c8d9b115e22c48fa87d905ae0b6c13485af15fe313c99d86168b5f17746f487df0b5e308c0cb8995132231ac2a186f90626181442e87b7109e057a07bc0f7088e03ba085cc6d0aae2b34279899513222ce40c8813f2a86308c4d782f106b6462c9ce8b730e7e2bfc38d90f104ba042c62785f30a161b5c36a84c110011d7e39e865b18c21d7c1b192bf0122147429584cb09b62db442681cf189e185c43980cb0172225699d8db72c011d7e17881432b4a308c59c9655267a1e6c42091f50fb24bc40af82db043a2e22299c979112a14cc3af886510a21fbc4c0887b15cd26064bc8533112a26043afcae319321d7c17f8eaf06ba067c2c2813b13870d440adc15b06d125e644a8533159a31a436785372906211442489eb108247d44e192f102be308c2f7807106ba067c2c284cd03ba072c06580e30c2e31848fb846f017225e462748958a664b240c08895283227f44e586cf10ca0d544238c4113ae2eca4e5c9cb139a30fc04b8c9693fb31a46358c230d9e1f4c30b453393fa185c9138a8716b21b3c2998af8912b2b8c44a8abe93fb185c5668c6916721b3c4fe90d6916f065c45b4a2586c2112a3ebc5052bdd0f9e1f3869a8ebf30fc7578c988e3713cc42091f529264eec38d8c02812f050c2a182ff032e1b4c914834912221f5c3f287e70fd20444085826921b21f743a48de9108247d416d831327e647ec37c92f102be017404b868d0c0a1d7a510d10f0df1184e204861294335a9c4fecb7d108d1d863b088ae8273064409c49e988da00024eec191032e2caa433c0b910cd2246084889093b7149c294833093af37a43a4958a93a3065cafc49cf88ce4c724e3c5430f921a44b5748bb927626c2394d44926a6073236dc50b0db648540a383b116ed1b3e39488bb10e60d54367475d816e580a367c6cf03f50c4618983110c0a1d7408f46cf88ea185c3678c6091771ca41aa88bb167127161ab834918d9270e64f809518d926de0fd89b1832e57ba44ac35515991ca64d8889510e6270c6218c2310ca21144238851227a1d243f790e71656052c30b89b70e522eca4e1d221184526de23884691856599461c49b1912a26c44db47f18c4e1fc24e0c345048e40e24ded39f016e07ea4dbc623136d26ee1238332936f14dc2b18b3923c60d74b05861703f6032c07180b718c226d6234939e93674d2c5ad49b1a56a21cc0a289b12d8a032c4a28c6101a2185a4d8d3b918d926be63690ef18d525de0ec8fa888b7116c00f49458806194c99c936a912b22544a289771846260625882e924fd25de4d784b110a21fbc4d8898112ee158c0c08c6c930312c442491f5108a463c8b88980936326bc2b18c6b00ea060464d49af896221443f789af12ee2ce24d7c4b1109247d4422913d21ce26065c483eb0c2d25162b18ae5157e25144c0818115cd26064c08acc928b2b3495a8a86912b21cc4a288951362308c03a89af188526c62a7963a912b2afc56683390a9e158c316917d269a5064573868505d60d4444a494590e62514258884923ea368460184b1109247d46d08075182e26bea029622928b2afc5668ab1128a4acc573494586a225124d6c0b7034d26a62388aee90e731644d488730e7a26b20fbd215278e05040fb49ad98b226b4643842b191125f6374845090e7185c4d78b4b135a321c43981d118b22b6c52d8c89136231d41b1897c936326bc5a5887303a22b6c4d68c8718b2296c6448b6d0a3a4afa4bec65b19020ea427885552b4a30c4754834902861f946af8b7690e750b463a88732af22b6a439c9af169612ac28f820d18b221cc1b18c8890e726b44be481f90e6207a4d6c9b115b626b46448aff0c2e31d462c858b86a2162a4d8cc59244e4b1c5a549afa44e31624d6cc59244e4b245a54451833e15841b0932108a236a22afc11302860d2487193b70abd26a63118c8493030d44505497d8856321a4bdc6f10e7e0bcc06280b71cfd252697d82ff129222d24bcd5a712f212dca2a4979ab4e4cfc884497785fe0dba4b7d159075d25ae2fb838292d30c8c055852c830b13f40e8814b0309255e2a3925a885b53a421688a092a709d4793494f842e40aa4a5ce0b1e6e08f479149399bb2403411190ae926f39ec85a823d20a5247e11e8dc8922f0b7c1718a948c6f18dc8248b0f0472) (ReplayFast.packedGroup 6 0xb0c0e880b30a8a016493a812b0d0a0bac5ec836f021b489c3f387e90fea210433e958f28ba13bc5a4405985d602cc16181d117b2150c5db854509ea156c24889cb235e1a443f387e90e9237a42e987f51082491c37a8109021a046433e86c30a261b2c36886150b5a53a490080c9090a04a41cb945d2bde06b431095890b3655c4ab9867b015a02bc43580e10292035c220802b0a52016428b83472a7e249c49287468f2f517433e471b89e621048fa86c528d24f72363c2ff0e351126a2e82b922910b0e22482c301662bb4320c9f90bbf0d441759633135d142e05c8b0e8973448c32095de88a3186c5d9444985fe151427a83e0858702cc27a82c305fe15141f0d0bd25150f1e0c8854306d247a43f387e909721d244208bb10d890b0e21589fb05d6150c553836f016e1f9c5d787490a2657ba0efc35d178d068e22385de81af068c20392188167151427a871d0e7a250c32d89331142117422883c70586074493a812b0d0a53a41f0837d068e569405980d716aa2d3c59794090a8202e40cb93828167283c5338a6f14be291c2ac819105d6439c0a28541075213bc3cc879b0f3a225440087490fbe2104410850b27ca0c4c36384490166077a06bc79721ce051464180d718ed11464998545078e0b0c0e8927502561a141f083472b4a49bc5e984ef05d644c2161c3c70e7a0b0c07f43e18cb6007c49984f512861cf42a28273252a0054a8442c38a8a24cc27a894312de1cf4450865b003e049400e8597004600540f5808b0b6e57b41f086650cd624a415c82c2878f1144022873d0a8a13d417593a9067e4aec83e86b7078d114602284f512861cf42a280ff08a20cfc18382eb20f906e61a982f7037243a4b1781090fd212e4900884116dd2f66913842b14212f5e9138a0e97a7489c5924aa5946629d4503434baa5a0d2c55246bda2be123a0e0c2ff0d22070408985130ba61af444695cc97a30d8ca84412586c6192c8f581250e692eee332863686cf02e42a08bbb06cd2f3e14f82a124010b9e18482e706823e325e4c2ab17912f2e374835f0a2d0e660968398885b516c2168825025d2f261569200961f099c2318b0e978f038c326847f28bd1ca6aa2872897771f9c3f687490d464cb40d34bb38a8602f4ac995f897631a148f681aa975f150c3a48de929ba1eba5d6c73f01fd2e96128934e97472574a174ba18c5a120c5cdd36f1733101ca2e838f0906048cb68464f833e1ba41b09191089e193a5a8c3fb16a12e5e2a686a70e9e2e4e09691d096fb144c940489b8b2a168c44d45e781b2179c9a940d58e72035222dc37906f6116a398c3630e610cce38283329567132c26d8ab30b09255e1c7843e831b448c0c685a881c303848ba895696e7556c5464b698c2e1dac3674b6594ea306a5a8c45f25d92d2e30d80bd2c261f4428895a8825304a41cc4333865a50e41994b1fa3a62d3258dc52b26a92c3e34295e8960f02dc73d4af7ab8e069a3d9c7491bd21ecca17497992f23112571c19f06ba2b8a31cc3490c724a3c8744667ad4e199c3b58ae7108e0424289837d1bd2583c37b4ae781722d94b534ae58d0a474a571d19126a92b868918f6a95b7048c0949352957f0e542594ab38a3e063c91d4ab18bea310a552c7e706d1115622a801e9543275cb1b4095aab6044c04a8bfa8bcf498c1cc439b8c5a21342648ddb090a151c3b4912b1782179c1cd9370950f0df45434a9b8f6e15ea4a8c4e308be2542490c92101dd2a663268476951715549b04a8787f210ea538ca07140a02f428648958322439c44a87991d46299a535c0b90a19226e44d837b2792007a515c0bd14c9265611f8e1a86d70d44b01899506d5143628681a68fab1f540774517868a0cc20dec115037a2b7c28b41bd97a206f45ec4a138d0a51324ffc4cd129127f634288628a2f145c0d343b38e8e45140a383b310010bd617a944293ab27ec570844d154d274e51b871f148927368dd89909397489c59049c5a71a27fa30ccb1b162d0b5616a8b610c322a323c2c78513f1179e2a385e693871d74179447788ee1ad24d7c35105e60dac3ae89958fca144c90442e986a20ba24c8c9ad05e5260607193e692f74d4c9f349798e3e306242bc875115d1b96624870115d9128642b84a0869f155c96a8145227106f60a181bc85bf0b7c7af42d583221b941a782d515d50ba608a84e705d125260cf835d0b09250e39e884c922b192493d4913818a2a82477c1d1178d22561a781910eb920e623780b927451fe629e923319621d9a3eccd8704e906a61b181a92892007c1fb41a986c606a407184db03991eee3dd91d48e6b1cd439984db2dad1eee1b084db25f1194e1b0819f066d0b0e49c8a128293006c0a4912e826307b400a802703ce04c416145338a662a2a321c653003e190a168d05f20560b4483747b78a3e071a3c2c701148d145e08a84e70a2d1d7e3808c448dcb0d3c8d54619828623ba299c701165d0ba6174969a821702e430b40f78a66042cad280f70dca159430c9227122624545ad809716551b9639e95a50cb60d8c95f80910a3a14ac26584db2b2a073c4268617019621cc2a080b90dca22dc55f46e5916e30e444a8c2a8b171d2441c410b821603dc2c58619a44e2a1a085c0f70a66042c57f94310c2e162c573893f157e0d74371873f05d60d444bd91310c5a)) (q (ReplayFast.packedGroup 6 0x4f417482df0c8204f216fc42b0279050608a83d6827b489c19f8141027a0b7c29e84e500b213f453d8a0f0cb61cf44a1814b03a229bc2558a7314ce50b428f845d07f6297caff81c701964bb44a8881d00e24464b2e8184867f0cfc0a0813d0f0a0b7a19fc141027a569453d413da44e04f218dc2fd0bee574c1b7413d827a0b7c0a095a506362cbc0cb833f09fa0d4c5a7858b285d0cfead28533063723541b1831b032e3aa438087e70e92501ca1784cb12862b7218dc05915860bfc1b1873d280e4afc265851d1286050caca8c2f0ff1050618d82de827b04f427e814116c6074419f80b9270e19f219fc2df0a7a17d445b8c48828304f416f84e50a7a1a3c0a0868f09ca563c44b87ef179a2bf20a0c4fd03a24e1c33e87b3111a563a09ec2df067e141a006c2ff022a14f4272880d06de04f40a087e70fd24a143a4911923ea44cc34981a70c7e055c1e6800c867f0b7c19f86e51106581c5624507951a220c5b1433f85be14f4272848b03be0c6c4f38aed192a045417f8cb3028647042aa86930ff21dfc3c085070e920ea41d881ab034e064c006431b89ca1a3c175875885bf016430b922700b203dc16f831b00b221cc05c854101ee0cfc02c95a5116e2caa19fc1d111de244a18dc05901ee0b7c4398b5d0172016407b831b0212069c3a487e71d522ac218dc05901ee02e42a0818500e22e745e687eb116e1dcc62180ef0196298a0dcca75067e1bc418d84fd03720164963873f0c2e2a7c08e8487090a29c417943598f6e12aa19fc05903720c6c2af827b0d5e0d640e8833f2bb5157e13d8a3886b306e402c86170a7a466ca13882b0a26228c9238a0e867f016491c83470c2e466c41887ef21d10c6e02c80f723364cd441841b983720c6c37885de8637016417b81b9286603dc416827b0d5e0d640e8831b067e570c620435985ee50cc4d9431b80b20bdca1985f501ed06e618d81b906b2157c31c84e50d2a5ac47ef80b90cfa48d4593463986b213f402c88730a8202e439f8aff0eea2a7c5a28b2b08fe4f945a9878f0bae420457c455f863606e41ac86f106ce5ac405b82f286cf016439f877525662d721acc2f704f601643578359067e0d9c08e86951e723e9c0b8907a86cf09ec1ac833f00b221cc05c8367165643441338b5a86cf016413d86af03a23e9c34888d519350d661ac853d2336509cb58882b0a2602e4451867d248e23bc5a7435980b217d4ad28b5c86370bdc13d80590a8e0c6ca1980f7090a13f42bd83c503a243445ad8803266a22a218dc059037213f416f853d2336509c41585131146491c1e284fd06360d4e4a18b6285bf13f49c3894303a22d720dcc05901ee14f408e919b284e20c441585130f2a228c923899080b301642af921b10d606e41b3835305be06cc4e28a2c86a70d9c16f8353032206e443580590abe486c44d863906b24cc43a4942f2b62304231cc54517e21cfc5b695b117de208c5f942df86ce06e443580590abe486c2a2893f05bd0d9e91381b910d601642af921b0e7e1dd459088ff120223d216fc8c3162106e61b381b905be0d9c43580590abe20b439f877514010b7e02c8aff11360d9c416871d10d6157c02c873f0eea2c9caa0836501720b7c73f810911490d9e53a83668b433aa43f287e921b221042d0436786ce21ac02c855f243618e450888bf117a23d231cc55f11b601622d0c2f7069218e48718109260257321b3c0592b62226c02c855f11b6007c435921b09ea1514248855b0e7e15e422e83670dba23d401180270b42598247ac33b01a90d9e17b886b09ea1514aa083670cf9236e2a288c38e7e12aa435c05915fe226c43580590dc6157c90d86f109ea1514248855b0e7e56c446182f3108623d446780b7017a2a92467c6e31cf638f43858e95047625a4729489b80b2225627a83c490d717d42af47f580f211b499b81568abf0bac02c873f175a157c36e92be8abf01643fa84f50a8a1cfc4268b6d0de221ac44a855f0d4e58b48e59121293e03141799153017a39aa2afc89b23de27ec2af8a3a913729244f78f651459225653491ef148121ae02c87f509ea151439f884d16da1bc443586a72c5a472c890949f018a0bcc8a989be90d701643fa84f50a8a1cfc4268b6d104221aa3a6c74d0bc521ae1838e6b017219f48f78bf11eca2aea410c4f50a8a516c06080d31149206e03c807b15251fd627a85450e7e15e4ad88bad109a1bc4248855b033e1b8ca86852d060e0314179884301562eea3efc191119d145e29485168f930bacadb479d913e5182395c6ed2bb90e2e2d8838a84b34d4439540a584b202923b3c3791135194e37486528077106c01d463f8a7a1d9a094c4f9025111f623e863e80e713cc039479989e6206a3a3c53f2b251b46b1393048d87155cb4f46218a7e54da2cdc53b288d14be23192b88a2f148446d450789e614ba18fc5b3063d12fe0388fd686b30d6425f43c78a861f221cbc3490a0d0d2e93a82ad12990b0e05c8b7c82330c1c1758f8c80b30164086c1b1016719b412f4059858602cc02c81d117ad016605985df00b102ce2158059858602cc0e88059244e2d8a02cc0b30586074402c81190256151493a868505d60d2caa0810d06d104661758118869729241a58a1082330b0c0e880590166550408c41498cf6032208cc543078e2c849388b3080b3) (ReplayFast.packedGroup 6 0x2b6c8e841b982ba1094283815d019a007c1b1800d03720b7c5228a6d05664b2453b42b386920bac9fa86171d5204ac27c8543001a235c0a587e50fce1f744f58de9065e46b413186850566487493a91d30a3e29940e7935501960e545a88a5c85bf4b240ae81b9001a2ed400582eb1d524fd43f287e70fd21f743a48de91082065ca17827b02ba003428682df192d14361a48197285e00da16fcb9f05be322a173c7e9108200340a58c4505d64fdc61f812b17021fac3b987e910821f9c3a4800d254230b4a2e8c3305ce2c24a1741b9801a0bac1b18ba7176a0cec3868397069241bc7cd8be1001605fc0dc4507801a2fa2212d5cb001a1094513436b86d619f40948c98884b1094a9387eb0ee61fa442093e701ba032c4c0801f06ba00345f49103128e2f6c9b6800b05d6132c9fb8be10bce42145ea4425884a4f9a25ecadb28b910960068be906ba440c4e043dd816e24840d3420b807e082a1ebc0b714550f46062854b1e4905b60b68a3687371c1471e436ba7ee32721b3c6af284241ea1aac54b24e90c468378f8d038a3b52173ca451876421461942df89f204aca2e91d318fa1a149a4429989de30b201bc1970a861b4c9fa8036837b13e40dcc54d0b4105b6522839714ed05760ae9221001a2a8c4fb80b705d6479c282836a82bb0574311800d244e2a220aec16d0372057400681dd25920b9a0dcc00d03ba545406580e3030227520b6c00d15d62a8c4fb92c9016e2ba40c08543116e2b0201bca9d27e647ec37c80370d1a0c420aec00d158a0d5457541418a7a1504439413d8e7e11fc0ea40598e7e12140ea400da44e06e40a084fd02da003409e80590e7e2bfc1e28a9f08fe06f414c8b25168205745a1429982da00340dc814109fa04f41e2873f153e11fc02c81bd05d613bc29e91ef14022c9c59480b906fe20a403d8af0837b185c59589dd053221ca0dcc14109fa05b4006813d0de206e402c83c505e606f416f888f017a281a0decaff0c320b0c58b414182da003409e8141037a2bfc5418eaf164906f60a0805901ee05b4006813d03721cfc57f8a83037a2c520a0c36702da24fc0b6800d00b203dc38e8a7f2a8205021b3c3c300b203dc0b6800d027a1bc40dc873f05e60d9c1cd837f017a143408a8a7d06720e7eabb90a48737016407b816d001a04f40dc8b17037a2a121b3c13d0e7e1b8c02c80f702da00340dc84c3251a27f453e400d827a4b1c006415d832e1b6442b950e801b05741b3893f027a2bfc39f805901ee0e6c431868523ae28fc4b3800c873704f457f873f1572130c1cd4367827a2bfc02c80f703722ab4518895b0019057649f815d027a1cfc02c80f706ce0e7c08a82ff10c61a148eb80c5143e39ec70782ab1cd50e7e09e8aff0e7e016407b853d073627bc55d957d017211b41ce847f157a0ea488488131032175c41587ef07a20dba1ced0c126ba3a3a1cdc13d0de20bcc4f982de86cf057409e873f00b203dc2a4862d09861214426839b099a0d9c43181410d0a0d1c94685270a5612f421d930f039d0d9e09e8aff13de2af4233808f103600020aec13d00b203dc29e86f1037205740cb8eaf069a270c4f6415d827a016407b81b902ba0e7c1bf82c3145a2aa408a82ff0fe90b0e57f873f0a921bc437182f3018a02f4742937f0585057609e873f00b203dc0dc839b06ce0e745168aa917e601e408a82ff2a66119c0ae439d827a1cfc371928d0d0a0c6c1ce439f80b203dc09e86f1037228cc557968b00f204544e6815686cf17dc02c80f703720e741b38a2c873b04f402c873f01ee06e4371928d0d0a218c548433fa5d60e7c0c242c3873a1c420dec9fd23ad05b609e81bd05861cec19f84fd0eea05b4500819700b2185c29e813d0e762a7c22e86f115fe196c1e28a051412281c179837f07f657e405e95d882db0b0c1eb8197027a1bc42a4805903721cec19f877515fe196c27e83c507ba0bcc44780c5153e1b748818e7b0cca0914388816d05d61d4431b43dd963218645d18b1687af04f416181bd0e760cfc3ba84fd00b22cac27289030e762a7c22e86dd0a92156c1ee8aff0cb64b141e28b2516521894593888f06fe21dc388436795522554006433f827a1b7439d92bf0ac90b0e09e833f05864b1c50842c3867e06f402c813d058614f427e873f15fe0f143ba8a9f0cfa2cc45a4847f01720dfc5ab895d27c90cfe0de805901ee0cfc524870113f50cfe02c80f7037a04f437882f3067e016407b853d016e22da19fc97f001a2b12161d2c716b906f609e92b3037a17d427e82c3027a1bc40dc8b2114220bcc05b83390dc6152439f8aff078a2a7c8eb8717169219f422e8685084906f6161813d2b4a1cfc57f81bd027a1bc40dc8ab514761db4b448c0f132201e48d341bd827a0ce437882f300b22bfc2619577018a2b7c0de8ad91cdd0b7e19c873f098651e2161c13d00b20d9c07b413da44e0b7c161813d0bbe283a174c2eb23de0d4429e84e510f627d4b2487e50fce1fa428986d70daa046c08790d9231e1d244208725035a1b1436485d9015e1a4c90a84c1028e503a161c2eb00b204f416f82e90bea0cfc29e857d0586016409e82df05d217d419f857d03a2052c27e8a4714ce065c36c950f115e21d4537835381c6071c28f847f0af50b0e8f78c3510f60b0c4fa433f927e3102174c05901ee))) (q (q (ReplayFast.packedGroup 6 0x10cc5a4415d801a00dc0a785db16c1056e006803702a6053c0eb809504f60bfc3a08f991f520ab41558341052a0aa47e88f0f061a3e2c7ad8673022a044425181e50b7a1f3c3c487550f461a6c0ff87c124f224745b081f71419053e04a862302ba053c964800d0de209ec01b82ff02a6050c0ad8eaf0e020d24754891101ee54ec3f287e90212436442091f508660b5c16d953302be31fc134884f0be60f9a0aec14f0c46057401b8153037205b407b41b9806e0034441875e82db003401b81530c9605b41b184cb099a55fc39b416d801a192c01b815306c60bfc0b6858509b61cdc28e83e082db00dc17f851f07c1057601b800d037a056e3638c46829f00dc17f8153001a252409d816d029e4f6c0dc80f70a9a05720a7c35d02da067c01b8153001a25240a78151099a06043719191061a00dc2798153001a056c1a889e5172e03dc08a84ac82db188c0068037061a054c4a484db26da056c0b6800d006e054c4a484db26da133417f8351193a0dbc01b8153110603dc00687e70fd2275c85e854b191905b601b800d0016296c5f44119809e10ea04ac03705fe054c00681c1012a05b40eb919d068e440c1a28118812b0704174803705fe46741a8809485d3070401b82e905ea01d459042f5806e0bd40e042e990ca2124420803705fe054c006894902760c1c9ed962b01ee1a140ae854d0a0d070601b81c10676054c00681dd02310706174803702a600340e081811639070638e803702a600340e082fd053200dc0a9800d03010bf60c08b5e85d30c3401b800d05d21b1c60d42e9806e044c17482ff02a600341ff80f70a9a0bdc7b28b6085ef054c4a484cd0276053ca1f946485d300dc17f8153001a0c1c28342b3832e1bec07b419b829e066c2c241bd806e3abc0068c9d13be278c04b41b9806e054c34286a706e203da0b6c03702a60bfc0a193db01ee1834342955b02120034325836302da161426684db0ada47420b6c51f0a56558c8e8415b82860bfc0ad415d806e0bfc266813b11224742092c86510a21fbc17592a306d102160ec8084806f188c913800d024a2bec0b6827b001a049448e8919006e05740dc921b16b20ba450641b985fa0034092803723e22d7a0b6c125001a00dc1a88afb05fa057458e83050e3e50cc5968b5909f24d2c5af800d03b259247c68f8f1f3204243828259121d00de01b9227001a04945064037a44e06e40b68125001a2cb40cb827b024a00340ae82eb069200dc5af921b16b214f43458b0a806f0d2417581970a863aa434588b70fca1f9c05c87dd0e9237a401b41b9a44e0034092816d037205745968b1d0e1a06f45ac41b9a44e2d7c5968397163905b691382b3244e003409281b916be0bac1b782eb024a00340ae87e70fd221049fb8b5902562bec9508b0b168e275c0b641b98372003417b92b316c90bde0dc82b3801a049414cd2b316c106e6006812505d617ac58e8afb001a2d7c3488bcd06361f9c0068b5f0d22150c88c919b16b200345af8b470ba61ecc084816da8ba2d32092c125244204940ae82eb06a206e40b68299001a067c9f3835d01960da48a891f10fce144c28286cb0e9257e43ae8a6514ee153c19c8331062218b414d934c83730d440b681b906ba067c00682eb06d245443f387e90a26141436586cd0e922104afc875d232229dc5328a372866185c16f93090d0a5a3452e4299837209ec006835123de4544522897112ea1b341748c45243630fa0dcc00d06a20bac4e991ef06d24544b248bf70fce1fa428986cd021225e4a198749108230fca1784f90a9a47442578c330d0a0e3c14c86c482db0d4417591510d9a0bca092c623037205741b58125259205b400680cd14da007c1b1814b14ee0bac1598a452a4e1ba45718aa106de29943f4812910820b9e9fb861682db05b40068a3705ee50cc30b84f9065e15342d08a4482db003451b82f7068a29dc348816d033e2f2c9b694330d6e544c30b917f104a3c5c1eb8a651cf2186ca358e74824b05740dc836b06ce4b241b180cd05d60f7409280b7001a0dbc3f382e70e9226c49f99444824b003417583dd068202dc066801f06c6052c27c812b096e145c28e852b095e49d40e7914f0d0a0a6c06c80dd243a5ab4092897313b20d24937412586c604949c7866328b63f8a28bc34109f20d8c066856107a239b41b7834905cd12de09584f9019a007c1b1814b0ac239740c49549104a0f440218b1a87bb4db40a584cb27ce032c1b1819f06de1f9c3f587490ee60f7412386a9052a40e21b3c15d03720dac05b800d25920d8c2b0834505d601141828e5d2b1a132c1e8836686d7003453c84b704f60034175836b2b6a14f428b8c47032e0d243454517833e4f9c1ae86e3067226ea1b5c00d05d612dc05b89e513c2052c64e8543116e0dbc62387e70fd2067c1ae952713ae21041b59354896f003405b8c1b2d62326427c85170a9a12dc2d08c46896f003405b96b119320bdc4f289e113024f9c16f8c9301962b6c3428759001a12dc277852f0f2e31fa28bc00d016e306cb588c9905ee27944f0814b193a0d143a08aa1072e39ec33e8c47104a04a4286c19f0b11141e1a284258e8241f20dcc62303710cbe1ae819f0dd246443288981003e4f9c2b0849109f215343988adb05be182c296869d0e0a2b8428b42df9302007c9f384f90a9a) (ReplayFast.packedGroup 6 0x39ec05b80fd14f10b0e11f8665216907de09984f501a64c1c73d884d0291075649e8b3a82db00dc0ae80a102da1d02092c00d14a6077405b8f01024a386a0b6c00d02da054c0fb8133180604540ea41f7801a05b46048c070d9a28bc05b8baf0f0207dc08493dd16f107de00684f31812301c36680b7175e22340a992010d0a23720eac6af05d905b60b6811302a6003418382fb1e5a034c9838e5d016e484c52a40a1806e057400680a1068a301419d873f02a600340ea8133180604540a9830705e23cca0eac6e30a9213d4006855b02a60c1c1788a2f1e4a26fa0a7c2f11cd50496069930681fb484c53b40a182ba00dc00680a118e2003408982e306760d141ff8c690a9a003407e82f7167503f61ad82da8143054c18382fb068a156c19d86e302a60ffc07b84f507a21cfc1e281491cd501d6a88820300a2060a02cc593186d00de0ae8059001a00dc62d80bd180a2b3c062807503b2386c713833b068a1c2438387050586457c26e96b118d101d60ae803700b2003403a8c69001a301462d80bd2d6101d602c8075024a003402c815d159e00dc05086e30ac2067c43784f91086153424880c5001a316c05e899906ba0b7c4c0869d01560ccc46740a182ba00dc0628059001a294c62d80bd00ea31bc1a286cd0c3639ec3e88e75114e198440b8e710aa211b4631912d18a100de02c800d006e2cec03a815d03ee294a01bc05902ba00dc0068c0518d21eb45294037806e01640068acf00ea478c092403782ba01640068acf09f200dc4218c0500ea028407e8125801a053c60240fd801a294c05b85610dc60f4471e81f1171502860068a53016e13e42b0854f180a4c243168c51014203f40ea966d29f10286006899906761c1416f403780b2003401b8b3b032231bc8778074806f01d402c800d18de30140ae803718d2047409288a70f2626b4529403780b20034567815d00ea028401b41d58cda39c201bc00d14a602dc09484f9029615841a28c6f180a39ec1e893710a56073c1a38036814301643a0409789ea10b202cc07502ba025c050805903a90b0e7088e2509760a1418e8e1683ab06cc0ea8aff0e7e00340628149027a39ec19d82ff0ff60c441618bfe85ff003430b887305d30a7463041d58e7e1af406281491cf6075419d40598366016405041f78322436c16a878b0fad02861a2800d014207dca9786af05d107de1a280a1018a052400686bd03ee38bc17f8c0717fe09941e342ff801a07c44e38b8c8143064400680a12a5e1abc17f8a2f284e185a17fc345001a02dc73c882529123ce40868c07023a31aa086d24b078d0286242810d09fa4e1c4268547068a156c00686bd025207dc17f83d126e202fc04e80a126e648048a4865d08ae0c6c93e8582863730044e78bfc85ff02dc1a2800d198a38bc17f8c0703e22e3217fc1910aae150c36683c70f161e543f188a9144107de0c8800d21de2952086c00d03ee2aaa064c1491cf5025e03a815d012e13f4064810d05fe4a5a188cbff06fe2ff20a4c00d02910bfe00681d11626280c3d68b38821b032400683452a5e1abc0868fa685d300340628e79029302dc05e8a4c821b00340e88b13167a542c59c40c9821a00340e88a03016e032439f805928f2003427e8843140602dc2ad833b0dc60f440ea40fd908620941e886df0dc61bf413b8582819300345898545068a2cf42a186cd006e1a4413386f7068e2c8c4538793034e06b4084818f0292032490086790661025e0068aab012e01cc566409781fa13d4421873f012e00344f880b709ea156c37183d1078a075627a86e31fe212442a4855b15fe56c446785b681fb00345558ad10a861b3401b86910dee0d1c4538793105e466c5668545001a2b442a1834513e202dcaf789b1034e063c55b810924024e9407e407582ba01d40ea82e885fb1e54454954c83ab00340ea8ad285eb003405b8a5684cb186c3a341d585ea13f40068a5703661cfc13281d485eb00340c88c0914ae509c6368545016e13f44d389a50ab631cc1a285430d220f1c3ca88a90dee1bd4aa686cb0c2a317c1e88129090a59b47388b9b18ce119c62a407580ea0ba60068c7080eb0034569800d167e13f40e892970bea01d216dc13f0322500c1ed42d78d9a48043d7868524e5052627c814923a10b561ad850285330a745c34269a27a597a132c00d109a11fc491829d18cd07fe49e8c5c83ef0034568835b006d07960eb8a1500fa292a0ebc07900ee2e0a0e0c11514d506f63a688211b0906e641990bd116105b60068c0918e60b8c08986912801057600681fa82b71a3c4b5414f8e3e3092092c699100501d627e855b0296560c0e8800d181231cc4d28c292b22065c132807505ca1a443f08545068e1ca204bc00d156e2aac38f8ad2812b150c4434075801a3024636807385ca50ca01bc5432a350036913807500e60494006814f123601d40398095006e054c04b8b2d0e0203dc35386dd258a1ce4a4084cb0d721adc5824097801a053c03a80730e3a0a6203ac623001a053c5af891d123201cc01b8097165a4db4265803702a6220c07b800d029e2c2c27982ff06de1d6425687e70d0a04244eb8b1e80e7057401b82ff233a056c0068153029e075c04a9541067233fc03a815d10ca21248fa8841108a154c0ad814f012a00dc0a9800d05aa2dcc03980f70212)) (q (ReplayFast.packedGroup 6 0x8ec121905680bb3afc776821504763b241218ed0801303ac2238661149e013c0258deb29d2056a003c73f0e7a197433186690cda07ec15482b70bb2001c497892b171a002401985b303c607d477386010476186c76782431d8e0174107838703c21ec47708eeb0f4a20ec2e796db0ce2059a0fac5b300660f3c2fc88610f4a07d4b6d41e3818a055650a892d113e4ed45c380d115e615f41c483f109f60fd402784d907760d0441291750b11002639f873d0cc619a433682a90cba07ec15b8007171a24b4495892f0bb2227c2ad80091d7a3b0466c83cf0c0216b430d8b830bf23a7c5c283f109f60fd41c8885f0ae2013c1dc83bb107e0d048ba867115c1002639f873d0cc619a433682a90cba07ec15b8007142a1c347a88575018a4ed41a08b8701a22bcc2be835d25f222ac1c440078bb2088c10e822502aa3b047598eb90c0216b41218eb51d3e078c0038341068a3a6c1868295055a3adc762867309461f3c3e6885d0f7e00241184155844a088c38690150e623fdc30080991ea2001c1a083451e320c3414a82ad04623fbc0aa9018856f0c7c1e182d70a7e03ac50a821f03e20ada29fcdfd047e3bb216bd0c5047e3a1a15bc0eb088e295452b8a2f149e3d9c6f58a4d02b6292c15b853f09de04ac16b43c39d7e404c71b901d088e03ac20c8a4f1ece293218fc5d90eaa2854394870904861d642d9831f07863b9c11f8dfa87870f3c07685f91be6217c02e9644863f28545c6870d01ce3a2472186010c3618ec18f8b8501a20f0c579857d07111d663ac8ebd01da37c23acc70d01ce38d2394c729047208ec6ff870d1d111d56111821d0e521cc43868eb504863aca398cfe7048612fa394c7290e1a37c411e8ec08e5338d411e90148e1b03ac22383cf149e37ac52542a98cda19a432e873d0e7e1ca43a89351229e48041f8815b0e1a458c154873101d63bcc74e8d8b1dc6126c6274731a18e4334844822529bd1c363868e0101da3ba20adca1514aa295c30b8a4b0d9a138c29d815a8e5307ec33686690cc619743988ef11dde3ba476187290476088c1e78ed31706027c83f83f08e631cfc39e865d0cc619a433681fb0eaa227c39880eb1f76432480b90c70aea031411d82230682528c412863920b208cc015849f009e379c5c14755942a295452b8dad25f6090c45888410eaa433c80f823b20b51d5611282230bee4fdc8118a4b0c2e186c1f8838f14991cc63868a151b5a090c398905d1ca208fc7f447318e6208ec11182391d211cc6811823d1c711ca67778ee91c023b0c076822314291c3607580e71d151c263848e4f01d637d2384c0e701da3b3a383c13f09da4b7222fc45f18b51c0676682391d751b263648d7c88bf117c235846118991bf66d38d8f050636fa1c5c03507151bbe231846f18c51b960068a148dbf0bc456741a5904a0692364cdbb0472369a363ce411ce635f42398e6e8d7b019c1f646a9801a266222ac37906f6115234ec24708b607ac122947c8d37382c737849b1cf1117e628845f18c51a6626981888d1b18948a5468ba002412c11c8e6c8cfb2e149da8b868cc3231c527879d269e4762320c23f1cf518e60078019017d188e04f93ce8c3b0dfc5254619a09a526c738461581d637e2307c0631789182e02f8ed48be7295403d8c528433390472e82191af917ae28e888484bb097455545e78296073a2efc1d905ed176e0ec8ba88ba72e9435a84d7275516fe4988d428b7b010caa9455fa08641dc11d8ff48953157c254902a8abf157c10a8f871fe9157e6d382131b8514ce299855f20ea084c80243c98792427c1e78dce87930f241e58dd28b43369c6ea823b1b75157e2af85328a2f145c853458b8b1640146d382251fe9162e2c5821f0442374a2c5d0750446370a2afc21b042e3fd212dc55f04b515b676e8df9047e3aea2b2d001212a08fc736455f8abe085c10e8da68abf40146e98215206514ce8198fd5044240aa297d0a7200608fc7384517a09a08ec8014515802e00944b680c08a0f00648e34503a596073a25bc32b0d0209e2256c41b159111de23b84c9259d0d660e88358834718040d1442d9aae353424d8ce68713079454a40838b7e01041c495ab01050ffe2df8041042a01741e596b5298107860f085d90c0253043d8885910761a1c30e43e787920e24ad594c487c305ec0ee435982960d621eec9f1158e01ec54a42b783ca27c215ac2b7056a594a1edc60f0ddd0e5e36688f086d700342a0854318b904e60068c6b10e604e459c4369a1de31721b3d4cf16690d261a4835185de2bca1a4c6cd23c22ce2199c00d11ce238c0ca82c9059e20dcb288b76865f14f4920883110561e5445181af0a264f5a18dc48b0c7e2a1c28a42ff90660d5c3b0409789fa025a176cc230d1e309a161c00d167a2c8c9fd8802824b003459e8b230f562ce2069c5432759025e0a59288806f00dc1768096806f0bb4050803702ba054c0898f3b0266034c98381251cf6228435e82c320190bb617680fd001a1cfc60242f7800a3e8a176c037022603f4050815302ba1cfc09242df9cba3fd411c904285b73e8c4ca8f4a83ef39747fa823f20ed05b602192f3017d03f607e816d012f028401b815d001a30140a9800d145e07dc05b8f3b1cf604540628c030a8e025a07ec15d006e054c050816d02263cec0fb80d3260e) (q (ReplayFast.packedGroup 6 0x21c9a98a9a812f068445388a3105e21049208109012e0b749fb40b3a57a275c45740a38ac6028c39e80a081471cf437880070146054c0e980e1167e056c05980f681c313cc0a9854300e2064409f923d27be03dc08484f50a8a097ca748273270e0e82051c6f10146280c5408b3f01c203942a2927502561a14a74837d03f602dc36689090a86001c0388baf100a22bc06992fb031e2d2c3188b3511a2112459b83e308ce0ea427783d281c3049434f82c28147028c0fd81490322150c37881e1035a317c3ca82650c3622a419e8c6c8147001c0b380a303f6151c0c8854301de13f4133927509223f3c342893d14ae26941e381450f161e5489e88a927261bdc63386cb01c1099e0c88559127a295c63683c7028a122c272878b0e921ffc89e83a727262a6463340a38a8e12142a194c92b22028c12f81d302de49d43d78685113a025413440a3a992151c2428267014631b2133c68f012a099c6144159816e050c273811502b2069a251c78102bd0b261648a548943042416e80968647307c59a832318bd0eee9c68a028697052c0e885450695099e272848b0a8647ec133889d015a4e2488783ba88a300344c44445801a2ce21fbc00d14790f960068a0287c7003459943c3801a292a1b4c36913e10eee369848b0a761a3c0d086f3274e229a1d2c6ad1c4504c62cb85a50d5604c21c4c833156d0da617d8a2e86930d5c55b43378c2e1a5451743259bd20682191c7cb13610c865648449158d0c7e1cc944907ed0c6e09f819123790b5e29e822481df03bc56942c9927a295a15bc1151fd648ca112c22524ed0aae1328451034e144c08495a316950a860dc8c1e853f2b24107c9f10172150c366820f03f50a565e38aca84b3151427a825883eb07440fa42598372309a112c78f0f2a20ac18d420f9696099457b41e183221b34b09836883af3f1c0fd4167890a163432a889e82b7370487a8b3c81df24f454040698a72111202ec4e50d1e14ec2504007801a001c33686690e7a1cfc034805d041e097c07b81fb01de097c07b807704be03dc29d868f07c6228c42080a727ed03be27280cb01dd017639f8069001a001c33686690cc61cf42ba857100b903be5688a55022a02dc29e81a70f1e1e44415877316d603bc1be807907e2314a02ec20f0196038c1a281fb02b603dc02e8c7300ef4a4c569405d80ba01da0adc1fb048e09640b3818d02b603140eb8389170a02e40f041d7816e07840eb807b158d056e123839926e2056a0c6ca1513e20f54525416787e20e3c062815b861218dc053c2ef09bd017602e80f680ef2e345688a5518ca0c0403b80b7113203bc629876f0ee20fc488c871b06fa18fc07b4069801a001c33686690e7a1cfc034825f04a2091c1a0834503f6029c27e857b0a3a147c19b829f052a060a053c0f7014e059c02e8ad3016e055608a832e80bb14ec34784e50d9a0e5c0d088a7114620bc420849d27ee0df41f8805d09bd029e5c68ad114aa2cf418080b70c7901a600680070cba19b433486630e7a1cfc12885750ae201a40e940a3814e4af2034c0cb049a091c0fd806914ae31cc59f83c7032205141d2406986820d14a9381fb0196227c2ad8069092249d409594e904e61a1415682a10d420df40c4934709b60fd42f680a30d9a05542988909031a02dc0c780d282ab231c25c82aa8147028c52a4069819601a40ad80a30a6203962a18348814f1b3445788b31bd21e7c0d092d51671028e5c68b3d18a601ec2fb835b1bb901a60fd834101964fc41f883f502aa0df48a784cf00d2196407280a7014614b436583211c5608941ad82c9119a2ce2155ca4d0553150c5a54225a2ba2cf210ac94114a9078e0f18d7a841f07441a281f589fa0614155934283c7247c6dc410d8d1e04320d0c53b27ad059e4f881d304be03ae94980f6800f003432e866d000e059c50a80eb1706000423684670cf9059e39f873d0cba198c334866d000e00041a0834502ce37b46c48447034236742ba857103c64ed46268c6518ce150c36684ef072e0e0c630868507aa49d456541e383f603140a48d80834300046f68d89088e156c88284fb149e03a46c08d9d104a15c40aa41678e7e0d040fd80070e7a197433180eb02ce4ed42fb8c531496313405b81a10bea2ccc1e380d10fa906862fb8c5318aa1b34525805d158e2ebc279878107c9059e0fd80c50bee314c5258c4b016e186c6c1405d8bee01741808ac681d71cfc1a28341000e19b432e86630cd2156c88283f109f60fd48a784d901d615c40b395270342286c0e9416787ea0eec1f881fb113e05540b381e1029202dc2208393118e434a0f0cd771b0608ec6bc416787ea133c0f58233046a0c94191849f285505561fa83b907e2227c06294a307221cac06b849e81d707ec58180c5029235d2003c00d0cda19a439e873f000e1d449a8914f24020fc40ad80eb02aa2e345c78b89170613bc29d839682ab17cc03d8c4f00123152075c0eb29be2e0c1e783cd217d03ae03d822500bb313c62a920b18a5002629d84e5072d001e15481fb0cda19a4331865d0e7a1cfc15b800700ba2e340048ee5218a055430d8b8480131cfc39e865d0cc619a433682a9000e017450a892d03f60adc0048ebf1dda3ab411d8575018a3b449da8825013e2e1c24f8467170501760fd82b700ba00248629013097e) (ReplayFast.packedGroup 6 0x4b2049c14f001a01dc051800702a603fc1a086dd15fe04f407b8157147a024c5254157801a070460e819702860bc43a140ff82a6053c03b80a3000e03fc07b80bd02860bc415b414f82ae1bc40a740ff8a8a25f407f415780ee196c00680a3000e317462b86dd06722bfc60f813d189613bc0cb88730752122c0ac86850df6055c56487751669056605180770cb6007c22886dd0a92001c38892110c525a3a0a7c3410283569403b413d89ea1a9c0ac4139853a2c4a096c2e90c2d047e0ff8b3480d3138c034410d9ace35c420d8cd681431264006811504b9024e0cb80a080ef003403b8a570ac600dc04980770de20bcc19c800d0146001c52683f7018a05240cb8aff0786043430b837f01423a144f8833f077504360518007025902861bf811510da18fa049c563006e003403b80a3000e0dac52b8a4d14aa024c30b80071142151427a86cd090e0f0c277818d142a49d42fb86850705024e0068a550d9a232c463848b093201749eb920b0d1e085408a889d114e0b741a389f1231e20bc0c392fb2b660f943188a4b032211ec5458a4e80ef01dc00380a3001a024c62f80a10eea2cfc14e813d18cd028600380a318be028463688a10362074459f829d2b350286639868f0146317c05c8563006e31cc0518c5f01422cfc0c881fb05fa57e2049c077012604342b1921b006d04360708077000e024c00680a3067207ec27e8a9f08ba1dd40a0832315fe129c0a0836716461a8c45994c91755024e04980e18ac600da049c077000e024c45085450932003427e80a3056a2f245e7812b29d209cc1d0834104f6001c0a980a3061a07ec06281491c7a383c6c28e6b1cb600cc07d821f023e1ddc3bc87890f5209ac2c381fc8143001c051835903a207d4a548e268127003403b80a303f6052400380c51c4e074409c80a1094e07ec0518007167a06dc04940a198ba043459a40938c363a5c74a956b02f101de006809300ee2adc569819701462b2405c85410db2001ca17878b231e55645d58a81068e031466a8a8b0529024e05180c5001a07ec03b833b0126001c0508c5f0176038409680f681c330a40518c5f10fe2bfc62a40a18146031400681fb00ee0cec0498007014202ec070812d914258b43538bc9025a40ec74b8e6b07be3a4a070c1fb01ee038449d89d081c304545358aff18390286051800d00ee024c2a480a101ee13d415040a1801a028c03b8ca9183d024e03b800d000e02840498c73185203ac450850b2b35024e0508077001a001c049814f01d613d42a281b9183a02e403c80e0829f309c629887f04b203da049c14f012603aa0a7cc27032e24eca1740a180ee0034051892318ba4a4c07b84f50a8a0a8203bc00d0146001c2b180a115922b4c01b80b906722b440fd80c51c4e074c10780768143158c050800d02ce028c06281fb000e4a4c0a480f71792053a0b3c563014213cc00680a3000e0ce462e80c50172389c0e9816703be04920b3c0070146317405c8e2708c63a3c2b7857316da314c03c80691b0a03dc3b282b92bd1056e26691e482b33fc42db41578ab2051489c933c82630ea42778559028a207a051c007014613f44264125801a3192085c00d167903beaa094c881674dc49ab40a38146151c00383c50c5a12149ff84c9071a02cc3b4966d25fe44aa059c007014612141e284f50a8e376c00680f70a7a02cc07789f1158e2b2c55b81fb13621e3c2eb9081152903be316811501ca20c43ca92c1034e065c0568c1d184210fc1be8a3d075201e4233888081cb18b431f88e106fa284a059c0f70c5a130c37181fb026623ec34280b313e21eb455540b3822a2384418875b0f2a069c05b83c306d228bc0ab829324060f3c11f8f3e8147028c00395cf109a51fc0e940a3868200340038485114203dc9ff81d31bb607ec03b8ad114aa314c03c8158812f4cac97a406380ce44aa00dc83318bd001e006800700e2158c031873f0e7a31cc01b80a315a2025c0598a550036317405c80e18a8a13d497390bd0d0a1e3ca6e92008037151427a80071f9e2b444cf89a30892141c04592cb003606e42868c268167028c07b81fb00c61cfc0518ad1000e01c40ac8a548147018c39e873f0ac600dc04b834b0bea15f462e8c6b184e065c6398c270db2052c0e884fd106622bc43a835318c9025e031873d0e7e31cc59e819114aa025c28282d4812f064439e873f03ae31ca031c0a30a861cf404b80e103f601dc031814901660aac62f40b381461cf404b80e103f601dc0318149000e01c436680b3175e128a031c0a30e7a025c0708563006e07ec03b854509ea001c7e7819f02ce1124045801b003a018c2c440778ac600dc2a180f709ca1a3c03b805d072e200c08a85ef114e23a440b882f01ca1274564837d06fe2b1c27d8bc3159615444f840e58a8e03dc34784e50916067c2a186f10aae1b34905805d072e025440182dd022a046c087889d114e04c48c78793105e1c8424e85d906fa16c4b348acb0c6627c405b833303590386378834081670a7c04bc5630e7a00dc003857d0696025c91c834703f6038463680b310e503862be868f012a317c17a861b065e12842cd4097ab22025c61181970afa21cc636854310660bfc45782630e920384084810b035d03866368c23106622c442089971326052c0e884fd243a2e249508c4f090e))))) (q (q (q (ReplayFast.packedGroup 6 0x30a206dc00b067204fc55b84b1108e1d2429b81fb000e07741fb80b7035a069c06d818f021204541a38c2303921a9c2a684cd23a104fe29b800b03f6065c09f81550962211c3a489b113a206b40d986a70292588c52b4155827e002c9648ad2812714dc04989f0827f327c03b40d393a206ca03bc53703fa1fda02ec10929e2307a005c00700ba05e4005805d00ee077a005d22100ba002c9dc8b3c8017034c02e813f13024f9c0058a55024a032c2264141816e26d209fc05d207a309a06dc845108e463c3a495170e45034e006805d000e2b4429b81430c1a21e41789483256e4f6c9ec8685184e212459e8c6b0212252442091f5099a1e648e9837d18ba2b9c52a409389d64ddc4d8405d801a01740498077000e31c202ec05d000e024c00681d480bb024c0ae8341000e1aa403b87410d9a00342a18a53016e0504a93805d18d24f9c09f80db18b50176a93814b001a001c52980b7033e1aa405886cd03420174905868f113a042416e809513d60d1c22580cb01a614444c0858918c65094b3c8c50828300340038a5303ba2b3c9498e2718d203142248c5102da55ea09fc14b000e059c23a8c62816300344cd4093801a01dc058809301d607ec0c8813d14ad03ae0068b3e8127057449e800d01261b34058853501fe473430d8140812700340fd80b101d64adc0fd80b1012503ae4f88a81032204f2058c00d027e03ac03b81fb14ae02c4a42813d18be211c2898de9239a0684342835518d904fe006800703ba03ac03b8ad314ae07ec05b87411c4e47dc0aa80c518aa112463640eb885607d40c681fb000e03ac09584f92a4e1b3429a9485239a282c07f88450d0a0d1c30d89eb1446474c2258989149a04f4288813e81d701dc003818d0e8207d4075800703ba07ec10781e10632075c7d6420f800e07744ff820e83af0d1c0fd81e128a20c7412b96b8831b1b3407581d701d607d455b818d1479083e0fd89f111ca23a40588ac921f20c7a0fac1fb083a185c05886ce83af06bc51e40eb9ad601dca11819701d61b4c0eb84f90256295c3b591cd15ca317a0ebd60918d903ae00681d700ee2b4c52b84ed0fa6317c075844923ee31520ebc5351a1a07d4369830d0a6a065c1a482a72a9e469434b81ad26c61384274841903ad07fe34385b483fb0c341a6834883eb13b43a541e18a6a12c400288ec83bf003463941d786422b320d7c4eb036e1a140d782ec83971384a6841c183da07ac3298960837307ac9e68888836f14d43e341b589620dc44238c6b13ae1b3a0d9c6cf032e23020c6c4b1109247d4479810910824cec60e84f728ba06343cc41af825613e451191d3031b0df45738c1e830f185c9fa82ef142905e60068c6e80ef003403b4167825613e4003854b28ba474c2578c510d0a0ab41be84ef08ce0ea437b8189114e01c440583d282b31f743f1840107661ef4116831506260b4c7fc8800829f04ac27c8a2323a60df4a048c1e819f0d8c0e581cd0a56136cac6407783f6003403b80070682053c5128a5518de02dc065819f0a6e033c4da8124829f01dc59e8a55000e31bc0c887c28283053c59a40df8c9611e42e940b193ae1c9a03bc3410162549c374800700ee052c1b0819f144a464406580df290a211c4eb815902821b3c27c8399061e4d520a0d485108e37a488c8749108a27ac2a1800d27ae144c287813d035a02b40a0848308f2292c4dc8a4e82b3521442389d71bd21d2442289eb0dd2067c1b091912a4e150c0068149035a144428991cd03421a144398a23027f2634065898126a6315c1ca89b91895037e1a086e900ee067c1b091910162001c512814b2a4e00344cd8a53016e036c62d80df18d213e41cc935481bf001c2a1800d09ca1a3c06f87491bd2459a06fc88d255e2e2a06dc0b7000e00344cd85430c3604fc289829116961174231846d06fa318c62880df01b613fc1db96bb07dd053e34283550919044630d80bd0a86159c42388111bd24d943e84077822202c4006800703b25214423874913ae01dc1f28b35016e04f40d38513021247343429237091901dea4288491082211c4eb8749068202c40068807078e042446388cb149a4db432886b726b612e416e807705cd04460888340828313943478b67093904fe2a1800d000e02f430d95f92c261e443ca850f102a22a421186f506fa1a143478a2318d10446003800d167606440a28a53016e0f1c3c5913d036a4e4c065864b18c6251493d8c5b18a2186c2368620816305041a0800701620604049c00d15020f9494991f7012603dc1f18449166902c61a0830d10ca21248fa8841108e1d2442290d9227a150c0068191078e201c0d688c9118a27c408880b1027e0b6497241418682001c0068acf03ba294c0a09225167505060068191078e1e2c3c7913d23ea4b94ab280cb18c6245499d8c50827b150c4e49484825b13dc55f40fface25212051c0051f95024ea4289d7108d01de2a595f4800f00340fd8077000e569419d4007829e01dc32d80a3000e05041a086dd15fe04f404980f70eea03fc2224093800e028c0a0834100ee1b7457f813d0126053c05e85410cb6003409681b30322142427e8a9f08ba06b43c58791227a20540ab829d0c3a44220abd33d184104b657f80bd0a82196c006812d0eea2cdc591836707ca56b499289b0825b4b2454040ff801a) (ReplayFast.packedGroup 6 0x1b3cb0485370ace212442092a1171903e600680f8830311d400685370396051c2b38845231e033c0accde503f5051eb409684827f2e141778c4b170a290c62b413d831e056209dc7492c7e5172039c00d00e6300207cc18714a9036e0f681e70429034e29b81ab1b8a2da2067c83314ad029613c800a805b02940678113005a22b49ec40cf805a0c1c45680cf014a00342e18ad10ac60774b2c40cf805a22b40529443014a158c00681dd005a15844f88ad309d649944328ad1108e21243a491191082466c5668491115a0c1c362868503f626b405b8f8d0212386407c883c814b00340168aab145e12c442491f507d62de203bc633242a051c1d8880080bb0c9442340558796312a016c02d0ac6060402a84b1109247d4016805d0dba1ce412b807680bb015425888470e9200340fd853700ba309c4d88a5480bb00b41b1800d03f6015402e84b1108e37a43a484ed0a6e158c0ee80d3019e06dc37c8685000a2acc05240d38a261b4c09f83f680bb12c44238749001a034c17681b480ab00b42b18181005a4b2400681fb156e065c568813d13e100b601684b1109247d4420856300ba25240a884cd06ba066c0f08093241a03dc47990bd0f32042428e86d100aa1294184822480ef483407b402d8ac601744a48151099a024c1ae96270336067c06d81e1001a13ac43288491082069c371874f066209bc03b802d159a1a9c2a68b92805b00340fd8ac9017a00b443288511bbe211c408884509d6239c471813b03c214dc2a9848b16ee0a7c563912d0bf62b2c1fd8461083e0df4a278071281627c214fc53725a20dfc23588eb07560eb4087841f0d121a4c1fe4077801a506c34292af1529017603b81a7053e00349e580f70d4e12c442381fb0a6e017460e878316fd0a7e0d380770962211c3a48845231e00340fd80930a6e158c0cb89b113a2034c0d586a70a9a04248e884cd003618b43d38585068e1fdc52b41a78126158c08ac741236101de0068ab700ee2b4a02ec749001a045407b914900ba10ca08ad1190e92003408a863f034e0df405680bd2506307a14acfb320f907fe8e681ff01ff14d407f429385d60d420d2c09d03490a4639c868c82f30dec0bc416d92da05b2139c093209d082e143820a84d7024ca8c4269800e54d2133c0930ea5099604994ac84bb024c6844259800e3be212bc093151d08b604982c4844b024c163421581260afa107c093057907f6049834483eb024c19d41e18b4e1d9a0ebc0930d650756049870e8393024ca8841b38126458a0c7c5550db506361ba84c081af008c06b40f9812603e20bcc129173105b60948ba08187030ca45400b80160b020afc09329c9055e00594e2827f150caf740e581c6007c9a940db8dda4e52049c09300160ce4003800d03f6309406d921b18d214f452989b10f1644f409f8c71259203920a1c62d0a9e4d3c23c8769261e2f0209fc093001a002c00380db0672309490d8c6903f614f445d8a5281cb4cf459d40dfa6222f0206dc00d000e002c04986a901622b3c06d873925924b1436f8b3b0c4a0c6c2dc8c6881b7002c19c8093000e0034612819703f631c42ab86d901b6294c0ee80b701be316c062854113a232dc3c587e315160fe4a8f8c6281bf036c24180db00160ce40498007001a309463886d90aae2b3c0cb854f0c5a112416b8c6881b700340058093000e31c45678339184a314452980df01b6550c59d40df800e024c005800d159e3144529807903f60ce461285af18b5036e003809300160034567807909e2155c19c8c2503f611d463183a90286057c3bf878116ee1d2428089b08127003404940b3859e33f2049c00b03f60ce429b80b301262c8c0c883f7016e06b43c58749227a211c06d8ab72436437461140dbad2230740c890d72aca4b9460f91071841024e0598537001607ec003819703b2024c90d80db0e72037c0a4816d035a1e2c89e933d166a20e422240df80161ce436e96232c4a0ae49ad92c481b7002c049921b032e02cc29b81fb16d24374423874913620f943ab8a56812702cc0cb853703f6036c00580930e721c740cb80b30a6e07ec19c840f0c5a16e407286cf13e22a0405b89b127461e2c06f8469227a055a049c197016614dc0fd809301b705240d6878b0e9244f4423933d166a280c86b8a80812702cc00581fb01b604fc98487570126295c4d48c54827f103c0fd86cf278a024a06dc62d0a9e103c0cb853703f6154c5018a81167e2bbc36c845d08e208941f193090d9d02ce00581fb027e0ce41fb80b701b6486c61184e10a6e437442388490e9221040d681a7031e144c0598c1f15ce126c0aad2af16fd02ce005833907ee0554005862d0a9e486c19c8c2321ba21148c7814b0e461c841a38631039e032c0bc8c2108f21da4201966d076a013c05941798016486c19c8c2309c211a4586416d8016486c29b81fb029206b43a4884702da1bc4b3d88c71196293427093a307021174527840d0c9211f435b86250bf619ba0b6c537039605b42b3954b08d6292a0b6ca4d2d22312a09fc1970016036c90d853703f62da486e88470e9226c409f8167a592295a09fc00b0a6e065c06d921b16d2138491540e5801618b407296230b721a1415940e58a9e14dc0fd8a5713622bbc238878f08ba315441580e5261231b206dc00b067204fc06d8155a592)) (q (ReplayFast.packedGroup 6 0x3430b8a5509d62194347884910824abc50a405780ba00344d2805680ef006c0068c27290a212442084eb05da0552039c49113722d441fc961514990176016814b0ac214dc03b819f010e13fc02e807301e21b8c227854d10de58d41fc80af2d4e11bc05c88471022107c1be84af02462b8a057c077010e017403980f1001a00b4984853727ce44b40fd80cb0282315a039c05d005a021c03b8537001a02bc2a696352436113c27f80f300e6048c8e8912d0f921a145278461281903ce463897a80e7113c4638a4d097a4f9a02ec02d00ee260402e807700e600b429b800d27ce07ec06580b710ce26d462b407380ee00b44c0840f0d9e017486e8845231e03fc03b88511bbe00b400680f321ba212442084e1001a11a4039941b0d0a043e9578b8681ff138403b871d001a015c4cf86cd0826256404992c32c4d017638e800d118e0172043c077005a260404340f3a7ce07ec06580b701e5021e043800d00ee051c0fd85370ad621446ef80b7005a4f9c06580f281e301dc38e805706ba07f4b13408780ee00b44c08077005a052c00f80af0dc6021c03b80af0dc6067c38e802d0ac214dc006805d10de0fe45258a4f205a21144f580d3ad0e4f9a057c71d001a231c0694087802a009c57140778e3a006c01685610a6e00344b080ff09d602bca4188471092210404380771846486c5f680cf183e11bc0784077810e006c0068077225a308203bc01b001a14dc0579483108e44648cd8bed0126122c043884910822044422918f09d6258438e80ff12c6257c016814b0aa6044434286930d12043c60f9409070a126c43e8513032a064c96d863500ed04462758154821f18b4241854f26661e9c38c83930d9617ac391834726e2073a043c01b001a14dca4188491082258438e80ff005a3074043921b17da0be45bf40f18172598c27c8b71160204241be930c810f02bc00d800d183a14dca4188490bae308c0438475183e0f645bf40878036003429b80af290621242eb8c1d184242045bf405d80ba003430b8a2f066e35fa02ec0af00ae1b8c016819f01264f9c1ae89ba80af003402e8c7300ae170c6044057810e003402e801b1852158c3a08056810f003402e8c73290a212442084eb18da1a3c9578b8e80bb034c2b18741005a052c2b0800d00ba13e407f819f27ce2604065801f15b6043c632886508d22114423885113d620446ef8111010e314ca2e8c5d01724944a0480f1074e0df4038917b07e6237c259408789222d444dc808718b904460168981001a319400f93e70196052ca93850d0252212c62e410f805a4f9c4c0801f15b6032c0cf84f90ac20034a429265108a27ac02b8c01021e2ff4a2e80ad17fd043e2488b5113722ffc043c3f90a963c5c375852c80af00b49f38981003e2b6c1ae84f90296024ca93850d0252015c0498563001a051c24490ac80af021c09680570312465c92140ff81a6006c016800d184e564493281af17d90176069802d0296003407f93e71302032c06c801f00ba13fc08784eb18d621944238849223221048cd8c072a4e14345c680872536219c2f78c5d0906127a087c02d13024f9c065800d083a318442586ce80bb00b44c08537001a072c2b488490bae01746298c6521022e3202ec02d13024f9c065800d028e14dc0e58569108a27ac08786cd00b9043e0068c610d9e49ac627405d8a6e01742b440ff8036003461382ed2b224732069c00d14ae00b406984f9029600340578981003e293c52a926509d628bca93850d073203e6526846101ab04440fd40cf9452033a069c00d14ae003452a841d0c2d02be00d83f6815b14dc333401b832e14dc00680ad015e006c46388650ed6211c09d8988803714dc006818f015e006c186800d1196035451740cf89fe05b4241854b071e45240bc843d26e60f4200dc0af015a00b4095945d2436024c0cb8537019e219442387491362006c3b58865109221044238de9108a13ac0cb85370aa6003462e898713162e1436980ff253617c40ff86030c02192c6aa401b90ca21148c784eb001a06043e9801a819f02bc056802d0256517490d8093093213ac0cb8537001a295452686d3030e1a1493a851b019e21a452785c108c235643368d4e819f295436985630aa61d0452b80cf1ab20d5c45791f31bd2104441a40af801a069c05784eb0a6e00349158166815f03e429b8865108e1d244d888491082211427580ad032e154c006876b01a62da40d6819b021e046c2459609015e06044ce89a1171a5994957929b18ca1a2434985f1027903e600686172c122952056c00d015a231c4c1847102b102b629b800d031e03e4186800d119628bc05680d58e3e50a452b8a5503ea0352056c4eb032e003451783c30c2e216caae96c9023a02b45268a5525a6153c316966d028d03e600680f9034f14dc0c740f9834e00b407c8499001a0f0c526967b0f7207ea0d3c02d01f213e409584990a6e00348e98685030e063e43288470e9226da0c3c02d001a2024b3d40f9801a072c07c8187031e14dc2b488470e9226c40ae418f812600341e18617149a063c1bf8739073d066e00686cf2c1231720c7c00d0786185c52692e114a9061e07c800d0396065c29b8569108a463c00d876b019d0606006903d18e503e620786cf001a072c049818122fa03e4b048c5308e20034049917d081e) (q (ReplayFast.packedGroup 6 0x166420281ae84fb153c8a78207036602c4aa34271855e0a5c90e426f8b620f9a136d61d0c5d096615782b10965095ea0f85d11a1e060a111c01b143906e631c9307085e488c5de809d02ca071a082c105065209ac1384017802e06e210fc0170521085600b85028413005c5e840d7802e035a0ffc017097107ee00b938e83c3005c3f841cb802e4d520e0c0172a1106de00b84c6836b005c36841b1802e5b420d7c0170dc106ae00b9174834f005c931419b802e2dd20cbc01723b9065600b85a88057005c0154193879237420c5c4c509a6062a0c7c18f0442253a0c7cfd504363fd2066c0cd031e08841118dcc831f4aac7ff4187a0e641e48388ff51b860ffc815418184f600da0bcc2e1122d04be085861b0223003459a405d82220a2402e41119dfa3bfc13e8ef68197032c0889061050e423a088c0cb051a09fc83640cb9e823ca41408f2e81833c6c11e8e06804f409411e8e3a803b003400e8959004e239417d801b27d62422013c01d003600344848027133e00742758959223621944c9884710921d2442096632c362dc2013c00d12b2170c00ec00d006e26644ac80270182007448480cb0fb62582065c00706be589a060c00712b2079c0f6873b133e562434885831f4d009e003895903ce009c00a81ed11ca04bc0898f2728961a140e981c1003a1cec407899e803b2564013801501820744097801c818306c4088401d800e079c00a81ed003a074446388e5022603046ed89830116032a060c0150046114406080b91c15044600381e7004e00540f681371e4e16942cb86b0819701e437e40b18a3a514a012c00d1809007e13982671f72081a00bc1110196024c058819b002e00944b680c1003e0604ad8859502ba08240fa844f03b212ea065c111032e005c01280b112da03042ca820702d902c6058800d134502c600680cb030e02c4275818f02f226343e989648197061c05885a30b4e16540c9864308b6032c0f0800d2d96242a0c9c187003e1d040c98981030e063c00b802502f203040ec8e27001a02e44c64193830e05e400f837b03ba547c006859c830f060400f837b06f22edc0ca847f04be560407181d282f305e40c381a701620604187819308621154065800d00361c1c48541a78302152c00f837721f5061e0c0801f06ee0dec2a58186833706042a6801f0aba0ddc00b837b0926024c385870309ba5a8425a41978cae065a0cac1812b5e007a0c0c179032a007c1bd80b1030200344d18997131a1a3c475951f1309065e332889e832b00340bc81e1032a53820bcc01f08fe05e20cac00d132e003400f837706f61ce44b68869131a14540c793e31309064e00688e8831f0034465418788f210f20c0c01f08f205e6326889e82db3f8c0ae4167a62e127a0acc1dd039905560068c5a829f00344964147801a2bca0a0c14708bd04fe65f8cba827b1014220413b850a3d22096cadf1cf1048e8a783ae823b13641f641118492091c22d410fa16a190480640ff9eb63f2c11f8e2681f305148b482ef23f903d644a825881e726ac880828a81e335cc6b3849b19d9035611281010429034e2418956819b4084846821f1bdd02be957937922d102b600d8036810f164c13a407784ea26aa039cdb5031101767a3827f1e91015e049826c805b0874721401b805a02bc4c080af00e600b403b801b0ac214dc2b1800d019a015c0e0864f144a032c02e84690ad621144f580d501a6033c043802d00ee158427c8537019a0174234856b108a27ac057856300ae289406580d5003600340e080730c9e034c06780ad0b862ffa06ac05d015e01dc02b864f00e601140cf84910ac2003428783f907f614b42a58bff24c23172069c9b917fa170c629405d815e015c03b864f001a01cc60085c318c9015e06680af033e00b403b84f900ba158400689a500ae319c432854d0dc621bc2348845108e0fe44f5881101a631540678c5f017250241be84af02121082066c0af00e601dc02e800d14ae193c52a85c3145d02be00d800d00ba30a403980af2592309a057c01b001a170c5f64073805a01dc90d8057019a01dc016921b00ae158c0578a2501961ba40cf801b001a07042b0853700e613ac432884513d603c423480f3171a03d406780d5170903d62488b83284a2d441fc9615027d03ce03b802d2436015c2b180af144a032c432807301e211a44288ddf10922104275812b09f214dc07980f90d0a1b0407a940c81f300b403b921b00ae02bc0a586e92a4e007c095812d15c503ce4328849108213ac29b800d255e219c34291d3027d03c60068b87001a01dc016921b00ae02bc4328849108201cc2b18a250196006c0e085612542219c62680cf18ad01ce03b802d2436015c2b180af144a032c374819f003600340e0856114aa293c2758865108a27ac0398a4b019e03e2057c01b001a01dc016921b00ae02bc0668c20815f006c0068077005a486c6138a3d290a21244208847102213ac0a7868502a901de03b92c9015e01740068c6d22363022057c077259201dc057801b00ba0034614802d0f1a003402e8b8f00ba003400d8c2910ca212442084eb255e219c342941b18bd02be03b800d00ba059a03bc02d00ae033403b408790ce317203bc05700ee021c2b18a250196003429b89bd10ca212442084eb010e003423784690d9e3194347810e810f) (ReplayFast.packedGroup 6 0x1cf401b4079801a01e400d8b1280f3286406d4069801a01a4602801b03b200947d44069801a036c0048bff017201a423f864d114211ec6018bfd062211b41ce4069801a00245ff80db1802028403481390a3e00345fe80db00122ffc05c80250956067c5558bed00f221fc60188210e9a35f2050c00d00122ffc06d8463004a2db4243854518060a745898a730266028479a4069801a30040048bff17fa01a406f8b13041a09441ac40df8752036c0a287de80d300345fe8c0101b600245ff80b9155601e403481bd1805036e0068a2e81a7164414240cf84f603ca059c77d04ad02be3408192803b036c00e408383da19ec0ca40538b9a171c33740298bca4632005c51d0669002600485470016003401480531b82185c27a908314960f5450a4053801a002407a8a548053003400481e514ad002e0068009001615f44f8400b8012079407a82c907c90026242802904be03d40f280090afa00340058acd15a22b4c3668053034222748c7838880a700a4004815b270d002e00680291606121412f80f503ca00242be80f700160aa46e08c548017097c07b8b03000e01e47cf8d9908ce002c0928dc118cd00a624280090afa02cc0298029015e198c2ba8547000e0574070808f00ae00040418399024602dc06f85a1013e35f2057c4851142014c01480b3001215f4047805701060002014c485080644ac22b84c90051020e04180ae8167034c6ed84fb00a6002407a857d0a8e1214003855b0cc6038406780b301be101ca4c843b0722453c184815681bf02fc2208061080a05b40f58245042902ce00880b281a719a46ed40cf8922034c1c7818081670054009816680a7014c0ae40af801203d40f2857d015e119c1548b83152e296c5ca40af801a2e1a041c00901ea15f40418467001a02bc07b4083801203d42be82a9001a03dc0418ac6815f04945658083860249a2029c0090afa1214003805326e255b403080831bb64dc4123809481074dc402b82470d9101868a7948f087d014e1238011049a014c21793cf009e02bc242840f000e01842d0865f010502be24295b91bb50186004857d00af00340e14053801206fc0e28255049a03d42be80e1048e015c24280070612014c02380a71cba41cc0768dc280a70c24007840f02da057c91180530952137c0c34057801215f427a80570732038202bc485114203d4004857d0a8e001c9b8806100ae02548a7848e812b198c0b640578922156c29680071cc203740da833100ae519a030d371090a228433185ea8053197442640098012100c2a38485269e193423b866301bd002e201854700c1002600480f9001a00a40f2800b012a02bc085918915a502be0f2800d015e31b40c8800d028a4e4c3cd88412c0a2e3a057c1e5001a2694068855b019e04c462a4095801a079434286910d1e3024636965b0215002e0578009801a079407a855b0ac6063459b890901fa002459c80cf2cb604ac1f1868529d2119c1d4837d001617dc579400b89de224a004c1e501d6003459b856301ea00a407e8907081e057434784e50932122c3668543016e00240d0832f012a482c44e88a71146042408d82dd231e20bc97d849d0c6a18cc2d880b309aa19c433a826300150636006802902162a04006926906022bca085c48501ee074c12f40f983ca02bc0068c66815f0d6c01492bd11661e7c96a402981ea049407a810b04da079407a82a903be2c0c0e9814501ea0aa4068840f0ab621c41ad90db273a45740dd87e511161e2c41385130a0a1b5436b87a1116a1c9431a836d133e26740678c6b09ca22e401486c3171a02bc17780f90d2613540c680fb16d50aa60068c5284db09b407a810a84db0344098c467026107964a184cb090a1cf42a38091023d01be037802a81c303d424281e50e7a03820f2c30b1142376c00688ad0d5e023ca978dcb038707941ee419386560f6a041cdcf1ba636c40c980831b4d069e0178d530476345a0c0c3f107da2ef426b860e825f314c62e88f914aa2e342f988fc823f15e40e1857e80f70034326847f048e115c294845909b2047c326847f048e4ed422b840b00f6510415b873f0c22146c22c84c92252196c003818101d62cd408586cd02ba02f409782a91cea09b41b341818cb6193412393b508fe115c15b873f081601eca208459077e0e9c89481eb0582314c277815d18ba31cc2b18181017a301c16181a70bc50b0e62e88f925d633241a742c18322196c3268247276a44a449e892318aa057405e95f90c361e3c3a3882b11ee31b203dc47f0c9a091c15b873f08ae14a422c84d9276a44a432d800d00f6047e12281ce80f7047c03d8b8f171a2e141608af2823f0f8c6258c550582314a03dc07b023e248a03dc07b1406295c52a82c183221b34b09815c80f701ec4f442bf831e36aa15ecb8308da2e1215cc27904590ade22c845709924efa15ac607013208c2159cd3f04fe33aa04bc4c50d31022e3a08f1e80c7006c529406180c2025c045406180c2018a156c16f03b90aae439861708de118c648413b9f2e04ec7c042a781260c12150c19b26d50a7e0038154850733c466f828319f50a46823908b047a398a146d2b303e90a260cb8364804b0a24003809300490a261448093001a06b65178537032221944238749035a02dc0ae42898036024c0068b12842b08dc0cf8214850b)))) (q (q (ReplayFast.packedGroup 6 0xa641494005800e05745c58065006a051c9dc8b8f0c96087c05a824522fa03140024007804a0b94003406583b200d600d8b8a8003023c0e18000800f001c0498035015900ee8108fdd043a36ba018d4fb08e25a0a003c03b001a00d4003815d054e00c403281d910aa3dbc7a4862d0472031470c4065804a001c3a08fff03e22e2c5c79265171901765c78af303322dfa018c025000e07f40fa81d904660c7402e813b260e1c2c018403b854e00ea002c0050749016e0ec935e8077024c0ae82050b2606cca45875126a254448a78bb9004a001c00982431c66032c01d81d900e900ee0ed8f931f223d841c38d96806b0a340fe4027806a08ec009803b1c5201940b680250126001c65c813f004e093412580052446030413f8e2b0cf61f640ed817d02d25612013c0350476009c009403b847600ec013c6bf004d00ee11d816d007637c412882cd1c6100ee2ee821b0c0a08ec04c913f0f620d0c118830d07360d0201ac1c90026343c2e886bf1cf1004e31b829100d2004c0f181c91cba08f4821401380d201fc31b8035079a0234009823d007640a43fe90430ec600949a88f21049a3b2c073805b02260202009ce3f1c92397404980250ea24d4410282031cd238242c98013050e10a41268e550fe6093c6fb827722aa399c18682b4811b01a41c3807f8c6e01fc11e90450302410a03fc6371cbe39240c080f880d318dc83b80690ea2423a034d077004a024c342935100d2032a01ecf3520623b6c8559003007a42a203ec24902d901be2e48294807f285c57a80d1172100c638280fe805f04cc03f83e900fe013401f806f005e001c049803103b900be03f8d19007e00bc0618096805f01fc68c8935005e00fc24881330ef6353465685bf1aa20f3456b406f80fe0574026807d007e124424b818b011a075409a82a3017a354c0378004811b00fc03f815d009a01f4017818b092204c489380f480ff01f4017849102661dec24885210a32110c439807f0cda043203fc1f31996333c20a8ccc80fb00bc24881330ef61484267851902ba195c18b866508a634bc21e849110e6185c15580bb199900be24881330ef600bc03e808d03ae01fa046c02f0cc6356a03fc66301e101f6050802f8922125c017807d005e1244099877b00fe0234152842c811b125c24a8275005d01fe0178495092e024c13a407d80a20a8c09b402f807e00bc6a48d3f00fa00941598281283e35ba03ecd53005f148428c849102661dec03e84430a4601fc121802f011a036ca0f8719198e3534a0f841b02721a3c6ab40db848600bc04685210a321244099877b088600fc06d80fb198d036e121813301b503ee24881330ef6003404b8d4d0b7e12b2046c02502ba4d443a8823d02cd01fe248849700fe01440468093026d023601f808c80ff00fc03f81c9011901fe03e85210a321244099877b088600fc04b849102661dec0468093004a2ee403f8d451986329c6728d4708360f3408b8ad480ff0b8c03f80fb198101fe13f807e81f71244099877b1a76328c69e841b079a2b5205ec1d5017901f668c803f00fa0754061d41f045501f60d9807c80df01340f38243013e000c12385911a1e01ba03ec49102661decab4842c807f01f40d9804d1a5e4dc46a9807d02ba013410385910366458c14b80bd000600bc38a95691a321244099877b085a355c69c8ce71aa2337407d8d4d041600fc0a9808f195900fe1b9803f071605343f940bd8a4a148c682407d892204cc3bd85250a421254269851900fa522c22180bd004a05743a8963d0186056c0c3823d005e38cc18c8247028a073c20d887302224f0c14f4187804a125424b827502cd056e24a849704ea056a061d63d004a125424b82770dfe056c0b3823d005d02f603e8491092e030cb2380bc818712542489416817b01f4a45818680fb0b7424881330ef609ec04982af052e0ac40c3815d001a355c6a6842d198e34e467380c30b762e2405e80fb189e01f439641878a321244099877b0a42110c0c34133a29e04ca0c0c09322bd04e60068c5c811b350c0468d38826704e409982af05760a8c0c08093045506062e38266826704e409982b109a6060488f84c5099e0fbc0498d0103ba15dc6ad4181826617446874133830204cc0624181898a133c0c083ef0cd60fca0c0d4910301061e6a98491030e10b44394181827204cc0498491030221cc6a9818788ca331a0c0c139012610b20b3ccb519a60a1c660415b99d635bc1438d3e828b359467482871a7504e626784c52a222ee41f941338906133c26283ef29720fb2098c00d1599040609881012826024c680413199e2340401281d503ea07f41418cdf063a0a3c0028d0b0e16341a080c623000a341a06ac10b01aa04044d58036825b0ae401b82771e4d04964a98036824708b47938036823704ac5bd410b844a0a2c01b40419e963e940208f9c82130f3c1e58e8281fb01c420c80ed0792296207cd077047a397207bc03f04dd03d6002956681e7374c6e1821b1b6103aea4880a1030503867488e650436391206fc2370b22167c00f406f89a6133c24b806e81b716f4aa9804702d902e63808df880830104110826e8143173479540878d1e2efc096407994be186c52c405980b21782034c203040a004c0434037801a00dc5ff8009180a006c0d68b12806f00340348079180a) (ReplayFast.packedGroup 6 0x32a066c15d000e05b4687914f0cd20fc432e820501760ac45118297040e014421f81e704a20304065c08b0555030697184590a4e102426b83bd0d060652045c0970d3500fe12d83c9007d00a6045815d010a19b405080290e721974689803b000e528c06288250c72032c06080030336176c1b1814b03f6563402780b081832094062859f080a09e42e2809f224e4c1c09480c081971cac1504029811619a4336815d007602140038741000a0c14a5180c50c72050c2a7802921fa0a6c0568529023206aa014c0c50a9e18e441294a3060a486c6818d130186052c06581a70a2e00c4015809d080e2ea40d7843b07c205fc01483a28063010c02783f1001a00c403140cb818a449c730811881870314a5185db03b20694001810101a50306ab58122817b17140cd872e81170574689803b010a054c0038a35048e090c04f912702c2013c020866b00db42d485690a51dbe07e46ec4041a16a42bc8529037070e376201dc0070cc60104050803b294608244bb403b810a01040508d13011a0c1468186650cae197c3318007018a103c31684370c7225dc0a5806d007605ec429406d82960934125806d042217a40e781cd0a4a05aa01dc03b02e23ea201dd0af007619fc85690b7214a24e4137403b8116409c808901b007603da056d43d048a2362016c02d1d0d0106046830504f6199432b865f0cc6001c0ae90af215a42dc73d8039229e343c1f896cf0082376201cce7b227640341238243007216cc76f8fed206d023600a86630159021600380a70612001404680bd000e057405d8243010a07dc8a78d0f012740ac83a94ff1b8611cc838408582ba001c05d8247048a092405e80850176027c33780a101261d040ac87bb09b65ab4ac640bd800e19a483e40bb8abe344c05ac0f9208502b6003907c814300240624099800e28d40ae4097812e42946e786630cd203f48504097921a105c6eb8d8f093621ca046c66320f90216336907c8107390473b81a31ce9007616e8015000e00740b6407f800e043c0ae405d81de525200ec15d040e01446878d13229e017400e8015000a001c05382eb00464d1c27e848f00aa19b40644055a29e0fbc09781491cea39bc6be8e710c36015203ac00d0292070c6be405d80ba343c10380510306029a02ec015000e057402e82da80e703bc2b2405d803a0312025c1d905b5007e0ee82da803b00740048015000a001c0ae80a70096007c059802385d6008a00fc009000a001c0ae806902da007c32581eb048a19dc39987370d5619b40cd854b0279012e0538d031a26007c025815709f20f42025c0a71a06012c1758639224e01d200fc51d0cf21aac09584f928ba2dec132801f04f2040c039401f8dd20cac3a08a34803b002400a8005000e0574133801d0d02007c374832b0e8201746898a34803b00246818015000e0574053801d00ba344c08582eb0c7201d65d4816f034e05cc0b180652b0a12a202ec16d229e10fc335866d052900760ae826700120014003824700ba00740348d0f040e0a8c0c1801101be4f9c0ec401d848a092400e87370d6e1ae40ff801e80d31d04087405d9a26027c983810a802b001400a860905ca029c01b8d0300ea132426c84cf00fe18bc034805c80ff197c331800700dd01d632f8663000e01bc00a82430c120b9401b8d03014e195c32f80050c5e01742f684cb09b61344034c0750f0e01a203ac12b28ba04a42a58189040e2dec6da820f020a12dc21340698cc6197c003829480bb198c32f8007052a00540f58609000a18bc0f0849505ca00dc68180830cf21a8402e8d2f08723fcc107405d802a090c30486570cc61a74002862f00120b9401b80a7048e09141138665000e0bac034820f0242049c03a8fbd1716006c02e4075a48606d49f389db010a4d5a034c009048e199403080eb002207649f3920480b300941e4821901e6010607683c2804b003415e8a14802b199432f8663000a001c00a80091142016414a401585d6029c00a8663000e057489d80eb00470bbc0324015814e057400286630cbe00540118d0305d634bc3328657000e031431c840f0012189c3158439086e046c0af804b260e4dc401281b9055a53540bb816502020fb4ac28ff30772098406b8288804b00940668064804b3e7c0208fa080470b9401b40158cc6001c0ae94a303ce44ea002c00702ba00140f681e9004600540f381eb004a528c0a78e5702da063c165865f206500962af941505bd00160068005000e05740348075001218b4012807f0cda19a4040855f048a091c121808d0127076c7c6408d82b205445de82bf006901fe012862d0a9e461c0468712804b18b42a7807f0cda009203ac069000a057403a8aff011e070c06281491af501d60038074811b55a4193855e80eb07747c6406982ba001c002806900ea024c8c3808d00ca3e32049c00722fa0574034809303b203bcb21409382ba001c034803520fa0236316800702ba19b4334807f0102157c121809f02c20afa040c04d04f901fe0fb914f087d01d60ae8007000a01a406280750cc619a40fb8013048a091c121807f0296073c3d38e8105a101fe0ec8f8c80eb001c002907c80d31cfc27e80090a922a7c06280258cca19ac00981f70e2e1c4c2e882070dc60044b564005814e0bac1778a15000a1cfc27e80090a922a7c2558b8508fe)) (q (ReplayFast.packedGroup 6 0x1c028402d8026002c00e800702ba00f42e6802d00a3014c0508249023e518c02e402d803a00f42e385cd005e004c2ad800b0b26163c003815d0cba0c1418486bb052e028427e806b005a490c02e8247010d00f6009800702ba00f432e86630cd20c2405080950a5e091c121856d017a0b6a01ec0130016001c0ae80a100a200f432f810e80a3047ca3180ef0d1500f600e8013014201442e585c90cae00242d58007048e090c184858102e205ec70683f104b6009401e4051800e01f43374013800e0574004866d018a0152005c24500160234028801d000e018400985d100b101862e38059814205b2009c009000e057400980a1029239e435f8e7280270574050801280a30574002824500160234028400b8612007402c800b0c56031202cc00b000a001c0ae8059229e55a48b18715052e02840a9874100c901660058245000a001c0ae8a3501421d02005c245003a001c005865f0b8e05b2005c00b060900a673a861b0d8d002e1b28245000a0074003815d0052173414b800b005a01463a081d9014500b60ae914f003a174451187150b9a054c003800900aa19b4af0817b07e201e400683c90116313a014c245000e057404a913a800b00742cb85930b1e001c0ae8005036e00a4334873f0e720c1418486bb1a061a943d3802d0baa0144025801d000a001c01483090b1e164c39c86bb060a340c2cb81b70d4a1e9c01686690baa014439f815d018a506c06140518b1e164c2cb81b7000e01442f3824701b241fc0b640518296163c2c98597036e001c0ae824504a205b40d381c7018a18e40b5814307220f02016c007003a163c2c98597036e001401483050d4a1e9c1848d030e721aec39f86690cda19742c8815d03de453c01782010e2a0a5c056810700a2052c0e580e504961e740e383e102d60fc41e0863900c200340a08063006a08bc05b802c80a300bc8a7836501de014412382370f3a006402c83f100e501661f08f9a80a30d9402e80810c8e4cbc4c7402984ba0c1200ec01d02ba081c102800f0cda00a401d8085000e01540288059229e054c175907d05620a5c032d0b520d642e4852820b1e7501664bb8b0700c5015600480c8803b003c3368029007601fa007c02900760214003815d003a0924122824700da016439e8055001e019411b80a90bce012a032c01d0492016402a800f00da1cf439c8243048e09140f5802900760214003815d0dce563426d84d700ca025c09381210096005c0d4816f2121025e01b9571060a033a032c059003a0914373958d048e05741248055001e01b439e87390cd2090c014803b000e0194ab884db0a5e15b40258d87039a09ac1f0825b016603a4111406580b20074122859f02ba091c01d80070052092402a800f00da1cf409182791b0e012a02ac1eb046a0a82007c085003a01640ae820700a200440078d0f00da19a48a783f1007600a4102873d0e72091c1228227000e398411b96ad25c61664ac683c10996136c0c482dd056209648a7843f03de01541b787e70fda1f148e48241012e5a641eb405982ba001c042803b005200741248247048601b4334806500f602ac10380511a1e453c24782050e7e13f4004815300b201e49a3800d00a901e68a782b1052e419c79a80cd04d101660ae8007010a00ec014801d0492091c121806d0cd2019403d80ab040e0144687914f07e2123c102873f0012016415880971afa39d41e4861500f101668a783f100b102ae00480ab0e7e156c297856d05b615c405e81f705ca00dc05d816f041e055c05781050f6902f6004817b01770524059c25b010501960368669003a090c1238245007602140038741000a0c14059814b0bce07343d383e10562003412d8064816701b43a08005060a340c334801d048e091412481eb005200ec042800702ba012c8a7802f1a1e081c158829707e2003c00887a7018202b407782370b32167c35d8073878205ac7cd406d82ba01b48a7803b0052001c087406d803a09140f581c100760924121824700520214003815d087e01b453988a109fa2a7c2bc8073021e0814687808724860a5c9a3907d05d60152043c0ef205e3b6484a90971cda017c8494073810a13f42bc851d0a321604539855b003a09140f581c1007609243378243048e00a4003815d02de05c40b1907d0bfe0b94a928037024e048410381b500e501b601d8029000e0574087815d000e021401d8029003a091c12281eb038201b410282b10166008c83e406d82a61c4c0348d0f00d9007601d8007005205b48a78087003a241421f8155003625da00ec08702ba00ec003802902da081400e80bb052e079c0428a7309fa15e428d851d0016017432580bc810f00ec003802902da057410380511a1e0214065873d030a021c02ec36500b9021e042803b000e00a40b6815d1a1e032c39f873d229e19a41f88205003a02ec1588a23052e10fc196834701a200340a480871afa39c40848c4e81a3003409740cb82ba00ec003802902da081400e80bb052e0ac41038051229e02140a980cb20ce252c85380cda13a082c85540cb82ba00ec003802902da343c8a7866907e21974102801d01760a5c158843f03ce0214066832d292a032c06080e301de03442938645032d0346ac686130335032e003815d007600a40b68205003a02ec8a780850562288c10380511a1e) (q (ReplayFast.packedGroup 6 0x3412382450492001c0ae801d00021644008873506121eec33680a70006002a008c1db0612029c7c6400d801a192c000400d801e001c0ae8011001a03149e780150012027402085de801b0034013815c802300340ae800f000e00440098936802f453ca5c80168027344c062848300a5004604780571bb10036009800d0e7a0002006c15d000e19b400a8619001e453c21f85df002214a40df8457001a006a008c1dd0296004400781e7000e057400e800106c6008c0e780b501ba0c1413882010055004600781e700320044010802f03f50056007800702ba013406293cf26e2002404e85df03ba00bc2f34013800e0bdc0ae400f806a004c32e800f003a163c00f804f002a4dc40188260802b0004003815d006a004c33180150051007e00e858f001e007c018c6390421007e00f8035000e004c331815d0002197400a826100530d8c2ed401f8026198c334866d005202c40008035000e057428b865d002a003c128809b2b1a135c35a85db006202fa009c0390026199432b865f001e001c014840f086e42bc49c8dd9201a42dc85290ad006609ba009c0390cae001c00f801d0002164c2e4961f04e6004a00fc01f02ea00e432b800f000e007400085930c561724b0f8036807300d404c4037818e04b201ac035001e027c1238249003e0054983801d0002164400187bb00b64daa01ad6dd001d00a6062800e803f001c00f80150052076c7d44029803e005400092bf06c60244295861e803f0054007800702ba19b433186690052007a017c363000100a603881dd1752449c02783f100ad007e00a800f000e18e40ee8bbd1b310056050800f800e057400a866d0cc6025412282470052007c025814b27ce073c0ce82370b22003a00dc06300361bbc0aa402982ba001c00a8663012a091c2b6866d0a5e1974004873f00f600340a48029088e39da014cc5714a2319200ac07f0cca197c003815d2276091c12190af1cf640348568edf206e03a410b86e480270c14009400b816a090c02840058002192c00e8593000e0574004873d11a6196cad284fd018a001408f858100a61474397873309ae0914125825102da527405c865f0b92172cace803f005210d413940058002057400480c50e7a192c0038665005e453c002851d0ade0154399400580021cf4a58800b008a007424395a5000a164c08d8015086a05bc6da80a4805f199403f40158cd61994000873d000e0054332800102ba0024062873d004f001c49b400b8cca00040ae8009018a1cf432580070e66091449b4001801600d400081d10082147c255866d2bc1000601a800102ba453c00e85c7002e123c2e885cd005e002406280050b26163c00386bb061200941218026804b0c240538092802f011c0478089090e13ec35e4001806a00742c98007002e198c33285c90002023c27d959d285a0c240339223044a004a000c01d002e172c332865f006a00240ae80c5000e0fc4000949d007a00240124001803a005c2e586650cbe0fc401a8009000e090c12d8025001a000200bc03500120574062801d000e05b412180170cd617f42978309011e12a40124017806a002400580c5000e05b41238245003a165c2c88017011e528424384fb046e085497c80490239005e01a800902ba002c062800702da0914123801d0b22005c008823725f2133426c8039006e00f6184858a807300240ae80c5000e19b40874037818a14bc1fa8024802f002c12282471b0e00d4004815d018a00742cb8591000e085400c801700ea133426c937c806b00d401e800b0ac200742d5858f000e057401b827b0086356c02c8949099a136c0a8806b206e00e4806810f146a2ef412482471bb242dc76f803309010166003801d0b22057402c810f000628d202cc01d0b2617241848272808700143a04037806a00140038037060605e42124035807a002c002800702ba00d4021803703e21d048064043801600d4003815d029600f400e85910b1e09ec01c80590c7208440218669146a0914123844b0005010e31c825b0a66214c02196b280b3007401e8005000e057413d80690073001c0ae86630cbe195c31590af216e031401c403d82ba001c002801d007a002a01ac00d0069015612282f68083052c0e38251228500f62e685910e8200f408a814b23c6010449b8245045208da020c04d279e4dc4b6f403d83ba1d042c785930d7600bc011907d0b8e17348a785610b1e05fc0bd806b0081002e002800700161d044bb402d8292386a014c01302ea36d4092401584860102009c0d500ee00da005c009018a00a4016800702ba002c0b6801505bd002e014802d00260024005801d000e05741248247048601ec01e86630cbe01ba01ec1f70a5e15942b6803d00aa3904717821301050156074823f08322984804403da16240d480384470426094a014c02d00260024002801d0b26163c003815d229e00bc2e685d10b8e123c01e865d0d7602840138247048600a4028d0731cba41e483b860b205500a60ae8007003a163c0028009002600b48a7802f0b9a17442e3848f007a164c35d800b0cba02840138243048e156c2cb82e5014e00dc27e820105d6021c1199527036200ac307812f029200a2013c55b016a029c27e82eb00d60144a6f814901c2392c73980270431014685990a31cf21d14828403d82ba00742e680130016) (ReplayFast.packedGroup 2 0xf0002173401d4001801e00343118001000600341218247048a0924003801d000a164411b80a90bce07647d48e1b1f463a9c7b18fa50cda017c7cf400180060034123815d001e453c00393e7000200149d481d90cda10fc0164003801e003400180092abe005c121914f000e00742e380248007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35169 : (runProg 6 (evenMask 217) (s35169,get4 s35169 0) p35169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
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
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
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
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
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
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h27 h30 h60 h64 h78 h87 h88 h91 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u120 (R u88 (R u87 Z1231 87) 88) 120)
  have u84 := (R u120 (R u88 (R u87 Z1234 87) 88) 120)
  have u96 := (R u120 (R u88 (R u87 Z1236 87) 88) 120)
  have u72 := (R u120 (R u88 (R u87 Z1237 87) 88) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s35169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R Z7453 u30 30),(R u1 Z3 1)⟩,⟨Z929,(R Z4773 u72 72),Z929,Z929⟩,⟨(R u45 Z1904 45),(R Z5610 u96 96),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2682 49),Z6898,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z163,Z3842,Z7744,Z163⟩,⟨Z1311,(R Z4927 u96 96),Z1311,Z1311⟩,⟨Z2086,Z5817,Z2086,Z2086⟩,⟨(R u113 Z2937 113),Z7016,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4204,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1433 60),(R Z5211 u86 86),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2298 45),(R (R Z6258 u16 16) u30 30),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3191,(R (R Z7179 u16 16) u30 30),Z3191,Z3191⟩⟩,⟨⟨Z611,Z4552,Z611,Z611⟩,⟨Z1743,(R Z5368 u84 84),Z1743,Z1743⟩,⟨Z2486,Z6726,Z2486,Z2486⟩,⟨Z3433,(R Z7343 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,(R Z7482 u64 64),(R u65 Z28 65)⟩,⟨Z1004,(R (R (R Z4803 u72 72) u86 86) u96 96),Z1004,Z1004⟩,⟨Z1967,(R Z5710 u96 96),Z1967,Z1967⟩,⟨(R Z2757 u56 56),(R Z6927 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R Z7778 u30 30),(R u65 Z227 65)⟩,⟨Z1340,(R Z4960 u86 86),Z1340,Z1340⟩,⟨Z2178,Z5978,Z2178,Z2178⟩,⟨Z2982,(R Z7055 u16 16),Z2982,Z2982⟩⟩,⟨⟨Z488,Z4246,Z488,Z488⟩,⟨Z1499,Z5246,Z1499,Z1499⟩,⟨(R u109 Z2322 109),Z6410,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3232 u59 59) u64 64),Z7217,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4583 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1780,(R (R Z5433 u86 86) u96 96),Z1780,Z1780⟩,⟨(R u113 Z2517 113),(R Z6776 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,(R (R Z7365 u16 16) u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,Z7584,(R u1 Z45 1)⟩,⟨(R (R Z1116 u24 24) u30 30),(R Z4851 u72 72),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z1993,Z5741,Z1993,Z1993⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z6950 u30 30),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z3988 u72 72) u84 84),(R Z7822 u64 64),(R (R Z295 u72 72) u78 78)⟩,⟨Z1356,Z5007,Z1356,Z1356⟩,⟨(R u43 Z2223 43),Z6058,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),Z7078,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4336 u86 86),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),Z5277,(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6533 u30 30),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7288,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z755,Z4648,Z755,Z755⟩,⟨Z1833,(R (R Z5467 u86 86) u96 96),Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z6833,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3524,(R Z7388 u16 16),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z7693,(R u65 Z115 65)⟩,⟨(R u87 Z1200 87),(R Z4876 u72 72),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2051,(R Z5768 u96 96),Z2051,Z2051⟩,⟨(R u120 Z2880 120),Z6995,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u87 Z345 87),Z4080,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u27 Z1415 27),Z5041,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u43 Z2243 43),Z6178,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3139 109),Z7152,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4514 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1614,Z5306,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6630,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3357,(R Z7310 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4706,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1876,(R Z5494 u86 86),Z1876,Z1876⟩,⟨(R u49 Z2591 49),Z6863,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3593,Z7413,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3656,(R Z7458 u30 30),(R u1 Z14 1)⟩,⟨(R Z933 u84 84),(R Z4777 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z1930 109),(R Z5616 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),Z6907,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3854,Z7756,(R (R Z188 u72 72) u84 84)⟩,⟨Z1321,Z4932,Z1321,Z1321⟩,⟨(R Z2097 u72 72),Z5827,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u60 Z2949 60),Z7023,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z459,(R Z4214 u96 96),Z459,Z459⟩,⟨(R (R (R (R Z1464 u84 84) u91 91) u96 96) u124 124),(R Z5215 u86 86),(R (R (R (R Z1464 u84 84) u91 91) u96 96) u124 124),(R (R (R (R Z1464 u84 84) u91 91) u96 96) u124 124)⟩,⟨(R u45 Z2306 45),(R Z6280 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3200,(R Z7184 u16 16),Z3200,Z3200⟩⟩,⟨⟨Z615,(R Z4558 u96 96),Z615,Z615⟩,⟨Z1754,(R (R Z5376 u84 84) u96 96),Z1754,Z1754⟩,⟨(R u49 Z2493 49),Z6743,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3439,(R Z7351 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,Z7491,(R u65 Z32 65)⟩,⟨(R Z1063 u23 23),(R (R Z4811 u72 72) u86 86),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1976,(R Z5716 u96 96),Z1976,Z1976⟩,⟨(R u120 Z2771 120),Z6932,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3879,(R Z7784 u30 30),(R u65 Z237 65)⟩,⟨Z1344,Z4980,Z1344,Z1344⟩,⟨Z2200,Z5991,Z2200,Z2200⟩,⟨Z2992,(R Z7060 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z500,Z4252,Z500,Z500⟩,⟨Z1509,Z5261,Z1509,Z1509⟩,⟨(R u109 Z2326 109),Z6426,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3241,Z7244,Z3241,Z3241⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4592,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u43 Z1789 43),(R Z5441 u86 86),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2521 113),Z6787,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3493,(R (R (R Z7369 u16 16) u30 30) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,Z7593,(R u65 Z65 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z4858 u72 72),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2017,Z5752,Z2017,Z2017⟩,⟨(R u120 Z2821 120),Z6961,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (R Z4011 u72 72) u96 96),Z7837,(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R u27 Z1361 27),(R Z5013 u96 96),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2228 107),Z6073,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),Z7090,(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4351 u86 86),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1573 27),Z5284,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2358 109),Z6554,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3322,(R Z7297 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z773,Z4672,Z773,Z773⟩,⟨Z1849,(R Z5473 u86 86),Z1849,Z1849⟩,⟨(R u113 Z2553 113),Z6844,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3555,(R Z7393 u16 16),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R Z7703 u30 30),(R u65 Z127 65)⟩,⟨(R u27 Z1267 27),(R Z4882 u72 72),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2058,(R Z5774 u96 96),Z2058,Z2058⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6999,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z357,(R Z4084 u96 96),Z357,Z357⟩,⟨(R u27 Z1419 27),Z5049,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u43 Z2247 43),Z6206,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3147 109),Z7160,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z596,Z4520,Z596,Z596⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z5317 u84 84) u86 86) u96 96),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6658,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3388,(R Z7318 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4732,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1882,(R Z5502 u86 86),Z1882,Z1882⟩,⟨(R u113 Z2616 113),Z6872,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3616,Z7420,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R Z7473 u64 64),(R u65 Z20 65)⟩,⟨(R (R Z986 u84 84) u91 91),(R Z4783 u72 72),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1946,Z5625,Z1946,Z1946⟩,⟨(R u113 Z2726 113),(R Z6917 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3861,(R Z7768 u64 64),(R (R Z193 u72 72) u84 84)⟩,⟨(R Z1330 u30 30),(R Z4939 u84 84),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5838,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 Z2959 60),Z7027,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u14 Z470 14),Z4228,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R Z1489 u30 30),Z5236,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2310 45),Z6298,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3205,Z7191,Z3205,Z3205⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4565 u96 96),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1769,(R Z5383 u84 84),Z1769,Z1769⟩,⟨(R u113 Z2507 113),Z6758,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3455,(R Z7355 u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R Z7533 u30 30),(R u1 Z37 1)⟩,⟨(R Z1068 u23 23),(R Z4829 u72 72),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1985,Z5726,Z1985,Z1985⟩,⟨Z2787,Z6938,Z2787,Z2787⟩⟩,⟨⟨(R u14 Z255 14),Z3883,(R Z7791 u30 30),(R u14 Z255 14)⟩,⟨Z1348,Z4985,Z1348,Z1348⟩,⟨Z2204,Z6006,Z2204,Z2204⟩,⟨(R Z2996 u124 124),(R Z7066 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4276 u84 84) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1515,Z5267,Z1515,Z1515⟩,⟨(R u45 Z2330 45),Z6438,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3260,Z7255,Z3260,Z3260⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4616,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u43 Z1802 43),(R Z5456 u86 86),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2525 49),(R Z6797 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3500,(R Z7379 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R Z7603 u30 30),(R u65 Z69 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R Z4862 u72 72) u96 96),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2038,(R Z5756 u96 96),Z2038,Z2038⟩,⟨(R u87 Z2831 87),Z6968,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z309,(R Z4024 u72 72),Z309,Z309⟩,⟨(R u27 Z1371 27),(R Z5019 u96 96),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2233 107),Z6088,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3113 45),Z7102,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4363 u86 86),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1579 27),Z5291,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R Z2381 u78 78),(R Z6582 u30 30),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3326,(R Z7301 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z810,Z4688,Z810,Z810⟩,⟨Z1858,(R Z5480 u86 86),Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R Z6850 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3569,(R (R Z7397 u16 16) u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z141,Z3818,(R Z7734 u30 30),Z141⟩,⟨(R Z1301 u91 91),(R Z4889 u72 72),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2067,(R Z5782 u96 96),Z2067,Z2067⟩,⟨Z2893,(R Z7003 u30 30),Z2893,Z2893⟩⟩,⟨⟨(R Z375 u16 16),Z4100,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z5197 u84 84),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u43 Z2251 43),(R Z6234 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3158,Z7167,Z3158,Z3158⟩⟩,⟨⟨Z603,Z4533,Z603,Z603⟩,⟨Z1678,(R (R Z5321 u84 84) u86 86),Z1678,Z1678⟩,⟨Z2477,(R Z6698 u64 64),Z2477,Z2477⟩,⟨Z3394,(R (R Z7323 u16 16) u30 30),Z3394,Z3394⟩⟩,⟨⟨Z894,(R (R Z4741 u72 72) u96 96),Z894,Z894⟩,⟨Z1886,Z5600,Z1886,Z1886⟩,⟨(R u60 Z2637 60),Z6886,(R u60 Z2637 60),(R u60 Z2637 60)⟩,⟨Z3620,Z7440,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,Z7477,(R u65 Z24 65)⟩,⟨Z997,(R (R Z4791 u72 72) u84 84),Z997,Z997⟩,⟨Z1959,Z5645,Z1959,Z1959⟩,⟨Z2743,(R Z6922 u16 16),Z2743,Z2743⟩⟩,⟨⟨(R u1 Z206 1),Z3866,(R Z7774 u30 30),(R u1 Z206 1)⟩,⟨Z1336,(R Z4946 u84 84),Z1336,Z1336⟩,⟨Z2155,Z5856,Z2155,Z2155⟩,⟨Z2965,(R Z7037 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R u14 Z476 14),Z4233,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1494,Z5240,Z1494,Z1494⟩,⟨(R u109 Z2314 109),Z6336,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3209,Z7196,Z3209,Z3209⟩⟩,⟨⟨(R u45 Z634 45),(R Z4570 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1775,(R Z5396 u84 84),Z1775,Z1775⟩,⟨(R u113 Z2511 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,(R (R Z7361 u16 16) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,Z7552,(R u1 Z41 1)⟩,⟨Z1101,(R Z4836 u72 72),Z1101,Z1101⟩,⟨Z1989,Z5732,Z1989,Z1989⟩,⟨(R (R Z2809 u23 23) u56 56),Z6943,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u14 Z262 14),Z3970,(R (R Z7796 u30 30) u64 64),(R u14 Z262 14)⟩,⟨Z1352,Z5003,Z1352,Z1352⟩,⟨(R u43 Z2214 43),Z6042,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3042 107),Z7072,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4312 u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1552,(R Z5271 u96 96),Z1552,Z1552⟩,⟨(R u45 Z2334 45),(R Z6498 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u120 Z3292 120),(R Z7263 u30 30),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R Z748 u16 16),Z4628,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1818 107),(R Z5463 u86 86),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),Z6808,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3517,(R Z7384 u16 16),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3771,Z7620,Z88⟩,⟨(R u87 Z1188 87),(R Z4868 u72 72),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2047,(R Z5762 u96 96),Z2047,Z2047⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6988,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4032 u72 72),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u27 Z1384 27) u59 59),Z5028,(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u107 Z2239 107),Z6110,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3121 45),(R Z7137 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4430 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1588,Z5298,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6597 u30 30) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3337,(R Z7305 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),Z4702,(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1863,(R Z5487 u86 86),Z1863,Z1863⟩,⟨(R u49 Z2576 49),(R (R Z6855 u30 30) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3575,Z7406,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z159,Z3825,(R Z7738 u30 30),Z159⟩,⟨(R Z1306 u91 91),(R Z4897 u72 72),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u120 Z2078 120),Z5795,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u113 Z2924 113),(R Z7007 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z406,(R Z4192 u84 84),Z406,Z406⟩,⟨(R u60 Z1428 60),(R Z5202 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2272 107),(R Z6244 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7174 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z607,Z4545,Z607,Z607⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5342 u84 84) u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2482,Z6718,Z2482,Z2482⟩,⟨Z3417,(R Z7328 u16 16),Z3417,Z3417⟩⟩,⟨⟨Z905,(R Z4749 u72 72),Z905,Z905⟩,⟨Z1890,Z5606,Z1890,Z1890⟩,⟨(R Z2651 u56 56),(R Z6892 u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3637,Z7448,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3652,(R Z7455 u30 30),(R u1 Z5 1)⟩,⟨(R (R Z930 u84 84) u86 86),(R (R Z4774 u72 72) u96 96),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u109 Z1918 109),(R Z5611 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2687 49),(R Z6900 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z164,Z3847,Z7745,Z164⟩,⟨Z1315,Z4928,Z1315,Z1315⟩,⟨(R u120 Z2087 120),Z5821,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2942,Z7017,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),Z4210,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1460 u84 84) u91 91) u96 96),(R (R Z5212 u86 86) u96 96),(R (R (R Z1460 u84 84) u91 91) u96 96),(R (R (R Z1460 u84 84) u91 91) u96 96)⟩,⟨(R u45 Z2299 45),(R (R Z6260 u16 16) u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3193,(R Z7181 u16 16),Z3193,Z3193⟩⟩,⟨⟨Z612,(R Z4554 u96 96),Z612,Z612⟩,⟨Z1744,(R (R Z5373 u84 84) u96 96),Z1744,Z1744⟩,⟨(R u49 Z2490 49),Z6727,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3434,(R (R Z7344 u16 16) u30 30),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3688,Z7483,(R u65 Z29 65)⟩,⟨Z1005,(R (R Z4804 u72 72) u86 86),Z1005,Z1005⟩,⟨Z1968,(R Z5711 u96 96),Z1968,Z1968⟩,⟨Z2759,(R Z6928 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z231 65),Z3876,(R Z7780 u30 30),(R u65 Z231 65)⟩,⟨Z1341,(R Z4961 u86 86),Z1341,Z1341⟩,⟨Z2196,Z5986,Z2196,Z2196⟩,⟨Z2989,(R Z7057 u16 16),Z2989,Z2989⟩⟩,⟨⟨Z489,Z4248,Z489,Z489⟩,⟨Z1500,(R Z5258 u96 96),Z1500,Z1500⟩,⟨(R u109 Z2323 109),(R Z6414 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7218 u30 30),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4584 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1781,(R Z5434 u86 86),Z1781,Z1781⟩,⟨(R u113 Z2518 113),(R Z6777 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,(R (R Z7366 u16 16) u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R Z7588 u30 30),(R u65 Z62 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z4853 u72 72),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1994,Z5742,Z1994,Z1994⟩,⟨(R u120 Z2818 120),Z6953,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z3992 u72 72) u86 86),(R Z7829 u64 64),(R (R Z296 u72 72) u86 86)⟩,⟨Z1357,Z5010,Z1357,Z1357⟩,⟨(R (R u43 Z2225 43) u59 59),Z6062,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),Z7079,(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4344 u86 86),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R Z1570 u78 78) u86 86),Z5278,(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6534 u30 30),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3317,(R Z7293 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z756,Z4652,Z756,Z756⟩,⟨Z1837,(R (R Z5468 u86 86) u96 96),Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R Z6839 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3525,(R Z7390 u16 16),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,Z7695,(R u65 Z116 65)⟩,⟨Z1254,(R Z4877 u72 72),Z1254,Z1254⟩,⟨Z2053,(R Z5769 u96 96),Z2053,Z2053⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6996,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4081 u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u27 Z1416 27),Z5042,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u43 Z2244 43),Z6182,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3141 109),Z7155,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z592,(R Z4515 u96 96),Z592,Z592⟩,⟨(R u87 Z1618 87),Z5312,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2435,Z6638,Z2435,Z2435⟩,⟨Z3359,(R (R Z7311 u16 16) u30 30),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4707,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1877,(R Z5497 u86 86),Z1877,Z1877⟩,⟨(R u113 Z2603 113),Z6869,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3613,(R Z7414 u30 30),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3658,(R Z7459 u30 30),(R u1 Z16 1)⟩,⟨(R Z934 u86 86),(R Z4778 u72 72),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u109 Z1931 109),Z5617,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R Z6908 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3858,Z7759,(R Z189 u72 72)⟩,⟨Z1322,Z4935,Z1322,Z1322⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5830,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2952,Z7024,Z2952,Z2952⟩⟩,⟨⟨(R u14 Z460 14),(R Z4216 u96 96),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z5217 u86 86),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2307 45),(R Z6286 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3202,(R Z7185 u16 16),Z3202,Z3202⟩⟩,⟨⟨Z616,(R Z4559 u96 96),Z616,Z616⟩,⟨Z1755,(R (R Z5377 u84 84) u96 96),Z1755,Z1755⟩,⟨(R u49 Z2495 49),Z6745,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3451,(R (R Z7352 u16 16) u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R Z7522 u30 30),(R u65 Z34 65)⟩,⟨(R Z1064 u23 23),(R (R Z4812 u72 72) u86 86),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1979,Z5719,Z1979,Z1979⟩,⟨(R u120 Z2772 120),Z6935,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R Z7785 u30 30),(R u65 Z239 65)⟩,⟨Z1345,(R Z4981 u96 96),Z1345,Z1345⟩,⟨Z2201,(R Z5993 u30 30),Z2201,Z2201⟩,⟨(R Z2993 u124 124),(R Z7061 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z501,(R (R Z4273 u84 84) u96 96),Z501,Z501⟩,⟨Z1510,Z5262,Z1510,Z1510⟩,⟨(R u109 Z2327 109),Z6430,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3244,Z7246,Z3244,Z3244⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z4596,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R u43 Z1792 43),(R Z5442 u86 86),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2522,Z6788,Z2522,Z2522⟩,⟨Z3495,(R Z7375 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R Z7597 u30 30),(R u65 Z66 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z4859 u72 72) u96 96),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2018,(R Z5753 u96 96),Z2018,Z2018⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z6962 u30 30),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z300,(R (R Z4012 u72 72) u96 96),(R Z7839 u64 64),Z300⟩,⟨(R u27 Z1362 27),(R Z5014 u96 96),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2229 107),Z6074,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3105,Z7097,Z3105,Z3105⟩⟩,⟨⟨(R u107 Z545 107),(R Z4352 u86 86),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1575,Z5286,Z1575,Z1575⟩,⟨(R u109 Z2360 109),(R Z6565 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3323,(R (R Z7298 u16 16) u30 30),Z3323,Z3323⟩⟩,⟨⟨Z774,Z4673,Z774,Z774⟩,⟨Z1850,(R Z5475 u86 86),Z1850,Z1850⟩,⟨(R u113 Z2554 113),Z6846,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3557,(R (R Z7394 u16 16) u64 64),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R (R Z7704 u30 30) u64 64),(R u65 Z128 65)⟩,⟨Z1279,(R Z4883 u72 72),Z1279,Z1279⟩,⟨Z2060,(R Z5777 u96 96),Z2060,Z2060⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z7000 u64 64),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z360,Z4088,Z360,Z360⟩,⟨(R u60 (R u27 Z1420 27) 60),Z5050,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6218,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u109 Z3150 109),Z7161,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z597,Z4524,Z597,Z597⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R Z5318 u84 84) u86 86),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6669 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3390,(R (R Z7319 u16 16) u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4736 u72 72) u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1883,(R Z5508 u86 86),Z1883,Z1883⟩,⟨(R u113 Z2617 113),(R Z6873 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3617,Z7434,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,Z7474,(R u65 Z21 65)⟩,⟨Z991,(R (R (R Z4784 u72 72) u84 84) u86 86),Z991,Z991⟩,⟨Z1953,Z5631,Z1953,Z1953⟩,⟨Z2731,(R Z6918 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z194,Z3862,(R Z7770 u30 30),Z194⟩,⟨(R Z1333 u30 30),(R Z4941 u84 84),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5846,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 Z2960 60),(R Z7030 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u14 Z471 14),Z4229,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1490 u30 30),(R Z5237 u96 96),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2311 45),Z6300,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3206,Z7192,Z3206,Z3206⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R Z4566 u96 96),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1770,(R Z5384 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2508 113),(R Z6764 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3456,(R Z7357 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R Z7534 u30 30),(R u1 Z38 1)⟩,⟨(R u87 Z1082 87),(R Z4830 u72 72),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1986,Z5727,Z1986,Z1986⟩,⟨Z2801,Z6939,Z2801,Z2801⟩⟩,⟨⟨(R u14 Z256 14),Z3885,(R Z7792 u30 30),(R u14 Z256 14)⟩,⟨Z1349,Z4986,Z1349,Z1349⟩,⟨Z2205,Z6008,Z2205,Z2205⟩,⟨Z2997,Z7068,Z2997,Z2997⟩⟩,⟨⟨(R Z508 u78 78),(R Z4284 u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1516,(R Z5268 u96 96),Z1516,Z1516⟩,⟨(R u45 Z2331 45),Z6442,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3261,(R Z7256 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z724,Z4620,Z724,Z724⟩,⟨(R u43 Z1804 43),(R Z5458 u86 86),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2526 49),Z6800,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3501,(R Z7380 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R (R Z7604 u30 30) u64 64),(R u65 Z70 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z4863 u72 72) u96 96),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2043,(R Z5759 u96 96),Z2043,Z2043⟩,⟨(R u87 Z2833 87),(R Z6970 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4025 u72 72),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u27 Z1372 27),(R Z5020 u96 96),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u107 Z2234 107),Z6094,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3115 45),Z7104,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z565,(R Z4364 u86 86),Z565,Z565⟩,⟨Z1582,Z5292,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6586 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3327,(R Z7302 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),Z4689,(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1859,(R Z5482 u86 86),Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R Z6851 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3570,Z7398,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z146,Z3821,(R Z7735 u30 30),Z146⟩,⟨(R Z1302 u91 91),(R Z4892 u72 72),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R Z2070 u56 56),(R Z5788 u96 96),(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨(R u49 Z2902 49),(R Z7004 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4104,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1424,(R (R Z5198 u84 84) u96 96),Z1424,Z1424⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6235 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R Z3179 u64 64),Z7170,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z604,Z4534,Z604,Z604⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5322 u84 84) u86 86),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2479,(R Z6710 u64 64),Z2479,Z2479⟩,⟨Z3395,(R Z7325 u16 16),Z3395,Z3395⟩⟩,⟨⟨Z898,(R Z4743 u72 72),Z898,Z898⟩,⟨Z1887,Z5601,Z1887,Z1887⟩,⟨(R u60 Z2642 60),Z6887,(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3632,Z7442,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R Z7478 u64 64),(R u65 Z25 65)⟩,⟨Z998,(R (R Z4793 u72 72) u84 84),Z998,Z998⟩,⟨Z1962,Z5646,Z1962,Z1962⟩,⟨Z2754,(R (R Z6923 u16 16) u30 30),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R (R Z7775 u30 30) u64 64),(R u65 Z221 65)⟩,⟨Z1337,(R Z4955 u86 86),Z1337,Z1337⟩,⟨Z2175,Z5862,Z2175,Z2175⟩,⟨Z2971,Z7038,Z2971,Z2971⟩⟩,⟨⟨(R u14 Z477 14),Z4234,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1496,Z5241,Z1496,Z1496⟩,⟨(R u109 Z2315 109),Z6350,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3210,Z7198,Z3210,Z3210⟩⟩,⟨⟨(R u109 Z657 109),(R Z4572 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1776,(R Z5402 u84 84),Z1776,Z1776⟩,⟨(R u113 Z2512 113),(R Z6773 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3463,(R (R Z7362 u16 16) u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,Z7558,(R u1 Z42 1)⟩,⟨Z1102,(R Z4837 u72 72),Z1102,Z1102⟩,⟨Z1990,Z5733,Z1990,Z1990⟩,⟨(R (R Z2810 u23 23) u56 56),Z6944,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z263,(R Z3976 u72 72),(R Z7807 u64 64),Z263⟩,⟨Z1353,Z5004,Z1353,Z1353⟩,⟨(R u43 Z2216 43),Z6044,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7073 u30 30),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z512,(R (R Z4330 u86 86) u96 96),Z512,Z512⟩,⟨(R (R (R Z1566 u78 78) u86 86) u96 96),(R Z5272 u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96)⟩,⟨(R u45 Z2335 45),Z6506,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3293,(R (R Z7264 u30 30) u64 64),Z3293,Z3293⟩⟩,⟨⟨(R Z749 u16 16),Z4632,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1819 107),(R (R Z5464 u86 86) u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),(R Z6809 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3519,(R Z7385 u16 16),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,Z7624,(R u1 Z89 1)⟩,⟨(R u87 Z1190 87),(R Z4870 u72 72),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2048,(R Z5763 u96 96),Z2048,Z2048⟩,⟨(R u120 Z2874 120),(R Z6991 u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z341,(R Z4044 u72 72),Z341,Z341⟩,⟨(R (R u27 Z1385 27) u59 59),Z5030,(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u107 Z2240 107),Z6118,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3125 45),(R Z7139 u30 30),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z588 u16 16),Z4433,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1591 27),Z5301,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6598 u30 30) u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3339,(R (R Z7306 u16 16) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R Z828 u72 72) u96 96),Z4703,(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1866,(R Z5489 u86 86),Z1866,Z1866⟩,⟨(R u49 Z2578 49),Z6857,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3578,Z7408,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z160,Z3830,(R Z7739 u30 30),Z160⟩,⟨Z1307,(R Z4903 u72 72),Z1307,Z1307⟩,⟨Z2080,Z5806,Z2080,Z2080⟩,⟨(R u113 Z2928 113),(R (R Z7008 u30 30) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4194 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 Z1429 60),(R Z5203 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2273 107),(R Z6250 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7175 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z608,Z4547,Z608,Z608⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5344 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2483,Z6721,Z2483,Z2483⟩,⟨Z3418,(R Z7329 u16 16),Z3418,Z3418⟩⟩,⟨⟨Z906,(R Z4750 u72 72),Z906,Z906⟩,⟨(R u45 Z1892 45),Z5607,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2660 120),Z6895,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3639,Z7449,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3653,(R Z7456 u30 30),(R u1 Z7 1)⟩,⟨(R (R Z931 u84 84) u86 86),(R Z4775 u72 72),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u109 Z1924 109),(R Z5612 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),(R Z6901 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z176,Z3848,(R Z7747 u64 64),Z176⟩,⟨Z1316,Z4929,Z1316,Z1316⟩,⟨(R u120 Z2089 120),Z5823,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z2946,(R Z7021 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z449 65),Z4212,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124),(R Z5213 u86 86),(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124),(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124)⟩,⟨(R u45 Z2300 45),(R Z6264 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3197,(R Z7182 u16 16),Z3197,Z3197⟩⟩,⟨⟨Z613,(R Z4556 u96 96),Z613,Z613⟩,⟨Z1749,(R (R Z5374 u84 84) u96 96),Z1749,Z1749⟩,⟨(R u49 Z2491 49),(R Z6730 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3436,(R Z7348 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,Z7484,(R u65 Z30 65)⟩,⟨Z1009,(R (R Z4807 u72 72) u86 86),Z1009,Z1009⟩,⟨Z1969,(R Z5712 u96 96),Z1969,Z1969⟩,⟨(R u120 Z2762 120),(R Z6930 u16 16),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3877,(R (R Z7781 u30 30) u64 64),(R u65 Z232 65)⟩,⟨Z1342,(R Z4964 u86 86),Z1342,Z1342⟩,⟨Z2198,Z5989,Z2198,Z2198⟩,⟨Z2990,(R Z7058 u16 16),Z2990,Z2990⟩⟩,⟨⟨Z495,Z4249,Z495,Z495⟩,⟨Z1501,Z5259,Z1501,Z1501⟩,⟨(R u109 Z2324 109),Z6418,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3236 u59 59) u64 64),Z7238,(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4586 u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1782,(R Z5435 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,(R (R Z7367 u16 16) u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,Z7590,(R u65 Z63 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z4854 u72 72),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z1995,Z5745,Z1995,Z1995⟩,⟨(R u120 Z2819 120),Z6955,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (R Z4009 u72 72) u96 96),Z7833,(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1358,Z5011,Z1358,Z1358⟩,⟨(R u107 Z2226 107),(R Z6065 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),Z7080,(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4349 u86 86),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),Z5279,(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,⟨(R u109 Z2356 109),Z6542,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,(R Z7294 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z758,Z4656,Z758,Z758⟩,⟨Z1840,(R (R Z5471 u86 86) u96 96),Z1840,Z1840⟩,⟨(R u113 Z2551 113),Z6842,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3528,(R (R Z7391 u16 16) u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R Z7697 u30 30),(R u65 Z117 65)⟩,⟨(R u27 Z1255 27),(R Z4878 u72 72),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2054,(R Z5772 u96 96),Z2054,Z2054⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6997,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4082 u96 96),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u60 (R u27 Z1417 27) 60),Z5045,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6194,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3143 109),Z7158,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z593,(R Z4516 u96 96),Z593,Z593⟩,⟨(R (R Z1621 u91 91) u96 96),(R (R Z5314 u84 84) u86 86),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R Z2456 u64 64),Z6646,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3384,(R Z7313 u16 16),Z3384,Z3384⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4708,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1878,(R Z5498 u86 86),Z1878,Z1878⟩,⟨(R u113 Z2604 113),Z6870,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3614,Z7415,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3660,(R (R Z7460 u30 30) u64 64),(R u1 Z18 1)⟩,⟨Z936,(R Z4779 u72 72),Z936,Z936⟩,⟨Z1939,Z5619,Z1939,Z1939⟩,⟨(R u113 Z2719 113),Z6910,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3859,(R Z7762 u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨Z1323,Z4936,Z1323,Z1323⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5831,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u60 Z2957 60),Z7025,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u14 Z465 14),Z4220,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1466,(R Z5220 u86 86),Z1466,Z1466⟩,⟨(R u45 Z2308 45),(R Z6288 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3203,(R Z7186 u16 16),Z3203,Z3203⟩⟩,⟨⟨Z617,(R Z4560 u96 96),Z617,Z617⟩,⟨Z1756,(R (R Z5380 u84 84) u96 96),Z1756,Z1756⟩,⟨(R u49 Z2505 49),(R Z6748 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3452,(R (R Z7353 u16 16) u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3712,Z7526,Z35⟩,⟨(R Z1065 u23 23),(R Z4827 u72 72),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1982,Z5720,Z1982,Z1982⟩,⟨(R u120 Z2774 120),Z6936,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z247,Z3881,(R (R Z7786 u30 30) u64 64),Z247⟩,⟨Z1346,Z4982,Z1346,Z1346⟩,⟨Z2202,(R Z5994 u30 30),Z2202,Z2202⟩,⟨(R Z2994 u124 124),(R Z7063 u16 16),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z505,(R (R Z4274 u84 84) u96 96),Z505,Z505⟩,⟨Z1513,Z5263,Z1513,Z1513⟩,⟨(R u109 Z2328 109),Z6434,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3250,(R Z7248 u30 30),Z3250,Z3250⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4600,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R u43 Z1793 43),(R (R Z5454 u86 86) u96 96),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2523 49),Z6790,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3496,(R (R Z7376 u16 16) u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R Z7599 u30 30),(R u65 Z67 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z4860 u72 72) u96 96),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2020,(R Z5754 u96 96),Z2020,Z2020⟩,⟨(R u120 (R u87 Z2823 87) 120),Z6963,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z304,(R Z4016 u72 72),Z7840,Z304⟩,⟨(R u27 Z1365 27),(R Z5015 u96 96),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2230 107),Z6078,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3108 45),(R Z7098 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4361 u86 86),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1576,Z5287,Z1576,Z1576⟩,⟨(R u109 Z2361 109),(R Z6574 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3324,(R Z7299 u16 16),Z3324,Z3324⟩⟩,⟨⟨Z775,Z4675,Z775,Z775⟩,⟨Z1853,(R Z5476 u86 86),Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R Z6847 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3559,(R Z7395 u16 16),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,Z7728,(R u65 Z130 65)⟩,⟨Z1286,(R Z4884 u72 72),Z1286,Z1286⟩,⟨Z2062,(R Z5778 u96 96),Z2062,Z2062⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z7001 u30 30),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z366,Z4092,Z366,Z366⟩,⟨(R u27 Z1421 27),Z5056,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u43 Z2249 43),(R Z6230 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3151 109),Z7163,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z599,Z4528,Z599,Z599⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5319 u84 84) u86 86),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6685 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3392,(R Z7321 u16 16),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4738 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1884,(R Z5598 u96 96),Z1884,Z1884⟩,⟨Z2626,Z6875,Z2626,Z2626⟩,⟨Z3618,(R Z7435 u30 30),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,Z7475,(R u65 Z22 65)⟩,⟨Z992,(R (R (R Z4789 u72 72) u84 84) u96 96),Z992,Z992⟩,⟨Z1955,Z5638,Z1955,Z1955⟩,⟨Z2734,(R Z6919 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),Z3863,(R Z7772 u30 30),(R u1 Z195 1)⟩,⟨Z1334,(R (R Z4942 u84 84) u96 96),Z1334,Z1334⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5852,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 Z2962 60),(R Z7033 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u14 Z472 14),Z4231,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1491 u30 30),Z5238,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2312 45),(R Z6313 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3207,(R Z7193 u30 30),Z3207,Z3207⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z4567 u96 96),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1772,(R Z5389 u84 84),Z1772,Z1772⟩,⟨(R u113 Z2509 113),(R Z6766 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3458,(R Z7358 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,(R Z7535 u30 30),(R u1 Z39 1)⟩,⟨(R u87 Z1083 87),(R Z4832 u72 72),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1987,Z5730,Z1987,Z1987⟩,⟨Z2804,Z6940,Z2804,Z2804⟩⟩,⟨⟨(R u14 Z258 14),Z3886,(R (R Z7793 u30 30) u64 64),(R u14 Z258 14)⟩,⟨Z1350,Z4990,Z1350,Z1350⟩,⟨Z2206,Z6034,Z2206,Z2206⟩,⟨(R Z2998 u124 124),Z7069,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z509,(R Z4288 u84 84),Z509,Z509⟩,⟨Z1517,(R Z5269 u96 96),Z1517,Z1517⟩,⟨(R u45 Z2332 45),(R Z6446 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3262,(R Z7259 u30 30),Z3262,Z3262⟩⟩,⟨⟨(R Z746 u16 16),Z4624,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1807,(R Z5459 u86 86),Z1807,Z1807⟩,⟨(R u49 Z2527 49),Z6801,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3505,(R Z7381 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,Z7608,(R u65 Z71 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z4866 u72 72) u96 96),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2044,(R Z5760 u96 96),Z2044,Z2044⟩,⟨(R u120 Z2868 120),Z6982,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4027 u72 72),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u27 Z1374 27),Z5021,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u107 Z2236 107),(R Z6097 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3117 45),(R Z7128 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z579,Z4425,Z579,Z579⟩,⟨(R u27 Z1584 27),Z5296,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6589 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3328,(R Z7303 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4691,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1861,(R Z5483 u86 86),Z1861,Z1861⟩,⟨Z2574,(R Z6852 u30 30),Z2574,Z2574⟩,⟨Z3572,(R Z7402 u30 30),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z152,Z3823,(R Z7736 u30 30),Z152⟩,⟨(R Z1304 u91 91),(R Z4893 u72 72),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2076,Z5790,Z2076,Z2076⟩,⟨(R Z2916 u59 59),(R Z7005 u30 30),(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4116,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1425,(R Z5199 u84 84),Z1425,Z1425⟩,⟨(R u107 Z2269 107),(R Z6236 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7172 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z605,Z4535,Z605,Z605⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5325 u84 84) u86 86),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2480,(R Z6715 u16 16),Z2480,Z2480⟩,⟨Z3399,(R Z7326 u16 16),Z3399,Z3399⟩⟩,⟨⟨Z899,(R Z4745 u72 72),Z899,Z899⟩,⟨Z1888,Z5602,Z1888,Z1888⟩,⟨(R u60 Z2643 60),Z6888,(R u60 Z2643 60),(R u60 Z2643 60)⟩,⟨Z3633,(R Z7444 u30 30),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3682,Z7479,(R u65 Z26 65)⟩,⟨Z999,(R (R Z4794 u72 72) u84 84),Z999,Z999⟩,⟨Z1964,(R Z5708 u96 96),Z1964,Z1964⟩,⟨(R Z2755 u56 56),(R Z6925 u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R Z7776 u30 30),(R u65 Z225 65)⟩,⟨Z1338,(R (R Z4956 u86 86) u96 96),Z1338,Z1338⟩,⟨Z2176,Z5868,Z2176,Z2176⟩,⟨Z2978,Z7050,Z2978,Z2978⟩⟩,⟨⟨(R u14 Z478 14),Z4235,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1497,Z5242,Z1497,Z1497⟩,⟨(R u109 Z2316 109),(R Z6366 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,Z7200,Z3211,Z3211⟩⟩,⟨⟨(R u109 Z659 109),(R Z4581 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1778,(R Z5407 u84 84),Z1778,Z1778⟩,⟨(R u113 Z2513 113),(R Z6774 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3464,(R (R Z7363 u16 16) u30 30),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R Z7560 u64 64),(R u1 Z43 1)⟩,⟨Z1105,(R (R Z4849 u72 72) u96 96),Z1105,Z1105⟩,⟨Z1991,Z5736,Z1991,Z1991⟩,⟨(R u120 Z2815 120),(R Z6945 u64 64),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u14 Z267 14),(R Z3982 u72 72),Z7820,(R u14 Z267 14)⟩,⟨Z1354,Z5005,Z1354,Z1354⟩,⟨(R u43 Z2218 43),Z6050,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u60 Z3066 60),Z7076,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4332 u86 86) u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1567 u86 86) u96 96),(R Z5275 u96 96),(R (R Z1567 u86 86) u96 96),(R (R Z1567 u86 86) u96 96)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6514,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u120 Z3298 120),(R Z7277 u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z750,Z4644,Z750,Z750⟩,⟨(R u107 Z1827 107),(R (R Z5465 u86 86) u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),Z6812,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3521,(R Z7386 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,Z7627,(R u1 Z91 1)⟩,⟨(R u87 Z1193 87),(R Z4871 u72 72),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2049,(R Z5766 u96 96),Z2049,Z2049⟩,⟨(R u120 (R u88 Z2875 88) 120),(R Z6992 u30 30),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4048 u72 72),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1413,Z5034,Z1413,Z1413⟩,⟨(R u107 Z2241 107),(R Z6134 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3134 109),(R Z7141 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z589,Z4444,Z589,Z589⟩,⟨(R u87 Z1612 87),Z5302,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6599 u30 30) u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3351,(R Z7307 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),Z4704,(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z1873,(R Z5492 u86 86),Z1873,Z1873⟩,⟨(R u49 Z2579 49),Z6858,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3589,(R Z7410 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z161,Z3833,(R (R Z7740 u30 30) u64 64),Z161⟩,⟨Z1309,Z4924,Z1309,Z1309⟩,⟨(R u120 Z2081 120),Z5809,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u113 Z2930 113),Z7012,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4196 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1431 60),(R Z5207 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2275 107),(R Z6255 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3185,(R Z7177 u16 16),Z3185,Z3185⟩⟩,⟨⟨Z609,Z4548,Z609,Z609⟩,⟨Z1731,(R Z5346 u84 84),Z1731,Z1731⟩,⟨Z2484,(R Z6722 u30 30),Z2484,Z2484⟩,⟨Z3420,(R Z7330 u16 16),Z3420,Z3420⟩⟩,⟨⟨Z907,(R (R Z4769 u72 72) u86 86),Z907,Z907⟩,⟨(R u45 Z1898 45),(R Z5608 u96 96),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u120 Z2666 120),Z6896,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3641,Z7451,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3654,(R Z7457 u30 30),(R u1 Z8 1)⟩,⟨(R (R Z932 u84 84) u86 86),(R Z4776 u72 72),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u109 Z1925 109),(R Z5615 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2694 49),Z6902,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z182,Z3849,(R Z7753 u64 64),Z182⟩,⟨Z1317,Z4931,Z1317,Z1317⟩,⟨(R u120 Z2092 120),Z5826,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u60 Z2947 60),Z7022,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z455,(R Z4213 u96 96),Z455,Z455⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),(R Z5214 u86 86),(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124)⟩,⟨(R u45 Z2301 45),(R Z6278 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3199,(R Z7183 u16 16),Z3199,Z3199⟩⟩,⟨⟨Z614,(R Z4557 u96 96),Z614,Z614⟩,⟨Z1752,(R (R Z5375 u84 84) u96 96),Z1752,Z1752⟩,⟨(R u49 Z2492 49),Z6742,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3437,(R Z7349 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R Z7487 u64 64),(R u65 Z31 65)⟩,⟨Z1042,(R (R Z4808 u72 72) u86 86),Z1042,Z1042⟩,⟨Z1975,(R Z5715 u96 96),Z1975,Z1975⟩,⟨(R u120 Z2763 120),(R (R Z6931 u16 16) u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R Z7783 u30 30),(R u65 Z233 65)⟩,⟨Z1343,(R Z4965 u86 86),Z1343,Z1343⟩,⟨Z2199,Z5990,Z2199,Z2199⟩,⟨Z2991,(R (R Z7059 u16 16) u30 30),Z2991,Z2991⟩⟩,⟨⟨Z499,Z4251,Z499,Z499⟩,⟨Z1503,Z5260,Z1503,Z1503⟩,⟨(R u109 Z2325 109),Z6422,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3238,(R Z7239 u30 30),Z3238,Z3238⟩⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R Z4588 u96 96),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1784,(R Z5438 u86 86),Z1784,Z1784⟩,⟨(R u113 Z2520 113),(R Z6784 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3491,(R (R Z7368 u16 16) u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,Z7592,(R u65 Z64 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z4857 u72 72),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2006,Z5746,Z2006,Z2006⟩,⟨(R u120 (R u87 Z2820 87) 120),Z6960,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4010 u72 72) u96 96),Z7834,(R (R Z298 u78 78) u86 86)⟩,⟨Z1359,(R Z5012 u96 96),Z1359,Z1359⟩,⟨(R u107 Z2227 107),(R Z6066 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u60 (R Z3076 u59 59) 60),Z7089,(R u60 (R Z3076 u59 59) 60),(R u60 (R Z3076 u59 59) 60)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4350 u86 86),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1572,Z5280,Z1572,Z1572⟩,⟨(R u109 Z2357 109),Z6550,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3321,(R Z7296 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z772,Z4668,Z772,Z772⟩,⟨Z1847,(R (R Z5472 u86 86) u96 96),Z1847,Z1847⟩,⟨(R u113 Z2552 113),Z6843,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3553,(R Z7392 u16 16),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R Z7699 u30 30),(R u65 Z118 65)⟩,⟨(R u27 Z1257 27),(R Z4881 u72 72),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2056,(R Z5773 u96 96),Z2056,Z2056⟩,⟨(R u120 Z2883 120),Z6998,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z354,(R Z4083 u96 96),Z354,Z354⟩,⟨(R u27 Z1418 27),Z5046,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u43 Z2246 43),(R Z6198 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3145 109),Z7159,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z594,Z4517,Z594,Z594⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R Z5316 u84 84) u86 86),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R Z2457 u16 16),(R Z6650 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3385,(R Z7316 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4729,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1879,(R Z5501 u86 86),Z1879,Z1879⟩,⟨(R u113 Z2605 113),Z6871,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3615,Z7417,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,Z7464,(R u65 Z19 65)⟩,⟨(R Z959 u23 23),(R Z4782 u72 72),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1943,Z5624,Z1943,Z1943⟩,⟨(R u113 Z2725 113),(R Z6916 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3860,Z7764,(R (R Z192 u72 72) u84 84)⟩,⟨Z1327,(R (R Z4937 u84 84) u86 86),Z1327,Z1327⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5837,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 Z2958 60),(R Z7026 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u14 Z466 14),Z4224,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1477,(R Z5221 u86 86),Z1477,Z1477⟩,⟨(R u45 Z2309 45),(R (R Z6292 u16 16) u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3204,(R (R Z7187 u16 16) u64 64),Z3204,Z3204⟩⟩,⟨⟨Z618,(R Z4564 u96 96),Z618,Z618⟩,⟨Z1768,(R (R Z5381 u84 84) u96 96),Z1768,Z1768⟩,⟨(R u113 Z2506 113),(R Z6755 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,(R Z7354 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,(R Z7531 u30 30),(R u1 Z36 1)⟩,⟨Z1067,(R (R Z4828 u72 72) u96 96),Z1067,Z1067⟩,⟨Z1984,Z5723,Z1984,Z1984⟩,⟨(R Z2785 u86 86),(R Z6937 u30 30),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u14 Z249 14),Z3882,(R (R Z7790 u30 30) u64 64),(R u14 Z249 14)⟩,⟨Z1347,Z4983,Z1347,Z1347⟩,⟨Z2203,Z5997,Z2203,Z2203⟩,⟨(R Z2995 u124 124),(R Z7064 u16 16),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4275 u84 84) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1514,Z5266,Z1514,Z1514⟩,⟨Z2329,Z6436,Z2329,Z2329⟩,⟨Z3258,Z7253,Z3258,Z3258⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),Z4604,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R u43 Z1801 43),(R Z5455 u86 86),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2524 49),(R Z6792 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R Z7378 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R Z7601 u30 30),(R u65 Z68 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z4861 u72 72) u96 96),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2021,(R Z5755 u96 96),Z2021,Z2021⟩,⟨(R u87 Z2828 87),Z6965,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z307,(R Z4020 u72 72),Z7843,Z307⟩,⟨(R u27 Z1366 27),(R Z5016 u96 96),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2232 107),Z6086,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3111 45),Z7101,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4362 u86 86),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1578 27),Z5290,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2363 109),(R Z6577 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3325,(R Z7300 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z776,Z4676,Z776,Z776⟩,⟨Z1856,(R Z5479 u86 86),Z1856,Z1856⟩,⟨(R u113 Z2556 113),(R Z6849 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3561,(R (R Z7396 u16 16) u64 64),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z139,Z3817,(R Z7733 u30 30),Z139⟩,⟨Z1287,(R Z4887 u72 72),Z1287,Z1287⟩,⟨Z2064,(R Z5781 u96 96),Z2064,Z2064⟩,⟨(R u120 Z2887 120),(R Z7002 u30 30),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4096,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u60 (R u27 Z1422 27) 60),(R (R Z5193 u84 84) u86 86),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6233 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3153,Z7164,Z3153,Z3153⟩⟩,⟨⟨Z602,Z4532,Z602,Z602⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R Z5320 u84 84) u86 86),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2476,Z6694,Z2476,Z2476⟩,⟨Z3393,(R Z7322 u16 16),Z3393,Z3393⟩⟩,⟨⟨Z883,(R Z4740 u72 72),Z883,Z883⟩,⟨Z1885,Z5599,Z1885,Z1885⟩,⟨Z2628,(R Z6877 u64 64),Z2628,Z2628⟩,⟨Z3619,Z7438,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,Z7476,(R u65 Z23 65)⟩,⟨Z993,(R (R Z4790 u72 72) u84 84),Z993,Z993⟩,⟨Z1956,Z5642,Z1956,Z1956⟩,⟨Z2742,(R Z6921 u16 16),Z2742,Z2742⟩⟩,⟨⟨(R u1 Z200 1),Z3864,(R Z7773 u30 30),(R u1 Z200 1)⟩,⟨Z1335,(R Z4943 u84 84),Z1335,Z1335⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5855,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2963,(R Z7036 u64 64),Z2963,Z2963⟩⟩,⟨⟨Z475,Z4232,Z475,Z475⟩,⟨Z1493,Z5239,Z1493,Z1493⟩,⟨(R u109 Z2313 109),(R Z6314 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3208,Z7195,Z3208,Z3208⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z4568 u96 96),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1774,(R Z5391 u84 84),Z1774,Z1774⟩,⟨(R u113 Z2510 113),(R Z6769 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3460,(R Z7360 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R (R Z7538 u30 30) u64 64),(R u1 Z40 1)⟩,⟨(R Z1093 u86 86),(R Z4833 u72 72),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1988,Z5731,Z1988,Z1988⟩,⟨(R Z2808 u56 56),Z6941,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u14 Z261 14),(R Z3934 u96 96),(R (R Z7795 u30 30) u64 64),(R u14 Z261 14)⟩,⟨Z1351,(R Z5002 u96 96),Z1351,Z1351⟩,⟨(R u43 Z2212 43),(R Z6037 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3037 107),Z7071,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4296 u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1518,(R Z5270 u96 96),Z1518,Z1518⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6497 u30 30),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3263,(R Z7261 u30 30),Z3263,Z3263⟩⟩,⟨⟨(R Z747 u16 16),Z4626,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1815 107),(R Z5462 u86 86),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),Z6803,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3506,(R (R Z7382 u16 16) u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z87,Z3769,Z7618,Z87⟩,⟨(R u87 Z1186 87),(R (R Z4867 u72 72) u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2046,(R Z5761 u96 96),Z2046,Z2046⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z6983 u30 30),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R Z326 u23 23),(R Z4030 u72 72),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R (R u27 Z1383 27) u59 59),Z5023,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u107 Z2238 107),(R Z6098 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3119 45),(R Z7136 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z586 u16 16),Z4426,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1585 27),Z5297,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6594 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3335,(R Z7304 u16 16),Z3335,Z3335⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),Z4692,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1862,(R Z5486 u86 86),Z1862,Z1862⟩,⟨Z2575,(R Z6854 u30 30),Z2575,Z2575⟩,⟨Z3574,Z7405,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z158,Z3824,(R Z7737 u30 30),Z158⟩,⟨Z1305,(R Z4896 u72 72),Z1305,Z1305⟩,⟨Z2077,Z5794,Z2077,Z2077⟩,⟨(R u113 Z2921 113),(R Z7006 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4120,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u60 Z1426 60),(R Z5201 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2270 107),(R Z6242 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7173 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z606,Z4536,Z606,Z606⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5326 u84 84) u86 86),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2481,Z6716,Z2481,Z2481⟩,⟨Z3412,(R Z7327 u16 16),Z3412,Z3412⟩⟩,⟨⟨Z904,(R Z4746 u72 72),Z904,Z904⟩,⟨Z1889,Z5603,Z1889,Z1889⟩,⟨(R u60 Z2648 60),Z6891,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3635,Z7447,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3683,Z7480,(R u65 Z27 65)⟩,⟨Z1003,(R (R Z4802 u72 72) u86 86),Z1003,Z1003⟩,⟨Z1965,(R Z5709 u96 96),Z1965,Z1965⟩,⟨(R Z2756 u56 56),(R Z6926 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R Z7777 u30 30),(R u65 Z226 65)⟩,⟨Z1339,(R Z4957 u86 86),Z1339,Z1339⟩,⟨Z2177,Z5953,Z2177,Z2177⟩,⟨Z2979,(R Z7053 u16 16),Z2979,Z2979⟩⟩,⟨⟨Z483,Z4236,Z483,Z483⟩,⟨Z1498,Z5245,Z1498,Z1498⟩,⟨(R u109 Z2317 109),Z6406,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3226,(R Z7201 u64 64),Z3226,Z3226⟩⟩,⟨⟨(R u109 Z660 109),(R Z4582 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1779,(R Z5410 u84 84),Z1779,Z1779⟩,⟨(R u113 Z2515 113),(R Z6775 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,(R (R Z7364 u16 16) u30 30),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R Z7579 u30 30),(R u1 Z44 1)⟩,⟨Z1114,(R Z4850 u72 72),Z1114,Z1114⟩,⟨Z1992,Z5738,Z1992,Z1992⟩,⟨(R u120 Z2816 120),Z6949,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z3984 u72 72),Z7821,(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1355,Z5006,Z1355,Z1355⟩,⟨(R u43 Z2221 43),Z6052,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u60 Z3067 60),Z7077,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4334 u86 86),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z5276 u96 96),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u45 Z2337 45),Z6518,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u120 Z3304 120),Z7279,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z752,Z4646,Z752,Z752⟩,⟨(R u107 Z1828 107),(R (R Z5466 u86 86) u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),(R Z6830 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3522,(R (R Z7387 u16 16) u64 64),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R Z7688 u30 30),(R u1 Z100 1)⟩,⟨(R u87 Z1194 87),(R Z4874 u72 72),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2050,(R Z5767 u96 96),Z2050,Z2050⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6994,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z344,Z4056,Z344,Z344⟩,⟨(R u27 Z1414 27),Z5035,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2242,(R Z6170 u16 16),Z2242,Z2242⟩,⟨(R u109 Z3137 109),(R (R Z7144 u30 30) u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4513 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1613 87),Z5305,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6625 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3352,(R Z7309 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4705,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1875,(R Z5493 u86 86),Z1875,Z1875⟩,⟨(R u49 Z2588 49),(R Z6862 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3591,Z7412,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z162,Z3837,Z7743,Z162⟩,⟨Z1310,Z4926,Z1310,Z1310⟩,⟨(R u120 Z2083 120),Z5810,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u113 Z2934 113),(R Z7015 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4202,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u60 Z1432 60),(R Z5209 u86 86),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2277 107),(R (R Z6257 u16 16) u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3188,(R Z7178 u16 16),Z3188,Z3188⟩⟩,⟨⟨Z610,Z4549,Z610,Z610⟩,⟨Z1742,(R (R Z5363 u84 84) u96 96),Z1742,Z1742⟩,⟨Z2485,Z6725,Z2485,Z2485⟩,⟨Z3432,(R (R Z7331 u16 16) u64 64),Z3432,Z3432⟩⟩,⟨⟨Z908,(R Z4771 u72 72),Z908,Z908⟩,⟨(R u45 Z1899 45),(R Z5609 u96 96),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6897,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3645,(R Z7452 u64 64),Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35169 ok35169)
