import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s27191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 1008911880453079184) (lf 900819992575541302) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8707800064226900869260) (lf 8707800028486463782924) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449960491)) (node (node (lf 110510650499207) (lf 13087801516) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062944631225090188) (lf 12886376568) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8855446076609906933904) (lf 140753864228980) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132507192074449)) (node (node (lf 1187857) (lf 774702708455309328) (lf 1187857) (lf 1187857)) (node (lf 106115288719541) (lf 954876383585796174) (lf 106115288719541) (lf 106115288719541)) (lf 680011) (lf 1720444884832141406)) (node (node (lf 10268893319) (lf 98966248030232) (lf 10268893319) (lf 10268893319)) (node (lf 98531217785703672605851654) (lf 140752455336016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1990891) (lf 3211559))) (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 109964049088584) (lf 11611185285) (lf 11611185285)) (node (lf 8781650092016033906830) (lf 1153035863346249742) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507057873069)) (node (node (lf 2885902347) (lf 102266796531766) (lf 2885902347) (lf 2885902347)) (node (lf 167133284016144) (lf 927843790034157622) (lf 167133284016144) (lf 167133284016144)) (node (lf 134704470204565) (lf 1071984262045827120) (lf 134704470204565) (lf 134704470204565)) (lf 16443662515)) (node (node (lf 114908697059469) (lf 1144008873016803344) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953542815) (lf 8855355999663247949896) (lf 12953542815) (lf 12953542815)) (lf 2056395) (lf 3162371)) (node (node (lf 10330573028832560988168) (lf 1080969473886650392) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 57729796874249) (lf 747685508200841224) (lf 57729796874249) (lf 57729796874249)) (lf 16443580645) (lf 3424567))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 112161729740876) (lf 15503646887) (lf 15503646887)) (node (lf 53331750395921) (lf 936839992696242214) (lf 53331750395921) (lf 53331750395921)) (lf 132507192090831)) (node (node (lf 112709673787525) (lf 123158390063200) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929061901273753084066) (lf 112163072458828) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103367511432038938879508502) (lf 1153049061915164752) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1103514964915290292)) (node (node (lf 10403094675) (lf 1144016569598197776) (lf 10403094675) (lf 10403094675)) (node (lf 17114259615) (lf 950352989259120652) (lf 17114259615) (lf 17114259615)) (lf 1843297) (lf 3293449)) (node (node (lf 221195) (lf 900818892124389406) (lf 221195) (lf 221195)) (node (lf 1663051) (lf 828737101985349640) (lf 1663051) (lf 1663051)) (lf 7986798631) (lf 3293515))) (node (node (node (lf 13355786375) (lf 102264782217240) (lf 13355786375) (lf 13355786375)) (node (lf 163830118498314) (lf 100067638706230) (lf 163830118498314) (lf 163830118498314)) (node (lf 123709085573265) (lf 1062957274937262148) (lf 123709085573265) (lf 123709085573265)) (lf 62129856946257)) (node (node (lf 9961593089371192508422) (lf 123158390112352) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1098979476296204436) (lf 116560715776084) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6510288981) (lf 13872496542763149099064)) (node (node (lf 117108257235077) (lf 837756402310299672) (lf 117108257235077) (lf 117108257235077)) (node (lf 97926681079912863791333380) (lf 950352991003951142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9445746397715736690848) (lf 3375389)) (node (node (lf 1288081172555022350) (lf 900825489194156062) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12249124497688531386436) (lf 639588116121894924) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 13282160193960349040712) (lf 3473749)))) (node (node (node (node (lf 548871) (lf 3260771) (lf 548871) (lf 548871)) (node (lf 319523) (lf 1008906383632629814) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 1153055654421626892) (lf 1695823) (lf 1695823)) (lf 16846266603)) (node (node (lf 9731907717) (lf 11543707683) (lf 9731907717) (lf 9731907717)) (node (lf 11476983951) (lf 112162266611788) (lf 11476983951) (lf 11476983951)) (node (lf 942163) (lf 1153049058962374692) (lf 942163) (lf 942163)) (lf 141303419347153)) (node (node (lf 26939175854089) (lf 810734804009205776) (lf 26939175854089) (lf 26939175854089)) (node (lf 106115288719513) (lf 1144027567935701070) (lf 106115288719513) (lf 106115288719513)) (lf 614427) (lf 17249067255)) (node (node (lf 10671546503) (lf 105565599760408) (lf 10671546503) (lf 10671546503)) (node (lf 15503843527) (lf 5239505895649074839560) (lf 15503843527) (lf 15503843527)) (lf 1990819) (lf 3162411))) (node (node (node (lf 1089541) (lf 3506545) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 123158188621920) (lf 99517413499013) (lf 99517413499013)) (node (lf 62127843434573) (lf 1062937482922655764) (lf 62127843434573) (lf 62127843434573)) (lf 130307497500845)) (node (node (lf 13624254603) (lf 107215270101046) (lf 13624254603) (lf 13624254603)) (node (lf 1378131176212152338) (lf 102266796179510) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 9002984002601856041108) (lf 140753461166128) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2007157)) (node (node (lf 88520417976457) (lf 1080962876280012816) (lf 88520417976457) (lf 88520417976457)) (node (lf 17114341559) (lf 8855365009061525962828) (lf 17114341559) (lf 17114341559)) (lf 15101305045) (lf 3252619)) (node (node (lf 101715631349909) (lf 105564660285470) (lf 101715631349909) (lf 101715631349909)) (node (lf 99135754527527676485861384) (lf 828750301493657608) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906676933) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 12416508041) (lf 1008922876307046484) (lf 12416508041) (lf 12416508041)) (node (lf 62127843385361) (lf 114359947362352) (lf 62127843385361) (lf 62127843385361)) (lf 16175194343)) (node (node (lf 918813498284261508) (lf 109964048269347) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740197) (lf 131954281758832) (lf 101716973740197) (lf 101716973740197)) (node (lf 2023641) (lf 1153055658985029712) (lf 2023641) (lf 2023641)) (lf 8121147447)) (node (node (lf 12013756563) (lf 7527172381168909221904) (lf 12013756563) (lf 12013756563)) (node (lf 17248559289) (lf 140751649488910) (lf 17248559289) (lf 17248559289)) (lf 193520556818512) (lf 3162383)) (node (node (lf 10671579275) (lf 1080962877219536926) (lf 10671579275) (lf 10671579275)) (node (lf 13893214411) (lf 7674674271766769500168) (lf 13893214411) (lf 13893214411)) (lf 15638257863) (lf 3457357))) (node (node (node (lf 13745036271623) (lf 105564056256536) (lf 13745036271623) (lf 13745036271623)) (node (lf 12550774955) (lf 113262181384270) (lf 12550774955) (lf 12550774955)) (node (lf 114912724066449) (lf 1071971071261786192) (lf 114912724066449) (lf 114912724066449)) (lf 62129856716849)) (node (node (lf 9731956871) (lf 139650862661667) (lf 9731956871) (lf 9731956871)) (node (lf 11437512781245968695318) (lf 139650460008568) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 6510288969) (lf 17114816755)) (node (node (lf 954846693886673028) (lf 105564660236312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125908377215173) (lf 950367284923760682) (lf 125908377215173) (lf 125908377215173)) (lf 942183) (lf 3359007)) (node (node (lf 8191075032088930599054) (lf 1008911880251244574) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12249124497688531337228) (lf 738678309214519308) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 132506789404873) (lf 3408215)))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 12886425772) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 1071944681774759950) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 15772246187)) (node (node (lf 110511187435657) (lf 12886376483) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040419471) (lf 116560313122900) (lf 16040419471) (lf 16040419471)) (node (lf 1990867) (lf 140748897255466) (lf 1990867) (lf 1990867)) (lf 1153054011731837136)) (node (node (lf 44531361882121) (lf 819749699845537808) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622745) (lf 1144030866470584404) (lf 12416622745) (lf 12416622745)) (lf 1810635) (lf 141304358904001)) (node (node (lf 13745439023113) (lf 1080966175351767064) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535120453701) (lf 7674476113383164837896) (lf 44535120453701) (lf 44535120453701)) (lf 7852597349) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 1324087979878400006) (lf 918844286689706056) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 44535523123217) (lf 1153035863748902932) (lf 44535523123217) (lf 44535523123217)) (lf 1067481769849749676)) (node (node (lf 1155085) (lf 12886425635) (lf 1155085) (lf 1155085)) (node (lf 102816619602099) (lf 927847088569040950) (lf 102816619602099) (lf 102816619602099)) (node (lf 729111) (lf 9002947964452679057476) (lf 729111) (lf 729111)) (lf 8121131093)) (node (node (lf 720655664502898824) (lf 864791193677381648) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1532087) (lf 116009886015530) (lf 1532087) (lf 1532087)) (lf 794719) (lf 3326211)) (node (node (lf 7969714099905612644488) (lf 954857689606422558) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 128106595131529) (lf 1062937482117349384) (lf 128106595131529) (lf 128106595131529)) (lf 15369543845) (lf 3293509))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 15637880997) (lf 123156846018656) (lf 15637880997) (lf 15637880997)) (node (lf 114912858317001) (lf 17181179952) (lf 114912858317001) (lf 114912858317001)) (lf 140203773485263)) (node (node (lf 918828891648401540) (lf 112163273834572) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973625493) (lf 109963646009416) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728663) (lf 1153055660595642472) (lf 1728663) (lf 1728663)) (lf 17114783975)) (node (node (lf 5704425491) (lf 7600977371862391160848) (lf 5704425491) (lf 5704425491)) (node (lf 565315) (lf 114359947386960) (lf 565315) (lf 565315)) (lf 141302345441489) (lf 3522833)) (node (node (lf 221205) (lf 864791194616905758) (lf 221205) (lf 221205)) (node (lf 13893197963) (lf 8707800026287440527368) (lf 13893197963) (lf 13893197963)) (lf 15503777959) (lf 3440975))) (node (node (node (lf 40133852274697) (lf 105564056305694) (lf 40133852274697) (lf 40133852274697)) (node (lf 129205167038635) (lf 12483723384) (lf 129205167038635) (lf 129205167038635)) (node (lf 132506252353737) (lf 1071984265401319528) (lf 132506252353737) (lf 132506252353737)) (lf 62129454063665)) (node (node (lf 13892722831) (lf 109964249989192) (lf 13892722831) (lf 13892722831)) (node (lf 12416639155) (lf 1080973874617516104) (lf 12416639155) (lf 12416639155)) (lf 5973286937) (lf 16846250171)) (node (node (lf 954862087250813060) (lf 954857689203769368) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8412670172896167502018) (lf 1071972721200316458) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1892581) (lf 3490079)) (node (node (lf 123708011454623) (lf 100067639132214) (lf 123708011454623) (lf 123708011454623)) (node (lf 130306155323589) (lf 936836692819181580) (lf 130306155323589) (lf 130306155323589)) (lf 15638241481) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 1138823) (lf 1138823)) (node (lf 160531180961796) (lf 123157785968736) (lf 160531180961796) (lf 160531180961796)) (node (lf 8781650092566125297862) (lf 936826793187737614) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7584194637)) (node (node (lf 1138699) (lf 13087703160) (lf 1138699) (lf 1138699)) (node (lf 1958031) (lf 139650057355384) (lf 1958031) (lf 1958031)) (node (lf 12544308436063486623812) (lf 1062963868517138480) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 7852679219)) (node (node (lf 10035389090457605750796) (lf 918828891647868944) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12550824091) (lf 1144046259633373296) (lf 12550824091) (lf 12550824091)) (lf 1826971) (lf 141304291786944)) (node (node (lf 48932092846101) (lf 918839887301017624) (lf 48932092846101) (lf 48932092846101)) (node (lf 57729259986953) (lf 7674485120582419595272) (lf 57729259986953) (lf 57729259986953)) (lf 7852564549) (lf 3195187))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 1499303) (lf 109962706485320) (lf 1499303) (lf 1499303)) (node (lf 53331750395977) (lf 90170691289124) (lf 53331750395977) (lf 53331750395977)) (lf 69826438324303)) (node (node (lf 95117487743115) (lf 109964250529864) (lf 95117487743115) (lf 95117487743115)) (node (lf 133603213631667) (lf 105565331062838) (lf 133603213631667) (lf 133603213631667)) (node (lf 778311) (lf 1153055658179723332) (lf 778311) (lf 778311)) (lf 134706416615636)) (node (node (lf 936836693155233928) (lf 927843787484020752) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 2089147) (lf 936823495659749384) (lf 2089147) (lf 2089147)) (lf 1843423) (lf 3547567)) (node (node (lf 7969822190145161560200) (lf 1144008873956327454) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8560226109437932765320) (lf 7674584199774221926408) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7047274567) (lf 3408201))) (node (node (node (lf 2617434119) (lf 98965710462992) (lf 2617434119) (lf 2617434119)) (node (lf 127555698213028) (lf 139649520484472) (lf 127555698213028) (lf 127555698213028)) (node (lf 123709085573321) (lf 1062950677867495480) (lf 123709085573321) (lf 123709085573321)) (lf 17114718415)) (node (node (lf 43431850270727) (lf 116561118781524) (lf 43431850270727) (lf 43431850270727)) (node (lf 828761849185206420) (lf 112162669264972) (lf 828761849185206420) (lf 828761849185206420)) (lf 1630359) (lf 66528306077753)) (node (node (lf 99516071190675) (lf 8855364976076177129488) (lf 99516071190675) (lf 99516071190675)) (node (lf 1663171) (lf 17181696160) (lf 1663171) (lf 1663171)) (lf 9445746397716005191888) (lf 3424537)) (node (node (lf 1302559) (lf 1008908581716361246) (lf 1302559) (lf 1302559)) (node (lf 59928820162629) (lf 1153049057083326472) (lf 59928820162629) (lf 59928820162629)) (lf 66528037642341) (lf 3293521))) (node (node (node (lf 9740205143287027277830) (lf 13087752364) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130303739125901) (lf 113262584037454) (lf 130303739125901) (lf 130303739125901)) (node (lf 8855446076609906966728) (lf 1099008062188847212) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 13577312604388730732592)) (node (node (lf 10671480967) (lf 116561319755860) (lf 10671480967) (lf 10671480967)) (node (lf 1515577) (lf 954875284074168396) (lf 1515577) (lf 1515577)) (lf 14564368537) (lf 958573)) (node (node (lf 3691192343) (lf 1144008873553674264) (lf 3691192343) (lf 3691192343)) (node (lf 8412670172895966150788) (lf 17181597744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1876131) (lf 3227941)) (node (node (lf 123708011454609) (lf 116560313548884) (lf 123708011454609) (lf 123708011454609)) (node (lf 130305886822541) (lf 140748226920460) (lf 130305886822541) (lf 130305886822541)) (lf 7449976939) (lf 3408225))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 90117) (lf 90117)) (node (lf 8265006124671624741008) (lf 918834391085056054) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8707854109071898132620) (lf 1153035863212032012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8255266859)) (node (node (lf 10268778631) (lf 112161730093132) (lf 10268778631) (lf 10268778631)) (node (lf 129753983303820) (lf 139650863104126) (lf 129753983303820) (lf 129753983303820)) (node (lf 8855446076609772716176) (lf 7674611236765148987428) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 141303419363537)) (node (node (lf 9346855575561) (lf 837753103238496272) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 1008919579114340430) (lf 12416639157) (lf 12416639157)) (lf 1007699) (lf 1720444884563640414)) (node (node (lf 12282175639) (lf 1144013271600185368) (lf 12282175639) (lf 12282175639)) (node (lf 13893181639) (lf 140753058463827) (lf 13893181639) (lf 13893181639)) (lf 1925315) (lf 3227943))) (node (node (node (lf 1597579) (lf 3441009) (lf 1597579) (lf 1597579)) (node (lf 15369347237) (lf 112163072344140) (lf 15369347237) (lf 15369347237)) (node (lf 1712209) (lf 1153051256509267982) (lf 1712209) (lf 1712209)) (lf 130307900154029)) (node (node (lf 9597722763) (lf 102266795745334) (lf 9597722763) (lf 9597722763)) (node (lf 167133284016144) (lf 954865387798429750) (lf 167133284016144) (lf 167133284016144)) (node (lf 9003002018649834406084) (lf 140753058463792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846348531)) (node (node (lf 88520417992841) (lf 819754097892048912) (lf 88520417992841) (lf 88520417992841)) (node (lf 17114341563) (lf 8855365006862502707272) (lf 17114341563) (lf 17114341563)) (lf 1663131) (lf 3187075)) (node (node (lf 10330573028832560971784) (lf 1144019868669952024) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 99135754527527676485877828) (lf 765699906710355976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15638241477) (lf 3506487))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (node (lf 12416508069) (lf 1144026467081896012) (lf 12416508069) (lf 12416508069)) (node (lf 62127843418129) (lf 140748629737510) (lf 62127843418129) (lf 62127843418129)) (lf 16175194347)) (node (node (lf 112711552868493) (lf 131954483085424) (lf 112711552868493) (lf 112711552868493)) (node (lf 8929043885775664726162) (lf 113262584086606) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777875) (lf 8781713142954398154832) (lf 1777875) (lf 1777875)) (lf 134705476960436)) (node (node (lf 12013707411) (lf 954868683783176208) (lf 12013707411) (lf 12013707411)) (node (lf 2089119) (lf 936825693877698572) (lf 2089119) (lf 2089119)) (lf 1585320401457315920) (lf 3326217)) (node (node (lf 2080595987) (lf 918833290633904158) (lf 2080595987) (lf 2080595987)) (node (lf 5302231115) (lf 936823494652854280) (lf 5302231115) (lf 5302231115)) (lf 6912794663) (lf 3375437))) (node (node (node (lf 13356032135) (lf 102265521373208) (lf 13356032135) (lf 13356032135)) (node (lf 163834346430498) (lf 12886425780) (lf 163834346430498) (lf 163834346430498)) (node (lf 132505178595473) (lf 140750643003460) (lf 132505178595473) (lf 132505178595473)) (lf 62129856946225)) (node (node (lf 87420906365067) (lf 131954281570416) (lf 87420906365067) (lf 87420906365067)) (node (lf 1499191) (lf 1144030866067931220) (lf 1499191) (lf 1499191)) (lf 5973385289) (lf 1040507)) (node (node (lf 117110136316053) (lf 864778000074522648) (lf 117110136316053) (lf 117110136316053)) (node (lf 97926681115941660810297348) (lf 116009885630506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 843877) (lf 3391773)) (node (node (lf 88521357615247) (lf 918839887703670814) (lf 88521357615247) (lf 88521357615247)) (node (lf 12248998395249496195084) (lf 6789041407241773760524) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 13282196222757368004680) (lf 3490133)))) (node (node (node (node (lf 155659) (lf 3309923) (lf 155659) (lf 155659)) (node (lf 352291) (lf 1080963977670688822) (lf 352291) (lf 352291)) (node (lf 61028197556295) (lf 87970460073998) (lf 61028197556295) (lf 61028197556295)) (lf 15906726091)) (node (node (lf 10268778629) (lf 11543707715) (lf 10268778629) (lf 10268778629)) (node (lf 16040419495) (lf 1144026467618766924) (lf 16040419495) (lf 16040419495)) (node (lf 679955) (lf 1153051257985663012) (lf 679955) (lf 679955)) (lf 141303419314385)) (node (node (lf 44531361898505) (lf 837756401773428752) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639129) (lf 1008922877649223764) (lf 12416639129) (lf 12416639129)) (lf 1007643) (lf 17249067247)) (node (node (lf 12282159239) (lf 900822190256619544) (lf 12282159239) (lf 12282159239)) (node (lf 13893165191) (lf 720652915320127496) (lf 13893165191) (lf 13893165191)) (lf 1597603) (lf 3195179))) (node (node (node (lf 1409359877) (lf 3391859) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 131954281644144) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535523155985) (lf 140748226986004) (lf 44535523155985) (lf 44535523155985)) (lf 1080994218402152652)) (node (node (lf 10403045515) (lf 927848737836482614) (lf 10403045515) (lf 10403045515)) (node (lf 1378164161762451490) (lf 1144016572148334646) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 9003002017000365523092) (lf 8707800052675719594040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121131123)) (node (node (lf 114908697043081) (lf 98965711159312) (lf 114908697043081) (lf 114908697043081)) (node (lf 1581215) (lf 9371873843126332932172) (lf 1581215) (lf 1581215)) (lf 15101305037) (lf 3260675)) (node (node (lf 101715631349897) (lf 900814494077878302) (lf 101715631349897) (lf 101715631349897)) (node (lf 114912455614661) (lf 882793497022201864) (lf 114912455614661) (lf 114912455614661)) (lf 15906676901) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 15637880999) (lf 116559776251988) (lf 15637880999) (lf 15637880999)) (node (lf 62128917192721) (lf 127554087092272) (lf 62128917192721) (lf 62128917192721)) (lf 140203907735759)) (node (node (lf 7527046280383705464964) (lf 109964048269379) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740181) (lf 12886425720) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777815) (lf 8781713156148537688168) (lf 1777815) (lf 1777815)) (lf 8523800631)) (node (node (lf 7748434236364146507923) (lf 7600959357463881646096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17248559265) (lf 950352989795991572) (lf 17248559265) (lf 17248559265)) (lf 141302345474257) (lf 3293455)) (node (node (lf 12550627475) (lf 98966650683422) (lf 12550627475) (lf 12550627475)) (node (lf 15772262603) (lf 7674728314962298044424) (lf 15772262603) (lf 15772262603)) (lf 15638257831) (lf 3490125))) (node (node (node (lf 40133852209159) (lf 107215269855256) (lf 40133852209159) (lf 40133852209159)) (node (lf 11611234443) (lf 116560716267604) (lf 11611234443) (lf 11611234443)) (node (lf 132506252353741) (lf 1098992669026058320) (lf 132506252353741) (lf 132506252353741)) (lf 62129722695761)) (node (node (lf 113809185431687) (lf 139650862964862) (lf 113809185431687) (lf 113809185431687)) (node (lf 93696104703966975552176150) (lf 918844288031883336) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 8120967257) (lf 17114816747)) (node (node (lf 954862087250813074) (lf 900814493675225112) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 117111478853765) (lf 950373881993625642) (lf 117111478853765) (lf 117111478853765)) (lf 843843) (lf 3408159)) (node (node (lf 123705863954585) (lf 1080969474289303582) (lf 123705863954585) (lf 123705863954585)) (node (lf 130305886871749) (lf 747685508469276684) (lf 130305886871749) (lf 130305886871749)) (lf 16175145191) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 109963646435400) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 1098966279539032078) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9224444023324234301610)) (node (node (lf 13490069641) (lf 12886376611) (lf 13490069641) (lf 13490069641)) (node (lf 1368207) (lf 1144037462735044704) (lf 1368207) (lf 1368207)) (node (lf 1728659) (lf 1153035865225297962) (lf 1728659) (lf 1728659)) (lf 1153054011731804368)) (node (node (lf 44533509398541) (lf 102266125287440) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953526425) (lf 1080987068757049440) (lf 12953526425) (lf 12953526425)) (lf 2056413) (lf 141304358772929)) (node (node (lf 31337759301653) (lf 102264782913560) (lf 31337759301653) (lf 31337759301653)) (node (lf 57729259987013) (lf 1152998479547695112) (lf 57729259987013) (lf 57729259987013)) (lf 7047258181) (lf 3211569))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 1324114369164140578) (lf 927851485944463432) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 62128917192783) (lf 1153051256911921172) (lf 62128917192783) (lf 62128917192783)) (lf 1080994217999302828)) (node (node (lf 5167489035) (lf 12886425763) (lf 5167489035) (lf 5167489035)) (node (lf 102816485367955) (lf 954868686333313078) (lf 102816485367955) (lf 102816485367955)) (node (lf 680007) (lf 1153035866970128452) (lf 680007) (lf 680007)) (lf 7852564565)) (node (node (lf 7674566190327676371080) (lf 105565599694864) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12550856863) (lf 950352988990685192) (lf 12550856863) (lf 12550856863)) (lf 778319) (lf 3350935)) (node (node (lf 7969822190145161576596) (lf 1008900885134966814) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 128107132035209) (lf 1071944681372106760) (lf 128107132035209) (lf 128107132035209)) (lf 1892455) (lf 3342661))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 15637717129) (lf 1144037462198173792) (lf 15637717129) (lf 15637717129)) (node (lf 123709085573325) (lf 882806692772347960) (lf 123709085573325) (lf 123709085573325)) (lf 17114718443)) (node (node (lf 1171471) (lf 113262583201827) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 1144024268998164552) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827015) (lf 1153052362329145452) (lf 1827015) (lf 1827015)) (lf 17114783927)) (node (node (lf 1677893637) (lf 8265060158517142978576) (lf 1677893637) (lf 1677893637)) (node (lf 581699) (lf 114359947485264) (lf 581699) (lf 581699)) (lf 123709622460577) (lf 3277077)) (node (node (lf 221197) (lf 105565599809566) (lf 221197) (lf 221197)) (node (lf 8634004080183119200394) (lf 8781587002582412951560) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1908841) (lf 3457359))) (node (node (node (lf 9739988966106397196292) (lf 107215269904414) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15772115115) (lf 139650460450942) (lf 15772115115) (lf 15772115115)) (node (lf 123709085524113) (lf 1099005863165591656) (lf 123709085524113) (lf 123709085524113)) (lf 13577312605488510992464)) (node (node (lf 10671480971) (lf 112163273244748) (lf 10671480971) (lf 10671480971)) (node (lf 12416639143) (lf 109964048662600) (lf 12416639143) (lf 12416639143)) (lf 8120901657) (lf 1144052310303654074)) (node (node (lf 1237015) (lf 1008900884732313624) (lf 1237015) (lf 1237015)) (node (lf 7822338331541218279556) (lf 1098994318964588586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1925349) (lf 3522847)) (node (node (lf 106113677861009) (lf 12483723436) (lf 106113677861009) (lf 106113677861009)) (node (lf 114912724033677) (lf 1044923083876270092) (lf 114912724033677) (lf 114912724033677)) (lf 16175145161) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (node (lf 160535408844834) (lf 131953878990960) (lf 160535408844834) (lf 160535408844834)) (node (lf 8191291231262545068174) (lf 7674674275065304383502) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7315693645)) (node (node (lf 1006739467) (lf 139650057355299) (lf 1006739467) (lf 1006739467)) (node (lf 130853293572238) (lf 105565600006198) (lf 130853293572238) (lf 130853293572238)) (node (lf 12544182333624451366932) (lf 1071971067906097200) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 111830139851395719213236274)) (node (node (lf 10035389090457605734408) (lf 927836090902626320) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1126002723126591642) (lf 139650862661752) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1728715) (lf 141304291655872)) (node (node (lf 10330428896601853558792) (lf 927847086555775000) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 57729796874309) (lf 1152999579059339272) (lf 57729796874309) (lf 57729796874309)) (lf 7852564517) (lf 3227955))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 1368199) (lf 1144024268058640456) (lf 1368199) (lf 1368199)) (node (lf 62127843418185) (lf 936838893184614436) (lf 62127843418185) (lf 62127843418185)) (lf 13503584177088541573222)) (node (node (lf 112709673787531) (lf 112163273785420) (lf 112709673787531) (lf 112709673787531)) (node (lf 133602945163411) (lf 1144019870683217974) (lf 133602945163411) (lf 133602945163411)) (node (lf 974919) (lf 8707908152260916215888) (lf 974919) (lf 974919)) (lf 134706416615604)) (node (node (lf 936836693155217544) (lf 954865385248292880) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 17114292383) (lf 1004417075240370184) (lf 17114292383) (lf 17114292383)) (lf 1827023) (lf 3383707)) (node (node (lf 1269787) (lf 819754098831573022) (lf 1269787) (lf 1269787)) (node (lf 8560262138234951729288) (lf 1153011673687425032) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7047274535) (lf 3424585))) (node (node (node (lf 9597689991) (lf 107214867136528) (lf 9597689991) (lf 9597689991)) (node (lf 127554490237064) (lf 102266796671030) (lf 127554490237064) (lf 127554490237064)) (node (lf 132505178595529) (lf 140749837697080) (lf 132505178595529) (lf 132505178595529)) (lf 9372026984762366017742)) (node (node (lf 43432789811215) (lf 116561118134339) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098979476296319140) (lf 1144026468021420108) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 2023575) (lf 13872496543863466164312)) (node (node (lf 117108257235091) (lf 8855446040869469945872) (lf 117108257235091) (lf 117108257235091)) (node (lf 1613893) (lf 950352990869733412) (lf 1613893) (lf 1613893)) (lf 8302034753247350751392) (lf 3473689)) (node (node (lf 10551960965571011592206) (lf 1080966175754420254) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 44535388872717) (lf 1153051256106614792) (lf 44535388872717) (lf 44535388872717)) (lf 66527500738633) (lf 3375445))) (node (node (node (lf 9740205143287027277828) (lf 12886310947) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 130303739076749) (lf 116561118920788) (lf 130303739076749) (lf 130303739076749)) (node (lf 8265082710607389065360) (lf 140753327358060) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 132507192107241)) (node (node (lf 13892706439) (lf 123158389522528) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136281) (lf 1008918479602712652) (lf 66524279136281) (lf 66524279136281)) (lf 15101272265) (lf 208915397509228)) (node (node (lf 3691241495) (lf 819754098428919832) (lf 3691241495) (lf 3691241495)) (node (lf 1630279) (lf 936856480203276356) (lf 1630279) (lf 1630279)) (lf 1925351) (lf 3309861)) (node (node (lf 864779649745617040) (lf 131953476337776) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 130306960629901) (lf 936825693676109836) (lf 130306960629901) (lf 130306960629901)) (lf 7315742795) (lf 3440993))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 90119) (lf 90119)) (node (lf 1008911880453030032) (lf 927841590339813430) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8707854107422429315212) (lf 8707908114877520871436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7181262891)) (node (node (lf 110511187370119) (lf 112163273670732) (lf 110511187370119) (lf 110511187370119)) (node (lf 129753983254668) (lf 109963243356232) (lf 129753983254668) (lf 129753983254668)) (node (lf 1728595) (lf 936838887815643172) (lf 1728595) (lf 1728595)) (lf 141303419347177)) (node (node (lf 26939175854093) (lf 864774701002719248) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107974297) (lf 1080977173152399438) (lf 101717107974297) (lf 101717107974297)) (lf 679963) (lf 14093884496544902529118)) (node (node (lf 10671546515) (lf 837769596450029592) (lf 10671546515) (lf 10671546515)) (node (lf 15503794375) (lf 140753326932051) (lf 15503794375) (lf 15503794375)) (lf 1925283) (lf 3309863))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 113262583971918) (lf 12148056197) (lf 12148056197)) (node (lf 44535523156041) (lf 1153055654555844622) (lf 44535523156041) (lf 44535523156041)) (lf 132507057823917)) (node (node (lf 10403029131) (lf 107214867447862) (lf 10403029131) (lf 10403029131)) (node (lf 167133284016144) (lf 1008908583326974006) (lf 167133284016144) (lf 167133284016144)) (node (lf 8117540287063797563540) (lf 1071986461069115440) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577880243)) (node (node (lf 114908697059465) (lf 102266662158352) (lf 114908697059465) (lf 114908697059465)) (node (lf 1581239) (lf 8855446071655795523656) (lf 1581239) (lf 1581239)) (lf 2056347) (lf 3219847)) (node (node (lf 84122774184073) (lf 819749700785061918) (lf 84122774184073) (lf 84122774184073)) (node (lf 99135164195684672269221896) (lf 87970057420808) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15638241445) (lf 3178809))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 11208532105) (lf 113261241368654) (lf 11208532105) (lf 11208532105)) (node (lf 62128917192777) (lf 936842191719497770) (lf 62128917192777) (lf 62128917192777)) (lf 140203907735783)) (node (node (lf 112711552835717) (lf 13087752312) (lf 112711552835717) (lf 112711552835717)) (node (lf 8929061900174174208146) (lf 116561118969940) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827033) (lf 1153051260938453072) (lf 1827033) (lf 1827033)) (lf 2023543)) (node (node (lf 10403111059) (lf 105562780925968) (lf 10403111059) (lf 10403111059)) (node (lf 1144019870952112286) (lf 140746884276236) (lf 1144019870952112286) (lf 1144019870952112286)) (lf 1585320401457315920) (lf 3244301)) (node (node (lf 2080595979) (lf 927840489888661534) (lf 2080595979) (lf 2080595979)) (node (lf 7181279307) (lf 140746615554056) (lf 7181279307) (lf 7181279307)) (lf 16040927463) (lf 3391821))) (node (node (node (lf 7305658333200028598407) (lf 102264782479384) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1342130965958639626) (lf 109963646500936) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 123709085556937) (lf 1044949473497514064) (lf 123709085556937) (lf 123709085556937)) (lf 62129856913489)) (node (node (lf 9731956875) (lf 131954483134576) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 1144037463137697888) (lf 31339772796967) (lf 31339772796967)) (lf 8120901717) (lf 8523833459)) (node (node (lf 117110136283269) (lf 819749700382408728) (lf 117110136283269) (lf 117110136283269)) (node (lf 97926681115943859833552900) (lf 950357389318963242) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 876645) (lf 3440925)) (node (node (lf 10805829787) (lf 927847086958428190) (lf 10805829787) (lf 10805829787)) (node (lf 12249124497688531386380) (lf 7674485122781442850828) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 13282196226605860044872) (lf 3539285)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 100067101835318) (lf 417827) (lf 417827)) (node (lf 100949364644900102929465414) (lf 936836692953399310) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 15906726059)) (node (node (lf 13490004101) (lf 13087637624) (lf 13490004101) (lf 13490004101)) (node (lf 1400975) (lf 113261778239566) (lf 1400975) (lf 1400975)) (node (lf 1745107) (lf 1153051258119880742) (lf 1745107) (lf 1745107)) (lf 1153054011731837160)) (node (node (lf 44533509398543) (lf 864777999537651728) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953526453) (lf 1080980471687282772) (lf 12953526453) (lf 12953526453)) (lf 12765696389844098957338) (lf 9445881521099734106334)) (node (node (lf 6715326495144419672198) (lf 927843788020891672) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8486430125394151096454) (lf 630578717843881992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8929278100447367282850) (lf 3244331))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 12886311032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 53331750412361) (lf 140747420860436) (lf 53331750412361) (lf 53331750412361)) (lf 1080994218402152620)) (node (node (lf 13624500363) (lf 1008913531129298998) (lf 13624500363) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 900825490804768822) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 729159) (lf 1153035866164822072) (lf 729159) (lf 729159)) (lf 7852679253)) (node (node (lf 114909770817677) (lf 1144013271063314448) (lf 114909770817677) (lf 114909770817677)) (node (lf 2089153) (lf 8855446073854818779212) (lf 2089153) (lf 2089153)) (lf 14832804045) (lf 3285391)) (node (node (lf 119307817394313) (lf 918828892587393054) (lf 119307817394313) (lf 119307817394313)) (node (lf 128107132035269) (lf 936836692550746120) (lf 128107132035269) (lf 128107132035269)) (lf 16443547845) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637733513) (lf 1144030865128407124) (lf 15637733513) (lf 15637733513)) (node (lf 101553901350691461298454544) (lf 129753110380592) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17114734831)) (node (node (lf 918828891648401546) (lf 109964250579016) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 99517816152213) (lf 139650863153278) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728711) (lf 1153051262549065832) (lf 1728711) (lf 1728711)) (lf 17114783987)) (node (node (lf 1220629) (lf 8265042144118633463824) (lf 1220629) (lf 1220629)) (node (lf 141300197695649) (lf 116009886548010) (lf 141300197695649) (lf 141300197695649)) (lf 123709890896033) (lf 3375377)) (node (node (lf 12550627467) (lf 1144013272002838558) (lf 12550627467) (lf 12550627467)) (node (lf 13758980235) (lf 9002893888271801679880) (lf 13758980235) (lf 13758980235)) (lf 16040911015) (lf 3359055))) (node (node (node (lf 13745036271621) (lf 107212585238552) (lf 13745036271621) (lf 13745036271621)) (node (lf 15772000427) (lf 123157786034272) (lf 15772000427) (lf 15772000427)) (node (lf 123709085556881) (lf 140751448309840) (lf 123709085556881) (lf 123709085556881)) (lf 62129722695729)) (node (node (lf 10671497359) (lf 139650862661699) (lf 10671497359) (lf 10671497359)) (node (lf 11437512781245968597014) (lf 954873085050912840) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 6510288921) (lf 17114816699)) (node (node (lf 7822230218758660702340) (lf 918828892184739864) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 125908377247941) (lf 1044951123436044330) (lf 125908377247941) (lf 125908377247941)) (lf 942187) (lf 3440927)) (node (node (lf 106113677910161) (lf 105563720450078) (lf 106113677910161) (lf 106113677910161)) (node (lf 112713566560397) (lf 87970325856268) (lf 112713566560397) (lf 112713566560397)) (lf 15638257865) (lf 3473751)))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 112162669690956) (lf 1466531) (lf 1466531)) (node (lf 100949364644899552838074382) (lf 140748226936846) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1941613)) (node (node (lf 13490135177) (lf 13087801524) (lf 13490135177) (lf 13490135177)) (node (lf 1958055) (lf 131953475911792) (lf 1958055) (lf 1958055)) (node (lf 1744981) (lf 1153052357899960362) (lf 1744981) (lf 1744981)) (lf 1153054011597586640)) (node (node (lf 44533509398537) (lf 105564660170768) (lf 44533509398537) (lf 44533509398537)) (node (lf 864792845495992472) (lf 1144037463540351072) (lf 864792845495992472) (lf 864792845495992472)) (lf 1810587) (lf 141303419248833)) (node (node (lf 31337759301641) (lf 1144016570135068696) (lf 31337759301641) (lf 31337759301641)) (node (lf 40136939708425) (lf 720654014831771656) (lf 40136939708425) (lf 40136939708425)) (lf 7047258149) (lf 3244337))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 1324114368157466630) (lf 954873083708735560) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 53331750412305) (lf 1153052356423565332) (lf 53331750412305) (lf 53331750412305)) (lf 1957999)) (node (node (lf 5167521805) (lf 12886425667) (lf 5167521805) (lf 5167521805)) (node (lf 133603213615283) (lf 1008911881861857334) (lf 133603213615283) (lf 133603213615283)) (node (lf 974931) (lf 1153049061109858372) (lf 974931) (lf 974931)) (lf 134706483601589)) (node (node (lf 936828446616682632) (lf 900822189719748624) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 17114292407) (lf 936823494854443016) (lf 17114292407) (lf 17114292407)) (lf 1040479) (lf 3449251)) (node (node (lf 7969822186296669536392) (lf 1080958479173025822) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8560262142083443769540) (lf 1098966279136378888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449944167) (lf 3162439))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 15637880969) (lf 131952939040880) (lf 15637880969) (lf 15637880969)) (node (lf 132505178595533) (lf 936849888300892216) (lf 132505178595533) (lf 132505178595533)) (lf 140203773452495)) (node (node (lf 17043571204107) (lf 113262785462350) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702591025301) (lf 927853685907243084) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826967) (lf 1153055660864077932) (lf 1826967) (lf 1826967)) (lf 1144050111280365750)) (node (node (lf 5704458261) (lf 8855355968876922372112) (lf 5704458261) (lf 5704458261)) (node (lf 1614019) (lf 134154579869812) (lf 1614019) (lf 1614019)) (lf 141302345441441) (lf 3375385)) (node (node (lf 172045) (lf 900822190659272734) (lf 172045) (lf 172045)) (node (lf 1679437) (lf 9002947931467330224136) (lf 1679437) (lf 1679437)) (lf 66528037642343) (lf 3490127))) (node (node (node (lf 9740205138888510980100) (lf 927848736225869854) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 109964049154120) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178546321) (lf 140753058922600) (lf 132505178546321) (lf 132505178546321)) (lf 13577312605488510795824)) (node (node (lf 113810124955787) (lf 1144027568137027662) (lf 113810124955787) (lf 113810124955787)) (node (lf 12282388647) (lf 1144024269400817736) (lf 12282388647) (lf 12282388647)) (lf 15101272277) (lf 1007733)) (node (node (lf 2080579607) (lf 1080958478770372632) (lf 2080579607) (lf 2080579607)) (node (lf 8412634141899923931268) (lf 140751649718314) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1990885) (lf 3178789)) (node (node (lf 123705863905425) (lf 12886376620) (lf 123705863905425) (lf 123705863905425)) (node (lf 130306155323533) (lf 1062937482385784844) (lf 130306155323533) (lf 130306155323533)) (lf 1080992019110461640) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (node (lf 1315106069256880132) (lf 12483657848) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092566125297806) (lf 8781587005880947834894) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13429734148749317144652)) (node (node (lf 2885787659) (lf 139650057355331) (lf 2885787659) (lf 2885787659)) (node (lf 20401496080) (lf 900822192269885494) (lf 20401496080) (lf 20401496080)) (node (lf 12544308436063486623764) (lf 140751447654448) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16577896691)) (node (node (lf 79724190736521) (lf 1080958478233501712) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953542839) (lf 7600977402648716738632) (lf 12953542839) (lf 12953542839)) (lf 2056403) (lf 1157564758318907584)) (node (node (lf 10330573011789929414664) (lf 954868684320047128) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 44535120437257) (lf 720657313366704136) (lf 44535120437257) (lf 44535120437257)) (lf 6778560549) (lf 3277107))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 1892519) (lf 954875282731991116) (lf 1892519) (lf 1892519)) (node (lf 44535388905489) (lf 140748495519780) (lf 44535388905489) (lf 44535388905489)) (lf 13503521126143666995278)) (node (node (lf 112711552835723) (lf 113262785413198) (lf 112711552835723) (lf 112711552835723)) (node (lf 133603213598867) (lf 7600977392753112088630) (lf 133603213598867) (lf 133603213598867)) (node (lf 581655) (lf 8781695128555888640080) (lf 581655) (lf 581655)) (lf 134706416484532)) (node (node (lf 3422724115) (lf 1080966174814896144) (lf 3422724115) (lf 3422724115)) (node (lf 1499295) (lf 140751649439752) (lf 1499295) (lf 1499295)) (lf 2089183) (lf 3178761)) (node (node (lf 253979) (lf 102266662273054) (lf 253979) (lf 253979)) (node (lf 8560262142083443769480) (lf 7674593206973476683784) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449927751) (lf 3457353))) (node (node (node (lf 10134560903) (lf 107215269789712) (lf 10134560903) (lf 10134560903)) (node (lf 127555698213000) (lf 105565331554358) (lf 127555698213000) (lf 127555698213000)) (node (lf 114912858284177) (lf 936856485370658884) (lf 114912858284177) (lf 114912858284177)) (lf 1974385)) (node (node (lf 43432789794827) (lf 116561320345684) (lf 43432789794827) (lf 43432789794827)) (node (lf 1098979476296319124) (lf 1080977172749746254) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 9076798002143725928598) (lf 13872496543863466033208)) (node (node (lf 117110136283283) (lf 774706007527112728) (lf 117110136283283) (lf 117110136283283)) (node (lf 46734412161093) (lf 950373881590972452) (lf 46734412161093) (lf 46734412161093)) (lf 9445746397716005191840) (lf 3490073)) (node (node (lf 1288081172555055126) (lf 102265185566750) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 59928820162573) (lf 1153055654153191432) (lf 59928820162573) (lf 59928820162573)) (lf 66528037642313) (lf 3391829))) (node (node (node (lf 84122371432583) (lf 12886311075) (lf 84122371432583) (lf 84122371432583)) (node (lf 95119165653132) (lf 123158188687456) (lf 95119165653132) (lf 95119165653132)) (node (lf 8855378520966094717072) (lf 1099009161700474990) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 141303419363565)) (node (node (lf 13892837519) (lf 131954482544752) (lf 13892837519) (lf 13892837519)) (node (lf 171527639580696) (lf 1080976073640771660) (lf 171527639580696) (lf 171527639580696)) (lf 15101272217) (lf 2089087)) (node (node (lf 10268893331) (lf 102266662223896) (lf 10268893331) (lf 10268893331)) (node (lf 5302198343) (lf 1062963868517163088) (lf 5302198343) (lf 5302198343)) (lf 1990887) (lf 3326245)) (node (node (lf 1008894837821472912) (lf 102266796605494) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8707854109071898132676) (lf 7674674273965792755724) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7315742763) (lf 3473761))))) (node (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (node (lf 303139) (lf 954863188104085558) (lf 303139) (lf 303139)) (node (lf 8707854109071898083468) (lf 1153051256375050252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040960235)) (node (node (lf 84122371432581) (lf 131954482970736) (lf 84122371432581) (lf 84122371432581)) (node (lf 1400999) (lf 1144024268595511368) (lf 1400999) (lf 1400999)) (node (lf 696403) (lf 1153035864822644772) (lf 696403) (lf 696403)) (lf 132507057856721)) (node (node (lf 44531361898509) (lf 774706006990241808) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953526455) (lf 113262583545934) (lf 12953526455) (lf 12953526455)) (lf 1007691) (lf 141304358985967)) (node (node (lf 12282159251) (lf 864791194214252568) (lf 12282159251) (lf 12282159251)) (node (lf 13490512007) (lf 140753327874156) (lf 13490512007) (lf 13490512007)) (lf 1990851) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369412773) (lf 116561118855252) (lf 15369412773) (lf 15369412773)) (node (lf 53331750412365) (lf 936836693356052500) (lf 53331750412365) (lf 53331750412365)) (lf 132507057627309)) (node (node (lf 11476770955) (lf 105565331415094) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 1080966177365033014) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 140753326932016) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9224480056519836713138)) (node (node (lf 114909770817679) (lf 105565197041680) (lf 114909770817679) (lf 114909770817679)) (node (lf 12953510047) (lf 8265069198701746569292) (lf 12953510047) (lf 12953510047)) (lf 9224371956932425629850) (lf 3227907)) (node (node (lf 88520954912905) (lf 102266125402142) (lf 88520954912905) (lf 88520954912905)) (node (lf 99135754527527676485877768) (lf 801728703729385480) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16443613413) (lf 3309881))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (node (lf 15637733541) (lf 1144027566593523790) (lf 15637733541) (lf 15637733541)) (node (lf 53331750363153) (lf 140748898172970) (lf 53331750363153) (lf 53331750363153)) (lf 132507192058063)) (node (node (lf 774698310208405636) (lf 139651064479870) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8929061901273685835922) (lf 123158188736608) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777863) (lf 1153052360450097232) (lf 1777863) (lf 1777863)) (lf 8523817079)) (node (node (lf 12013723795) (lf 1144019868133081104) (lf 12013723795) (lf 12013723795)) (node (lf 12953526433) (lf 950352989393338382) (lf 12953526433) (lf 12953526433)) (lf 193520556818520) (lf 3293453)) (node (node (lf 10671579283) (lf 1008905283181477918) (lf 10671579283) (lf 10671579283)) (node (lf 99740291179273090748661770) (lf 7674647250169005228040) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577798375) (lf 3440973))) (node (node (node (lf 1122313) (lf 107214867202072) (lf 1122313) (lf 1122313)) (node (lf 1342130965958639626) (lf 112162669756492) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 132505178579145) (lf 1062963872007028816) (lf 132505178579145) (lf 132505178579145)) (lf 62129856913457)) (node (node (lf 113809185431691) (lf 13087801464) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339772698647) (lf 131953878564976) (lf 31339772698647) (lf 31339772698647)) (lf 5973385241) (lf 8523833451)) (node (node (lf 810731505810817156) (lf 102266125352984) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 117111747322053) (lf 950360687853895722) (lf 117111747322053) (lf 117111747322053)) (lf 876647) (lf 3522845)) (node (node (lf 10805829775) (lf 954868684722700318) (lf 10805829775) (lf 10805829775)) (node (lf 12249124496039062568972) (lf 1153002877862707212) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 13282196226605860028488) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 1144014372453990454) (lf 1351843) (lf 1351843)) (node (lf 100948774286038799349235726) (lf 1044923084010487822) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16040943787)) (node (node (lf 10268844169) (lf 12483723427) (lf 10268844169) (lf 10268844169)) (node (lf 1958059) (lf 1144027567130394702) (lf 1958059) (lf 1958059)) (node (lf 1728707) (lf 936842186350526506) (lf 1728707) (lf 1728707)) (lf 1085498367919587536)) (node (node (lf 26939175837705) (lf 98967590404112) (lf 26939175837705) (lf 26939175837705)) (node (lf 106115288703129) (lf 116561118429268) (lf 106115288703129) (lf 106115288703129)) (lf 1810643) (lf 141304358904033)) (node (node (lf 1253401) (lf 954865385785163800) (lf 1253401) (lf 1253401)) (node (lf 1646665) (lf 6789032397843495747592) (lf 1646665) (lf 1646665)) (lf 7315726437) (lf 3309867))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 139650863038590) (lf 1368103) (lf 1368103)) (node (lf 62127843434569) (lf 7674728321559367811092) (lf 62127843434569) (lf 62127843434569)) (lf 1080994218401956012)) (node (node (lf 7453250302387237781643) (lf 107214598504502) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1378164161560985618) (lf 918839889314283574) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 974937) (lf 1153051259327840312) (lf 974937) (lf 974937)) (lf 8121131109)) (node (node (lf 114909770817673) (lf 837769595913158672) (lf 114909770817673) (lf 114909770817673)) (node (lf 17114341535) (lf 8855446074954330406990) (lf 17114341535) (lf 17114341535)) (lf 123160135106764) (lf 3293443)) (node (node (lf 6789122479188201341064) (lf 927836091842150430) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 114912455598217) (lf 1044923083607834632) (lf 114912455598217) (lf 114912455598217)) (lf 16443547813) (lf 3260741))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 12416491657) (lf 1080987067414872160) (lf 12416491657) (lf 12416491657)) (node (lf 101553901350691461164236816) (lf 130852622024752) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16175194319)) (node (node (lf 918828891447050372) (lf 112163072270412) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573477) (lf 1080973874214862920) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023635) (lf 1153052362060709992) (lf 2023635) (lf 2023635)) (lf 16577880247)) (node (node (lf 1677893651) (lf 8855337954478412857360) (lf 1677893651) (lf 1677893651)) (node (lf 140750441873568) (lf 10738098224) (lf 140750441873568) (lf 140750441873568)) (lf 141302345474209) (lf 3457297)) (node (node (lf 837756402512576650) (lf 837769596852682782) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15772278987) (lf 8560226073697495678984) (lf 15772278987) (lf 15772278987)) (lf 16577781927) (lf 3408207))) (node (node (node (lf 40133852209157) (lf 107214867251230) (lf 40133852209157) (lf 40133852209157)) (node (lf 102815948431499) (lf 131953879056496) (lf 102815948431499) (lf 102815948431499)) (node (lf 132505178579089) (lf 1062977066146562152) (lf 132505178579089) (lf 132505178579089)) (lf 62129722499121)) (node (node (lf 113810124972175) (lf 139651064529022) (lf 113810124972175) (lf 113810124972175)) (node (lf 11437512780695877238806) (lf 1008916280579457096) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 8120901705) (lf 16846315707)) (node (node (lf 954862087049461892) (lf 927836091439497240) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 117111747289221) (lf 1062965521945559082) (lf 117111747289221) (lf 117111747289221)) (lf 106994141370981130044981282) (lf 3473695)) (node (node (lf 123705863954577) (lf 1144019869072605214) (lf 123705863954577) (lf 123705863954577)) (node (lf 130305886871693) (lf 882793497290637324) (lf 130305886871693) (lf 130305886871693)) (lf 16175145189) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 116560716202068) (lf 1351717) (lf 1351717)) (node (lf 131405666967695) (lf 7674584203072756809742) (lf 131405666967695) (lf 131405666967695)) (lf 7315742797)) (node (node (lf 7379382255801213173892) (lf 12080930936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040386703) (lf 1144046258828066928) (lf 16040386703) (lf 16040386703)) (node (lf 64327135043605) (lf 1044949469739221040) (lf 64327135043605) (lf 64327135043605)) (lf 1990771)) (node (node (lf 10035389073414974177288) (lf 900814493138354192) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12550824107) (lf 131954281218160) (lf 12550824107) (lf 12550824107)) (lf 2056415) (lf 141304291786976)) (node (node (lf 31337759285257) (lf 900825488791502872) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729796874311) (lf 639585917098639368) (lf 57729796874311) (lf 57729796874311)) (lf 7315693605) (lf 3309873))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 1080973873275338824) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62127843434513) (lf 1153055654958497812) (lf 62127843434513) (lf 62127843434513)) (lf 69826572574799)) (node (node (lf 9887797105876965343236) (lf 13087801530) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133602810945683) (lf 1080969475899916342) (lf 133602810945683) (lf 133602810945683)) (node (lf 679959) (lf 1153051260133146692) (lf 679959) (lf 679959)) (lf 134705544077493)) (node (node (lf 936836693155233932) (lf 918836588229263376) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1532063) (lf 950373879711924232) (lf 1532063) (lf 1532063)) (lf 778271) (lf 3514795)) (node (node (lf 7969822190145161576584) (lf 94568604172318) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 7969930299079227113608) (lf 140748226887688) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7986815079) (lf 3375433))) (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (node (lf 101166211170440) (lf 1144046258291196016) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912858316945) (lf 1044936279357980728) (lf 114912858316945) (lf 114912858316945)) (lf 17114718439)) (node (node (lf 43431850270731) (lf 116561118134307) (lf 43431850270731) (lf 43431850270731)) (node (lf 134702322458773) (lf 954875283671515212) (lf 134702322458773) (lf 134702322458773)) (lf 2023623) (lf 66528440295481)) (node (node (lf 10182981044251920580612) (lf 8265069165716397735952) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1630403) (lf 17181179987) (lf 1630403) (lf 1630403)) (lf 141302345375905) (lf 3408153)) (node (node (lf 156132396138508) (lf 954865386187816990) (lf 156132396138508) (lf 156132396138508)) (node (lf 59928551710789) (lf 1153035862943596552) (lf 59928551710789) (lf 59928551710789)) (lf 66527500755017) (lf 3539279))) (node (node (node (lf 9740205143286557491204) (lf 107212987891742) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130303739125925) (lf 112163072409676) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353681) (lf 1071986464424575084) (lf 132506252353681) (lf 132506252353681)) (lf 13577312605488242360368)) (node (node (lf 13892706443) (lf 1008922877850550356) (lf 13892706443) (lf 13892706443)) (node (lf 9076626847213796245654) (lf 927853686309896268) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14564368585) (lf 1007725)) (node (node (lf 1677910023) (lf 94568201519128) (lf 1677910023) (lf 1677910023)) (node (lf 8412670170696942895236) (lf 17180549168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1876163) (lf 3195173)) (node (node (lf 123708011454617) (lf 109963243782216) (lf 123708011454617) (lf 123708011454617)) (node (lf 130306960629957) (lf 1071944681640542220) (lf 130306960629957) (lf 130306960629957)) (lf 1925227) (lf 3375457)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 12148121765) (lf 139650460385406) (lf 12148121765) (lf 12148121765)) (node (lf 8781650092566125265038) (lf 9002947934765865107470) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507057873101)) (node (node (lf 2885804043) (lf 102266795638819) (lf 2885804043) (lf 2885804043)) (node (lf 20402012209) (lf 918836590779400246) (lf 20402012209) (lf 20402012209)) (node (lf 121510330671253) (lf 1062977062656868400) (lf 121510330671253) (lf 121510330671253)) (lf 16846332147)) (node (node (lf 88520417992845) (lf 94567664648208) (lf 88520417992845) (lf 88520417992845)) (node (lf 1581243) (lf 8265060189303468556360) (lf 1581243) (lf 1581243)) (lf 1728667) (lf 141303352131776)) (node (node (lf 10330573028832560988180) (lf 1008911879848591384) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 57729259970569) (lf 7674512142180183867400) (lf 57729259970569) (lf 57729259970569)) (lf 15906709733) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 12282290311) (lf 1080976072298594380) (lf 12282290311) (lf 12282290311)) (node (lf 62128917192781) (lf 91270202916902) (lf 62128917192781) (lf 62128917192781)) (lf 140203907735787)) (node (node (lf 95117487743109) (lf 116561320296532) (lf 95117487743109) (lf 95117487743109)) (node (lf 6863008549520194945170) (lf 109964049203272) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 974871) (lf 9003056057440805912656) (lf 974871) (lf 974871)) (lf 1103514964915290292)) (node (node (lf 10134659219) (lf 102264246042640) (lf 10134659219) (lf 10134659219)) (node (lf 2089143) (lf 87970326142988) (lf 2089143) (lf 2089143)) (lf 1826975) (lf 3227913)) (node (node (lf 221203) (lf 105565197156382) (lf 221203) (lf 221203)) (node (lf 8560262142083443753096) (lf 7674611221371986198536) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449927719) (lf 3539273))) (node (node (node (lf 11208302727) (lf 107212048367632) (lf 11208302727) (lf 11208302727)) (node (lf 127555698196616) (lf 1008906384169500726) (lf 127555698196616) (lf 127555698196616)) (node (lf 132506252353743) (lf 1044942876427747396) (lf 132506252353743) (lf 132506252353743)) (lf 62129856946281)) (node (node (lf 43432789794823) (lf 123158188548192) (lf 43432789794823) (lf 43432789794823)) (node (lf 1098977826827436180) (lf 113262180892750) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1777753) (lf 13872496543862660726840)) (node (node (lf 99516071190661) (lf 810734804546076696) (lf 99516071190661) (lf 99516071190661)) (node (lf 46734143692805) (lf 1004417077119418404) (lf 46734143692805) (lf 46734143692805)) (lf 9445746397716005126304) (lf 3522841)) (node (node (lf 1288081172555055118) (lf 1144016570537721886) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 59928551661581) (lf 720654015100207116) (lf 59928551661581) (lf 59928551661581)) (lf 13282196226605860044900) (lf 3424597))) (node (node (node (lf 9731907719) (lf 12886310979) (lf 9731907719) (lf 9731907719)) (node (lf 129753983303844) (lf 131954281709680) (lf 129753983303844) (lf 129753983303844)) (node (lf 8855446076609906966672) (lf 140753461575790) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 141303419363561)) (node (node (lf 7600770206283894702214) (lf 139651063988344) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 171531867463734) (lf 1144026468424073292) (lf 171531867463734) (lf 171531867463734)) (lf 14564270233) (lf 14093884496544902529118)) (node (node (lf 10671562903) (lf 105565197107224) (lf 10671562903) (lf 10671562903)) (node (lf 4899528711) (lf 140751447679056) (lf 4899528711) (lf 4899528711)) (lf 1892547) (lf 3162407)) (node (node (lf 1008911880453079192) (lf 105565331488822) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8117504253868195217548) (lf 1153029266142167052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449960523) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p27191 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ef41688b9f01561e4414e81010e5307540638b908ad3090c5df820b04c61e24391880d13f502ae48787290ad22f1c055801f0022090c5de8bbf0416083c12882c9179e08b42dd857504660b8c161490f8ad22f1c0558011177a083c5e4825d0b4a08b41678bd5121e1e24391880d1252158c2df8bd313f70b4c3038d2e925315a45e38011041e02ac12e85a5045a090c1668b9f0e522ef45df8d2b1732028c6a9490f8132090c5df880784160982394c569178e02ac04c801104862efc105820f0efe1e043918725101a1e2c13285650bee17f45e885ab045a0b241678bc91a5e2f522b4c09904862efc10585690f021c943c582608ad302640038243177a2efc1058bc3046634ac1728b991792094414c8bcf17a6199c3008265057f1e243918d48800f090c5de8bbf0416159c2b485bb04ca2f3c3c5878d04a21c943948bc90f021e6c00340ab84862ef45df820b01562f1c15f878b0f1a1c9439487810f36201c2b485bb179e09445e4800785ca001c1184807848602ac5e382bf0f161c943c087890e461e445de8bbf04162f0c1198d2b05ca2e645e4825105322f3c5e983eb8cce0a7a15fc243177e082c3ce40ab8132090c5de8bbf0416243c0558bd1050617f405182651a762e62055c90f043e088c04c801f04862ef45df820b041e2cdc59d8929046608d469582e300122e6415f82c301561bbc2c086970d42098414c8bd50f1a2f4c3948601100e15bc2c88599179e2f2c1f58d390be618aa494c243177e082c69e490f8132090c5de8bbf04162f0c2b385bf04ca2f4c3c487230f220a744878bd104f62e440828816921f090c5df820b0132159c13287890e461e445e1829f043e18541418bd7017a2eb41a5861914ed21663008bd285a30b341688bc705ca2f223afc92917591c86390800c84871d7c1048bc3051e0a345cc89fb0efe1c8c3c8829f0cba3384121822710b229ba121c859041e090c2d2822d00860a344874a6f8c1a18b2487cb9117862e6409a8105121d090e121828704b924a61a58bd68557082417282aa90b30a345e182751722087c13b8b99026a041442c829d0f221c8c3bf89fb177a091c1458ce10d1e24a24fdc0571aaa08d2169c6f917a1090e1698bc70592090c1288bcf17862f4c33389fb04ee09a43478a6e93f709445e78bc304862f4c33382d3178e0b2410789fb0d1e16ac6adc22d0086011c6af8b9084870b4c5e382c904a22f3c1218bbd0b7608245e1860f05222e6402b82350efe1c8c3c88d5b053e19743368bd10b5618b26adcb99178609d41348b91026a041449242d384862ef41288bcf0b760b4c391877f1ab1220e0f38bac85a7356c1698251179e2f0c1078d5d1106010c11685ab17a20a3c336868f13f50b4e1218bbd04120b4c1688bd5173e1a6409e82ae91072e445e78883008e357e0ea8b9e9abb09445e78bc304ee2f443368d489ab7090c5de8251179e16ec3cc87250f023566104823500ae0a345cc4d558b7e35526abc65d0c5934be3168bd70cba19f43428bd3179e1b64697475f850e2ef21fbc35506f30fe41bc43eb87ee0fac29347398e721d7a6aac28f17a5354e0ea8b909aa30d541bc406380c613726a7c83f0f250b0610782c09a9b2f4c40bc29917311cce39988169a9720f43bf4d498f220a7a696c67d17ad1e0e39487829107083c11685b1179616ac5e88bc3172210041ef88831a59351e3158d458c12182c2934d3f9a7e2efa6a1c77f107a1e426a0c6a10d7534fe1218251177a2f3c2dd82331a7b1e04392878b0f3b1e741318b910bfa09ec5e8479d813a0982154c13d05511cb6396879c9a771e2c39287811a5534e61aa804b0b620dd269bc355009616c41bb4d35841208ca699c83d0f110ab63c0883f0f31001e00382ac880f1be45ea4401880e144420047478fea1d1a51fc82d0ef1220e2e98883045a16ac5e882910cda1a3c51f4d318e52201c2b742c1857e0b040098575045934be2da85de9a5b2e445cc8135020a2462319c52909ea156a317c62f0ae618ca695c20b00ae08d2694c84d0ed1349e2d185f4964713043b688350fd52c7635082cf0d7d252e4a58d291a4e10ec212895892972c74693894f0852252a58ecb1d164210ac5914b1d888610dc58e4d29889210f42188b289a4f25444aa842f1291349602985bb0469348e12e82570b4a17d2690c6a10b421ae268fc5390aaa154c38685210831347641b87bd904e1ef268dc53909f611cc2ad49c99382272c2ee89c89a3314e424684f509b9345e29c84530792106a68ac53b19f11a8e26e85270d46163437586d49a270c6c1dfc6f10dde16321dcc3bf098e0ee2688c355094216b41bc4d0f89fe06d2686c4ff036d342e3fc85e7908a1f722f2c5e70ac61792684c49b1a0f075c3ef88350ec934160eb85451a071d8c42287f89a030f0c1f147d587a2108239bc7370fa933fe1888163036933f629d83830792114420d4cfb8a72116467cc383083d33de1c1853908b2106a67ac53908ca14ac2ac4cf387920ff2678c33713112e9e5d48ba105ca2e9a677c769109a1d52676c70103731dc44008854835f06e426581ae99d716842fa4ce989e60bec36e4ce7862206d2672c53109c2151a671c17b03b933865e98bd10cc62f0a66fc4ed0a8502a605280a90a4d3376105826299b7050c1614cd9840e087266bc0410191) (q (ReplayFast.packedGroup 6 0x1f4013479f909a1e7a6aac8310db9354e1be87e7909a1f9c26046d18d9a1b442c6477f8a161dfa6a7c53908e213ec2ac4d4d90a61f4e41387d29a93055435886329a7f186405a83e49a7b1be41f44d3b80e20682697c155033d34b606680b517f129be29b8a6e9a5702d45fa4d1f861e06ba688c4eb0a8d3386380879d0a8d2f5623b855e97a7058c2534bd189de2f3e2ee86de97930ac416e454389d211142a14bc788c6107a5e1c4bb074d2efe371877e977b14ac235855897730d7462e4b9f838e009a537c6e314de338a5ccc4e9088e151217fc48d05fd2e463bc8175100607743b9c7ab0ee52cee295846d0ab51e8641a87a0967313b43bc819f166f1fec3acc8350eb12cd630c8cd494df06e43bf49fb8c9610623d8c7b10ed124a637586e90b19243e077841a9107123429684a690b3123425344a386ce128a40dc0b10261205e24684a28fff15b43ab465799de067a329c6530cae16323efc64d0e191e9629a87a48f6321343fb45d18a6a17423d2c5470fee21342e8c76910961742071c1c901c607a2319c4e7090e18ca391c7230fb91e763fb8799909a212a3c5c05918c11e2608181d68eff14d436587008ef313b42a3477187060ef23b1c84510851d7e317873b816a18645fa47358fba1ca642287b88e4b20d43ef4723908a213a319c49d033e17f63ee88450ead17460ee84bf0e01173e0c181b28b4b20043b8456d908a1d8a2b5c7ff100220e22b4c5390c65087601b821c8acb14b41b384a485cf0f4467b42618ba2173c26e4233907220043ae42198f1620fc3c9829c81a3001c5dc820704322ef4143829505262efc5e98b9901a2099210cc23304322efa119c28f17a616fc6ac82610efd086610c8775107a001c5dc823305ce3532203cd4f0eed03463c6882d0ef20862066c0cd002203421f7c5ad0d750996300826485cf015c10383ef046a158c2b3821b05ce09921f7c2070efe1e0441e883f0eea1e2c10d856504c90de626384c91a3d099604f826485ff14a425342e79a661dd2169c7f50f610b461f783fb0a4d0b262d386ba8583171c2c642ad870e009a155c351092e0d8a0e6c09f0399098e3008cdc84c320f43ba8219800e2ee4103824317aa08645e88597043508660038bb9040e08642d38007177200a401b803300622f2c5cf8b9106aa12841bc4243840e166c10d42338b7e180416041cd840e09820ccc207043101660248d10800f2f0c1218bbf0416001c1238bcf00b21e743c487230f220a7c14e86670cda2f4c5e8827b1722041414b8b9880b3090c5df80590bfa2f442d5860117a617dc696862c815719b414f40598016089c5e18007048e2f3c1218bbf0416098c3c487230f220a7c32e86670cda2f4c5e886070c59013e0e681cb004d002e4fa831f13e5001e1218bbf177a001c1288bcf0b76002c16087230f222f0c14f866d17a2013c0038251179e2f0c1218bbf177a16ec00582c10e461e4414f866717a619b45e886070b56355a005c00700160b241218bbf041e17f45e885ab1ab6090c5df85fd17a2013e13d8b910442001c00582c9177a09445e785bb0156090c5df820b041e1e7469f81d50f160b8c5cf87250286336c3c08587046a013c013400b977a001c1288bcf0b76090c5df8bc700161e2c39287811a562e6402c8bc7177a090c5df820b000e09445e785bb00161e2c39287811a562e6411a804f10361e24391879101562f0c14c8bd30cce0a8431e81010812220c07f400b977a001c1288bcf0b76090c0058bbe80b30a6442c400b8416098c130856d000a002c11a82ad055d001e1218bbd177e082c5e4800700b22f1c17282330f021c943c58799055615b4131405980b206641678bd505a20b4a0ccc19913e90b4612e85a505a2181c33d80590c590b4602c80070156090c5de8bbf17862f4c30082c10e461e4414e81010ebe27d411282cd0e522e7a160c20b0efe1e2411a800504c90666192831f058101660038243177a2efc105805917a618040cc8235000a013c13287890e461e4410f822101562f0c107829f19c209ec5eb8b91175a0d2c44a80270286357a0ccc243177e2f4c300820b17861dfc3c087230e4a1e443c58265013a2e4413d8ce1053d01661218bbf04161e740038243177a2efc3c587250f0234ac40b4007977a159c2df8bd300b21e243918791000d01661218bbf0416243a003cbc9177a01641728bc705ce0b8c003821f0b7e2f4c2e085c31786083c59c8b35053a0a645cc810517222eb413d8bd117ae1c2c1a58a830e06214439a87eb0982066416186a1080d066626f8bc90286051c5cf81b5033225fa02cc007177a090c5df820b00b2001469e823080b32ef41218bbf0416159c132878b0e4a1e04118805900ae1e2439187a50f22001c2df85c10b8609742e98bc917862ce459a829f053a0bfc17e84f309821f9c39d874d1042045c05886730c2a0a0a003c5b30ad6159c2b1825d0b4a090c5df820b17860b4401480430096011c5c88bcb173e02740038265178e1e2439187910f5a0a7c32e8d23071e0d8c24a8497163a2f52168c56704862efc105826317920b44107825d0b4a08b45de85bf17a6159c2b18243177e082c3c587250f0208c40028007178e0b3c2b48bd485a3090c2b38bbd0b7e2f4c5df820b05a21c8c3c4890f84ca027c40b42d19786083c12e85a5045a) (ReplayFast.packedGroup 6 0x3b409a4bc783b6075c5ccc0d31b0d2ce631b840c844f089c1128d508e8b1c9c3a249fb87060ed2426c42307521ee43d587c50ff61514514846d08c2371a422c6a90df520fe1bd84bb06fa1c145128635083d20f601d803f094920d60c5806109b920ce2948558905b061c013482b8a5a0d9c251840107fe169c1e5862c904f0ee46e5835b06ce371a40fc5331b99206627c8dbc902b14c459c4813890e3422405c5311a09202622d89fa900b14ec5e348018a622e6210ec59d04391fd62988d1085530834154436189f233fa0efc53703bd08c61048230855f08341574235841208d2133c20b04cd0d461a8836086c70d441b1436586a20d9210dc2070435103e299840e893b121c24e4499890e12622a4c5310a911c0629a870083b714dc0ed41e18a6e0782382c5350e0910562998414882714cc209440d8a661032208c53308211ed640087b48e4f20b4393473f905a1cfa3bbc83f0eed1fce41f88148f93209c3e4474f904e1d3a3e0c8350f811fc641a88328d37211434d47e9908a1fa23e2c8450f891436426850c8f531ea440947b38f521eca1e3c7f5078d1f663fa87d88e971fd43a547418fea1d023a9c81f0ea51fb641e87ec870320f41c04721907a1c823f7c83d10311d2641e87488d3720ac34d456f901215ba3f6c8050add1fae405856e8a1b1fc428647e98fe61432260c7ed09811f063f584c08f6b1fbc26047318fd213021e3c7c1078d0e063da8380801b1cc4006472b8e560032393c727001908de2dd8209046d150e298854283bb14dc0ee4dd589da15162988544894713dc29684a28e0714d43814ce98d9233a259dc539167533e622d8cf8909307e442442658416099258ec5af16391f5629d87d4845b083c116437186aa0dc21bbc35506ed1a9e24886a68297124c0a5455f8a72157a2aec5390ab9156e29c855a8ab314e42ac44ab891a12aa252c48d094912a624684a887a70d641e9437386aa0dca6e9c0a519ad0dd61aa8374883714ec20d45618a7215821c6c3570719107629d841c883314ec20c441f8a76107a210c53b08411c3629e870c858b085416242c7842a0b1a161c2150585336e10a8cda83d314fc0f44db989f636e267ac4fb19e937460be81b09b1f363c5154dcf81e2345a62cc62f0c3231626e6c1db0a12103a6e2cdcb144a0ef41dd846906b637145114dcb870611741de4d8f8866363c0788a249b93186463d4dc7944628946e2c61919bf0f0c1f04b3789da14c40d08b3719bd212e211846708b6212c5114dc38a760e0c26e4dc181c626a26dfc6e3145d36f60d981b702b601f2071c53f01c536ee16c82b1142136e629c852b08ca156a6dbc6190eb935e63dc8757033a12f40ba83a7135211246bc4bbd837a29ba3e5c8010f95210e29c84230876156c2958a228ef314e45de476986fa34041d287298e521f123aec6350ce5159639a83a2894f14c43bc43e79b6e289c294848d09e614dc0de817507ce1aa425384a3029a288c0cf87550eba213440087690fe220e40ed86df01a61bd425a850d07820f0c67b8a2487cf36dc513848d09e61b844188839108a20043e288430eba067c0a68565094a288c1ad86190df6141c0ea83e69b6f13cc3588d59010e1b826dac175067626a26acc4f31ab1151e29885469097340451247dd83ae142437c83e68dff1b1c3718535090e139435886db105e20c4426884510961f7442186ff09321bec31b835b0c2a18645128a23079236ce295845307f936c629186128ba3121c37185350e021744427884d108a1f6c42087f309321bec286835b07ae18541e083fd144536be41886da9b5b0c140b18d5e9b5714dc0ba81dc9b5310b46ca4da7829a21623ddc45707f91eae41a87ba8ecf1eac3b34cf98c9e33e26d2c0ed0271368e36f882f0fbf213429a884b0e011e9629e87de8f3720b43cd44af8f4a12c42578cec9b03360448a4bd58a7207bc5ea4da18a7a192c38684d701e22f1a487c53f070611744874d9f8d921b7a6cec0b107c9366e0d187b699f314fc67c40c18182009a67cc0fd19f1126e243849a9b3311dc0fd4d9782aa18ca65ac35d196936561be83a69b27289468b8a229b2307d468d4d8f887e11142198a23144233f4512472f801a1fd43974b91837a14dc5c84d8d82ea067a6c4c5371b11362e23a81389b1312fc0ee4d87816204d26c2c911016a280a671c53719c5360e36386c9145e0cd44ff4d819446033405a844117e11b1636286c909ba060c4ff49fb870627ea6bfc4ff012204ec09c80a3019e011402083b71afb13640d84d7b874e1ef43ad47cd81e233da3a8c7ab0ea1068e42687cc8337068c258819a9af307bc48a44a3891a128a08cc0b5085604626bbc48d0ac9209641388249a5f139c697403d807a0b826bac0fd14492f4e2468bd29ac7358c4214ced8a6a33b26b2c4f31ac935ce279848702aa1ac424e8d71810e1b726acc48702aa35626b7c6b50d6e16326b6c16502ba009a6b5c5dd074d35a605a81d69acf0f242934ce18a621b8c6704d65833e08cc36e4d63908a20c23f1c6e30d8e121c27286b10fc535860aa81750c652f0e5e186da99db33b40ee4d5f8306357627c81b29ab7121c6acc6b10939206e069881a9aaf024468648498a721c545ea47e3893a1f743f18845100220c442788490db61bfc32f86fa810f179c418407d810e))) (q (q (ReplayFast.packedGroup 6 0x28a44b48187145a37343fd87590fe21fe43e287f709da14c417c8303034237144ff437f830a009a0e1c9691452061c5168dcd0ff61eac276882703862ea41bf82fb1bb627fa0e1c187104e25a40cb81c318b611d43458a2118ae097c1cf8d3918a5309e515862f0e3e37225dcc6c7173f1b8c38045db82e605d44d480e3173e07a2203c6190ce902be057802686ff288c515862f0c322ec20e1ca2318b228aa0c3c82706fe15a45138caf03860be40808969184e28b417d89ff1af62eb4044809302d228840c38143080e0bdc2648b3b1771101e12682451892319461d85db0bba101c10d4d7b904e070c1bf8569144e32bc6138969145a0bec4ff80671af614ac51186b118d6016462e835d1422288427d83b90be60cd438c85609af725a4413837f1a36157c510806f104e070c1bf8569144e32bc6138969145a0bec4ff89f50d6231ac16b8c3b033228443bb83350f26376438c437f86fe25a451484ed0386209c51682fb13fe37543fb87fb1a521d646f489a902ea35ec033819c86ff25a451484ed0a62070c413819703262eb40498a21145a0bec6ea81530fee0dfc3ca8dd90e3e31b26ecc1010cba0a94624437f96a228fc3c181991876094c1228c6518821b5c11b837f0fcd36962d68374985f0d746174d7b837a202c0ed80b101a604ca67fc08709311b0e1e48418838733fc41381c30ad231546138a2d144e1ac463582d50d7b1b0c2ba86bc9773288c1b98bb89aab139c358849d0c66179c25f8d5499ff209c0e18569144e32be0aa8968838728a465781c312d237640cd4caf838628b4413810118aa2eb412a824f0126319461d8c491442176c01985dd19b2101e20382a499170f0c20741c3904e070c6458968991b14242074c8b945213b42a28c6d0ff61c6c3ac819f0e4f36d450841c380ce209c0e18da51351070e64581c3144d071606981da838700ac4b48191029a019c51484ed104e040443f887b0a8a31b43fb871f1a5219746f38c490272288415280d300d61e540ed81c3038a1c9a645ca29104e25a40aa896909da31542a287fb0eb2067c0bc89f5171f0c0c4ff4b7b8d621514685849c904f04044b48a2d09e6209c6458b8f05f62dec0f7855708da11cc23b8461135228845158a25037a05d42ee837d074e1edc69481db01be32325bdc969145a2dec5c7cc8b104e04b40978969145a13cc5c781ef08e611dc23089a9144228ac51281750bba0df46bd81a0971f25a45148dd5166e1fec0bc875913fe066c4fa830303aa2e3a645c82712d228b40808c8b05f632bc2ab846d08e611dc510806b191b28ac51189ff0c5e1864653829d0f2a08e43c18231191932be4b48a2d16f6322e4138969145a040467f855708da11cc23b8a21145601bc2ee8a2b144618bc30c8caf194e3334128829d19161e5451f819899ff25a40ff8cff12d228b46f18a27145237543fd87590fe21fe43e287f70a6207fc413812f09e6067c0a68153029e37ac6e2c1a309e621fc43d86c919d21b7c35486af0d56174c1d58a2100d617741cc839f0bae28ac3f3846308de14045128a2307c60f8420680b30bf21cbc3f543ab89ee11d42548a2b075637126f7c3990fcd37b62d18374995b197c2064cab8ba617741dc8a20904f28b44b48827195a07bc4d481bd02ea379451384f510662f1c4b48a2d104e32b40f789a902ea37945138cab05f637b44ff4de589e605546ac8db78bfa0672656ca2d12d22dec655c82712d228b42798cab03de26a40de8175034236dc3aa4cab904e25a451481ff166e05e44ff89f5060632b41a0871a904f25a45168827032a0bec4ff8cab03de26a40de8de5144e13d44198bc71bdb13d44198719066a28426eecddd0db537960f789a9037a28b44b48d590fb636de69481dc995725a4516882716f70bec4ff8de903fd209e0338969145a378c5138b7b0a5207bc27a8559135206f40ba8827178f1c3c5178b7d8d8e1b8c676482792d207bc4d48175037a28b42798827029a067c3aa87571a5215b45e34827945625a40f789a902ea06f45168de3144e14a427a84f3094a21641ad86a9104e28842ee86e1105e20dc69487bd104a076c1d180d306f60df45128d17083e36dc5114827945625a451684f303de26a40ba89f50a6e378c51384f507ce35dc2e98a23195618bc41383bd0c320c0c3e2837b16fa27fc364873096f727d44b481ff16f633fe0bc8dea96f7019c4b48a2d1bc6289c5148dd50fee1fe43e287fb0fe237943ac81ff09e6067c0a68de7144233fc5bd8deb93fe37a61998a1096f702c46ea87fb0fe21fe43e287f70a6213cc3648ce90dbe0e7c1cc87e70a022dec1f186f914460fe45be4de78ff21f143fb81a309ee17cc6e58d77077a0ee45128a2306f60d6c1e1840f17320f8a6f2ca2d145214c44b484f314561c7c6568b7f060627fc36481790dbe1f9c2e985dd06f6288427b8dc49bc705546ac86b10bce18cc3fc81751baa26a40f78a289bb711d42318a21144a0df41d385d31bc1375e3f88dd71bb60d6c35484aa9bc308e412e4dd9945a13cc3ac8dd89bbf15ac2a24ddd89760e8a6edc5dd0dc137663fd85449baf1eac3f885dd074612ec36f4dcd89e615126e3c3c3081936f62e9825e9b0f205c42c816506e934461ad85d30745342602483749957288c515862f0c3232aa3a2c745016d34161e4841a99ff) (ReplayFast.packedGroup 6 0x1d6c3cc87bd0e0a0e9431a837b06fa1b0c51247f38d8e1b8c27986b11a0e35621a0ca2d0e1e0d042ac84f5144d17e64b4852b145a0f5432e887d11020e3c27d85f31a9e1c3c51785f9144e35dc2518367076a0e1c1c289f50d6e1ad46b6858d079a187c1fe45f98d8e1b8c27986b11ab21f6c2f387250f3220c442387050db61bec2da85f90b1e178430e87f3101d37c63e984109bd3288c510855917ae13d4513835d0f7e32ca6ecc6e31af31b1c382439387261b6a398c0d31bb11bae24383bd07720dec1ad87310bce1262320cdc50a72022448a8969145607ec6f3852b0dd6288403884f10892034451685dd1af2289c24684f510661c64320823398a608cc6cf4d798bba13c40aa8d590bce35e26bac03b012d20fe29a84f102f21b2c0ce87550f321f9c1be8d75107d379e51589151446110c6f346eb89f614e404489690a5633d451687190682289c246882b1aee128c1b38041018e007c1e680a902ce0ff437586b70c590d060aa8d5505f60d044ff4de79456245451180cd0c5e02d430c8c00906b007c0b3464193fe1b4c41a86409bc716846758ddb8afa1ae26ecc0db144a0f246ebc65908391cd61d487350931373e3b687d1103d3736629823319d1371604482049b8312f436c81a09b7700e40658019012d36d636387009b4f1aa46d34d9f85f6367a6c7c383083535ee1ae8ba89adf0f341ff4c5382f20bec0d04bc78d8e33825e1c37d081d20b6003825e8f7f00fc1b94641907a025a092c6b101cf17745e140898f7e288c092842301ce20b44b486410ad2289c5cc8a21084a28945168d590fb634a46bd8139026e019c0448de5019e05cc0ba8dc09733024c2f9813b02720ee402280a3019d20b632081250846039c2b48a270f7e288c4b48a2b0c5e10ec21486191442289427d80930706372c1db85f11aa205540248c2881cf039c32081ef135206f44b48175024a108c5e38529144e2e6451643e79a520712073c641024a1efc5118a2b087628842148a2501ce13ec0498dcb145a17c42e9842307060edc0f789a912d221f444083e705f20bec4ff89f518a6289c1b588330e321b4c68c818b1059039e07382e698a712546a88227009236ea3dfc641024a108c4b4852b0f7e15a459d855f144e137c5168c530e1e28bc3588d590d8e1b8c683c7db0bce1c943cc8831108e1c1436d86fb0c6a32be2e98c598c2a1a3a629cb3b098e36e45108a2b085e373c512482990521f6a3dfc6410a5607bc4d487bf178f04942118641145a06f44b48175178e156427a8a27173335646f2890f0fb6019c6948b9903b52f1e0de896902ea2f1a3dfc7bf144a0f24320852b024a108c629811f1a2e107426385590cb21c62629c3c90a56100c1ff85a90c5a181c413c0f108391efe515864103de26a40de896902ea0494211842f1442314c41380d303b61dac2f387bf1459314e320809309f607bc4d481bd12d2049421180b1017628b443e8881121e289c1b38d77076e0e1c6b689f4921f05546838d58904f0494515842f1442024c21181348f7f20ac6ac8a268c8304942118a290c82288c21c84271442289404987bf01e204e23dfc1251452190451184391442108c04988270be60ee42138a2503fe243c07783d1026a01140674641904e28a4092842312d2314c510842d144a31646578067079213b443e88810f7e151c0a681550fee289c4fa8d291af6106c20e84c7071219046b788829af7034c07789a919df05d40f04caf89da04e406980ef135205d459f4c59824a28a46298a21085a28941e48827084607fc0778c578c9e1072629c827145204942118969012617cc1dc835b06ce289c2768ce50ff2179c613c15509352ea63588ce5171f342c24c4b3f8a8e06f4426c7f7105334a40ed48279452363c09247bf89da1efc06980ef135205d40de819d19de076a3dfc41d0c6a192c51786e30a8e1fdc3fd87990eb21c1425f819c8e4f179c3fc85468bb70d7424d83e10f921f820c3c22f04b504960c3882712d20494236847308ee11845118a21145628941e184f106fa28b42ee882900ce0e9c3db87bf03461ce42068637145e176c393819c8f730d044d445db88e628842308a2506fa11dc51585dd09e20e9c3dc85e708da288c0a6862f0c32356463d884d144e15442a585da8acb0d742b2849a905325a44138187024a11dc5158a2d08da288c317861918f61c6459f82fb067e27fa39bc40d0ce61cdc4144b3f830e049423b8a2b08da288c30c88270c5e31ec38c896908e62cfc5088db514421184512837d09e2067c1e187550eae068c3e2840f10360f9259fc47708e628842308a2506fa11b451183c3029a28ac5108a2d0bba13c4511862f0c3231ec2a8854b02aa289c252835b0e530e8c39483e08bb70d6c252412592d204940e1c17902ea27fc6f489a8824b04944b48a29145a37340c8c96909da1fec3ac819f05f627fc5088333172226a2092ca2d030e209c4b4887d11020644033807f0112024c092812b0bb628a42768dcd0ff61eac51081c30eb21fdc29881a1171e118c512837d074e1b5c3f381d5167d2e3e6138a228387115c2378a251456064e1be8d6a8323209c4b489f50386064c0c88179171e2ea20e1c14d12d2054c0a78155144e27d46298a29030e28b46e687fb09da209c0e1852d08d211bc5108a2b0e3e375c0cb8bb698a7)) (q (ReplayFast.packedGroup 6 0x16b41bb44d586fa371a1afc727093905461bb85a90805035e06b8a29144e33943fc85e7144e05342708e1f093903e607980f9004d035e26a8a211452289c27080d7144610e41ae85450ff2179c71040d79bfa13545108a29144e035c223882d1229035e70c8dfd09aa28845148a2709c202242a287fb0fe2387c5168e1b035e388c48a808909c215143fd87f11c3e386c0d780670ff2179c24e8e2106be200c3a8865d10fe21ec0a881d501ae045c51280d318af11541e48c569c47023c0444dfb86fa37ea710c4991c3f1ac45164cf388aa33ca70cca29144e33943fb87991c320cee19d8a109c3328a426a8dfd1c32080270ec0891c0a06d40b984d10d8a1f0270dc08905f21b74364830b13fd3866513882d1441201632788049a0b12f41be81db144a034c682482d8112023c67287fb0fe213844fa8311145a1ac46bd8ba9144628442378d830db60e6c2e9839f1059385e11d80649c2b1ec42a24e13811e06ba708c08f036d382615c86a69c0b131c26c81b486770ccc19d89ff177e28ba6feca29145613545108445144e13842a287fb0fe228b42ee86b10db6360c5084deb81120be41858bcf0d9227fa092c7ab0fe204926c0c17303b52fce2f984750772097c0248b7b8b6235424b4c4ff09b205fc1de84750401212e16c8d2105c120360bf81b6901312f420744d5944e022404a84ff145213842a387f90ff6179c3f88a2d0d622ea44fa849d06b60c440a68d0f09a2135426c86c50776174c36d47b9838628bc40f87b7867e05ec4ff45f98cb210620e1c6370826104425e81918a12076a06cc6e30c6e1c1425d8412811317e40c889690112245406c81c3144e15a427a8529084611c4235845f0aba288451180cd144a1a2c03884f1016a1da45c5835b107a27d440b84a5012e0b5416b875f80be09620e1c969011224543af8a2100e228b40e18de48ebf17e40c880d909f611c451685610e1e202451745f9832203640448915145617e42248443144236e4511463b86b61aa440b45f9945606444b48089122a03643af852b1b72288403884f10bf2289c2b484f508a61574512837d145a1c642ee8233074e27fc3db8d29034637f43dc45f992d203640c88db9144213c4044891500e228b46ac85dd1bca1f8425e85f8832325a45168a2909da022448a81911c0a37543fd87590c7628840388c5313fe1fdc6948a1112d20ccc4d487ef837a36aa31dca2912d2022448a81911c0a37543fc87c50cba03641c785f31bd6288c6c080cd016a212c5f98bf90b261a24341871b17ea2fdc37e86170b6a178440687ef0c7506464b48089122a28a4515844b1baa1fec3ac87ab0fe22dec51384ed0ebe14b46f58a2100e228b42ee83a7097a12ec70481909bd725a45148dd50ff61fc45bd8a2709ee128c3548d77145a0534508819119d205d46f589fe8ebf28ac044891501b2288c066875e9c1f05e417d8d2e96f725a40aa8a2909da383c7028b7a9c1f25a40aa8a2909da022448a8a2b08962dee5bd8a2c93f70d9c4fd4e0d86b60f8a705cd710939382636d814d0f2d381e02283749c0b108c0448915088e110421a8a21144628941c183c91c07193c20c4dff881a35343824df3907a097a6f5c333135137160ba80db033a37063ac8dce9b770f041f04d0786fa036c6838dce9b6f36dc24e4d078f560e9a611c7ab0749154e1f283418a0e1bea06cc341011208142a68969122a03645108071084613c4611845f144a11ac51180b50ed20d6c2a9835d144e205c51686a91a0e07ea3cbc4f10d5212ac1ad83a91b820e9206ccc2306820224238820481af045c08d80d901ae0a7c397879698470d046e285530aae15345158089122a25a46f58a2100e237fc5128453144618bc30c8bdb1b7637cc6538c07144e041441e8c231c03016c04b4dff92d2022448a8deb144201c42788a2d145617741a0842306fa0e9c3db8d2903461e646fe89a9107e0d0c517483f8dc61b1c41f4dfd82ea37ee06d881e9bf3288c3178df7819a37a630c8de89beb025c00d81669be712541ae87bf196d37ae1a08dc508ca288c51586190c5e155c0448915019a37a605a8c0698b31f4c3b74b43897e1b7241fc6370e0920ce1ad85d3077500f601d803c901f15b43e281d70a120f8a3f9c5f11aa11f763aa877f9a521e64320c77f19c517e63de83a6898313d44194341811224546e2864103f617e451180b5019a0d0451784c10a52153c5138c03087a28844048a2c89833714320808903f617e451180cd068228bc3718915016a25a451684c1144201c421e87f31bd22d0c51385551bd613cc41f8da71b9913065118341145e28b427d8809144e288c29a86c70be637ac4b484f30112245405a81790982019c6e68c530d521d5c42c88170ada1f140a6835b0fb913061de83b906f60e0c1ad8a2508562d0c68087c9098120262f989690d8e1b8c3588d590fb61c943cc88470e0a1bec31a8c588683022448a80b50a7225a438783411806144421e842b1442202451245f98a5628b44b485f9068228bc3f98a2709ea25a45108089122a01c4371880f086228941e48deb0d8e13cc62987550f321c1431a80fd0839203e4b484f30112245451080710fe6289c4078d079b9a37aa407c6c70dc625a4044891500e213cc3548859102e05341ad880f0336067436c84bd074e1f7c3db480f8eaa) (ReplayFast.packedGroup 6 0x36c5e14125824a27d23d3c7cb10a90496079805902491c9624c8087810e1b6a092ca23144e022418881af011e02540458915019a28841b980b506ba2fba079c0590112049439289a902fe03cc4fa87358112035c27e887d110205640af802701060c440db40f3811205fc02c81c901e607a2392c125029a289c02c80d71b72288404484fd0a56156c2298a2506fa11ac51584e308462cec48a80db145a1ac42ee849d0bce1c944188dcf097e1b6a2fdc7d70ee6077a092ca2700b2022406b84fd024a26a40bf85d197b606ca092c05901ae36e4510808909fa14ac2ad8453144a0df42358a2b09c6108c59d891501b628b44fa8311035e06cc0338173024a373a1e3c6db06c31ed441c433b9012076a17ec38b01f6345a08cc1190cc60f9202cc08901ae07ac4d481bd09fa0164294833b0ba21c3c5178a6f13fe060c18583610e6a129442c81b50b5a20f41ba83d50112035c19d85d103d626a40de870f145e29bc4ff830b09fa060c39a81b500ce016429488590d5212941ad8a2d06c2288427786e30d8e14dc0fa8915031e21fc6768701096e12f4427885110aa1d8c3f487f10f56169437d85fb0dba0e940ef82fd086203541e387a68e6b01646fe808886c3022404a83608ba30cec06b80590a5202240f589a9037a14dc0fa891509fa13043bc8d4f0846117c51180cd1442289405a83c301b60df45a2840f0f9e1f143f486f707c90cee02c808901ae07ac4d481bd03ea2454515833b145e1b8c2e884c10f6e108c2298cf5144a288431b80db06fa104c3eb87d30ee6214c0ed84bf0e09174638c833b9456035c02c8529011213f42e884c10f6e108c2298cf5144a288419d8735145a13bc2ee86a906fa022406b81eb135207d448a80db06b638643b687d10f710cee06b833b00b1174606b80590a52022427e85d10e6b37f425247318b4233ac2be86ba8ba3035c516888110fa022429c84fd03ea016429485571bce20ac51084ef1456177448a84490ba21aa40f589a90e620d6c70c87349057123404a8d7706ce20ac0b083b70772031c1c285f1125202a22e8c0d7067714a404484fd1bfa216202cc08901ae07ac4d481bd144e36ec2e886a9145a139419d80590aae153c59a40598112035c0fa891509fa1de451180cd016a284404a84710be613f437f83b900b23812508ca23144e28841ae8bff0b5a0dc237fc5f308e20ef219dca2d144e035c515833b145e1c6437f87b70bba33d4510433b9456289c51684e50112035c0f589a903ea245419d84230aae1edc67a84531442289406d87351422019c0924a118112035c0f589a903ea245419d85570f6e114c51280db0e6a33d4510837d144e28b42728dbb090e14dc27e85391956053470e47b79456022406b81f51bf2245219dca2b144e28b427285d10d52022406b81eb135207d448a8de70e621cd4392849d029a0cec03380951442112409247358112035c0f589a9037a1db43db81da867728b46dd8a270112035c27e8539036a38140b984d10d8a0cea2e8ca270112035c0fa85d10a9a14ac2a78de71c3e28a22e8c08901ae289c0f589a9037a07d448a8735029a069c51684e50d6212743f28a110ece360c0eb80b5144632ac514846b0e1e17445174cab81ae02240fa891503d626a40de84e50d6212743f2876703ae02d451185e7106228446c186db0a6e28ac3f185dd145e288419a846513fe05ec19d47358112035c51381eb135206f451684e50d621cd45148557166b1c3c51786c70ba128a604480d703ea245427e87791446033405a8c088e6b022406b81eb135206f451384e50d62121c29b81f5122a28ac5148067012a288422485dd024a1bfc39a876d0fa228bc1ae8a231422360c19a86db13fe20bc0bd87e71bf60dec6828453144928a65158a270d6213946dd84870112035c0f589a9037a14dc0fa891509fa14e40da8e0502e613440c186c513fe29bc517833b0846155c5ee8a29166a11942298a21144a0e5406d8e1d1b9d2cd65158a230c5e2cd2514c6b109ca022406b81eb135206f40fa891509321f6c3f087251a521f2442381db0682034c06d8d92867728ac35884e50112035c0f589a9037a07d448a8de70e62076c3b5876d0bce1fc424c86db06b632aa06bc33b0112035c27c8a291c4628842748dbb0a8e1fdc6948e211bfa06ca681cd030a8d388e19d808901ae02546dd8dfd035d0eae34f86ba8677035c51480890756288427485470fee34a47108dfd06753886044817302fe26a46f5c1bd03b90cee1d58a21145213a42a38dbb0fee1e6404480d709f206d4047833b040136ee0448bdb862227d24b4c08903062efc4ff43ab811202541d585f301ae25a41b0c36113e92e1e36286da970b0e0c20c43ab8112035c6fe871f145228ac04480d709f214c451684eb0a8e1fe43fd87fd0f8a1fc43d588250756288422285dd1bd63884511862f0c322e146628b870ce611e42418635011e06bc7028bdb1c3a049c1ca8dbb084138862968883094a1aa41ad8ddc875728a45158a2d09d6151c3fc87630f8a022438f80d709f235dc04a8a230c5e10fc30c8c33198a0eac35486fb03aa386e28383e48757022427c8d77144612a41ad83ad07d20eac05a89149c331fc43d58ddc868318641a083e09bfb058c4fa487b87861432416c4c909b606c2401c04506e51d4626d81b28e4f)))) (q (q (q (ReplayFast.packedGroup 6 0x1f141f2496b82e215122d5c5ab04f608b2445c35d093522266ef86dc90fb027c403482988be157a3fec26906351f7e27286b11c151ece0bc8d648f5b11ac2af4701873e318a359c0b30e5d19d65ef8b95021e302a2e8c4eb101501a604a830b03063432006c059001a01a22dec87d076901a618f8a16801b003402c806903e216f44ba895d0ba206f44bb86b10cea29bc4bc46758d9213940bd8537090e338c3b5876d0bce1f0424c837b06b619d44b5867989f611c42f983b48ceb0dec1be835d12de25b422f86338c961b0a2dec05900d207c40fc80590cea18cc2de89b70cf21ab637186c7109e1c022dec4e70b7a1ac44fc80588c6705544d4815502ea1ab44fa87ad0c651ab635887fc8ceb20a43d9815512e505c63ef87f682d705c4009816a85bb0bec4d241c182aa2052034c00d00b20b7403481c08ba3288c4b241c1863e259a0dfc6b10db901a60df85d100d2070418e8a1880d3055433a8b9100d10b7602c82dd0c7325e4191896685bb016416e81c114a60cd450c41c199ca2e440e042dd85ba01622dec1bd02aa12743ed83959a5236aa16ec1550cea33943fd875905ba2e4419789a8837f06fc52a41c18cf21fe20dfc9b3149d01b63cc8bb880d326a40f680690bfe26cc50440698a6a0554243891f14a22834444888b19ca05e436586e30fee1fe43fd87990fce179c3ac8705093a126c0ce85bd0d5a1acc1ca806d00d228e467c8a45081618e428687eb037e070439749a9935226da4d9cce51a163562412c1551aa9003602c800d104a25c40f889b102ea06f44d98a4d0dc6292c3638cec93670c8c50b482580b2003441289b314470c744b349b380b2003441281f103f226cc29a81550fc620944fcc31d143927d60ba81bd09ce05546db849d0fb61f9469487670f12076a4d9c059105320a418e89a6905301644d98829063a244a4d9c7b300b120960f881f9104a25944ae81bd120229bc4bc8713136633d44b58977089214dc0bd848709ca1ac436485dd0db620bc69481a30fce076c6fd837b01a6345c4b749b3920219743178df712d920960aa81f103f220944b9c973105226a23eec7dd1c1d26a64d489a4905305d40de890f1ab23794081882892e71eb46aa482583e21ecc4db87fd977a28323f6cde913591ece50e832314b11eb648882fb123d0b7652c8e0f141d00362e8805913ea00344d88a4b064e0b7232ac0fd08410b7652485d10a8e1fec3f88971140e1b2417d8ce91b3e1aa42e989f9061a0b72006c059001a195419389b28cab016467287f70ff21fec3cc87f10ec619e44bb86b10caa25e419a89668cf3179c6ac8327136d003600689730ceb282452885ff82aa26a2006cce50ff61fc43fc87630fee1e64006895d12ee1ac432a832f12f1003667287fd104a1fec3ac87f90bce1f143fb8531090e05546ac849d093626dc444888b141a1ab435981ed02f2247c0ce844b00da01c4034800d101602d408786f90dea0d4433a86790a1a1eb42ff85b50fd9003628481bf038200343d98d3f06a1288630c83e494231fb43d649f58ba227d44b88b9114911b1667486a9061a1b124fac05913ea25cc4bb86b119ca259c3fb87f90ff61e643b187f10caa27fe191897893eb016419281551722282452889a985f635524b4c45f0c9e1a4a48acc5908252206288855890ff115420e487d807e3542421c3590a4d20e63658ce0906f1ec467241b983721c0a419c6b11b9920ae03885dd04652026494870c8f471e8c3d085a50c83214432047f38d8e1b723e5c23904b117b62f685f10b191ee611d82568e6b169c37fc6070b191b163fd87f105f61b246cf85d305b9195637186c70df61b6c32f87048323036c0c884108ca3036c08b45fb81b6076a16ec7fb0eb21fdc3cf8179033e06840a6806705ba0974153822f05d517462e8897109da29222e8c4e709c225ca07accd90f661df2079c6550ca21632071c70d0c6a17ec20940d7804e072407a81e8811306f4671405981c602246fe89f501e6038c06b8529011213f425288590b5a016418881af107a02541ba438d8746347436d40f381e627d2092c38d09b903ce04480d700b2038c29484fd10b215a42528db91442114c512837d08d628ac354835b0846123429c8a2d09de177418883a303661ef426c8837170d038e4fa812501ae016404484fd01c615742958a230ac2289c0af80f308ee11cc515862f14420dcc30c835d196d03ce06b8059011213f42ae852b144634b448a40e381e6288c02c80890d8a26a40bf85d113ea02240bf8a2701ae13f41888735036e038c0e48067012a24540f48a21016a10f407a84e306ba1da451245d18112035c27e85d08d8b27d451380f3024a053406b808902be0c4437f8a250f7228841b984e314460d74044831100b2035c27e849b0fb61e643628843087a28ac48a870f011e28bc4b481b68d8b288c1ae849b0fb61e640448311037a016406b86c50a0e1f2c515870f145a36d451747cb86ba197430c862f18c11ee627e8459012a0e0c3dbc3b70fe60ef237fc1bd144601641e186ff0d8a139451646ff9446108c2148425085628ac5108b9912291b1629b848701ae1b14510835d0bb6126c30c87db145614343878dbe8d8b016404480d709fa14e404a8d0d09a2136437f8a2b0c3228b435886c5093a1f842f387c910620f8441986da8f6b) (ReplayFast.packedGroup 6 0x4400f8168841b003c00d8168830f244c05a8a1482e30fd423f411b816a046a06ec4530ab102ce29484f50ab901561da8255076d00ae1868313005603744af8055065e260a02ac30d062600ac4c0830712f61b24371817100560c4c1868d711a7e1fd44c0402b9ae234fc17c8055061a0c1c059892302f2205449584a70ff613b43ac8c5301ba2424197802b125902ce06e830d016635c469f84ed05f2129c3fd8759041a05e40d08071102a053406e837f061a31843548347030e175c254434798c213b425387fb0eb205e40d08071102a05343fc87c5138213dc3d989c308820f120c3cd711a7e083417c8179102a07546b88d3f041a3184354837f05f205e440a814d030e132c441834709da129c3fd8759034201541a486b28e23011432b46b397f201140648c510146042460a418785f20c341bf8d711a7e0d1c10684ed094e1fec3ac8179034201c43f88d9f0ba6318435486c9102a053402a85d71106216428a81e90692061c02581d517f2195e05180c88baf0c8427b8a64841b03741868307041914c605380c8878b02d435484a906b634f2151c211041e096a02ac347061a0c1c02a832b1411015602a80dd061a0c1c151832f13961b244dd42a380aa35c469f84ed01ba14c41bf830d05f20a8c1e289cb18c2129c40a86a90ff21fec0a687c50fe21d6436f8c530ba6019c2eb84f71b96128c25489c50f42270c1ad81d51a01175e4e089c907321c445ab87c0878b0cbc02a4381808e012c25242a380aa03741868307065e26ea02ac0dd061a0c1c02a820d865626ea02ac0dd061a0154059c9cb064229c202acd711a7e13b417c80b31522015462981ed8eb21fec2534055820200ae01586c902f213b429882f918c2129c0a787f70ff61e7c3cc87f10dbe16440f687c106a616e402a839900ea1cf43a183810f5220fc2f041ed85f2083428184890e0a0a8c0f687950f361e0c1e242a3969e0d345bb41ed8cce0a8a059c6c902f235c469f84ed01ba14c41bf830d05f227340f68c61102a129c0a786a9029a054c3fc87fb0f8a1fc43ac86df034202cc3e0834916ad02ce03385d311362274080837b00aa0e64543807509ee1ecc6e5873d09520ef45458a8f0e420d6c21180b31a0103766b88d3f0a620dfc189830d05f2076432b84eb06922a24364817b179e35dc54a8547113a226c3fb87f90ff634a43e287f10eb21b7436f8d9703421abc35585d3005606f40a781db166a03745438a510bae0e841cc86b30f822a2c2378b7e81bb04040288067113622741c784f71b9601d454780dd0e792cd649681fd166935de5e78d711a7e195c5448313061a2a544c14bcf861a0c4c6bb8d711a7e195c2758bcf0a8d35de191897c979f1fdc69487ee952b13ac41c4a899ae234fc1898307061a2e444bd40dd81ba1c82542c7f10eb2364a4fdc4eb088a377c5e747b389ee128c6bb86a9029a1eca106c209041a0baa4b7c96f0ff120262eb86b28caf0d246b88d3f061a0c4c4c0830714c20dfc17c81bd0cae05346d58d290fee37544048a85152920264fd8d711a7e0c341898981060e06f46d58a611a521fdc6ea880914de2a62542c445087e2a146858a88951b17ac32486928caf13b432b49fb9ae234fc186837f125636ec21184410896111c21a8a89152a2a1454685f309ee27ea6ddcd71062606f469f830d130213b41838a610a8a369e3fb8d2919c535c61a38d708a031dbc3e9876d0a6e036c1be87c10a02103a6cbc4f3033d20ae279882a9b2713cc6c98ce8881b141c2064d939b4e067a6c1c6e30c3213d4294856908460f0c41f884f0f8a1d8c1f0863b0df51e9e1e1863707ca1e9c38247b38d921eca6b8c37f09ea14a41a4855c9aab09a406182829aa709a413f41b98372022269fc30d063e29b268ec3d1004d342e27b8d769a0b010402284a49443192414d4a1181ca03a401345ab808616aa44bc44314412026211830d112e22645088a85085a10e45468a890c960f2434984190bd617bc26b88089423108c1868093136617cc5088695151a109c54483f9068e04ea508c45b0c961a4a1e2c2af1a4a0baa1b1c3e507d20f1450883628fd71e645df46b3887213b42988b37033e00ac1cc806b073e1f9c280848b07c60f8430b86b30fd533e60498138995b17843d4877c995711a41dc4837906e338a630cce90ad6129a5f7c175038103ae075841a97b7024c1db47a19386109c4e2418782f21d643d081a105da019c0c34b998b5a0eea4d9c093136520463a088109673105c23f4a9182f22052527c03901910dfe1a3837e941305e40ba89ba86ff0d24504418983120dfa522c43b07860df459c45db88760f0c65685da94130c345228a91061a0c4c5048a45149e2602516c52b14590d861b086de970f13ec23983bc968b14cc6a94a238d62288a59ac10918a11eb629587ac948b29141a4830d0d7a294a52ac4fb08e61582529c6b11901294654b85dd150d293e0aa8c2a9497177463a4a4982f2365a522c30d063e29aa517c7f10dbd1d7630a875c945b11b42af4a2b89f611c42b04a2989e601c46294a278d8e35ca512c53306fa0d82511cd710931285e1e9852694130c4c186816a8caf05ec32b8ce28b930df42e449f98d921f7a4d9c5f308ea0ee24d4c13f031908b602385af045925ce0ba86571b5517260388dc48b8f17242e384dc92df)) (q (ReplayFast.packedGroup 6 0x96a6eec5d30d521b6a6cec27f04fa18546ce461189321f842f387bd106237721e9c61107a53ad62158d009d6712dc3f44eb186fa1ca23dac43d07861ed2757c5dd0d653ab627a82fe9d5713ec1c18459076d0ab61ab82ac8aa71f143b185529d530bec52e45658bba222c2b285e7097620c45e84ea789ea34146d245bd88b20e0c27d85bd0ee11cde2ee8a748dc32bb458085dd07861cda31dc7f10f561b8431d83a298ab0c0c62a4ea598ce399c6324ea384720c0c12b48298c9e1a3a1bcc70f0c96117c41483790ab13a8625987e89d3f1c3c6a74e9d8ee229d274dc35b0d5237ea74cc4711d2f17cc3474e9588c215a2749c0b30ad211dc38c4e918dc62b3271ac59f0be90b2e165831a945f08e471a450b9a521e6428547378ce61cdc41184bb145d3a3e3e987e09d1b15e435dc5890d753a2e2bb85870d7539962b88e649d1315dc2bf85f49d0f171c2fa468388421a0c20d4b7b850e0962025c04b16f53a161b983711a7200fc2d1825e9d0708941704e81843e0b821e2c3c505b539fe69c8dfa9cfb37b43988dfa9b4b13d417f8da5121139ee1d7883d06e939e6107821304f917b612f85ed1ce939de074823b053539d612f82570b9633aa739c3230e2d39c610f82849cdf0d3c19487169bdb0eb46f64e6d82860b2c1614e6b89ca356a734c27d0c1b18343154e678b3e17d4732c57b0c55398e38a834e9cc31a7c3794e5f8476096a164ce4f059137f63718dfc9cbb15cc2c086b88b5b16b40228d509cb7393c1574e5982ea17ea6fecdfd1771131626285269caf1a842d74e4f8aea16043154e2f9c9e2efa03ece2f00f9395621385449ca7179c6ad4bf381262fca6b2c6c905f605ec6b240cb814e032a728c6a905b5393e1eb884e85d3034c09842af8b4e1ae203cc2e905da0abc2e180788c831db43204e4d88c6193c4134e4b81f6009a710c27f01951ab61eb86ac88b7116c7104e498c4216323afcc53043e1d7c04b4e47843e260a715c45b1c5538fe2138b0492d71b8c4b5456f887238fa1ebc7630bce1394358849907ae15ba5c7c43906ba2e3c2a245af8b5e1aea722c41d08420e0c24143d787ae1bea721c20f05b1253e21c894e9c83174c1de4de1860e3782046c08d044a095a71fc39f07d107b60f68d8c8ee313ec22c877098b30f0c06d81db18b2103a285cdb50a1636aa71ec6db1ac7358c37d4e3b8d921b1c55d4e398d6229ea71bc50d104138d6181821f04ad13761ab848f09b9374605c80bf004d33fe27c815b1ba1089e113825e847f139467f406581d208fc0324e33856605f40a5475189921d42718c6850b56097a717c21504220bda6bec4c71af901961c380649c5b168c6a84957888610fc21489568adf121c3f4407b82c6389a03cc72d0add000603c800100f527160c189c49c57193c5c24cff99fe1b82714c183011e0c2c0db4e278622384a712c2e105b21a8416347d581ee1f52711c095062206ba6c7c0f108ba363a710c64f1a29387e27d84590ab5387630c89b494470d745114e0b898e156a6e6c0f10cb2107a67cc47519f1367e29a87990fce140c6da4d9788c2156c26384cb0836148c0f44d7b89e637326b8c4e91af508ce27982328acb138c2b24c53861a365a5d4c4e117511ace2798d9e8d3713cc629448989121a6a250c5ad0941037629580dc834b01740d2421d814e1aca103c20704391f8e29a87e2921313d46b8422d85ae08b2184c3090306242268ec41f083a0e2c68e4c7183ee02ca491cc7105c1221e1e18922910b221430c88869bfb213c3b186fa8f4f10a43d34db386aa0d646d94dfb89ea14a440b4df986b20d5c23080f1083537de1aa83590a5611b41fe4bdb86aa0d5c27d847317b536ee2348dba9bcf0d542c3857709f2129440b81630d7532f665d8c970cc632f26efc0d300ce04c26e2c4751b7536fe1aa835709fe0eea4afc427078625bc4af4dbb86aa0d5c04884ff076d365e10f825e9b2723441ae88dc9aef087c16d45db913a18ac304870c89370df4278835d02aa126c2b287db0346176a203c443080d35c629484a49a7f02d44d644a189420dda69eca1f14de27f23d8c5490f62077a692c4f30d9205e46cf82fb105e1e7c1754cad85c2169c638c2d90d421ae21fbc0450b520fda324c07f0f71190e32486430b192f3e11c82f696ff0bdc1a24b0f952a2c3a0b8c53b0a7205c25bbc21504260c6a177c6cb05dd08261048d248d331a64157473f8e7e1e325a7c77b0e8201ca3fec21f04f90d2610a823904760d242c380268a7f08f412c45178a32145c29e853f0ffa0d1259ac6e3095d270e02989c2951f18041334a898b2a199c2da8cad0435294633385b50bc1282608080c8939b015c4e149c980ae08d24e2c305036d270e2df82349383188c2c649bb814603fa4c1c3030f95260602b85bb046925ee0de81d692bf13842a247878bc21ea43c3492d8062066230ec4fd0ab90bbe0bd87a305dd06960d289a88acf16d42ca8cad006233622b1c5630ace1872495c4fd03ea2cea491c37d085a103a484c4fd03ee06ca32bc039023a195a44ec6070c55191e323838908310ec61d885a3007e0dda328c42b0ca1226e274842d0a89220e27485448f4312b425e85450e871ec40ee473d89de177470c472198ee313c3368c708d6709d402180ce8baf004c06443c585c20d260a182c6868f) (ReplayFast.packedGroup 6 0x1752370cdad133e13ac2a387f70f323ba44c4463b80f6267a2ecc7f71a5206f40488d8b0362034c6c045d580f615be158898886c301040b442e98fae1dcc0ed42b18ade17541588a2d0e320ba417d846d037a05d42ec8b3b09ea2052174c1750ade17541588b3b09ea28b438c82e9098e11b46dc85371a9229ec1b08dcd16010d8657685dd085e0df45a88c5506c22aca174cb0d1a920bec4648ac8856306f40ba82e9101e15bc31d82f905f61b8457c8a7b1566186402c8ac5056235dc72d8c7b066a1c62370c5d51d260ce42ea8e9305f60cfc54d463b901e17542b7863b11ae2be430c86e114aa0ce438c46e195f213cc57685dd08763a942308b010dc218dc19c8b1091af175419c8e9291970cc4556463b958a15a423984230a5213d40de8175157e18ec3b681dc901f06f42b78175101e2c34174c90f1bca356405880670fb634a417481da901f15bc2ea85691d260164564880f05f6232619a8ab6901f11cc2118afd09e629fc10f880f0d6e23247348284919311cc294812b1d4e0b5473a480f8a5213d417f8dfb1b0e05341ad85a91b1a0a143ab80b1101d22d637186c71c79205619f8ab286c313cc17d86c906c117565c888150baa2c5240ac1bd0d5705d45be45d597220ce4563456f82ea15bc0de85d508de1aac2b48bd1102920260ed80d306c604da2eac1bd0ade05d435584770ad2175440488158bb2202e5888a6f1565202623b8569037a1c3c76386ed145631b4264870d0c9636ac3b585e71ab22be4576842516011bd610f8d528d572e442b78ab5158e06f453783391629033e10f80ce8adf15bc19885d588ee06f40ba85d50bb3243c6f280b100ce04ea2eac569158915be5c881bd02ea0cfc5be8b1486c7030c02c41c583b6034c09b41c19ba209f20d0c6190bba31ec7338c7481d703ac17c84eb0a6e06f42a387f90ff61fc40e281a11332267435883d70dba262437186c913460cd44c341a18a8e1fec3ac87f71a5206f429b817503822be40d0871f161a2d5c30c843f18f631b472d845d19022c0437a887a838b13ac2a387f70f3203ac1b18b911332071438f89a1087e31b422e899b107e0ce44d141c589d6151c3fb8d29037a14dc23a856f066a261c049817b038a362a2b7c4eb0a8e1fdc3cc871b13462d5c63686c70dc61c14213850d0c6a266c1e08b8486c726245608a6302ea0be440a814d01d613dc27585470ff61d643fc87c50fee34a40d0871f159210fc636845d06060d8c45a835b0d5212a21b1cac91586186421f8cde834306f40ba81db01a606840338d8a83db0f0c70640eb85f213ac1b180eb0a8e1fdc3fc87fb0f8a1fc43ac81ed0ade05d40e08af911ae236c1818ab30d923b74630456f933235c44ce41ed932e2fbc57640eb85f213ac1b180eb029a07b44cc8997037a10e440580b109d60c0c2b7436385f214dc4bf8a77062a29d40de8175094e10e43fb8b371a52019c0ed80d314c60d8c53f833513f61b1c541436382723b04231833516ae29e454183c30dc61432075c49505f203ac38f836306062e444c389a10d9227ea1b1c99715d6232c4648af102ea205425381530c3210fc3fc8c7b0f8a1d8c7328e3518ea07542ea85d91c360d8c35586fa81d70be427588091dca0c0c2a387fb0fe215bc07586dd067238ea2b7c5470ff61d643fb8d29037a0be46ef8ce3130d03ae35484eb0a8e1fec3f887f90f8a1fdc69481bd0df2016410f82df042a0acc0758b91133103ae058843907d20f941ad83c1078612a4263856f10d6266c6e8846301d515be21c83e5078605d459b81db00ce15bc06986b30272118c5584ddf837a05d40d08ddf03b53ba619a8b911dcf2ee44d14ee59722265a404c809060622d64c48c611535202617c8abf06061abc35588b511622b044c48a9b02ea129c36487f70ff21fec3e287f10eb220243594ee38d9205ec3f3488790a21fc436d4751827604c423180d3110e2c0203ec305030606bc3a8807c9dc32ee43918e6a9dbf28440984e6f88d20d9c1ff4227812617cc11389b286030c047374edd8d661aac35788088acb10ec2b2405b80b6009a0dfc4e5037d3b6e3588610902702d41ae88129c6706f440941cb839638ca0a8c15107fd3b66045815f035d3b5e1f9880299d7171c67544ab88da15a21b6c6b706da12aa76ac46f026d3b4e30c8a56859714ac235855a84df05640af87b709b20ab40db826f059508fe1ad823e8bf314442fc4ed18c32282a2e7c3050b9d378e6358de318c93a6e30c86b11d1f31ec72d8c8089ab0d7474784d487c33414064436b87c23a6c37d404d86d620f4682838100990de61bc864b08be1444289841909ae1c3226ac42509a932ae1b3809119553b3e1568081076d3b36061813a9c1714ac2298e0b0d853b2e229855a984711cc2b4461f89fa156a309c36d1bf50f2e61187fa84e7163430f83cb04e6184a764c5210a26128c1b383ab0b4e0ff2444c4eb11112f4638787ac968712c45a143ef894a0fbc42c463b8bba13bc3f8863b09762f42763c4770e1e1582308c43b0c21322e2138c8a9d1f3a3c7614ec586ba3b0a308c35d0bba1842740c3111d013b0e2728498819709d40654b9989fe0254188821f1c0a248c170884b17313b0619a871a9d7f16a41b8461189de184275ec183061606d275dc30b1c253ae622f84c08e4b13943924eb78472))) (q (q (ReplayFast.packedGroup 6 0x39406782b10a6e11bc0de81330a562f444d186e3131207144278bbf0662261a0e2c4e50d62121c2f387e909320f041ad836307fd04ce237899f01d72ea41ad836301d50396067853701ca24ac0e28b0b09d606f42a387f70ff634a43cc87f106c60bfc38f8b0d16ae04cc576844518da115c580837d107e2c441cb8ee315650e5e19a8ac4826724ac58584eb08d2024427f8c6d026610cc0698b0103b6372c0b984bf0ba6355c17c86de85ff033c072892b038a06f458584eb0a8e0d8c3fb8d2908de0bfc559817b03b6034c047813285ff03940e280cf12562c2c2758547037a1fdc6948ac5066a2c446c48ce0838b033c49581c50c760bfc03d8a7d09de1f5a0e2c46903890e4e3198b0284df06f42378aad15de05ec27585470fee34a440441c59a1605840b181c484bb189c14241c5894632ac0e285a10d75071627c852d091a342c1b380911d92056c1db84d3055a02a41e68e6e81cb033c158899d09560ac4072899709de033c4cf81bd0a8e1fdc3fd8d290f560d8c0e2871f134217742228c6d08ae266c6ca80670262034c0ef41c5856206f44cf80cf01ca265c277854706c61fdc694846f044e261c0bd81c4844f0ac4198898881d71004313805881cb033c29682b110d221ac2348d0b06ce13dc1b18e6f079a25fc0ae81651d9e35b2067c2b10a6e03ac11380cf13322be424386b109ca0394575825d15fa17743868aaf02f61b2436d882f0f321f9c5df837b06fa2bfc57b84611b99097627e8ec715fe06f47148a6f155d039635884fd012215bc55789c514ed033e11380eb0a6e0e4c067875101ca121c35884e504de0974308835d156e29fc24c817b0d921f6c51187250fce0be41be8399072e023c76c8b0506e611845e5426f8d6213f468d84730122144c28a856f04de35f4720823e84df229c54d8a5d04de016211fcd7d035e0edc17c823e8adf024423984e5090e13f429b817b0d921bac40585d30ba1097607287510ade0ce455f40e58726089c0758a7b11b2237427e8311011e3b6471381b702b2060401380e5026202e402c40cf81d60e4c27e822708ee3b1c2b087511c761f3435884e5102a15bc1ae8a230e4a0be42e9808f04ba04e409d825f01460a5c0678e310d1d033e76c80ce902b13943588e3b0a6e06f440588310bce0f5c6ad86e3029a389c541480b81221b7436d82f90ba6355c26c8b868adf2bd455681bd0add1f365888ab3037a2efc0bd88550b4a076c069808f02711d4607583930e1b13f471444d586fa10941d2439381d6089c1588537133a1ac4272839313421864308899709f6346c239851109aa261c0bd86c90f9a266c214870d0ba6024c375470d89ca1ac436d8e3d10621f142f38e1b03aa356a26ac0eb044e0ac44ce83930d622684308899714aa1c6419a898887271ac415881bd08ee0e4c4c3856f13461c3c7638a2b0abe13244cb85130e1a18d432584d5133515be29b86e31c5d0e4e35882b1037a14dc1c98ec306ba265c52a870f13461b8c35643938fb61e644c483351dcd089e1588227133201ec53b42ff80f629d2113c2b101d63a4c1c98569084611cc23b8461044e01ec53a8a7f0c32177417f81611cfa15ba17fc4f505fe1cc42b7cc73059231ba1c9c3391311089e27a86a905fe37ec1ad839302c629d453f822714f10e4e4d089971336089e30c84ef0bba0f0c75840eb8ade03ac57d8b0b0d62089c38f8b130c323a3a113c56f01d62c2c27286b1090e2bec158899f0a6e089c55a817b0d920e4c23a809109fe1bac2e986db0ba31c94417835b0fce0dec1db43938d922c2c27286b1090e2bec577835d1446126439282f90fb6174c53e87e71c4e023c1cc825f1d0a0b5c5e642278562267c1138aef012213fc4e28a7c844f1394358835d09321f6c3cc8ac703430cd45dc8b1481d715bc15884eb01d60e4c0d08af90a8e29dc3fc85e710290686158856f01d60e4c38f84eb0a6e06f42a387f90bce089c0d085d11902396c35e8c7b0c322c3402c8d5b029a2e622e8c6b110160ce456241a189d606843588b8f19022bc472d8dc8844f089c27f8e28844f13ac2a387f9044e0cd40d086b1171e0f5c3718af483432c340d08aec87271c7c4cc89a11d362672075c4eb0ade14dc07585d10ea22abc57c817b0d92121c3588ba90a8e1fdc3fd85d90fce1fc41c98aea8ea313ac2a385d90ea2206c3588b8f14e917663fc85e70fee34a40de84eb012213fc6c585d901a605340ed8d5b02f62aca40dc4eb0a8e1fe42f38751102b356c407c14d1c4d1d4627585470fee34a40de8ce31565174607584eb0ade174457c854714ee1fe418285e71ab6053470945d1830613ac2e886bd1c72151c6408b550ff21c6c2f386d30ea211d404884ff18d606c46e18427029a356c580475199021c6c19a82268ba3060c1828d57037a13ac2a387f90bce17446ad814d1d75174627585470fee068c57684391d76023c0a685d101621d42113cac51ae22afa075c56f05622664075899d1ae2265c113897e8bab16a42d388168adf17542b782f914fa06f415884eb0a8e1fdc3fc8d290ada25fc27c808f1c2606dc0a6817312f6206c0ed456f8baa15bc53e84eb0faf151c3fb8d29037a1b866718a5c8adf175453e856f0c7713e4714456f8ade03ac19a871b18b5175615886e10c7613ac2ea807b130e20e44d145d58672) (ReplayFast.packedGroup 6 0xbb2419c1631d591dce0bc883281b31dcc42b876f0fa6036c06c4c8d89f611644408b8498ab023c098441386fa10c4209474d83fe01f21afc6b106bd194605a863b0e9a19421a6c52909ea116470f834d0ab11e5e01c80970033006406443959baa0e543fb41d782aa075a27bc4f70951066e05a8eb4832b1e5c0a6819b033a1b640ca4ab79a5237aa553caa7156d0f2e21583ca835f07dc27e830f02c62c140d74bf3811606d23b0c63b0ec12fbe04781b4954f0c7c5534be589ae0eda133c5bf0c02099a5e9c59f0c552f4618880951a19029605280c8979f2fb40818ba4979b364c4664bcb9c722a025e3c21104260a6a1a8c4fd03ea38a20e4c1c903d103d607a8350973307ac3c74b878c6e10dc37184071042250e0d187991b8e12ec38247af8116057c11287ae9277250c18f893a96ab14ac7654a9185f62a4259dc71514551eb638a87ac966f13ac5e3419f82f20bec0cf439989d20df41cc4b058a5220f46d24af1817a03140134aef8b460dda3c7c4fd0ac1100631384008e97041c5f64157806a055a132c09f04ca03843a5878e84cf08d400282668e231c4432b83b6948b13ec2ac44b583ea1872156c4f11a75021627f82ad004e02141db41c7838e07a20e9c619078618dc371853506fa29146ff87cf096a1f143f481d307c923de0fb861c8c77068c69481bd079503be23080ee86cb024427f852d06ce342c234804d076e056c15680bb1add055e0ab863b06c922b6333866d19a50d261898aef166e07cc04881af15de05346868183030205f40758b05017e02e46e8816f17b636fc47d821f11ee22b42e9825709ca1b2418f83491ca2021a075caef03e60244075854106fe06bc5f98af0966f07cc048813106fe34340be81af06fe0a4c12b821f044205ba586c1bd109a1522582c09116092bbe0488aef160b083c108831304ad2bbe0f98c2315de371418981f315e30cb438b834e95df07cc0488cff15de37440c083131aad2bbe189809103e604c467f81af02c22842575c4eb167d1ec60de87b092df07cc0488d1e8ad70f0c213861912de15222a1c4eb0bba150c2b586da955b2ab4651866519392ab6334866719812a166b68eac832b13c425e8195074d288e27c8bd2938b07dc0064081829a02024cbc7130165236e130812491b311042a4487b8a6621ea445c14102cd1afe24686be8d7702543b844b380560c52205c4b308161fa2077c0ef111607bc2888515083613640f442e98c9e1aea08cc3c30856036c05a81bd03b60ba43b5876f0f8a1d3c08c48d7819a34aa464cacd0c6e2b22453c37f0629222e0f78d9690ff1b3c704484389c6222a419c2fb15090d260a183488f670bec3d945018862140240fc4e51065206e2778e188fbf139c6db4769884a1da224dc42909351b0635086c0882305ec3ef42e981b60ba420841e1886a078240ac4350a9207843fb480f886a036c274880106fa1fdc70a81a3103d202e2d386c0880b0d641aa840490132f940878c18900b196435d47df8d9633b23ebc2690ff907860d18d2901b607840ef84bd19191f36754897e8c230c4430840cb8086032a3d7c84b04bd1d4e24788428ea3189c20141dd96860772392c18306162f3a35fc4910d7d1c361bd83a48dd7085472146bb81e2115c1e4841c8c771d4c3d74633892612441634611812a343a2ecc3c910fd174629d8d6686df0dbc252456f879238aa0e1c0db0385134e07b8e4a89432a7454a8ad28323036c0c840e780e2039a0c8c191097a104a24ec6b10db5126621a85450fee34a40d183cb87860cee06d833a878f0e0c0724399885a0f2c44d43979a0625ea043c08709390e4e1888ed8872310fc71f41b182fa05640d8436382aa127217fc1d507d10ac611c825684df16a46a8423f884e31b2113c143008f011c0b741cb823a09f20e2c5970435068602484a083171b1c6d1413382b2072a026c4ff02c20132040c6a91d590196040818b00c903ae2348ecc81cb03c440240cf816225ea03ec537019e039424386b109ca04cc49580eb0e3e0684589807d156a05ec36481c508ae11a45818aef06fa17741e341c5925613943588487038a2bbc2ee86db0e4a20bc3f3839118d9071627286b1012213fc11f407d819e04cc49581a114fa033c099892b01d6068458980e50d6201a457785dd09ca01f441886db0d8e09ba0d0c0cf026624ac075871f01ca139417f40eb819e04cc49580e509ca121c23782b1044e03ac0d08ab50d9207143ed8d5b101e29f20e2c17b0a6e1e643f38bbf06f60df41c98b148343033c07280eb026624ac53e80cf01ca03ac099892b00fa213c0d08133019e24ac07280eb158d01f649588e109ca179c6ad8ac7029a0cd40e5871b00fa02ec0e240eb88de03aa158c0cf08de04cc49580e509ca1ac429b809109fe0ac41b18ab502f61b2411fc6eb0ba61b6c11f8831029a394a1b1c4950bb23392158c13309fe0244067892b01ca13940c18d5703620be40a687df1ab61b1c2f387f919ca09be58a8335158d089e067813312560394272826f15de151c3fc8abf0bce0cd41b18d5b0e360712099c2b10266089c4c34133856204cc4d080cf072e36e44cb85dd08da039427286b1092a121c29b817b0d921b6c392882f0fce0e446f14397856204cc07284e5019e267c38f82ff8a8e1fe42f383631ab607160ea8bf88267)) (q (ReplayFast.packedGroup 6 0x151c3fd87590f561fc43fb8875086614cc45c8e890bba2e0c48e8cc100ce12040f9886705ba378445249159176230c2c185770c5618642b581d5186523fe0e988f91182230c43a843318da23f447d846911fd23ee47d88c291ff230c2c18577117618ac6e448fd90be076443a8023003a03fc42d80db182923ee45c8e89149523e61aa8909117e074c2c385770d721ac461b8c8102aa23ce0fb886691e31ac40aa8c3691ab242416a8dfa911b1f44428837890bf217c195888c918b1b240bc87e6915f205c16b84a491330d5400b802502ce3a2c254488d90be0cdc45b4877979222a2437c1d5181121b61898d0290bf21cc18f886e86a337dc51883508f6b06f40ef40d9886e03621a8c35506b211b429583fe83a7074c3da88c51132223406187d683a71ed446281d3066e21dc1a888f111ce0d244464351918a21d44798351067223ec47f84e906fa14cc72a87f70ff634a419888af02f61b2c69d8ce286a3074c3da88c5066e21dc19c88ff177a0d4445741d390ea1ed4462886d03a623ec19b8877147223cc2138dd5109b1fdc694808883a721b447988e703f2213447e8bdb085223c424d88f9132e074c47f484d83f21c5423b8b3b016623c4212886d06aa005c01288f902d2055461747b591ce007401187b501fe0c8446247b590ea231442f884d147a2354436832110ee05d40de81db0ede1f4c3da8915064623fa3dac85f018e19e447987b511e1245637e81bd11aa21b40ba885f109a21d42c1857f11fa196c21b81190c6e245460e8a3711e528f606d832110ed2136462884d066e21da51ac8e7063e2312426c85f11aa21b447d8875086a036c0ba81bd109a375246ac8c510ea28d446a887711f6217c21a80db161a05ec51cc331115d235643a885f146a21dc06d801d004603fc46285830afe13f451c88d514820b2c6088a3d0cb5290627e88d5059623f431b88ff147b0c8c47348d590be005c01188d511e528e60fb88e6946f11944784a35918a0c8447348d581922352519c1f9016528c6061862c94170d5421286b106ba32c2503c7150c3926c66688cbf0aae31ca063c355002e0d6401180c6880311bc061840092ef14b46f349718d622372116c909045a37ea063c52b08d60ff406383fe8cf30d541ab8678818f189c063493b89c22e3a47ace151bd5235606d8d1a917b01c45cd47538a521d4a380c70118e921d643a88d4915713e4252435f89d60d7a43ac8bd064221d40de831d11560c8c53788f4923f14a46f3491d89d236a248dc0b5180924660ba8d06922f04b406647c98c4a392224ec4e30bba127226ac1051715103e1be835d078613546cd840e87c71f241f14901861e20fe0b18d5c8f1f18dc4a1440d8d961b2452c437986fa10bc31b840d1af10c2607e8c5685bb05e436486b31bde1a6a0c8c70f06f101a616e819100b236e448080cd167618bc03483090f1e0cb4521478f816a2fe45fa87131da50c263178919124224743898dc880d336e448080cd167618bc29a80691232247448b861906422fd448381bd123e29bc3c78d8512360c2422c814d0ad21f8c49d40699b72240406680691b72356c1908b3b0c5e20fc05a8bf50c32286a41fcdb9142901a6034883e8ca310ac328483f9b72359a3c7c6e30d8e10a41e1883f0c6e1e3c6ff496d8f860f9248bc913120336e42398d7e8f4f03b40f4478f9d42213a0c8c05905ba13f40c88a370e2a1e3c23b8d2c8323355c6a982dd09fa1e9c5198191084610a42ad852b14611e9e0de865d05ba28e43d3891714de2804184814d0fc628d42b4845311ae28c23d3c2dd147224ac2308a310ad2186451a86b11bf9064637181bd0a6e28e416e883f0c6e213c42988550fa616940c88917125628c41eb8d8314690b7602c8d5106560b723c5c83f078618dc3d38b8710a604146f842dd9b720b744b6878b019a240405a8bf90e2a25d446bc62f0c32235a3c5cdb912da295461187150e2625c44bb897512f21ac430c8dfc85bb36e416e878b1372356c38989b08f1736e40de8a0713621c543898a590c5e290c769892108e6308c6338a4d02aa243c3588c2907b61e2c63c4a079b72281c38a87130c5e290c76988d6940f36e408080cd01662fe405a8a3d13ea1ac452042dd864a0b724d8cdb919c22954317891d1b92246216ecd6f140e241c61189b1136e0b744124a07837a29bc4888a5518461c545038a0d141635c60aa87e29adf36e46ad83251acf06f408080cd14de280c6c28bf90e2a18bc76888d69ab704040668d3f135a2fe438a862f1c3a2fd2696c91705961c546968a309aaf0cac4d54d5394760c8c5094d51863e284a6a4c175023124561be863701b624542fd45058a021f0428285fa9a7714143e04d2b837a1d863b08d68855b036c218837d02ea37041564d1f8a5623da68dc0b517bd341e27880711a0d0b764db82dd12b9236e4da89b70bba26aa031c06311b5235e08088d69a1f00ec6fa4d0d8146335a3ffc7ff1a5d340e0f98e1089bb023c100418d803a00940c684dc99ff0d743b44ce19456353c294800c8ea7008c01281cf0ea5337e0fa878e99a706f44b946998166366426042ab87e637b201ac035055504f609e86989957125c6314c5b990231d436c8c5a97a30e3c04b485783ea01f206bc17f07260c445e881b7036611f4041815901ad0bb63cf87f11686) (ReplayFast.packedGroup 6 0x165433883a1076217842f2844d00ea000422785b50b7216dc27983c302ee1f043e88414815702ac5ba421b891a0e3c1cf8b6907e23afa055c5571699015e246847a806312340068b6706fe0162014c00d04962d9a006c05716c22d8c00680290eee1e4c018829c81331244247859f0dfd01de02c803786962dd2018cb6300620a4c5a3403182120934599400d96c62db42ca821b0eee1e4c00680ab16dd0036018800d169900c6246803700622da41fb8b40801b015c5b084831666017c5b18b6d0b2a086c3be87a90e661dec3a38211091e1234249800d007e0aac1d7826f07ee009c5b583d51682026408980b6801b120c5998b6d042e12345b48077168209f400681a7112901de02b8b610422016c01c812911722d2c2b1838f07362dac1fa807716e9158e5b1859504361dec169805716c20844248848f151200d45b88b730b9a1cd2241c2f9042e019c12f447b871e0e7c1d08b691dae2daa1d8c051021201d2155c03f091a1c9c3df837716e60f542d486d916de19b42b185de83430a5c5b840778a3613342ab847b0d06120a02bc48d00521dec3a080570b3a165c2cd859516d22dbc5b98b6d07ee0ec45a08b330062014c38b807500e60e3c0cb81a11695015e2f18b41117a0b945b2821500ae016c1554057969a178c5a08057007200a45a388bd05ca2d9424882e309260b0c3ba8d4b05f2085c24688b9139216ec4258b6c80af00a403b8b69006e2d1c02b85e316821dec3a08b330b5a04245b145ad90fe16b403948bd80521dd46a58d35046216fc02b8b7105322d1a2f1c5e3055522560ea8b4a8bc7123424981d5169600ec0b481a716990aae11782f9042e095a03bc77d0f521dec3a0848d092601dc5a08031112a0aac45e8b328557124424683b116da16ec45f8b6b05560e3c2f085e30cd61b645b782af16e50aae28d848d0a1e0aaa45fc48d075e0dcc39383f116e61be45b748bd80a61c5c43f80731696063c0b44895807e01245998b4b00a621fc38bc10f16c50aae0a8837280ef1df43d4877b0e82123402282ab16d622f45b683b115de2ccc1c7802d00a601dc38b85ad831e22545a542ab808a123415583f316da16b41b985bb16e60e3c36c85e2917b12341fb8b6f008a16ec33585e10bbe0e3c36c872716e500a6014848d0b3a165c5b48b6f07ee24b45a0402999b200a4016803316662d2c45dc8b91699016e01c848f0926028c02d48b9891a124c0d38168912b12342498360898b130c262487f805a065c5a78cd890f32adc3fb4877888e112c590487585f206d21efc3df088610fc4a643df9292112c58f43dd8a2210621edc3db17fe32cc1ee8cb687b70f7c66283db180d0f7e1ec83df18050b0636782c090bf050c0b4479d8f3a376225cc6b11d89102e25c840a81eb00dc07a419f89e6067a286c4f10a19216e0f98c549033139c613476189ea2c121b1c4e706c500d62cc803487a737e406340ad815a0f4a25ecdb3018d01e625e807881cf13bc07341c3886e070a043c4e5010d159627285648ea71b1c6cf47458856316212ec0c304b91d0e2968e6e8e0b14a475344138e0a3534209472184b206ac12d46ef8dde21fa38bc19700ed03d62ce80f48433180410c8cdc86df14b41b746f3884e25622a2c7210a8a198c3338c6e8a8b313432f8c4a81bf0a7c6a18d348137026c06f874483a705bc0138181103103ae10f831104ad031e42f8545018e05ec37988a8818f074c06380eb10bd19e61888bee81d706f43a187f4818f074c42f8545018e2384075835510d619e44848dfb029a1aa43798d6511511bce19880ea8cf321ac44a80170b0e00942bb86b902d223743588d6105f20bec43b40c78a8a238443a81d310be15140ec8587004615dc00e891f0d72215c07f88dd10ba1ac406d8c13184a155c60f84370856239406388d08b93087c4254545863e03aa1a8c5830aee0d42286c4310b910e5635c82da85bb13f40fd41e185f63582075c0eb116e0d2c0e980eb116e078446382dd0e2a2cdc46042dd8b0e07842c186f3118e03ac42f81d903a621d42bf88c30e2e196c31b85390ea6161c2bb88bf0d721ac463e41e1865a22da075c8b710be074c43a82dd118203ac42d843509d615140f087f681d70b7446080eb10be21d428681f310ce06f433c88b9085a0e52286c0eb0a1a22e433cc3551365143607581d305ba2304275885f10ea10b4299854516ae31b43fb846f11760f0c0de850d065a1b8c46342dd81d6074c43a85870aee19e445c82dd03f228cc5168477117e22ec35c8a0a85bb03ac33c885f03b2074c43a8587004615dc00e80ff05ba31c40fb88bf0d72294a16ec8b910b6036c00b801d10ce025c45e40eb90be07640e988750046007446182dd029a03ac45c8e8909de10bc2ee876110f203fc42d80db0b9223cc607487983f223ea3b0c1d3118603ac45c85dd10ea10bc2778e8910be230466084810a8e23ec3fb81f31a5221e2075c2dd029a217c43a81bd01d633d45ed88bb10b610ac3b040eb90be074c46084eb0a8e1fdc69480eb10f31fbc43340eb9182217c43a88f911fa03ac43c48f983e6205442d42dd9186217c0ec81d310ea23e446084eb086606f42a387f71a52068c47f891505ba28c46dd885b038617ec463817b06522292518cd0b117e219c0fe815508d230c216ec8ff03a623e446084eb1186))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc27a8529005621241b8834b1b4a011c230848d0a7234e4183805a808f05dc0fc8c23035e07e461181770a5221241b8830507a613d44368313011e05f4023834b1dbe074c69c80b904590d2e1c08df280bf07e461181770a5221241b8856908c213d424685391c520d2c02f43718a5213d43988057024d0dae31b86e30c320f0c4a187c310820daa1a5cd390702016c48483079bf6160434f822283a721b418982d302fa05840e943058af23a3409342f789ea0b242ea812685eb14ac2e842f38872220a175c51506350b9634e86d485a707cc1898e12858b0d5c1ac8419018d0aee15a88a6856f0d5c1ac80c708c6380a155c17506c62adc3ed42a584260a8632780c70c850a060de81750ffe075a137c43911e9093e2c486cf004e0aec35341498292073a122c15512f908de015825e846304540848808828b15c46ed412580360514092422380e6222c50b421b8d92150a10bc1b302fa3892104c52b0c3d072e00f85d683431c642af413d8d92318417d86b3029e1a6c028872b0e5e1cb43c2813d04120baa0cbc3c90f7505de0fc84aa82df19843348c4c82d705ac42f82da82db0c445f9412f9ada342a093cdfb1a123ab206fc0df021a04545ca40df974a042c60540b798922eb40878bf0815f0adc35340ab8d6e216204cc461104d01de28085fa80eb17543154073802220d202dc5af1cfd014e3768a630dda014c53686ed065e26f40de8a7109d6151c3fb8d290652338c52d40538dda29c437485130e260cbc02d89bd12fa01cc27a80530eca1dcc1948a5a80e725f4538816b0d7a23c45354053837a13d40298a33098205344928d6914ce119406e8a650a1a29a202fc3070f95016e38988f680af168c2d0881680ab07ac30e405389ea0fba025c22304fa09fc31480c8808f023c12f40379b122e7a01ac1f51c2500c618281b480530abc16f400d875e1efa002c1e703fd00060008b5b000a087c03b8b4c800b00045ad848d0926011c24984910a3a147c002831b05860b8c178831d05ea2d840068b6300022d6c2d58b6f0052094c5b6866d0b76037a014c00116b6010c5b3848d09262ccc014816d1696065c4bf4029891a124c26884c302de06d2006c895168100162488493058a00c40068005168100365b2800116b6133c268800d166600d417b8247005100d60008b5b0b562dbc1718b6304a20bcc5b68b610cda163c02b80530b761e1c11b40318922124c1628b65000a2d04006800116b600c45b38251005100c6006800116b600a41238b6105ca297401b8b4c80532ccc0008b5b0b562dbc5b68057005227dc11186bf0df22dca014c48d099a130c1dd83bd07e6012a006cb6300022d6c2d58b6f04a62db4336800d16ce09145b085bb05ca037a006c001049e2d6a002c00116b622542468493008d00060008029169500060068b67000200c45a38033000a2db40cc87751a9626041248b60806300cc0028b6d0b2a0004018800d16ce085c26684c3039600d45a681ab16c606643be87a904fa00e402d8e0104220e3c02a8b6114a202dc03a8b710cba02ac59c4035800200d45b98033091a00fc393838f000a2db42ca8b6303321df409387a916c229440d04035800201cc01a8123169900d60398033000a2db42ca8cd90ef60b4c000805f16d200d41cd8b6b025e2d3202fc0010062147c28d848f092600fc0938b610422017c6e880ae80e700cc0028b6d0b2a33640398b6901322d84093c00516da16ec000803f0efa1ea43ba8d4b0062085c2468b6313922d1c0938377071e0ebc03a867116d5049e2bc85a900b60a0204cc001001a09245b340758b2a16ec2f04073806200cc0028b6d0b2a33643bd82d30eea352c000800d16ce085c01a838f04922d842dd89c9168e01cc700803904f901ce0068b670002092400282170e422d32014c001007622ea002c001001a09545b3400196c62ccc01681990eee1e4c0008b6b022a00145b8866905410016599800116d600b40cc877d0f521dec3a0800516da165433883a10bc20ec42dd8b47052e2d82002cb3300022dac08a802d03321dec3a0848d0b8a001404c8211002a2d840298075071e0e745778b68800b2ccc0008b6b022a00b40cc87770f262dbc33782a480032ccc01681990eee1e4c3bd87410eea352c211821b02ee2db40028001168e0144084807309e2049c0148b60824f00c410b8b31090a27242e185c104620a840bc87e710421d7413f40019666086c0bb8b6d000a1a041c78001082e049c24040059666086c0bb800516d9086e599802d03321dec3a0800d16ce0ec45a3826f1682043c03a805316c2086c1258b6c84df2ccc01681990ef61d041d88b47000204841378b6d016e0aac3408b3885572db45998005805a06643ba8d4b001a2d9c0028b7084df00b40cc877b0e820ec45a3877d0f521dd46a5859514a22dc414b820916c1086e5b18b41052e2dc4333856682ef00c410b805704360a02093c127169900060008b32816f0f541f980f516d102ae2ab8b7480032d8c0558000800b270c0bb4001805a06643be87a90ef61f643a087470eea352c2a08b310a361214246850f09862dac2ac811500022db4137838f073a2da42d18aef06e201141ea840316821a1471a80b70b66172c002823516c109be0068b67022a00b40cc877b0e8201d4029817784962d82000c115005a) (q (ReplayFast.packedGroup 6 0x2b321b6c36d12791a965548ee11555162632f8c9a85cb051417286d50d4a0b6a1cac2150af2083c2c48394828b15f40a283c48ebb0d6c39e4751866e298a34ec21f05bd1466214878e824b1464092400d9cf600321efc10107bd0d4e0db89e6861b0fe434e42fd8b160bf209ec13d033d01e61a980788137036c04d42f78a520bda10bc5cf042d04962498124849f161c127408d861a023207cc0fd018e03e23a6c22905c2010413e44458896111449a4747977a2a922e6c5cd0d251d165548bbd13b91d066d085211c991cde67288010dfd06560b1819483b307643a646438d521ac432181b686db150c49a41958a5a0db2073c44900e21fc43d58759032a039a24dc96313d6279c4f2849b13c11b4e53f87371501038e36980e28e7f0d742128c5c8a1313040db43e38fc214241f146d789c633fa1d6ce75075917066158cab190114161be84ef0a6e05ec36485051b9d14ce51d8bbd14010ab61be84310a6613cc0ba80db055a17046e786d70a091cd65dc8bbf15711cce02e80611a311cc643d87da8e5f2ae45de8b1a833b139c0aa819c8e5b05ec2fd472b89de35aa393c9a105f62a9a390c7cd15011c5e0de89d2875b37ec12f8257075a172c69346ff95a2342c57040bd879a02f423146f3821a044c5c446ed82222f8236cc41f083a131c288855a89db05d42768b3e8d9f1a9c4ad41c7830a071a20dc35706b2106a268c4d10369000e14f87950f2228fc69980028d9b04a4527426f89d209ba1efc44907bd1b2e2648be483d307ac0f442679a66099a361c38f08f9164e1c7837487630e7c1d841ab83560812001ca8f000633621d8c02f0b260ec44088a508d3f1a7c35fc44110ed1a9e37989548d3f1a7c21f894e8d3f255422289488d3b16a4703468187621cfc43e41e982fe07a2132c43b12a5014602882648cf30f0c19d4677958a1ac4565433b8a6e1fa43b587cf067519d653b835d14e90c4e05883128cab030c76a45b7891a16da329c7150ef1070e4c38ab910ae24c206cc0d90c6e17ec0e184bf0fa6214c381461391922b0a039c61300e62e4a1d3c7151a9d0de63718ae886d710a41b543078bba13bc22486c7060e22341be83790f5604241d3464b934e0cc44d24649843e096a322c6a90d62288c20a44dd861613e426e8d5e82bf057c74146438a5a288a31fc21f0e410de62ee83788b7332cc4018c02859716e4165462983d613f4314463b9b7a021a314c52b05961c6402a41e983d201521bcc6370cee20840d1879906f118762918b8483db07b448446139a1e1d82039c4f50a52341406480730e0917f62158d2a8bdb06f43a245e5858a34722f1c42b0c750bf61ab82fc8bc307dc50345df859e395a2cbc4f90b2d147e322863f0c96031c2c64079897601e206bc51f01ad065627781948baf08442f645d186221eba073c44901cd1716186875e8b8713cc46245c18862246226ac675179e042426a45bb8a5213d4142827f014e0f822dcc627089916de05483e084e70efc32182728063060c01845b381520ffa2d7c6cd0f4916b635b86128b570d0c38c459b84d21ff41fc86f486df05941b7450d8786166a17ec5770b0e1432111c35706b2088a17ac2fd009e0bd22cfc1f51d29166e2128bc28b2f05841b7459594be2ef4549458f88aa1a3a2b8c48d0baa351a20dc41b018d159e23b8cde881f138c212840e8ac7034c20f44638a56118a0e0c26902660c440e04531818e284228fc311011e203228ec64f09b5146e0de89dc89bb137475e450f8c4e3552286c2a106b2195406341b98d9606e2280c28704ad070604782110381075e0ce811103ad136e22986c284230844107825681131b2c29a808902f62c8a267cc31186a19a461644cb89c6204a242c6291381120e26484db0cf105b60af816c890334bc2fe881886ff10ac1bf447b8cb2031c32941e98a2a07a2231c46b0ea1113e313868e889b1a3c2ab868c806b087c18881f5006a023c324839302b2374476f44179bba097a0f1c1e30a4d10560db8415082e2c440db8ab3177a279c19b8ac4882f0ce42014193889222343d58192882b0cc4201c1b71589064e279807103250fbe656827e860b087c738853104fd06de18f8304830306040db434b829a0b4a182c32b060a275c5de834a875f1b1c22186190dc61e2a00cc00f00310e6e3368c6486ff02d41e1863b12d90dde722847e8383087c32481c081c7036c1be843101c50d2e1928aa28627034c42d43078c6e104a130c31104bd08b6116826115460c945624261958a0984182c32d15c5098654a8ae0846f022c12b422d86620c7c19c8ab3161e2c42111c421018d03062338e96817702ec06041d387e60a120bbc98f063e26720b3c1ef17aa11dc28a856109961e9a031caf9063e2b5a02fc28504fa175430640478a5221240fc89970ad211840bb84f51846123429c802b008e016c02f81d31d5a049c2ba8057046e260c12c816700c5074e02d86b71cf639d202fc1f9184613d42948177008e016c424802b132e15a4230848d0a7224246fd86b51cea0c9402f81678656069202fc06319d6096202dcd39115d011e02f81f9184605dc27a8529005621241b8834b1b4a011c4cb856908c2123429c805b04b2074c031813f02cd018e03182610da9074e27a85290696369424685390aea160409383ab0445016e0fc85691846) (ReplayFast.packedGroup 6 0xac18287151b7202ec66b808d050e1ff2182c21f07de17245bd421780560e5438a821f03ee13f41c982170302056405d8b55018e009c578826b0ff902ee10f802b060a393c72d83c480cb0bfc01580bb069e07c418f832d00c902ee18f82ff0e260cac03240a58a5213d40528011017509161228a711dc229ca032c0651379029629485390b76029402f41519a6e0ff413d81508603139411441818106060201ec21f00560b8416d803d1aea0aa442f42ff86560ba618f832d005e0c940ef42a9843e00ac1e284a31c9e0c1207dc163042d03de07b80fb1ad90a961f3882e833b05d43b68759033909be0de8b7c84531b1c35888871771089638a80b2843724fc56f80d915d107f65538d711555077e4ec874715c9074e0178a6c837f08a400884f50a5206fa03dc07b12c106fe1b780ba832b008400a820f042639e4064862704fd061e5438a9715163b6c54c415f87e2074a0abc0db0a09033e36386e3019d04be3ce87f4819f1ac46b181be81770f8402f40a5814a15c204dc5df0d42175a045c17b15d500de18f802f844a00bc192832d017500be19680cf0cba0c9401b815709f206f4017848905a613ac3fa815f0fee1fe43fd8d2903461e642b687f11a7a061c0978441016a0f2c6b4809b0c2a1bdc37c86170c36022c55588a3113e1b1c6ec86db0b6a18f440e879b055234c2097c12f125d061e187803702c607cc4b7883f094205cc13740cf864a055c01b84f9005e033c0ca87f50fee1fe469481df03fa15b40de8913030e286c2208d690c32026a0fec7f50fee34a43fc81df0ff61fc42b684eb061e00dc0b184f9037a07f422080b51ad2026c30a8619154e022e364808b0609026e3b187c51c36211404d41fd925e087c74086c91c4a1aa40be861106d9077e187803703e620fc0b98dea832b06f45738aa9087e369c2a440cf819e0c9401b815702c600bc2a08ad9153e13ac3fa86c902f61fdc3fd8b3f1a521fc406981df126e285406d808b1d022b5418286b70cb239141e7862a82bf2a7c5378ada817701943af409b8f8a0534254835b05fd00be196802f14e62cdc538406594e62ef452d402f80ca0c3c01b81630dd6342c2968a230d6a1aa427c84a5005e026c0ca815f037a02ec3fa87fb03fa0cb41ad8d3d0c4e0a8425084471036174c10f828507e61a3a0fec02f0136019401b80bb0fea1fec3d5815f037a13ac27c852d02c612941ad803100ce07f422387a1074907f6032803702c600bc04d83290176342c59b8ad28177122401b8163092a1cdc37f87fb088e1eac50e8627017600dc0b184950dfe13a429684f9094a0d6c18786eb14461ad40ca803100ce0a841d483990ba6163c56f415f806e058c29684f9094a0d6c6858a230d6a1aa40ca848913ba27543fa84470ff6206c2e989a7043e189c142827f07e60a94347406580ca055e192832d172201ea05dc32d05a50196244802f006e25844ee806513aa1ecc19289ce80cb129c3fd8759091228a403289ce813700bc01b852d013613e40ca830f1446058c25286a90d6a342c375835b017606f4067832902ae13ac3fa87fb0f56057c0fe8acf154e111c40d86c902f6174c03b8b3f18a62b74069847b00ce0f24386842083fb1fd43fd87f71a5200dc27c81630a5a288c6858329037a12941ad86a908961cf46718a9c82bf27f4509821b1435055e39b884d1551033e0de8489064a0b4c3fa87f71a522cdc6718aaa817712244ee89db13aa1fd422585dd10361fea04dc02f01360c945c889911326261422584eb072d026e2a08489005e04040fe80370a5a25844ee89db094e1fec07389d50f660c044e7407b932a2ef44c2402f86f213ac03d85470ff61fc43fc87630fee1e6401b802f0176026c097892f124a13e4296864302c6342c252893506b6033a097c839065a2502067c4eb00620ca4033894107321b1c3718dd912721b6c37d863508aa32ba05dc37909d601ec2a387fb005e00dc04d893d124a13e4296864302c6342c2528935088a1d7203dc037005e1224485807b1379026e27585470fee34a40ef402f805e0de45c887f50ff61fc42758489137a026c36289ce81371224032c329082d00be1bc802f09d6240c032832d02bd01964be846f091225840de886310ce1fd43fd87ab0ff21fdc3cc84eb006e0ca44ca86e31bb20ba431a898d081601944c5842d12ce189c2008d110d1d0196685806502ba04bc05d83cd0e8500be2708b9109c20de4257890310c221944c887f50ff61eac3fc856d0fee0f5401b849506522614364817b15d6034c402898d005e262c6858469012605340678134805f10cc57584eb0bba150c1be8b45123a1abc1d1848b02ae00bc04d897a89c30de424487f50ff61fc4257803713b6258419489cf0f663abc4ea44af89120de420b84eb064a2e440afc15f1329105e59b89de86f30cb41bc439782f623d203dc1f300f50de657484890a360e5c1bc84ae872f12244ee408b861e022a189c6c9093900de18f803685a71d145744037844a0c940db84e10a8e1fdc6948799037a0cb441b80371555089624489dd166e0cb44ef41d782aa1dac3b6856d0eb2075a0afc8391309022e112808b082e057a0efc1bd05a605341cb831303bd1d861ac8d8f018d1d7e24489bc8dab28746ac896689130d0c19586d5066e0cac59b8aca85530aa424446d5866e))) (q (q (ReplayFast.packedGroup 6 0xb14148805904a638820c6c8e711ba233476d88e4819b00dc063819108be0b1431a80cd031a1c5447388dd11de23346ec87230971063606680c7006e117c1ea85870aee1ae41aa8583197233241ec8cd50c6200ac5e640cd818e00dc22f82c508360f541aa85771d5616f432b867b0cfe0f6a01bc0c706b2051c0c6803711ce237446886b11276233471580cc806f00dc066c18d028e161c2bb86b90e3e239c46e8489034a32041af8201019a21ba0d2c18d028e08b435888e6831b23840a3c02b00150516063802f88be00ba07dc0c70b0e162c1ab857708f6136a066c12d023e106a034c40507fe115431640598506002a023c4bd018e314463d885d11ca2384225866d18da31d42288e88806f031c22a802f8c9e0b12005c00b006e011c02c802f1431011e18f8058806f051c02c80cd006e125402380fb061e05141a786c909fa00dc24a804700d2139424380590e261c540c68a57143e3b6c1898321148620bc4dc8b5502f62d14523418d806e1254023806909ca01640c38229071e17740d288da830f05ec137414589fa016401b8495008e01a44fe83230642283c4d286c7037a051438a8aa71db6127450187f116aa223450241458dc614d401b8d1f0d5a280a07dc05901f625944fe81450d8e0c8c5074145806e35642f38831092a011c03480591ae6127417c8e63154d03ee01b8495008e01a435884e500b21b2407d8ce906261b744ba82f91cc503ee07d87eb105d03ee01b805901f620c42f386d51ab227fa07dc0370d6233a431c40cd828e016450e80cd064226da066ca0d177a051452c4047938a016201bc0fb019a00dc0238058806f016401b83211225033607d803700b2011c4838913006e011c19c8921177a0cc44884037831a00dc0f5817f00b20c8448089f2806f01640c38069006e13d429481f112ba26ac1d389b5035e155c0df89ad0c3203320dfc7b30c9503364da81010c5e26b40668d3f088630020d7c9b50ab233d431789170fd9061e01b818700b20cbc19189a6830f061c0c6c059006e0c7c4d34187830e063402c81a58642286a0c6c05903e208920c3c037030e257402c832112cd061e01b8529030e039c4288bb9137207c402c4187830e063408080cd0cba18bc39d8a42831b06344288bb8831b14a407341878cba02cc38c80710bba00dc27a8b55030e26bc11983271409061e32e80b30e3200dc0c9832b1371051e1928058806f01641928147006e01640fb806909de14a42f084f5037a061c0bd8bbd081a295c03b8a4716aa235c521418783ee01a41c785290bc213d45078aa70dc60c1c5028b55035e27c201bc147037a00dc4b286ab141d00de0de814700b213d42948bbd12f21dcc3b68e59148e00dc52b871508be156201bc52909ea1dcc3b68cef01a6051c5de81bd1cb2291c41182fb00b20404415853319fa33ec22c834d1486033431a8037080d051e1968058828b0c8c02c40fb836e016202ec05d013503de5568ca9199e19c466340bb8176325c64f8661194102ee05d866b0cca329205dc5891931026e65e86690cde332a02ec6670ce2330a01bc037020a04345fe40379836044c5f1402b864a00ac18f8037065a0cac0ef403b88de113a015c05d007600ac0fc8e6280bb0cac02e408d8852146431b88210ce501ee078853080cb06743f7405d865a017418f832505a50176192803b05d2011c0db802b00ba0cb4032831f060a05343528ee113f20bec4ca406580760ba4023802b00ba0e5401ac3d30069017601d802b00ba0d3c0fc832d006e29b44e3831d0b29017602e871300ca2a644e581bd14e20c745378a6080cb00ec02e80470e2606dc032831f0489019601d83491256061c1a58ee080bb39cc0e9404980921a7c4a6826512b5012e1c08d050509012635f83df164a10f4596403d829a32b201dc32505fe00ac18f8065043e00ec01e80490982012c0b2805d098214a427a821f0ca6353c2dd86870b8901760b2802b069e07c426084f5091a087c29c80a519ea16b40af808d1bf5012e29484f5043e00ac71289090156004c0af8ded001a314a024c02b05fe0c7c032821f007600f427a848d0a721c540df80a50b5a012402581f10ad236e41d685c51d0e01746ba404b85fe0c7c032803b009614e427a802b043e00f438a81bf014a16b40248713091a023403d809b0f6627745de8ae881372aac55389cf1142229449781bd01b22a8407b8cfc811b087c01585c51d0e069473a404b8e2a06fc015821f007a37ec1e282a90afa349c2e24049891a087c01582d91c4a342c0a38e870b8900f627a81f701f500ee17f802b007a01941a781f103ee06dc18f832d0092053401d86a900f60aac1b185e710621a9467489dc8077087c0b5874d00761402024c21f1c4a248c2e4801f00262dec025403d86560bfc18f8065036e1c4c10b807b0e2a00f435483630fb634a4024851b13ba338c55440498bfe07f201ec02b05fe0c7c032821f036e1c4c10b808d013601ec10689a90aaa1c5429c82db007a0f140b582a70c66314c12b85750092174c743822f1d5602ec28d8ae70436277205dcd2503f9026e17f831f00ca085c29c802b043e1c4c172808d0aaa063438a81b705b20b843548e5d0136019c03d81550fbe05d40bc89ce811b085c10f802b028a1c54182820d068e02346ba8d231cea0a1c3a6816a811b) (ReplayFast.packedGroup 6 0x88441e8223082a1a1412c82f9159620944c4410788be193c14682e90e2a041c06389d2820f193c146845f083a0ba438a81070266193c146845f05d21c540c880c7159904ce0de83c101971b1c3718537177233b4759884e800f117c327828d05d21c5436c841d07a2107c1c585d908b6064400380cb0269041e0638aca819707d40f7821d0202032c08380bb1d462a02083c213020e258c41289bf082a06943824107837a041c4d18a6f038609cc4bf41078162084c14084150e0a031c0d28a6281970be415880bb0196274417d89628197032c4c38bbd1345032e17d80c7153502ee39789ec800f117c327828d05d21c5436c841d07a2107c1c584d9098e176422d81910426001c05d821f050e0b0412b85d30d0a0be41548415157e138c5658e9103162b3205dc33703f604cc0b68026800f117c327828d05d21c5436c841d07a2107c26385d90322001c0f580bb018e24ca05dc0bb19ae031c75e8344817702ec068810705b62e5a003c45f0c9e0a3417487150db217640fd833d066e0a1c18a872104ae032c4998007178202ee05d823885ff1ad441942fd828e298a17ac1df019a17bc34742e9883e107426388808463013c18d400785b608c400342e58986134216dc2310de50b4e2128cb28597122455a42059a521fdc3b787d31caa12b4645410b834e0812083c10d020e2e3205dc10b017508e640481150dd907f60fe8774820b31245f881051819085e32e839108662bda0c0c2390535053e0ad802682070c1c53a402d805a066205dc2311012040c5fd409b81860b4a01dc32b00761c6202ec0bb00ba19b404d403b88de03b40a382250596030c0f7813504a600ec34a870b0e35035e0a38b19162e2cdc58c818101ae085c4f58719159214a402a89a109ea2c5c1998aa70ee6214439a400b829e002a025c04b001500ee01d800a82a305440054195832a002a0afc15f00150b5e34e800a85a739c400540bd817a002a165c65500150b1631f800a8583192400542b79d02002a155c7d700150aa62dd800a850b0b2c00542838b36002a0f9c1f3001507060e0800a84ff143c005427d88c6002a01ac035001509ee2e4800a81d703ac00541df83be002a13cc401001509de6ce800a84bb097400542758dea002a139ca2f001509c6723800a835f06bc005426f8a2e002a136c623001509ae13d800a84430884005426984ea002a133c27900150316062800a84cb09dc005424584da002a116c271001508ae135800a843f087c00542298c42002a112c6270015088e142800a84371894005420d8456002a0d9c27d001502e605c800a817f02fc00540d78302035c0a38415041a2c64371852b0e3201544f581bd082206ca106cb17134205547708b1881af105410d8181028e2c644f58023162e1c6436380d7041a268206bc8e309fa07ac06b8b988437051c10bcb19037a29bc0d9c1b3154d017e02f800a8187030c005420d9ae61c9c0d9c331159106060a38b1282ff05fc188816d036606040ac80f90393072401341fd9a96099a0a7c21f06060b6203cc1bd02ea13cc363853505f610443bf86410f46334c28186e70dca20bc0a787c10dba1b7c2c88078802f005c26941f9802e09ca0fbc01705e907ce00b84848383005c0e041e3802e0b020efc0170f91035e00b80d68313005c0c44085802e02120e9c017150906fe00b85d6835f005c6e8404f802e013a079c01701e5069600b8d6c8343005c3684197802e24a20c6c017077d051600b86a281f7005c68940cd802e1632013c017004d031e134800a814b169c360408b9922324c3348c9480d330245ff849717cd011e5ae8b5f0a4d00de023803700d210ac21a8b2c80d31b3c023c957008e10cc21b8952808f255c4a8844b164d00de59786a708822ca2012c025112500be73c800a805709fc0054025863e223a011c14714fd00760f98a7c802f005c0a388b6802f051c01288e1005e28d42c3858b0aee005c28f83350446034c0158873011622a200bc147004a1c6c19b8025028e00dc42e801700460074064820117f202d4468402b85fa00ba012c037005e051c01280c706b20d5c48f802b08be15a434180fd03f500de15b802f803a051c51a80c70b0615fc2bb862b005e1d842fa88cd11a2239421d85dd0c3232ec66684610e3d00be0a38025005e247c38f885d002e008c00e80c90aee160c31588d11bd22392017c01d004a0d5401784f5121237ec44c82d7014a002a017c1470e3e15dc00e85830c5623444728619040a31ea00ec0250a5a25dc0a380c70a760d642478357003a13d426d8d17028a03745aa83510e3207ec38381e2803b00944bb814710d614b40638355002e0d6400e88e1006e01a401783ff0c4e115c228871f10ba081404b8bf9176e040c0234069806e051c470802512ee21ac1fa841b01a6011e24484ed10e500de0a380250a5a25dc063835519e6065c38f8205008d00be01280c706aa0d642c185770a5a01a2015c0251d72031a012c147004a25c44734025806e031c01780cd01f600940a388d0804b00dc1e980c7002e160c012858b06ae15dc29584bd08a6345c316802b01f21c640d082dd01b903ee01b80fb019a00dc2c385770d72160c468862b00561c4c4428cd4819b0f5406681a5028e06320d2c5770b0618ac01b80c706aa005c1ac802317b63aac22c8cf70b7a)) (q (ReplayFast.packedGroup 6 0x6f439641618912267a0a7c161029d056e0478a4e80470074011405588560152046c6e30c320232081ca79086e249a01bc47f006e31b204bc0b50996210c1ae83e2810b083c109802a80a708ec0d7404d80a6025c4a380850099038e0f584fd02fd021619b893280a70ce4499404d977a2432012c529003a008c0fb8a7900a636444938437004a29dc02a89bf06d60d0c54140258a52013424680250a7236e42328d0b06ce128c0ad81a7077202142d083cd075616ca02ac0b50bfa178c0a687c303d9014e02981f714f229d41be801d004610bc02a81f5095629dc1e1861915021b4c1b884ef0e520d6c0f8405594ea07dc53c892700aa297407189bf02a22a02071c01d0b55015600e833f0e31014e5408a7503ee29e427a8529003a01542ac84b5137e249c23e81bd02a22974081805301c507de00e826f09ea03742cb8025091a1c6402981f714c509be2cf892709ea14a400e80230a7229dc22180b50c3209bc22c8383009a09f460080c90e220b9a13ec48d0baa351c44e861c84df167c493801d004629dc30c844304de1b4c17b83711976155c666426f89ea14a470f8b55003a008c53b86190da60bdc1b88c6e83e30f54484814d016615a427a8dfb0a522a0400e80230e320b2430c826f03e229e2137c343137e01f42fe892683e3118470f81f1124e1b4c48d410395061b8c00e80230e322a0467a81028407080c5db4017802e179212ec2d90039087657b80db13c5081607e841e83e314f402985b683cb126c4f141d18c1e181c01541b7891229f20c5c1631155061e170801c8093108c01b8d15009101ce0db8a7a803b051c0c3801d14ee00ec38d8072830f0ce4531401d94c60cc4039801d14fa1c3c5418a5d14c60cdc5de89be803b007424489be803b007446c87f71a5206f40c586e080e700740398a7d091226fc0de818714f2036c0e88a770932081425885fa83a301cc53e8489003a061c53c8435020208040e88a7508ce31b20e8c07314fa12244df801d030e29e4407817b14ba062e1988a62830f01cc53e8489003a193c08082010cba298c0638c4718fe314415f826280e7007401d8a77016a01cc22f864f0982323453d8a750cea10f42dc407394f201cc01d8a77003a353c2948a7b090e062c0de837f0dee02ea039ca79007629dc53a807309fa062c1be801d0ca217f42f68067029a05cc0bd81b506162972039ca7514f2007401d8a77016a04044bf80710dae01cc53d401d803a061c0a38a8100fa062e3a889be803b061c0a381d114fa00740f789bf12fe22445408a6306722a0c03c818a83a3051c531814703a20ce454141d1828e2a0454a818b866229720c3c147124d055e1bd841e82a310c40ab401d83ea00720a2c14704dd03be08f8d0c818b1bac01240c1842a1a8406640bd8a520d4a05dc42b0cf1018622f80fd00c1026e1ae82d280ef144c175405b89ea14a401d84770d1211c402d82a880c3193c174403b80c2026c01d8147128900ee030809b08d600ec03b80bb0316249c10f8933044a087205dca2705f6051c04b409b8a56212404d827f14c5026e112809a80ef01840e88147128e097410f8a828077051c03081d1007601dc495890d128e2ef404bc931066224ca03bc061120a09fc4c4403b80c207442958629120a00ec5ea406183a201dc05d862919e211ac030856903a201dc05d84151b7202f403880c1103e025c55d83331599030619b8aca812f025c20a40bd8ad22bcc57a8aed012f05547704061818201dc0e880bb0c5211ac0a880610612031c0c380d1157e10c4561406182a201dc05d80c714c6074403b80bb0c5203040628101012e06540a88061003603bc0f280c7048a0cf41128223017a06240e880bb0c5214ac2358539051e1a3c34885ef0bd609542aa82f51c4a12441b081450d6a0fb46fd4151844a00ac077c07701760cdc0a840c5844a0312060c22500ee02ec0608337051e054401540c5818a03ba0c3c98900e22afa0a8c21f14c502ee0f887ac80ef01dc08080070ade051c11281870056065405d852b079209f4062846b02a213f428e8c570c9e005c142815b04a607e61288e04830f11ac080852b020d02ee38a864f03f6382a03bc1d100ee051c05d8331159501de0a3807703a22a0c1408acc80ef0b040c380db037a0404295846b0a721b8c3638bbd05b61aa435882b109fa0c14112819505ba10c42778077082605cc25b863506761a3c1e0827d07fa03142d18aef091a20cc2e38a6314ba1bbc0fc43058d52128c33b833115650b6e1608bbd030e036c37181bd0a5611ac11282db05ba0c1431a8dd910aa16943da4305844a3a6216dc6c701b610c41be84ef00ee104c25b863506761a3c1e085d307fa0d6c16d42dd91962afa16dc4ef07190b060a38225137e09d44e942b188d610540c581fb0ad10a061128274830f061c13cc14715620cc4561418783a2061c11cc1471611061e0c38147160d0876063802a83a30cb40e8846b0e1e14ac1a1810683a311ac38784c10a563a7c13c8d3704b900ee01d825c83171c54284416d872a0092099c5cb0b9904360e88e6a820b04140868bdf0226302a086c10d0e95037e06f8c49181a04245d641078ab20b742af40ef8442088a003c64f08be0a3436c85d9083a0f4400386cd05d21c54288841f0716131c22d810701de0cdc0f58097050e) (ReplayFast.packedGroup 6 0x374c118829b054e08bc00b80a9099a00043ea8cdd0f1a28fc023855716922cf40848b78802f16140d9802b0452035c01b81cb000a01341c581d10bee15342a78017011633743c68a3f01fe110c21b8abd062a0bbc59540ff81a200b464340498a7214a42db40118b0a06cc2c0802b006e00640e58005071618240e8890900920044051823105360b0c125827a809306cc0158229067207ec01b8019000a14e41c581d10ae6012417280ff0a9a351c18c82d903f2041c5de814a81ff00140fd84fd005607440d98229006e00640248e050af60edc71a40498af6092c14d80ff1d5638d201bc26d00550016015826d005608a414081b3039600ac114804d0716182c0e8800506ee01246108c9d18da04241008bd7066e06ac0858e2505f9001614981d10536001406981470046080463f8c510cd2052c3d8820e800b00ac0d981d105360e342c085850af6077c0f980eb000a00dc1018c3d188e31fc62181fd0059011e26287b7129603440168046871707440d9802b071606041c6c26d0cad0e2e19883899d460bf21c1c0410b0216142bd80a300f607cc66b438198ce31a43318c4882b700ac053815a86f326cc15f43758be60afa1b8cc9d178a0e84651434f8d621052174c3bb057d085e10b834f08520ba20b0c161024d0d8e11185a706c503ce0798420820b04dc082804c86df0a340d941318262135402641c9838e072215cc2bf00e60ae418b436d873e0afa1b1c2230c1a06ca1b0c383057d0d762e985dd0d760afa1acc4fb057d039652282be8063058c018400b81ca0ce406b4007800e002a021c28b063e0d340aa835d1c65002e021800b005506de0f5861e828f051c0db4357828e1c5a081c147020505860a381608407051c101421d828e0872012c147004907960a381e48597051c165410b828e042a1aac14713d1085e0a3821686a3051c563434f828e2bea1a6c14713dd07660a381d88697051c46741ab828e06aa002c14700090d260a38676868b051c30941c3828e070a19dc14709b90cd60a386988667051c5e5432f828e38ea196c14711a508060a382008657051c4764329828e23a2193c14710e10c960a388de83ff051c0ff41fb828e07ea191c14710d10c860a38aba863f051c57f431d828e2bda18bc14714ed0c560a389e2861f051c557430b828e2c02184c14714f10c1e0a3899a860b051c4f242f1828e2ac2174c14716050b560a38b0a8577051c4cc42b5828e267a151c147130d0a2e0a389a284ff051c458425d828e2a6a12ac1471581093e0a389888427051c459420f828e29f20fcc14714b907b60a3897e83cf051c38e41a9828e23aa0c8c14713a1061e0a389d28297051c4df4127828e258a08ec1470689041e0a38a8281fb051c58a40ef828e2b32072c147159101860a38ab48087010c22f800b1051010e003864f0086091c14d40438076002c00380590c9e117c1078043002e007c07880c88017002c07280608017051c22f800b0d0a19ec17480f1000e03f40f3803b0322041c0d980ef00c2144428985150c8e10640fd819503be135c702811d06361c941a2411d828e0bc41a282b50039041e0a3845f00161a1433d82e901e203f40f38107028e117c00586850cf60ba40788293000e03f40f384c1032214442898515083207ec26c84d7023a07b40d4831b16fd04760a3800b0cf6117c28884190d0a03f417481e701e207e40fd40e5801619ec22f851108320e2c34280fd191a0ba4260812301ca069c6ba40e584a609540c3825504a6348412e4061828e117c00586850ab2131c03080e5020d002e005896881fb15842af84c707b903ee21e82ba80170c1400540c1856a08c2005c0fd023a09ac00580af8526096a005c45f023a1dc433e841f083a1b641c583890a22148429183d10546051c0ef84d709b209ac133821b04520c3401d800b017e06bc0fa825f015e049c46a828b14c502be06080af049e229a060c6bd05aa03040a5400b83be131c1358267043600ec1f08cd7060e002c12e8cad1a82061a005c14705f2084c07d8a63001609fa109c2f904260bc413fc147082a262433b827e860f007426384d919cd047622f803b060e00e44b4867d023a195c0e581950bc9047608e81290db10c1e07e8305843e007207ec007036500de07e80368123024415f42f787720afa17ac1471585025604a82be85d736e415f40658fde01943b5839d0bce2062173c147068618a216dc1471596051c19b89ed06720b6a16ec3c9170a0afa16dcb1b177a0cc455c42d3828e10bc2128afc859b02d42f1835d0f863ad203ec14700f90b2610f825e8583087c712410d8bce04341eb42bf828e0afc4f08337157d0afe0a38abf057e0ce457a42bf828e2ef446542bb82aa025a15cc35d07aa3afc62f42b189ea14a4113805e832f399429c8e5b0b4e14a40cb85b682e305c41fa82810a9615442b885250b6d0aa60a387188517030407d42858cae092414d41b584b20a2c01540a5862e2c74052802a82b305f40ac81b48503051c38f4169862205a213fca49153509f6043841484df1ba42d7404d828e013211dc64d0d21089e2ac812d0ab9084e15c82ba82e705cc43a8b4283ef07dc6678ccd0cc6328a0fbc8ad194e197c3368ca8810b15e42c2862b0109040e0808023089611240818e9d14f907c6239846d06e907b6166822682ff)))) (q (q (q (ReplayFast.packedGroup 6 0x4400081b30c9a0d0c3a0826f002e01f408f8bc7053604cc066401786aa0c1418a82f3085a0f0c3fc87c504ed00460d9812b0056001423a830d0d0e0afc096801a800b000401581b3000a00441fa812d025611cc5e982b1057e200c00d40118366030c0058001036600ac5e980170252004200bc02b00022f4c002800b036600ac26083f707720afc0808371053a1e5451f82db0bba2f640168c88800b002c00081b30056030c05c8bd3000a1b34096825b052a03da002c02b000206cc061862b0b522f4c00b812b000a117415f801b8e022eda002c1b3018600040158bd30c5616a47328005002e04ac090865b182a314463f8bb718ea0ec46314017801600466288c6d0ce231d2002c02b000206cc0618bd30016001407b8659005100160d980c3068600ac000862b17a602e400580b10256097c17c80050cb20b6c03e8315006a0d52002c4230b4e16a419f833905fa0d44042800b05b601f40c886c9111227ec35882bf082a39dc0d284f6800306cc058802b0ae615ec2c285810c160004002801103be07cc05f800b00360d0c19c8017025a04ac00f85db09ae20b416d80f3006607641a88315006b15ac182403385b6002c1588a5503e20afc733807d0bba0c5465a8352803f04b4005828108e6007c16d401783a2006c14d80010af616142c0802b03be002c0d981f3000a005c094824d01260a1407b8281057e15a416d8cad0bba0ae200bc1d100560004008801b06720d0c2c285810af607cc0ef80050ae606cc09c80330bb6132401a81f50562089c1fb8016806b07fc24182fc806700ac2bd85850b02077c140801b000204e400881d106720d0c14d81b3017216142c0802b0af607cc0ef853d000a15cc2a780331cee092c0d784931a8e052416c82fc8067004416d801b000204e42a7855503ea0744384802b0c16209c19c829b045e0d0c2bd85850b02077c00581b3017207cc29e8005071615cc058861504be0be42598e77035e124c6a381bb0292049416b83b90d520abc1ad8033006a00dc15d8dab0eda1dcc54f403787d210a417a40358f861f1c69487f103b900ce18a8191060a1b242148d010f860bb43e3401b805606cc1c6801b015d007e15f870500fa0c5476d8352803715ec2c281b3000203b4078811f024200ac2c081df001607cc00d801f0051006e2c28581005615ec0f981df0ae60a04005856905b61ae403e831506a60c14358842918d5004600081d10b0a06cc0088e77035d0046000802b0b0216142bd81b30036004c24982290016004402780331a8a07cc29c853b03ce085c5c0812d16b100ce01586090022006c009858504620acc0d98229000a000430581d10bee00d4096812b024200dc01985290a9602946238cdd0f1a011c51f8bbb04862f72023c78d147e00b461e4033836600ac1fd81e708f20e3c60a8c51187a311c5db8c2b00661a0201bc101081202640f38c1518fe311c0288bb6806b0004015860b03a2209c0d9802b0b0a006c0098609002208c41fd82b30452000400580050202074401a85290552133c66f81ed02aa01ca01ac1e7042e022c64e8219198d00a610b8c6c80231614000838b0022047200fca551ccd0046009801b030a007c2448350800b0e2c0158005092605040a18011028a3512008c585005606cc00283fb0022000400d80410c12050c118813f071600dc297811d003f03b40f781c8802300042c2802b036600140a084930c1214f4168860b0a4e006c0208143046205341c5834300220e3408f8293003e00dc297401f8a520b6c12b82f900fa0d4c4fc819080230d0c01581b3000a050430484930c1614f4293801f000215ec2c2858105a2077c00d8041028608c40e8829b002204b401b852f013211cc014803505f900a616d807d03c9007e24f83f68023161400d801f02821824249860b0a7a149c2bd801103a216042b98017049200a401bc15d05f900a635c816a802f002c09c81ff0a9e176c3658e3501ed0046047814f027207d42974005800207440d980410b0a01ec029829a800306cc0158609000a00dc01483f700020d0c0e582290b0a0aa400b80c901f207a41a38010805313d4024401183660e2c0028037000216040e58337058e004200bc1b30716001401b80010b02072c19b82c700820114008c909002e0bf2000c38b002200dc0e88001036600ac14280050b02182401481fb034e06b41708049055d00a601b81d1000206cc1c5802b071a0a6c142824d03960014114858100520b1c19c82db055202cc1578c5a800306cc01b81cb000a00ac1148581071600040088029058e0ce415480b307ee0abc0238e6d0b821052023c2db04be09ec2e9814d065e1054358827c805300ac0d9838b000a00dc0088019045216142c08609008e04741548231016601040144047800a00ac0d982290672005c05981710ad1005e0d9803703961604015838b055e0f1416f804102d100460fc814b037a0bf45378339020d00060d98037000a00ac2c0804d0c1218540fd84fd0092000412f831110160b6c011810302960c5c199837f13620d741844001836600ac3048005006e07ec27e804907ee006411485850b020e2c0e88001023a065c7338eab13760a6c12583c505f900060d9802b0c12001401b81fb09fa01241fb8019039608a42c28539009a182c0e885f706720044020838319ae) (ReplayFast.packedGroup 6 0x9417a834306fe061a012c24f02ba0d4406d8255001a03bc018861905b602ec051835d01c6097406e80b5004a154c1a1876b030e0d5c0bd810903b60d842b14031849e05741a880db04aa003407782db00620bd4019835d02b2042630c824f02ba0d4416d84ef0176028c36480b5004a154c6d740dd801a19640774031849e028c018818701b6095430c837e81b7093c0ae835101b6014c22982f501ba0b9c0c340db849e05741a8800d01de0b6c29581b7030e036c27785dd01ba0bd41e480e304ba1b240bd8357004a1b6c1528dd681bb093c00680ef05b6028c0a8815881b7093c0ae83510a5606dc0c380e304ba028c00680ef01ba0bd406d843702fe1dac3b785e70e9e093c0ae83510a560b6c27e80a305fa04347358109080504360a681d5022e019c188814e81c700340a940dd82ba0d441b0865909b502ee127815d06a2028c221842b0016001c17a400d801a00c60ae8351049e084c07182fc801b003412e8bbd030d003616d815d06a2003401d80070dc6095417a80310806121c19e824f0146061c1ab80ba81b3100c27286c70a6a0d240868dae8063093c0ae83510146015419e8186801b0bf400685d304e10036127815d06a205c40f5818706ae0364127803102c6003206cc24f02ba0d4420184e500161bf427e80a305520d2406c88b505ea186406e8254801b002c37e824f02ba0d4427e80a30a52062c05582a901b2156417a8453001905c6127815d06a2002c27e82fd1b5a173c201814d0fc505760b8833f02b905c616d8b3701dd057612e854105b613ac0ae416b86c2040c20f4169826a04f417a836b04a9059e09580ed0261028e051835105b613ac0b3825d02bb2a540ae80ee82cf059c17e403189f200c20b3c08504e505761a88343067e061c12e817b10f2151a0acc33f04b9055e061804c82a70cfc077414f82b20b02051c14904aa028c2118099026604d400582f507860df416d84ef0bba186476d872906b6100c294818b05f9028e01484fd010a084c026813901460bf405f80e90362009a0a4c029027a08220a2c0990ab503560c4802701aa385a0a1c1211c5a042a084c109031504060808bd082830404361413f8202080209dc10103f5013609d804c826f04dc026413982720132081c1030099024e049804c8123024402640c38186013209ec46d009904d6230804c825b04b4026411f823e0132099c477009903c6078804c81db03b4026412b83de013203fc07f009903a6074804c817302e402640bf817e0132094c1290099048e091804c812f10f404b40a589120292092c38f06e504861de82be82230ed415f410b876e0afa084c367057d040e22e82be8127024c15f40ff8bd20afa07cc369057d03de2f882be81e70ecc15f40d5870e0afa064c385057d030627381d68153031c18d4047808e2f5a039c073041e008c18b83090c32257a03bc2b300ed029606a80c1067206f419880a501922e4459a80f303520a2c69487f70a92226c21382bf06ca02a206bc1a31a52076c286817b061d029606a80a501820ce406b81bd06620f1c15f84e90a8e1fdc69480f3966a338c19040d5814a030419c80d7037a0cc40268b35102a0c840648ce30c9e34a43fb854911b2200421182dd063d032611c8bbd05e1030619c834d166e0b6a052c0a505b502a618f8bbd061d02962a08331014a022c3fa87f70f320ce45df834c814b0ce419880a5166e0c82052c0a50a820cc4197809b02c602a435481c10a860804057ce23057d02a60b182b6813713ac41c832b0652026c14540a589d60cc419c81f91072041a04dc541094e1fec3ac87f10fee1e7c276817b152207640a9804d01aa04f2012c2db004a0d3a04cc2bf08e60132047c471057d022e1658190810b023c026407d85b601ec6748081033d00962948645004901ee16d8e0f0829014e23282be809f013c6274051826a0132027cbb3021e2fda024cba5016e04445f6404799820e7c659404187720db201bc63502ad00d60b1833a8067116415f402983ea0132000c2450001007e1498256803313fc15f4011841a086c0154005803a00140d9803b0032001c015821b032a000400886870cf6130400f824b0b96212c0208016803f0a6c19b89ba802300140088311036600ec00c802b04360654000825f04b200e400dc23d002f03340c680c0802300140d9802b00760cdc0fd833514560fdc15f87970035001600b8331000a004400b8a8d00520b6c0028011002e007c15f84ef067200ac1128215069601dc19b80330abe01f41928191069a10e4364896a806706cc015811f025200cc5e34029836602e405f802b04360004066818d005208c415e8026805300ac03f80331ced007e0d980350055005e0d9802b000a005c2b38167066a0fdc1bc81b30056001400b856702ce0cd41fb800705b6086c1128011000200dc08f801f0052084c066826f023900de2af807d017a0c5404d8304803f011c0d9401785b606cc00f8037002e011e0948388802f0afc16d802b000a089403e833d002e193c0788180806f00ac002822500220f1c01b807d067a0d54182823f062900de0d98005025217cc75b401f836600ac0028011003e0afc01ac035025217cc0198692806b33e404985f304b60a5c349401f85b6007c1a88489023900ce33d829504b500a60998a20803f00ac002821b044a)) (q (ReplayFast.packedGroup 6 0xd5200ec3370019005e01a84950d7a0b6c358804f0022006400e820f028e0a041af8ba9190205341ad81d5027e01a404880c300aa01ca008c035092a0b6c35880a10022007435e828119010046008803505b61ac40278495043e0c4400680b704ea00f40434011806a0b6c02784950ba6177400580230ba2087c188800104be14fc0b68083001a031c0088016814300d416d86b109c6013c24a80a119ca1fec00687f1016e150c36d8023014b174c05240b78d8e1b2419c83310641028616d8035009e125410780a50ba60282052c311043e0b1412f81a7195a0a1c01540a186a20ce418080fc81370ce4006406d801a0cc4151404f809e0b6a02cc2750019013e0278161056a003419c833101360a8a01ac04f006a0ad40bb80a5049d00d603682d5041e01641aa803500c202765de80fd06720d42027c04f094e1fe42f382db1ab201b600680a50829013e027835500b30cdc1a8404f86a20cc40308bbd067203f2024c03b0639011e1548046808307dc346800a801304c40d98289026206cc148804f009230fc61c80410011012609881b30522013c004810f17d22fac020c9c30f021ddc0164009801201240d9400980b201b45c5805904ca2e8c04e820b0442087c0208251048e2e84050804f0b7e1804547878d0f0608d469a800905c62e9c05b8bab01961a5c3508d310b322ed2065ccdb03aa2e7205bc3f11bd9028614c813080b32edc5d88059174a010409880a105221a2c0278663001502865d88ba5043e2ebc336802280db2ebc5d28041176e04c4344800b0cce0a640274049818e0032020c0030196012408a804c804b03c409b400380da037c0d98c3b004a317410387751a66000c0058c450142319402082db0bba03d41ea8657039a3032050c06d01be00ac2e980030016185461d802518ba081c3ba8d33188a2d445a98cdd100e098c3028603014238dc339400380da30ec0128c5d0b3a037c622865d189200ac636867d000631a2012c06d01be009401583f90365009606f806d005602dc2d1806d01be00940d980450b260dd2012c0df00da06cc1fb8569004902de06f806d18763194624802b036616a41fc80450b262a246368c690cfa2272020cc65175a010462e406d816e01b41358299020901b6624821f18ce01b412980dd004501b605b829900d902de10f8c69016e09ac06a8022816f312406f8c4517e202dc04e8253151e3194699879107d5037e06f80e5020a02dc14880e281cb037c1b7810481c70994129805c81bf0a346068c4900da09a41338c3b18ce07143ba87771a961e4c06f8c41139a0a3c63440df849a037414f40b7816e013206ec66f073503561c0816f189e19bc63b40cb97162e94026811317590126024804c814f029c50440bb86620032036c0df0271017602e868f001501561b081030215014e02980e480630d64029855a804b0a04636400d804a00341a884891722061a012c031004a015432e83590176036c036800d031e0bf419e813b012609ca05dc031004a03bc16d80550132014c0198255075e0bd2046c27101e609ca036c03100aa0b6c036800d04ba0234211809900a600cc12a82f504661a6c1e187570eb61f143a780b5023619b41f2408d84ba015401282db00da03bc006869b0eaa02343cc800d02f21b1c279865d0e061d4c31a834506f60812046c25d05b601b4006869b0eaa0094077850b030d00c602a82db00da00342ee803104660972018c031011a0094077805505b6003432e82a9098235c4201408d80aa0b6c2ee802501de04f409a8255011a0bd2018c05505b600940778213001a063c0c982f505fa00c4229825501f6100c29484f5043e09cc1388001107a015c08081e30e6500c6006818f067a061c09d8569006100fe01f812480db02ec0658187025601b2065c02501de0b6c00682fd00ce09fc03c827304b901b603380bb01960954006806d0806055402a82db04260cf40b380ed04ba02fc05c81c705f6159406a40db8552158206cc3590289032e09e8156817701b42018067004a03bc29a800d00e20d6416d8487001a0bf4139825d02f20bec70784810eaa1ce41ad85c310760dec35985d305d101b602a865d004a00340368255019604f405d40cb80e2014c05dc2a9098101b602a865d004a03bc006836b05520bd4260816900e200ca02ac00d001600ec003825505ea032c05d852909ea01b416d82fd00b60154033807106ea09cc17b825d06b61dcc3e3819a80ab002c01280ef0196001c17a803b04aa0b6c371805506b6066c06c87c280ab02ec27a85290016001c17a803b04aa032c02a818705b6003440b86a91af6036a036c2db001a002c05d84c1011e13c40658071031e0cd400382f50076095405a876906b624240a6806d0eaa067c06dc33d04b901b6012806d01dd03663cc8db4817702ec00540cb8016032c05dc00d080600ec12a802501de1b8c16d80d90bfe174c05d40cb80160094077803b04aa04cc00382f5078615a409582db030e0d5c065408189e61fc43ac87f30102363205dc25d04e20bf2051c21f000100961a180248063003420a834913e900960068187067e1fbc12e876d0fe21d6403e400d849e05741a880250016001c17a800d01de1c3c16d821301460cfc326834304ba09bc0c38151011e08ec34980ff03bd0096127800d01de028c06d82550c32) (ReplayFast.packedGroup 6 0x1caa00bc013000a007409d821f05160b6c008800b0892005c03681bd00220544208877f060e141c00687c308a6031c13b82ba80270014009801f01f61054002801d031e04ec009801f01f610f40018071004a0084005802905b6009c415802d06ad00a60de8027800a00740c7813b002214a427a8013003e03ec21e800300e20094010800b07aa0b6c0738765043e35a40a680ab1212017c0228592804300440038021061500961ea8005003a0044204865102820d4c010c05b0165007e0088013003e023c00582db06b200140108d49005e1b2417d83c3000a352405a801d002235cc44b8353017a1dcc3e340218022001400e818f0276004c01180210609007e0088005003a063c09d8023016a000c00f842b037a0c12011c0070066002c2218002804300440028013016a0f5400e818f027606f400f808f0066008c0c78030803f0b6c0088569121e1052009c005003a063c09d801100260d641758315003e008418e803306c2156c2fc80da8043001400e818f0276004c00882eb062a007c0058175037a10dc2fd80030eda1fc43ac807d011a0c3a00fc175037a00441758007011e01242b480030bf60304031401385b6001400e8011002620ac005803b00360ab418a401b80360042009c2db000a004401782ad0026002c00dc0070091004e002818f003a04ec224800305b600bc1568011002600842298026802700440098453067e0c3a009c33f05e1001600280290016004c17c803480270044002809900361304014800b0e1e004c2948359003e21640a6801d069a06f401282db09e625ca00fc01b000a004404c8029001613043878013035200dc07c82db004a007c35486b5054200e4167803d0d0a03fc066800d0de208b46d880a8807b06a4008809906b211340ef82650192048403381231af60a6c12083208073006c35a86a9000a004404c8029001613043878013035200dc07c82db004a0d6400080cd019203fc09080671af602ec19040378a520d646fd88af0d6a1adc00080cd019203fc0884035812600da009c0050052002c009803505f200de1ba82c8806b0b6c5dc8011000a006c16d80250a520d644288773010200be006802d803a0cc40c840298022001404c865d0036003c260401b8022007c014841505b600dc00e86b100360c5415d81e1004d006e04d841505b600b400e80251ab21f9439c800d00f60cc41908191037a006a012c09b0022007c014801d024e0a2c0de8a6f00d9006e2438d590dc61cc2009c0050125003e04d82a8800b007c01c821f006e004402c800509ea14a42ea800f017202fc01e859311aa0842007c0110a52123410f8001006e00b4204801f0052007429c802f03660aac056822b007a003c00981d3039e0d8c29380251cc1001601a821f000200b401b8011003e047c09680bf07ee099c0068339007e001433e821b0d0a2f1c14d8e5f003500fe1698bd3008d00f601e8593121223543dc81a4807b14a427a86b700ae397c0e94037818600d2016c011003e00a40168307007a05dc01f828b090e03c409a801d024e0b6c272800d0662070c0448037037100fe0088007001603c409a8dd70cb20b6c1e4816b1db60aea01ec09b0022007c014802d007e0c1a016c011013600b401e803f826a130400382a8807b026c010402d813600740168305061608e416d800d0fba0cc4178402d803e00b401cc129006b0aac006402d8022001c00580f1026a007402880c3017e00e4016803501a100e61ac8361028500b6008813501e2014406180070016026c00e806b00de00b401ac43b062a0194031402d843e09cc0788011026a007401c829d190a306401687750e92038404f8035191d00e63ca8791147e1d240cc8c1701c2027c6418035818e0472012c0110e1e0cd2010c32d003a0c1416d823900f209e200fc011003e04f4099800b026a0264012831d006a0084031403585b6007418a8027090e13bc364831302f62892013c0bb061d0096008801f0266002c04c8025082a3b6c16d40258022007c09e813300470044010c52909ea087c000807500b1007e0088021004a02e405f813901d200340118339017615a400f402389fa187c0d885130a2a2ddc013401f882a0b6c197801f04ea0be430a8d73019e0a2a00fc21f003d00860428025016200442b48023001a008406c855b09be105413a861505b61ac400e83391bfa010a010c00d018e009405c80390a26145403b8b77004100960268025012500c6185803505b500960268067026e034c0128023002215a400e8031010a00442b4803d00c60c2c2128002807b00f401f819d19dd00fe15d873f060d00f6182840f062900c601f8125017e0132011c0110a56156c26380230ad200ec20a800b00620b6c0a48035085e000a01ac3070bfe09e2011c0f11a2d008603f80268033004427a85290b2617542d8802b014e088a00ac021002a282401740178ab6000c2248358802302ec011801d006a0b6c35884e5009e004400c84870116018429b81bd19ca0d7c5d487f70ff21fec006814d06b61fc400b813f01220ce402a8173065e0c8417887e70dc6102c0974017806a0b6c1af814d002e0044057804e8047005c01a82db0d62004402786c90046025418880af029a087c31d402385b61b2400b80350d6213940278495004633943fd87f1014a1b6a011c01d013a))) (q (q (ReplayFast.packedGroup 4 0x15742b4800100b6005c46a8dfb0d6a1adc15481bf03421ccc08040178022001c002801d0012058c09d856902ca087c0af80188013007c0038013000a0044756890905b61aa41ad80090016112439e87c7108e0d04006801b002e0aea00dc00700223ab448486b509ea14a4055848d0a720c44062801a8013001c0088ead0d6a242427a85290156087c002801d0076164c00a8d05009620f400481df027617ac130401f8022001c29484f5091a004c00e8539024e0c9c0c582ff02c602ac00dc21f0622000416c80cd0a7e08f42e38237030605f42c98283058d001e0098005003a0044003812706a6006c01d8315012e0534010401b85b600740098007024e0c4410f800b06a6004400f814d0035007e00e87e301360d3200dc84b195a06d42a2805d0aae0102003c2db00260014008801f000e00ec0128021029a006c03185fd0615006e008803b000e00140de801d099639ac00d821d0fb602ec06b4025802200ec003817705760b341834021843e0c4413d8cad04be056c111401f843e0b6c00980050016105476d801f029a008415d8311056e32b42e8802b014e0d8a010c005003e053410f800d002e0c446568058802f00442958339002d007e16d84150d62002c2ee8449037a39ac13e87db0fc21f9425f84bb1a521ef43b381db0f12) (ReplayFast.packedGroup 2 0x404a825f17a60162000c009000e004c002801d002204ec09382bb00460c1c2fe86510856087c0a680670006000417082d9011e1a840df4009800e004c002801d00220c4409d81270576008c183842b0606000c151808f02f604640054007843e0044003852909ea004c002801d0012058c0b2813b0646)) (q (ReplayFast.packedGroup 1 0x44000852b0076003c02940018006001c004800106ea02541644003800e002410f8001012a097c07b80eb0b96001400a80a3019a16040038009043e) (ReplayFast.packedGroup 0 0x680010672041c19b814b06622ef40fc4001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27191 : (runProg 6 (evenMask 217) (s27191,get4 s27191 0) p27191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h30 h62 h64 h78 h84 h87 h88 h95 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u30 (R u14 Z1529 14) 30) 62)
  have u32 := (R u62 (R u30 (R u14 Z1535 14) 30) 62)
  have u26 := (R u62 (R u30 (R u14 Z1538 14) 30) 62)
  have u22 := (R u62 (R u30 (R u14 Z1539 14) 30) 62)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z827 u78 78),(R Z5445 u22 22),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1992,Z7023,Z1992,Z1992⟩,(R u49 Z2694 49)⟩,⟨⟨Z174,(R (R Z4332 u22 22) u32 32),Z174,Z174⟩,⟨(R Z1144 u88 88),(R (R (R Z5614 u26 26) u32 32) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2100,(R (R Z7397 u16 16) u64 64),Z2100,Z2100⟩,Z2872⟩,⟨⟨Z353,(R Z4736 u22 22),Z353,Z353⟩,⟨Z1440,(R Z5768 u32 32),Z1440,Z1440⟩,(R u45 Z2306 45),(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u107 Z547 107),(R (R Z4988 u26 26) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1807,(R Z6672 u64 64),Z1807,Z1807⟩,(R u113 Z2515 113),Z3500⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z921 84),(R (R Z5464 u22 22) u32 32),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z2048,(R Z7162 u64 64),Z2048,Z2048⟩,Z2764⟩,⟨⟨(R u1 Z211 1),(R Z4470 u29 29),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R Z5656 u29 29),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨Z2201,(R Z7679 u88 88),Z2201,Z2201⟩,(R u113 Z2928 113)⟩,⟨⟨Z383,(R Z4812 u22 22),Z383,Z383⟩,⟨(R u95 Z1601 95),Z5792,(R u95 Z1601 95),(R u95 Z1601 95)⟩,(R u109 Z2325 109),Z3317⟩,⟨⟨(R Z590 u16 16),(R Z5017 u32 32),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1856,(R Z6765 u16 16),Z1856,Z1856⟩,(R u113 Z2550 113),Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z980 87),(R (R Z5485 u22 22) u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2064,(R Z7314 u16 16),Z2064,Z2064⟩,Z2816⟩,⟨⟨Z286,(R Z4536 u29 29),Z286,Z286⟩,⟨Z1302,(R (R Z5709 u29 29) u32 32),Z1302,Z1302⟩,⟨(R u43 Z2225 43),(R Z7836 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u65 Z437 65),(R Z4858 u29 29),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u95 Z1617 95),Z6050,(R u95 Z1617 95),(R u95 Z1617 95)⟩,Z2435,Z3357⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z5238 u26 26),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1890,(R Z6819 u88 88),Z1890,Z1890⟩,(R u49 Z2590 49),Z3668⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4077 u29 29),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R Z5595 u26 26) u124 124),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2084,(R Z7379 u16 16),Z2084,Z2084⟩,Z2843⟩,⟨⟨(R Z323 u23 23),(R Z4572 u32 32),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1359 u94 94),(R (R Z5740 u29 29) u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u43 Z2243 43),(R Z3078 u64 64)⟩,⟨⟨Z500,(R Z4926 u29 29),Z500,Z500⟩,⟨Z1754,Z6350,Z1754,Z1754⟩,Z2486,Z3451⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z5268 u32 32),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R Z1964 u46 46),(R Z6889 u88 88),(R Z1964 u46 46),(R Z1964 u46 46)⟩,(R Z2651 u20 20),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3771,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5449 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1996,(R Z7036 u64 64),Z1996,Z1996⟩,(R u113 Z2712 113)⟩,⟨⟨(R u84 Z179 84),(R (R Z4357 u22 22) u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u87 Z1186 87),(R (R Z5629 u26 26) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7482 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2880⟩,⟨⟨Z359,(R Z4771 u26 26),Z359,Z359⟩,⟨Z1445,(R Z5773 u32 32),Z1445,Z1445⟩,(R u45 Z2310 45),(R u95 Z3244 95)⟩,⟨⟨(R u107 Z556 107),(R (R Z5002 u29 29) u32 32),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u107 Z1827 107),Z6713,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2519 113),Z3517⟩⟩,⟨⟨⟨Z35,Z3831,Z35,Z35⟩,⟨Z926,(R (R Z5468 u22 22) u32 32),Z926,Z926⟩,⟨Z2052,(R Z7184 u16 16),Z2052,Z2052⟩,Z2779⟩,⟨⟨(R u65 Z227 65),(R Z4476 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1275 u26 26) u29 29),(R (R Z5660 u29 29) u124 124),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2205,(R (R Z7686 u64 64) u88 88),Z2205,Z2205⟩,Z2946⟩,⟨⟨Z390,(R Z4834 u26 26),Z390,Z390⟩,⟨(R u95 Z1605 95),Z5819,(R u95 Z1605 95),(R u95 Z1605 95)⟩,(R u109 Z2356 109),Z3322⟩,⟨⟨Z603,(R (R Z5212 u22 22) u32 32),Z603,Z603⟩,⟨Z1863,(R Z6769 u16 16),Z1863,Z1863⟩,(R u113 Z2554 113),Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1023 84),(R Z5494 u22 22),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z2068,(R (R Z7337 u16 16) u88 88),Z2068,Z2068⟩,(R u87 Z2820 87)⟩,⟨⟨(R Z295 u78 78),(R Z4553 u32 32),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1335,(R (R Z5713 u29 29) u32 32),Z1335,Z1335⟩,⟨(R u107 Z2229 107),(R Z7842 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u65 Z449 65),Z4868,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u95 Z1658 95),(R Z6166 u64 64),(R u95 Z1658 95),(R u95 Z1658 95)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3382⟩,⟨⟨(R u109 Z659 109),(R Z5243 u26 26),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u109 Z1918 109),Z6842,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2604 113),Z3675⟩⟩,⟨⟨⟨Z146,(R Z4082 u32 32),Z146,Z146⟩,⟨(R u87 Z1070 87),(R (R Z5601 u26 26) u29 29),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2088,(R Z7385 u16 16),Z2088,Z2088⟩,Z2850⟩,⟨⟨(R u87 Z332 87),(R Z4585 u32 32),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1383 u31 31),(R (R Z5751 u29 29) u124 124),(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u43 Z2247 43),(R u109 Z3143 109)⟩,⟨⟨(R Z507 u78 78),(R (R Z4956 u22 22) u32 32),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1771,Z6422,Z1771,Z1771⟩,(R u49 Z2496 49),Z3460⟩,⟨⟨Z772,(R Z5272 u32 32),Z772,Z772⟩,⟨(R Z1969 u46 46),(R Z6917 u16 16),(R Z1969 u46 46),(R Z1969 u46 46)⟩,Z2660,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5454 u22 22) u29 29) u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2020,(R Z7065 u16 16),Z2020,Z2020⟩,(R u113 Z2726 113)⟩,⟨⟨Z185,(R (R Z4429 u26 26) u32 32),Z185,Z185⟩,⟨(R u87 Z1190 87),(R (R Z5640 u26 26) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7577 u64 64) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2890 u88 88)⟩,⟨⟨Z366,(R Z4801 u22 22),Z366,Z366⟩,⟨(R u84 Z1453 84),(R Z5778 u32 32),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u109 Z2315 109),Z3299⟩,⟨⟨Z567,(R Z5008 u29 29),Z567,Z567⟩,⟨Z1838,Z6725,Z1838,Z1838⟩,(R u49 Z2524 49),Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z957 u20 20) u23 23),(R Z5473 u22 22),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z2056,(R Z7282 u64 64),Z2056,Z2056⟩,(R Z2785 u126 126)⟩,⟨⟨Z247,(R (R Z4513 u29 29) u32 32),Z247,Z247⟩,⟨Z1281,(R Z5665 u32 32),Z1281,Z1281⟩,⟨(R u43 Z2214 43),Z7821,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u62 Z2958 62)⟩,⟨⟨(R Z400 u88 88),(R Z4839 u32 32),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u95 (R u87 Z1609 87) 95),Z5903,(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,(R u45 (R u43 Z2383 43) 45),Z3327⟩,⟨⟨Z613,(R Z5216 u22 22),Z613,Z613⟩,⟨Z1879,(R Z6775 u16 16),Z1879,Z1879⟩,(R u113 Z2558 113),Z3639⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1030 84),(R (R Z5500 u22 22) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2076,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2076,Z2076⟩,Z2827⟩,⟨⟨(R Z299 u78 78),(R Z4560 u32 32),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1347,(R (R Z5722 u29 29) u124 124),Z1347,Z1347⟩,⟨(R u107 Z2234 107),(R Z7848 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u14 Z466 14),Z4876,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6269 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2478,Z3399⟩,⟨⟨(R u30 (R u14 Z677 14) 30),(R Z5248 u32 32),(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨(R u109 Z1931 109),Z6870,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2617 113),Z3683⟩⟩,⟨⟨⟨Z159,(R Z4214 u32 32),Z159,Z159⟩,⟨Z1077,(R (R (R Z5605 u26 26) u29 29) u124 124),Z1077,Z1077⟩,⟨Z2092,(R Z7389 u16 16),Z2092,Z2092⟩,Z2859⟩,⟨⟨(R u87 Z336 87),(R Z4612 u124 124),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u95 Z1387 95),(R Z5757 u32 32),(R u95 Z1387 95),(R u95 Z1387 95)⟩,(R u43 Z2251 43),(R u109 Z3151 109)⟩,⟨⟨(R Z511 u78 78),(R Z4960 u22 22),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1778,Z6438,Z1778,Z1778⟩,(R u113 Z2506 113),Z3465⟩,⟨⟨Z813,(R (R Z5431 u22 22) u26 26),Z813,Z813⟩,⟨Z1981,(R Z6926 u16 16),Z1981,Z1981⟩,(R u84 Z2670 84),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R (R Z5459 u22 22) u29 29),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z2043,(R Z7112 u88 88),Z2043,Z2043⟩,(R u62 Z2748 62)⟩,⟨⟨Z194,(R (R Z4460 u26 26) u124 124),Z194,Z194⟩,⟨(R u95 (R u87 Z1194 87) 95),(R (R Z5651 u26 26) u124 124),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨(R Z2176 u46 46),(R Z7674 u88 88),(R Z2176 u46 46),(R Z2176 u46 46)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z377 u16 16),(R Z4805 u22 22),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u95 Z1504 95),(R Z5785 u32 32),(R u95 Z1504 95),(R u95 Z1504 95)⟩,(R u109 Z2321 109),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z581,(R Z5013 u32 32),Z581,Z581⟩,⟨Z1847,Z6742,Z1847,Z1847⟩,(R u49 Z2530 49),Z3555⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u84 Z967 84) 87),(R (R Z5478 u22 22) u124 124),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z2060,(R (R Z7295 u16 16) u88 88),Z2060,Z2060⟩,Z2801⟩,⟨⟨Z276,(R Z4520 u29 29),Z276,Z276⟩,⟨Z1293,(R (R Z5669 u32 32) u124 124),Z1293,Z1293⟩,⟨(R u43 Z2219 43),(R Z7832 u64 64),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R Z404 u88 88),(R Z4852 u29 29),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u95 (R u87 Z1613 87) 95),Z6007,(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,(R u109 (R u107 Z2409 107) 109),Z3339⟩,⟨⟨Z617,(R Z5221 u22 22),Z617,Z617⟩,⟨Z1886,Z6787,Z1886,Z1886⟩,(R u49 Z2578 49),Z3653⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3997 u26 26),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5507 u22 22) u124 124),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2080,(R Z7358 u16 16),Z2080,Z2080⟩,(R u87 Z2833 87)⟩,⟨⟨Z307,(R Z4566 u32 32),Z307,Z307⟩,⟨(R Z1354 u94 94),(R (R Z5729 u29 29) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u107 Z2239 107),Z3067⟩,⟨⟨Z488,Z4885,Z488,Z488⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6292 u16 16) u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2482,Z3434⟩,⟨⟨Z724,(R Z5263 u29 29),Z724,Z724⟩,⟨Z1955,(R Z6877 u64 64),Z1955,Z1955⟩,Z2639,Z3694⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4328 u22 22) u29 29),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1131,(R (R Z5610 u26 26) u32 32),Z1131,Z1131⟩,⟨Z2096,(R Z7393 u16 16),Z2096,Z2096⟩,(R Z2866 u64 64)⟩,⟨⟨(R u87 Z343 87),(R Z4684 u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1413,(R Z5762 u32 32),Z1413,Z1413⟩,(R u107 Z2272 107),(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨(R u43 Z522 43),(R Z4965 u22 22),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1782,(R (R Z6490 u64 64) u88 88),Z1782,Z1782⟩,(R u113 Z2510 113),Z3491⟩,⟨⟨Z823,(R (R Z5437 u22 22) u26 26),Z823,Z823⟩,⟨Z1988,(R (R Z6931 u16 16) u64 64),Z1988,Z1988⟩,(R u49 Z2682 49),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z828,(R Z5446 u22 22),Z828,Z828⟩,⟨Z1993,(R Z7026 u64 64),Z1993,Z1993⟩,(R u49 Z2699 49)⟩,⟨⟨(R u84 Z175 84),(R Z4338 u22 22),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5616 u26 26) u32 32),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2101,Z7417,Z2101,Z2101⟩,Z2874⟩,⟨⟨Z354,(R Z4740 u29 29),Z354,Z354⟩,⟨(R u84 Z1441 84),(R Z5769 u32 32),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u45 Z2307 45),(R (R Z3236 u31 31) u64 64)⟩,⟨⟨(R u107 Z548 107),(R Z4990 u26 26),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u107 Z1815 107),(R Z6685 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2516 113),Z3501⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z922 84),(R (R Z5465 u22 22) u32 32),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z2049,(R Z7169 u64 64),Z2049,Z2049⟩,Z2770⟩,⟨⟨(R u65 Z221 65),(R Z4471 u29 29),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1226 u20 20) u23 23) u32 32),(R Z5657 u29 29),(R (R (R Z1226 u20 20) u23 23) u32 32),(R (R (R Z1226 u20 20) u23 23) u32 32)⟩,⟨Z2202,(R (R Z7681 u64 64) u88 88),Z2202,Z2202⟩,(R u113 Z2930 113)⟩,⟨⟨Z384,(R Z4826 u26 26),Z384,Z384⟩,⟨(R u95 Z1602 95),Z5798,(R u95 Z1602 95),(R u95 Z1602 95)⟩,(R u109 Z2326 109),Z3318⟩,⟨⟨(R Z591 u16 16),(R Z5020 u32 32),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1858,(R Z6766 u16 16),Z1858,Z1858⟩,(R u113 Z2551 113),Z3578⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),(R Z5487 u22 22),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2065,(R (R Z7319 u16 16) u64 64),Z2065,Z2065⟩,(R u87 Z2817 87)⟩,⟨⟨Z289,(R Z4540 u29 29),Z289,Z289⟩,⟨Z1304,(R (R Z5710 u29 29) u32 32),Z1304,Z1304⟩,⟨(R u107 Z2226 107),Z7837,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u65 Z440 65),(R Z4862 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u95 (R u87 Z1618 87) 95),Z6077,(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,(R (R Z2456 u46 46) u64 64),Z3359⟩,⟨⟨(R u45 Z631 45),(R Z5239 u26 26),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u45 Z1892 45),(R Z6823 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2591 49),Z3671⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4078 u29 29),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z5598 u26 26) u29 29) u32 32),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2085,(R (R Z7382 u16 16) u64 64),Z2085,Z2085⟩,Z2844⟩,⟨⟨Z328,(R Z4574 u32 32),Z328,Z328⟩,⟨Z1360,(R Z5742 u29 29),Z1360,Z1360⟩,(R u43 Z2244 43),(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z501,(R Z4927 u32 32),Z501,Z501⟩,⟨Z1755,(R Z6402 u88 88),Z1755,Z1755⟩,(R u49 Z2490 49),Z3452⟩,⟨⟨Z752,(R Z5269 u32 32),Z752,Z752⟩,⟨(R Z1965 u46 46),Z6891,(R Z1965 u46 46),(R Z1965 u46 46)⟩,(R Z2652 u20 20),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3773,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5450 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2008,(R (R Z7056 u16 16) u88 88),Z2008,Z2008⟩,(R u113 Z2713 113)⟩,⟨⟨(R u84 Z181 84),(R (R Z4359 u22 22) u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1187 87),(R Z5631 u26 26),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7485 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2883⟩,⟨⟨Z360,(R Z4773 u29 29),Z360,Z360⟩,⟨(R u84 Z1447 84),(R Z5774 u32 32),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u45 Z2311 45),(R u95 Z3246 95)⟩,⟨⟨(R u107 Z558 107),(R Z5003 u29 29),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u107 Z1828 107),(R Z6715 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2520 113),Z3519⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,(R (R Z5469 u22 22) u32 32),Z927,Z927⟩,⟨Z2053,(R (R Z7187 u16 16) u64 64),Z2053,Z2053⟩,(R Z2781 u126 126)⟩,⟨⟨(R u65 Z231 65),Z4488,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z5662 u29 29),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨Z2206,Z7755,Z2206,Z2206⟩,(R u62 Z2947 62)⟩,⟨⟨Z392,(R (R Z4835 u26 26) u124 124),Z392,Z392⟩,⟨(R u95 (R u87 Z1606 87) 95),Z5822,(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,(R u109 Z2357 109),Z3323⟩,⟨⟨Z608,(R Z5213 u22 22),Z608,Z608⟩,⟨Z1864,(R Z6772 u16 16),Z1864,Z1864⟩,(R u113 Z2555 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1024 84),(R (R Z5496 u22 22) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z2069,(R (R Z7338 u16 16) u88 88),Z2069,Z2069⟩,Z2821⟩,⟨⟨Z296,(R Z4555 u32 32),Z296,Z296⟩,⟨Z1336,(R (R (R Z5714 u29 29) u32 32) u124 124),Z1336,Z1336⟩,⟨(R u107 Z2230 107),Z7843,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z455,Z4869,Z455,Z455⟩,⟨(R u95 Z1661 95),Z6182,(R u95 Z1661 95),(R u95 Z1661 95)⟩,Z2475,Z3388⟩,⟨⟨(R u109 Z663 109),(R (R Z5244 u26 26) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u109 Z1924 109),Z6863,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2605 113),Z3677⟩⟩,⟨⟨⟨Z150,(R Z4084 u32 32),Z150,Z150⟩,⟨(R u87 Z1071 87),(R (R Z5602 u26 26) u29 29),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2089,(R Z7386 u16 16),Z2089,Z2089⟩,Z2852⟩,⟨⟨Z333,(R Z4586 u32 32),Z333,Z333⟩,⟨Z1384,(R Z5753 u32 32),Z1384,Z1384⟩,(R u43 Z2248 43),(R u109 Z3145 109)⟩,⟨⟨(R Z508 u78 78),(R Z4957 u22 22),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1772,Z6426,Z1772,Z1772⟩,(R u49 Z2497 49),Z3462⟩,⟨⟨Z810,(R Z5273 u32 32),Z810,Z810⟩,⟨Z1975,(R Z6918 u16 16),Z1975,Z1975⟩,(R u84 Z2661 84),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5455 u22 22) u29 29),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2021,(R Z7066 u16 16),Z2021,Z2021⟩,Z2731⟩,⟨⟨(R u84 Z186 84),(R (R Z4430 u26 26) u32 32),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u95 (R u87 Z1191 87) 95),(R Z5646 u26 26),(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7622 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2891 u88 88)⟩,⟨⟨Z369,(R (R Z4802 u22 22) u29 29),Z369,Z369⟩,⟨(R u84 Z1456 84),(R Z5779 u32 32),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u109 Z2316 109),Z3300⟩,⟨⟨Z568,(R (R Z5009 u29 29) u124 124),Z568,Z568⟩,⟨Z1840,(R Z6730 u64 64),Z1840,Z1840⟩,(R u49 Z2525 49),Z3546⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z958 u20 20) u23 23),(R Z5474 u22 22),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z2057,(R Z7289 u64 64),Z2057,Z2057⟩,(R Z2786 u126 126)⟩,⟨⟨(R u14 Z256 14),(R (R Z4514 u29 29) u32 32),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1286,(R Z5666 u32 32),Z1286,Z1286⟩,⟨(R u43 Z2216 43),(R Z7822 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u62 Z2963 62)⟩,⟨⟨Z401,(R (R Z4849 u29 29) u32 32),Z401,Z401⟩,⟨(R u95 Z1610 95),Z5978,(R u95 Z1610 95),(R u95 Z1610 95)⟩,(R u45 (R u43 Z2393 43) 45),Z3328⟩,⟨⟨Z614,(R Z5217 u22 22),Z614,Z614⟩,⟨Z1882,(R Z6776 u16 16),Z1882,Z1882⟩,Z2575,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1031 84),(R Z5502 u22 22),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2077,(R Z7355 u16 16),Z2077,Z2077⟩,(R u87 Z2828 87)⟩,⟨⟨Z300,(R Z4561 u32 32),Z300,Z300⟩,⟨Z1348,(R Z5724 u29 29),Z1348,Z1348⟩,⟨(R u107 Z2235 107),(R Z7850 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u14 Z470 14),Z4878,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6271 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2479,Z3417⟩,⟨⟨(R u30 (R u14 Z679 14) 30),(R (R Z5258 u29 29) u32 32),(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨Z1939,Z6871,Z1939,Z1939⟩,Z2628,Z3684⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4216 u32 32),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u87 Z1083 87),(R (R Z5607 u26 26) u29 29),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2093,(R Z7390 u16 16),Z2093,Z2093⟩,(R Z2861 u64 64)⟩,⟨⟨(R u87 Z340 87),(R Z4640 u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u95 Z1391 95),(R (R Z5758 u32 32) u124 124),(R u95 Z1391 95),(R u95 Z1391 95)⟩,(R u43 Z2252 43),(R Z3153 u126 126)⟩,⟨⟨Z512,(R Z4961 u22 22),Z512,Z512⟩,⟨Z1779,Z6442,Z1779,Z1779⟩,(R u113 Z2507 113),Z3467⟩,⟨⟨Z820,(R (R (R Z5432 u22 22) u26 26) u29 29),Z820,Z820⟩,⟨Z1982,(R Z6927 u16 16),Z1982,Z1982⟩,(R u84 Z2673 84),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R (R Z5460 u22 22) u29 29),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z2044,Z7131,Z2044,Z2044⟩,(R u62 Z2751 62)⟩,⟨⟨(R u1 Z195 1),(R Z4465 u26 26),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5653 u29 29) u32 32),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R Z2177 u46 46),(R Z7675 u88 88),(R Z2177 u46 46),(R Z2177 u46 46)⟩,Z2916⟩,⟨⟨(R Z379 u16 16),(R Z4806 u22 22),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1517 u94 94),(R (R Z5787 u32 32) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 Z2322 109),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R Z586 u16 16),(R Z5014 u32 32),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1849,(R Z6747 u64 64),Z1849,Z1849⟩,(R u49 Z2531 49),Z3557⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u84 Z968 84) 87),(R Z5480 u22 22),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z2061,(R Z7301 u16 16),Z2061,Z2061⟩,(R Z2809 u23 23)⟩,⟨⟨Z277,(R Z4524 u29 29),Z277,Z277⟩,⟨Z1296,(R Z5671 u32 32),Z1296,Z1296⟩,⟨(R u43 Z2222 43),Z7833,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R Z405 u88 88),(R Z4853 u29 29),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u95 Z1614 95),Z6008,(R u95 Z1614 95),(R u95 Z1614 95)⟩,(R u109 (R u107 Z2419 107) 109),Z3341⟩,⟨⟨Z618,(R Z5235 u26 26),Z618,Z618⟩,⟨Z1887,(R Z6792 u64 64),Z1887,Z1887⟩,(R u49 Z2579 49),Z3654⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4008 u29 29),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5587 u26 26) u29 29),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z2081,(R (R Z7361 u16 16) u64 64),Z2081,Z2081⟩,Z2834⟩,⟨⟨Z309,(R Z4567 u32 32),Z309,Z309⟩,⟨(R Z1355 u94 94),(R Z5731 u29 29),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u107 Z2240 107),(R Z3073 u64 64)⟩,⟨⟨Z489,Z4894,Z489,Z489⟩,⟨Z1731,Z6298,Z1731,Z1731⟩,Z2483,Z3436⟩,⟨⟨(R Z746 u16 16),(R Z5264 u29 29),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1956,(R Z6880 u64 64),Z1956,Z1956⟩,Z2642,Z3707⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4329 u22 22) u32 32),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1140,(R (R Z5611 u26 26) u32 32),Z1140,Z1140⟩,⟨Z2097,(R (R Z7394 u16 16) u64 64),Z2097,Z2097⟩,Z2867⟩,⟨⟨(R u87 Z345 87),(R Z4700 u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1423,(R Z5763 u32 32),Z1423,Z1423⟩,(R u107 Z2273 107),(R (R u62 (R Z3179 u46 46) 62) u64 64)⟩,⟨⟨(R u43 Z531 43),(R Z4979 u26 26),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1784,Z6629,Z1784,Z1784⟩,(R u113 Z2511 113),Z3495⟩,⟨⟨(R Z824 u78 78),(R (R Z5439 u22 22) u26 26),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1989,(R Z6976 u88 88),Z1989,Z1989⟩,(R u49 Z2687 49),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z829 u78 78),(R Z5447 u22 22),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1994,Z7027,Z1994,Z1994⟩,(R u49 Z2700 49)⟩,⟨⟨Z176,(R Z4340 u22 22),Z176,Z176⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5622 u26 26) u124 124),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2102,(R Z7428 u88 88),Z2102,Z2102⟩,Z2877⟩,⟨⟨Z356,(R Z4741 u32 32),Z356,Z356⟩,⟨Z1442,(R Z5770 u32 32),Z1442,Z1442⟩,(R u45 Z2308 45),(R Z3237 u31 31)⟩,⟨⟨(R u107 Z551 107),(R Z4991 u29 29),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1818 107),(R Z6697 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2517 113),Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z923 84),(R (R Z5466 u22 22) u32 32),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z2050,(R Z7172 u64 64),Z2050,Z2050⟩,Z2773⟩,⟨⟨(R u65 Z225 65),(R Z4472 u29 29),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1227 u20 20) u22 22) u32 32),(R Z5658 u29 29),(R (R (R Z1227 u20 20) u22 22) u32 32),(R (R (R Z1227 u20 20) u22 22) u32 32)⟩,⟨Z2203,(R Z7682 u88 88),Z2203,Z2203⟩,(R u113 Z2934 113)⟩,⟨⟨Z386,(R (R Z4827 u26 26) u29 29),Z386,Z386⟩,⟨(R u95 (R u87 Z1603 87) 95),Z5807,(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,(R u109 Z2327 109),Z3320⟩,⟨⟨Z593,(R Z5210 u22 22),Z593,Z593⟩,⟨Z1859,(R (R Z6767 u16 16) u88 88),Z1859,Z1859⟩,(R u113 Z2552 113),Z3581⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1018 84),(R (R Z5491 u22 22) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2066,(R Z7326 u16 16),Z2066,Z2066⟩,Z2818⟩,⟨⟨Z292,(R (R Z4544 u29 29) u124 124),Z292,Z292⟩,⟨Z1305,(R (R Z5711 u29 29) u32 32),Z1305,Z1305⟩,⟨(R u107 Z2227 107),(R Z7839 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2999⟩,⟨⟨(R u65 Z443 65),(R (R Z4865 u32 32) u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u95 Z1621 95),(R Z6097 u64 64),(R u95 Z1621 95),(R u95 Z1621 95)⟩,(R (R Z2457 u16 16) u46 46),Z3375⟩,⟨⟨(R u45 Z633 45),(R Z5240 u26 26),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u45 Z1898 45),(R (R Z6828 u64 64) u88 88),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u113 Z2602 113),Z3672⟩⟩,⟨⟨⟨Z139,(R Z4079 u29 29),Z139,Z139⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5599 u26 26) u29 29),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2086,(R Z7383 u16 16),Z2086,Z2086⟩,Z2846⟩,⟨⟨(R u87 Z329 87),(R Z4576 u32 32),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1362,(R Z5746 u29 29),Z1362,Z1362⟩,(R u43 Z2245 43),(R u45 Z3117 45)⟩,⟨⟨Z505,(R Z4954 u22 22),Z505,Z505⟩,⟨Z1756,Z6406,Z1756,Z1756⟩,(R u49 Z2491 49),Z3454⟩,⟨⟨(R u95 Z753 95),(R Z5270 u32 32),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R Z1967 u46 46),Z6895,(R Z1967 u46 46),(R Z1967 u46 46)⟩,(R Z2653 u20 20),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5451 u22 22) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2017,(R Z7062 u16 16),Z2017,Z2017⟩,(R u113 Z2714 113)⟩,⟨⟨(R u84 Z183 84),(R (R Z4360 u22 22) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u95 (R u87 Z1188 87) 95),(R (R Z5635 u26 26) u124 124),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7563 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2888 u88 88)⟩,⟨⟨Z363,(R Z4774 u32 32),Z363,Z363⟩,⟨(R u84 Z1450 84),(R Z5775 u32 32),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R (R u45 Z2312 45) u46 46),Z3258⟩,⟨⟨Z559,(R Z5005 u29 29),Z559,Z559⟩,⟨Z1833,(R Z6719 u88 88),Z1833,Z1833⟩,(R u113 Z2521 113),Z3521⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,(R (R (R Z5470 u22 22) u32 32) u124 124),Z934,Z934⟩,⟨Z2054,(R (R Z7237 u64 64) u88 88),Z2054,Z2054⟩,(R Z2782 u126 126)⟩,⟨⟨(R u65 Z239 65),Z4496,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1278 u26 26),(R Z5663 u32 32),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2212 43),(R Z7758 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u62 Z2952 62)⟩,⟨⟨Z394,(R Z4837 u26 26),Z394,Z394⟩,⟨(R u95 (R u87 Z1607 87) 95),Z5828,(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,(R u109 Z2360 109),Z3324⟩,⟨⟨Z609,(R Z5214 u22 22),Z609,Z609⟩,⟨Z1875,(R Z6773 u16 16),Z1875,Z1875⟩,(R u113 Z2556 113),Z3632⟩⟩,⟨⟨⟨Z87,Z3881,Z87,Z87⟩,⟨(R u84 Z1025 84),(R Z5498 u22 22),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2074,(R (R Z7339 u16 16) u88 88),Z2074,Z2074⟩,(R u87 Z2822 87)⟩,⟨⟨(R Z297 u78 78),(R Z4556 u32 32),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1341,(R (R Z5716 u29 29) u32 32),Z1341,Z1341⟩,⟨(R u107 Z2232 107),(R Z7845 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z459,Z4871,Z459,Z459⟩,⟨Z1670,(R Z6242 u16 16),Z1670,Z1670⟩,Z2476,Z3392⟩,⟨⟨(R u109 Z664 109),(R Z5246 u26 26),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u109 Z1925 109),Z6867,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2614 113),Z3680⟩⟩,⟨⟨⟨Z152,(R Z4112 u124 124),Z152,Z152⟩,⟨(R u87 Z1072 87),(R (R Z5603 u26 26) u29 29),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2090,(R (R Z7387 u16 16) u64 64),Z2090,Z2090⟩,Z2853⟩,⟨⟨(R u87 Z334 87),(R Z4587 u32 32),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1385 u31 31),(R Z5755 u32 32),(R Z1385 u31 31),(R Z1385 u31 31)⟩,(R u43 Z2249 43),(R u109 Z3147 109)⟩,⟨⟨Z509,(R Z4958 u22 22),Z509,Z509⟩,⟨Z1774,Z6430,Z1774,Z1774⟩,(R u49 Z2499 49),Z3463⟩,⟨⟨Z811,(R (R Z5274 u32 32) u124 124),Z811,Z811⟩,⟨Z1976,(R (R Z6920 u16 16) u88 88),Z1976,Z1976⟩,(R u84 Z2664 84),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5456 u22 22) u29 29),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2022,(R (R Z7067 u16 16) u64 64),Z2022,Z2022⟩,Z2734⟩,⟨⟨(R u84 Z187 84),(R (R Z4432 u26 26) u32 32),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u95 (R u87 Z1192 87) 95),(R (R Z5647 u26 26) u124 124),(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨Z2155,(R Z7631 u64 64),Z2155,Z2155⟩,(R Z2892 u88 88)⟩,⟨⟨Z372,(R (R Z4803 u22 22) u32 32),Z372,Z372⟩,⟨(R Z1462 u124 124),(R Z5782 u32 32),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2317 109),Z3310⟩,⟨⟨Z573,(R Z5011 u29 29),Z573,Z573⟩,⟨Z1841,(R Z6732 u16 16),Z1841,Z1841⟩,(R u49 Z2526 49),Z3547⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z5475 u22 22),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z2058,(R Z7291 u64 64),Z2058,Z2058⟩,Z2787⟩,⟨⟨(R u14 Z262 14),(R (R Z4515 u29 29) u32 32),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1287,(R Z5667 u32 32),Z1287,Z1287⟩,⟨(R u43 Z2217 43),(R Z7826 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2982⟩,⟨⟨(R Z402 u88 88),(R Z4850 u29 29),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u95 Z1611 95),Z6005,(R u95 Z1611 95),(R u95 Z1611 95)⟩,(R u45 (R u43 Z2394 43) 45),Z3333⟩,⟨⟨Z615,(R Z5218 u22 22),Z615,Z615⟩,⟨Z1884,(R Z6777 u16 16),Z1884,Z1884⟩,(R u49 Z2576 49),Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1035 84),(R (R Z5503 u22 22) u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2078,(R Z7356 u16 16),Z2078,Z2078⟩,Z2830⟩,⟨⟨Z302,(R Z4564 u32 32),Z302,Z302⟩,⟨Z1349,(R Z5725 u29 29),Z1349,Z1349⟩,⟨(R u107 Z2237 107),(R Z7851 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u14 Z472 14),Z4879,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6286 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2480,Z3432⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R Z5259 u29 29),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1943,Z6872,Z1943,Z1943⟩,Z2633,Z3686⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4228,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1127,(R (R Z5608 u26 26) u32 32),Z1127,Z1127⟩,⟨Z2094,(R (R Z7391 u16 16) u64 64),Z2094,Z2094⟩,(R Z2864 u64 64)⟩,⟨⟨Z341,Z4672,Z341,Z341⟩,⟨(R u95 Z1397 95),(R Z5760 u32 32),(R u95 Z1397 95),(R u95 Z1397 95)⟩,(R u107 Z2269 107),(R u62 (R u30 Z3165 30) 62)⟩,⟨⟨(R u43 Z519 43),(R Z4962 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1780,(R Z6446 u64 64),Z1780,Z1780⟩,(R u113 Z2508 113),Z3488⟩,⟨⟨Z821,(R (R (R Z5433 u22 22) u26 26) u32 32),Z821,Z821⟩,⟨Z1985,(R Z6928 u16 16),Z1985,Z1985⟩,(R Z2675 u124 124),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z906 u20 20) u22 22),(R (R (R Z5461 u22 22) u29 29) u124 124),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z2046,Z7160,Z2046,Z2046⟩,(R Z2757 u22 22)⟩,⟨⟨(R u1 Z200 1),(R Z4467 u26 26),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R (R Z1222 u20 20) u22 22) u23 23) u32 32),(R Z5654 u29 29),(R (R (R (R Z1222 u20 20) u22 22) u23 23) u32 32),(R (R (R (R Z1222 u20 20) u22 22) u23 23) u32 32)⟩,⟨(R Z2178 u46 46),(R (R Z7677 u64 64) u88 88),(R Z2178 u46 46),(R Z2178 u46 46)⟩,(R u113 Z2921 113)⟩,⟨⟨Z380,(R Z4809 u22 22),Z380,Z380⟩,⟨(R u95 Z1599 95),Z5789,(R u95 Z1599 95),(R u95 Z1599 95)⟩,(R u109 Z2323 109),(R Z3315 u124 124)⟩,⟨⟨(R Z587 u16 16),(R Z5015 u32 32),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1850,(R Z6748 u16 16),Z1850,Z1850⟩,(R u49 Z2532 49),Z3559⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 (R u84 Z969 84) 87),(R Z5482 u22 22),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z2062,(R (R Z7306 u16 16) u64 64),Z2062,Z2062⟩,(R Z2810 u23 23)⟩,⟨⟨Z283,(R Z4528 u29 29),Z283,Z283⟩,⟨Z1299,Z5680,Z1299,Z1299⟩,⟨(R u43 Z2223 43),Z7834,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u1 Z414 1),(R Z4855 u29 29),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u95 (R u87 Z1615 87) 95),(R Z6026 u64 64),(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,(R u109 (R u107 Z2420 107) 109),Z3351⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z5236 u26 26) u29 29),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1888,Z6800,Z1888,Z1888⟩,(R u49 Z2587 49),Z3656⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4012 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z5588 u26 26) u32 32),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z2082,(R Z7377 u16 16),Z2082,Z2082⟩,Z2840⟩,⟨⟨Z315,(R Z4568 u32 32),Z315,Z315⟩,⟨(R Z1356 u94 94),(R Z5734 u29 29),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u107 Z2241 107),(R Z3075 u64 64)⟩,⟨⟨Z495,(R Z4922 u22 22),Z495,Z495⟩,⟨Z1742,Z6326,Z1742,Z1742⟩,Z2484,Z3437⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z5265 u29 29) u124 124),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1959,(R Z6883 u64 64),Z1959,Z1959⟩,Z2645,Z3708⟩⟩,⟨⟨⟨Z172,(R (R Z4330 u22 22) u32 32),Z172,Z172⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5612 u26 26) u32 32),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2098,(R Z7395 u16 16),Z2098,Z2098⟩,Z2868⟩,⟨⟨(R u87 Z346 87),(R Z4712 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R Z1434 u20 20) u26 26) u32 32),(R Z5764 u32 32),(R (R (R Z1434 u20 20) u26 26) u32 32),(R (R (R Z1434 u20 20) u26 26) u32 32)⟩,(R u107 Z2275 107),Z3211⟩,⟨⟨(R u107 Z542 107),(R (R Z4980 u26 26) u29 29),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u43 Z1789 43),Z6657,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2512 113),Z3496⟩,⟨⟨(R Z825 u78 78),(R (R Z5443 u22 22) u29 29),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1990,Z6995,Z1990,Z1990⟩,(R u49 Z2688 49),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5448 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1995,(R Z7033 u64 64),Z1995,Z1995⟩,(R u113 Z2708 113)⟩,⟨⟨Z178,(R Z4356 u22 22),Z178,Z178⟩,⟨(R u95 (R u87 Z1185 87) 95),(R Z5624 u26 26),(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7478 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2878⟩,⟨⟨Z357,(R Z4769 u22 22),Z357,Z357⟩,⟨(R u84 Z1444 84),(R (R Z5771 u32 32) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u45 Z2309 45),Z3239⟩,⟨⟨(R u107 Z554 107),(R Z4992 u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u107 Z1819 107),(R Z6700 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2518 113),Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z924 84),(R (R Z5467 u22 22) u32 32),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z2051,(R Z7182 u16 16),Z2051,Z2051⟩,Z2776⟩,⟨⟨(R u65 Z226 65),(R Z4474 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R Z5659 u29 29),Z1254,Z1254⟩,⟨Z2204,(R (R Z7684 u64 64) u88 88),Z2204,Z2204⟩,Z2942⟩,⟨⟨Z388,(R (R Z4828 u26 26) u32 32),Z388,Z388⟩,⟨(R u95 Z1604 95),Z5818,(R u95 Z1604 95),(R u95 Z1604 95)⟩,(R u109 Z2328 109),Z3321⟩,⟨⟨Z602,(R (R Z5211 u22 22) u29 29),Z602,Z602⟩,⟨Z1862,(R Z6768 u16 16),Z1862,Z1862⟩,(R u113 Z2553 113),Z3586⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1019 84),(R Z5493 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2067,(R (R Z7331 u16 16) u64 64),Z2067,Z2067⟩,Z2819⟩,⟨⟨(R Z294 u78 78),(R Z4552 u29 29),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1306,(R (R Z5712 u29 29) u32 32),Z1306,Z1306⟩,⟨(R u107 Z2228 107),(R Z7841 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u65 Z446 65),(R Z4867 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u95 Z1657 95),Z6118,(R u95 Z1657 95),(R u95 Z1657 95)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3378⟩,⟨⟨(R u109 Z657 109),(R Z5242 u26 26),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1913,Z6833,Z1913,Z1913⟩,(R u113 Z2603 113),Z3674⟩⟩,⟨⟨⟨Z141,(R Z4080 u29 29),Z141,Z141⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R Z5600 u26 26) u29 29),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2087,(R Z7384 u16 16),Z2087,Z2087⟩,Z2847⟩,⟨⟨Z330,(R (R Z4580 u32 32) u124 124),Z330,Z330⟩,⟨Z1368,(R (R Z5747 u29 29) u124 124),Z1368,Z1368⟩,(R u43 Z2246 43),(R u45 Z3119 45)⟩,⟨⟨(R Z506 u78 78),(R (R Z4955 u22 22) u29 29),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1768,Z6410,Z1768,Z1768⟩,(R u49 Z2495 49),Z3458⟩,⟨⟨(R u95 Z758 95),(R Z5271 u32 32),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R Z1968 u46 46),(R Z6916 u64 64),(R Z1968 u46 46),(R Z1968 u46 46)⟩,(R Z2654 u20 20),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5453 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2018,(R Z7063 u16 16),Z2018,Z2018⟩,(R u113 Z2720 113)⟩,⟨⟨(R u84 Z184 84),(R (R Z4426 u26 26) u29 29),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u95 (R u87 Z1189 87) 95),(R Z5637 u26 26),(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7572 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2889 u88 88)⟩,⟨⟨Z365,(R (R Z4800 u22 22) u26 26),Z365,Z365⟩,⟨Z1451,(R (R Z5776 u32 32) u124 124),Z1451,Z1451⟩,(R u109 Z2314 109),Z3298⟩,⟨⟨Z565,(R Z5006 u29 29),Z565,Z565⟩,⟨Z1837,Z6721,Z1837,Z1837⟩,(R u49 Z2523 49),Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,(R (R Z5472 u22 22) u32 32),Z936,Z936⟩,⟨Z2055,Z7272,Z2055,Z2055⟩,(R Z2784 u126 126)⟩,⟨⟨Z244,(R Z4504 u124 124),Z244,Z244⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5664 u32 32),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u43 Z2213 43),(R Z7765 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u62 Z2957 62)⟩,⟨⟨Z397,(R Z4838 u29 29),Z397,Z397⟩,⟨(R u95 Z1608 95),Z5843,(R u95 Z1608 95),(R u95 Z1608 95)⟩,(R (R Z2381 u78 78) u126 126),Z3325⟩,⟨⟨Z612,(R Z5215 u22 22),Z612,Z612⟩,⟨Z1876,(R Z6774 u16 16),Z1876,Z1876⟩,(R u113 Z2557 113),Z3637⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨(R u84 Z1029 84),(R Z5499 u22 22),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2075,(R (R Z7340 u16 16) u88 88),Z2075,Z2075⟩,(R u87 Z2823 87)⟩,⟨⟨(R Z298 u78 78),(R Z4558 u32 32),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1342,(R Z5721 u29 29),Z1342,Z1342⟩,⟨(R u107 Z2233 107),(R Z7847 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u14 Z460 14),Z4872,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R (R Z1677 u88 88) u94 94),(R (R Z6245 u16 16) u88 88),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,Z2477,Z3395⟩,⟨⟨(R Z665 u78 78),(R Z5247 u29 29),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u109 Z1930 109),Z6869,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2616 113),Z3682⟩⟩,⟨⟨⟨Z156,(R Z4212 u29 29),Z156,Z156⟩,⟨Z1076,(R (R Z5604 u26 26) u29 29),Z1076,Z1076⟩,⟨Z2091,(R Z7388 u16 16),Z2091,Z2091⟩,Z2856⟩,⟨⟨Z335,(R Z4588 u32 32),Z335,Z335⟩,⟨(R Z1386 u31 31),(R Z5756 u32 32),(R Z1386 u31 31),(R Z1386 u31 31)⟩,(R u43 Z2250 43),(R u109 Z3150 109)⟩,⟨⟨(R Z510 u78 78),(R Z4959 u22 22),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1775,Z6434,Z1775,Z1775⟩,(R u49 Z2505 49),Z3464⟩,⟨⟨Z812,(R Z5276 u32 32),Z812,Z812⟩,⟨Z1979,(R Z6925 u16 16),Z1979,Z1979⟩,(R u84 Z2667 84),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R (R Z5458 u22 22) u29 29),Z883,Z883⟩,⟨Z2032,Z7076,Z2032,Z2032⟩,(R u62 Z2742 62)⟩,⟨⟨Z189,(R (R Z4458 u26 26) u124 124),Z189,Z189⟩,⟨(R u87 Z1193 87),(R Z5649 u26 26),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2175,(R Z7673 u88 88),Z2175,Z2175⟩,Z2893⟩,⟨⟨(R Z375 u16 16),(R Z4804 u22 22),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u95 Z1503 95),(R (R Z5783 u32 32) u124 124),(R u95 Z1503 95),(R u95 Z1503 95)⟩,(R u109 Z2320 109),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z579,(R Z5012 u32 32),Z579,Z579⟩,⟨Z1843,(R Z6736 u88 88),Z1843,Z1843⟩,(R u49 Z2529 49),Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z960 u20 20),(R Z5477 u22 22),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2059,(R Z7292 u64 64),Z2059,Z2059⟩,Z2795⟩,⟨⟨(R Z270 u22 22),(R (R Z4516 u29 29) u32 32),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1290,(R Z5668 u32 32),Z1290,Z1290⟩,⟨(R u43 Z2218 43),(R Z7829 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2992⟩,⟨⟨(R Z403 u88 88),(R Z4851 u29 29),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u95 (R u87 Z1612 87) 95),Z6006,(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,(R u45 (R u43 Z2395 43) 45),Z3337⟩,⟨⟨Z616,(R (R Z5219 u22 22) u124 124),Z616,Z616⟩,⟨Z1885,(R (R Z6778 u16 16) u64 64),Z1885,Z1885⟩,(R u49 Z2577 49),Z3652⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z5505 u22 22),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z2079,(R Z7357 u16 16),Z2079,Z2079⟩,(R u87 Z2831 87)⟩,⟨⟨Z304,(R Z4565 u32 32),Z304,Z304⟩,⟨Z1353,(R Z5726 u29 29),Z1353,Z1353⟩,(R u107 Z2238 107),Z3061⟩,⟨⟨(R Z483 u26 26),Z4884,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6289 u16 16) u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2481,Z3433⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),(R Z5262 u29 29),(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨Z1949,(R Z6873 u64 64),Z1949,Z1949⟩,Z2636,Z3688⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4244 u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1128,(R (R Z5609 u26 26) u32 32),Z1128,Z1128⟩,⟨Z2095,(R Z7392 u16 16),Z2095,Z2095⟩,(R Z2865 u64 64)⟩,⟨⟨(R u87 Z342 87),Z4676,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1410,(R Z5761 u32 32),Z1410,Z1410⟩,(R u107 Z2270 107),(R u62 (R u30 Z3167 30) 62)⟩,⟨⟨(R u43 Z521 43),(R (R Z4963 u22 22) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1781,(R (R Z6489 u64 64) u88 88),Z1781,Z1781⟩,(R u113 Z2509 113),Z3489⟩,⟨⟨Z822,(R (R Z5434 u22 22) u26 26),Z822,Z822⟩,⟨Z1986,(R Z6929 u16 16),Z1986,Z1986⟩,Z2681,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z920 84),(R (R Z5463 u22 22) u29 29),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z2047,Z7161,Z2047,Z2047⟩,Z2763⟩,⟨⟨(R u1 Z206 1),(R Z4469 u29 29),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R (R Z1223 u20 20) u22 22) u23 23) u32 32),(R Z5655 u29 29),(R (R (R (R Z1223 u20 20) u22 22) u23 23) u32 32),(R (R (R (R Z1223 u20 20) u22 22) u23 23) u32 32)⟩,⟨Z2199,(R Z7678 u88 88),Z2199,Z2199⟩,(R u113 Z2924 113)⟩,⟨⟨Z381,(R (R Z4810 u22 22) u124 124),Z381,Z381⟩,⟨(R u95 (R u87 Z1600 87) 95),Z5791,(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,(R u109 Z2324 109),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R Z588 u16 16),(R Z5016 u32 32),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1853,Z6758,Z1853,Z1853⟩,(R u113 Z2549 113),Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z979 87),(R Z5484 u22 22),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2063,(R (R Z7308 u16 16) u88 88),Z2063,Z2063⟩,Z2815⟩,⟨⟨Z285,(R Z4532 u29 29),Z285,Z285⟩,⟨Z1301,(R (R Z5708 u29 29) u32 32),Z1301,Z1301⟩,⟨(R u43 Z2224 43),Z7835,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z4856 u29 29) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u95 (R u87 Z1616 87) 95),(R Z6037 u16 16),(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,(R u109 (R u107 Z2421 107) 109),Z3353⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z5237 u26 26) u32 32),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1889,Z6812,Z1889,Z1889⟩,(R u49 Z2588 49),Z3660⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4040 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z5593 u26 26),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z2083,(R Z7378 u16 16),Z2083,Z2083⟩,Z2841⟩,⟨⟨Z318,(R Z4570 u32 32),Z318,Z318⟩,⟨(R Z1358 u94 94),(R (R Z5735 u29 29) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,Z2242,(R Z3077 u64 64)⟩,⟨⟨Z499,(R Z4924 u26 26),Z499,Z499⟩,⟨Z1746,Z6328,Z1746,Z1746⟩,Z2485,Z3439⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z5267 u29 29),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1962,(R Z6885 u16 16),Z1962,Z1962⟩,(R Z2650 u20 20),Z3710⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4331 u22 22) u32 32),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5613 u26 26) u32 32),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2099,(R (R Z7396 u16 16) u64 64),Z2099,Z2099⟩,Z2871⟩,⟨⟨Z348,(R Z4728 u124 124),Z348,Z348⟩,⟨(R (R (R Z1435 u20 20) u26 26) u32 32),(R Z5767 u32 32),(R (R (R Z1435 u20 20) u26 26) u32 32),(R (R (R Z1435 u20 20) u26 26) u32 32)⟩,(R u107 Z2277 107),(R Z3232 u64 64)⟩,⟨⟨(R u107 Z545 107),(R (R Z4981 u26 26) u32 32),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u43 Z1793 43),(R Z6669 u64 64),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2513 113),Z3498⟩,⟨⟨(R Z826 u78 78),(R (R Z5444 u22 22) u32 32),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1991,(R Z7021 u64 64),Z1991,Z1991⟩,(R u49 Z2693 49),Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27191 ok27191)
