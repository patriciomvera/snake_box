import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s39858 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303419363561) (lf 1004403883113906214) (lf 57349)) (node (lf 119309428007061) (lf 3440987) (lf 801731997298212902) (lf 119309428007061)) (node (lf 106115288719513) (lf 1008900884732313624) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038938879508502) (lf 112161729380410) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 40134926016521) (lf 8389615675) (lf 1099005867393450088) (lf 40134926016521)) (node (lf 10773348927598900822020) (lf 10939990040) (lf 1153035866970128452) (lf 10773348927598900822020)) (node (lf 1663171) (lf 131952938975260) (lf 1663171) (lf 1663171)) (node (lf 16980386013) (lf 9371864823832450269238) (lf 16980386013) (lf 16980386013))) (node (node (lf 9961593097067773902854) (lf 3285391) (lf 1153035862943596552) (lf 9961593097067773902854)) (node (lf 1062946280693907596) (lf 1008913531800387648) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13758980235) (lf 94568603664414) (lf 13758980235) (lf 13758980235)) (node (lf 7852564517) (lf 131954818023496) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013723795) (lf 3326251) (lf 828759099197292592) (lf 12013723795)) (node (lf 3825639445) (lf 11543904272) (lf 3825639445) (lf 3825639445)) (node (lf 44535388905489) (lf 12214255656) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057873069) (lf 122604942245900) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 1335431) (lf 8892402629997261095088) (lf 1062972119015325738) (lf 1335431)) (node (lf 86871821664394) (lf 3342697) (lf 8560118005998136262698) (lf 86871821664394)) (node (lf 94905178124557991190806554) (lf 105563317338136) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288981) (lf 16107536496) (lf 6510288981) (lf 6510288981))) (node (node (lf 900803497552822404) (lf 141304224768237) (lf 747685508200841224) (lf 900803497552822404)) (node (lf 15503515783) (lf 139648916504604) (lf 15503515783) (lf 15503515783)) (node (lf 7822338331541218279556) (lf 1135007169977434140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600517712) (lf 1144019866924613690) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9346855575561) (lf 3293453) (lf 765688906628022284) (lf 9346855575561)) (node (lf 130853696258190) (lf 1008919579315667022) (lf 130853696258190) (lf 130853696258190)) (node (lf 100344827939109294114947084) (lf 9371765731446508404766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927751) (lf 138552290541646) (lf 7449927751) (lf 7449927751))) (node (node (lf 83417800140907063963435012) (lf 3391803) (lf 134151156957246) (lf 83417800140907063963435012)) (node (lf 134702591025317) (lf 1134986279256539152) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085573265) (lf 1008911876090232872) (lf 123709085573265) (lf 123709085573265)) (node (lf 8855504637150434525356) (lf 1044957718626762766) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 2483200005) (lf 68727329300565) (lf 140752455073840) (lf 2483200005)) (node (lf 999887088878010510) (lf 3228021) (lf 1071953475719905328) (lf 999887088878010510)) (node (lf 69823350956091) (lf 138548666662936) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007691) (lf 8855301945472603127860) (lf 1007691) (lf 1007691))) (node (node (lf 13624270987) (lf 14093884494345342271550) (lf 6567788562548890320904) (lf 13624270987)) (node (lf 31338833158153) (lf 1597480) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 13690830876) (lf 44535120437257) (lf 44535120437257)) (node (lf 876645) (lf 1135030259721961530) (lf 876645) (lf 876645))) (node (node (lf 97316511015053) (lf 3408153) (lf 140748226986004) (lf 97316511015053)) (node (lf 12953460881) (lf 684626310882066448) (lf 12953460881) (lf 12953460881)) (node (lf 8707854109071898083468) (lf 112160789856286) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 108807456308923179341512744) (lf 139654083887216) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1237015) (lf 3178821) (lf 8560054952304818077732) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 116557896908816) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8855446076609906933904) (lf 1080977167783411752) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194347) (lf 140752454844436) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 2617319431) (lf 1103514964915290292) (lf 140752455139384) (lf 2617319431)) (node (lf 8265006124671624741008) (lf 3539327) (lf 1153055656971763762) (lf 8265006124671624741008)) (node (lf 106115288670369) (lf 105557411561500) (lf 106115288670369) (lf 106115288670369)) (node (lf 1663131) (lf 9371954894725486215220) (lf 1663131) (lf 1663131))) (node (node (lf 112709673787525) (lf 141304224686305) (lf 828737102388068360) (lf 112709673787525)) (node (lf 11611234443) (lf 107214597996598) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 17046683676) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990891) (lf 123158187999296) (lf 1990891) (lf 1990891))) (node (node (lf 114910844690577) (lf 3195173) (lf 747687708834709540) (lf 114910844690577)) (node (lf 133602945179827) (lf 7084261372214724771856) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125297806) (lf 105564659515432) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846282987) (lf 1004417075240370184) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282159239) (lf 3440975) (lf 1044925280483262500) (lf 12282159239)) (node (lf 1515577) (lf 711652306692849688) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406084) (lf 864790096044884020) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946281) (lf 1004393987374891044) (lf 62129856946281) (lf 62129856946281))))) (node (node (node (node (lf 90119) (lf 141303419363505) (lf 1044957720237375526) (lf 90119)) (node (lf 6789122479188201341064) (lf 3408225) (lf 8560118003799113007142) (lf 6789122479188201341064)) (node (lf 101717040857240) (lf 98966247473176) (lf 101717040857240) (lf 101717040857240)) (node (lf 1777815) (lf 1409082) (lf 1777815) (lf 1777815))) (node (node (lf 79791760605869320014209030) (lf 17114833147) (lf 140753327874156) (lf 79791760605869320014209030)) (node (lf 810742502000967812) (lf 11544059932) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 918833285130780700) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1135030266232471756) (lf 9298113876334496874550) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 9731956871) (lf 3350935) (lf 1153051256106614792) (lf 9731956871)) (node (lf 11879669903) (lf 1144019869408149568) (lf 11879669903) (lf 11879669903)) (node (lf 1679437) (lf 1144008873956327454) (lf 1679437) (lf 1679437)) (node (lf 15638241477) (lf 8855365009061525962828) (lf 15638241477) (lf 15638241477))) (node (node (lf 15944596496403) (lf 3309873) (lf 1098975076840013872) (lf 15944596496403)) (node (lf 64325255864341) (lf 7600869285471334072336) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192777) (lf 109955995090984) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091621) (lf 1062972117002059788) (lf 139104396091621) (lf 139104396091621)))) (node (node (node (lf 1597579) (lf 1990771) (lf 1004400585250062384) (lf 1597579)) (node (lf 1946329101) (lf 3260781) (lf 140748897370154) (lf 1946329101)) (node (lf 3959857181) (lf 109961363914776) (lf 3959857181) (lf 3959857181)) (node (lf 6510288921) (lf 819754092120686644) (lf 6510288921) (lf 6510288921))) (node (node (lf 1006739467) (lf 139104664527069) (lf 1044923083607834632) (lf 1006739467)) (node (lf 31338833174565) (lf 864780749256523806) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 123151745237020) (lf 1630279) (lf 1630279)) (node (lf 1585320401457315920) (lf 1144024264971190330) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 44533509398543) (lf 3375377) (lf 828739301411323916) (lf 44533509398543)) (node (lf 35737416572945) (lf 1080987068958376032) (lf 35737416572945) (lf 35737416572945)) (node (lf 112713566560397) (lf 1008893184392511518) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577798375) (lf 9298167936022699835476) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516071190675) (lf 3277117) (lf 1071971071261786192) (lf 99516071190675)) (node (lf 1098979476296319140) (lf 105562780467216) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 114912724066449) (lf 918844280247222312) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826572574827) (lf 122606285127700) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 10000343173) (lf 112434676543674628493180980) (lf 1044957721042681906) (lf 10000343173)) (node (lf 123705863954585) (lf 3449251) (lf 1153029268558086192) (lf 123705863954585)) (node (lf 34638576148511) (lf 810734797835190300) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827037) (lf 9298059832039456702516) (lf 1827037) (lf 1827037))) (node (node (lf 1155085) (lf 141304358953199) (lf 8781397851398063046664) (lf 1155085)) (node (lf 57728186064937) (lf 11544059962) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135164195684672269221896) (lf 1135020364117164060) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 942183) (lf 1144046255204073530) (lf 942183) (lf 942183))) (node (node (lf 114908697059465) (lf 3375389) (lf 1153011674492731412) (lf 114908697059465)) (node (lf 132504104607917) (lf 83572547584016) (lf 132504104607917) (lf 132504104607917)) (node (lf 61028197556239) (lf 8855392005370522796062) (lf 61028197556239) (lf 61028197556239)) (node (lf 131957033582820) (lf 1004384089891045384) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 3691192343) (lf 3293509) (lf 8560081973902582349860) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 9372026932528314974224) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 679955) (lf 14227767336) (lf 679955) (lf 679955)) (node (lf 140203907735759) (lf 122607358967856) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 11208302727) (lf 8523800679) (lf 129757338239038) (lf 11208302727)) (node (lf 352291) (lf 810737552788455440) (lf 1062950674377457720) (lf 352291)) (node (lf 106115221553312) (lf 123151745089564) (lf 106115221553312) (lf 106115221553312)) (node (lf 6510321749) (lf 9372080995515052818484) (lf 6510321749) (lf 6510321749))) (node (node (lf 918813498284261508) (lf 1157564759124345056) (lf 9002839845076273135624) (lf 918813498284261508)) (node (lf 97318390292621) (lf 105564055535674) (lf 97318390292621) (lf 97318390292621)) (node (lf 7969930299079227113608) (lf 864777994169024542) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1990819) (lf 139650862661696) (lf 1990819) (lf 1990819))) (node (node (lf 7674638256168252850316) (lf 3326245) (lf 90170691403812) (lf 7674638256168252850316)) (node (lf 8929043885775664726162) (lf 79168729841680) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523156041) (lf 1409064) (lf 44535523156041) (lf 44535523156041)) (node (lf 15772246187) (lf 1099000913752653832) (lf 15772246187) (lf 15772246187))) (node (node (lf 10330428896601853558792) (lf 3375445) (lf 8781695104366632828964) (lf 10330428896601853558792)) (node (lf 35737953558569) (lf 86871619387416) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002017000365523092) (lf 1008905284121002036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856913457) (lf 1004403882979688484) (lf 62129856913457) (lf 62129856913457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 132507057856689) (lf 140752454991910) (lf 77978150488493595035746308)) (node (lf 7969822190145161576584) (lf 3514795) (lf 8560172046994641551398) (lf 7969822190145161576584)) (node (lf 4228341803) (lf 9371765728147973521432) (lf 4228341803) (lf 4228341803)) (node (lf 1827015) (lf 13691617356) (lf 1827015) (lf 1827015))) (node (node (lf 110511187370119) (lf 17114816747) (lf 6493884492663606050824) (lf 110511187370119)) (node (lf 8412526040113556504708) (lf 113260637044764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 12080021532) (lf 125907840344261) (lf 125907840344261)) (node (lf 1040479) (lf 131953610063926) (lf 1040479) (lf 1040479))) (node (node (lf 13892722831) (lf 3178761) (lf 747685508469276684) (lf 13892722831)) (node (lf 16040468623) (lf 1008916280780783688) (lf 16040468623) (lf 16040468623)) (node (lf 59928820162629) (lf 98966650126366) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676901) (lf 131955086458956) (lf 15906676901) (lf 15906676901))) (node (node (lf 15944596496389) (lf 3277107) (lf 1044932980823097394) (lf 15944596496389)) (node (lf 64324987297813) (lf 9371756716550672252944) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858317001) (lf 123151745237032) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104396091565) (lf 122606285078542) (lf 139104396091565) (lf 139104396091565)))) (node (node (node (lf 1089541) (lf 16577896691) (lf 122607358165040) (lf 1089541)) (node (lf 10551960982613777399830) (lf 3285391) (lf 828759092620623920) (lf 10551960982613777399830)) (node (lf 8389140533) (lf 8265096191712208519192) (lf 8389140533) (lf 8389140533)) (node (lf 14564368537) (lf 9297978767246163886132) (lf 14564368537) (lf 14564368537))) (node (node (lf 2885902347) (lf 1153060609606910172) (lf 6493992579054663139336) (lf 2885902347)) (node (lf 26940786663433) (lf 13087522846) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503794375) (lf 1080969471201902620) (lf 15503794375) (lf 15503794375)) (node (lf 141302345441441) (lf 13825065018) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 44533509398537) (lf 3522833) (lf 1153035863212032012) (lf 44533509398537)) (node (lf 1369129474381381648) (lf 16107462768) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 130306960629957) (lf 1144001175226892318) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911047) (lf 9372026969911710318676) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108257235077) (lf 3350935) (lf 6494001601647080685604) (lf 117108257235077)) (node (lf 1499191) (lf 8855337954478412857360) (lf 1499191) (lf 1499191)) (node (lf 132506252353737) (lf 13422362664) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574799) (lf 1004399483859370004) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 11074117765) (lf 134706483601589) (lf 122607895035960) (lf 11074117765)) (node (lf 106113677861009) (lf 3391869) (lf 9002839868166017318962) (lf 106113677861009)) (node (lf 11732417495893935570974) (lf 954849988058529820) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1810587) (lf 8265069185507607035956) (lf 1810587) (lf 1810587))) (node (node (lf 42333143932933) (lf 1153061708850118878) (lf 792708305369038856) (lf 42333143932933)) (node (lf 89464347826477860678582280) (lf 1597612) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455614661) (lf 14227767324) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925349) (lf 7822320312737077985344) (lf 1925349) (lf 1925349))) (node (node (lf 97316510998665) (lf 3522845) (lf 1153018271562596372) (lf 97316510998665)) (node (lf 1466419) (lf 79167521783824) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 8855446048566051340318) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1925227) (lf 1004396184519131144) (lf 1925227) (lf 1925227))) (node (node (lf 10268893331) (lf 3424585) (lf 7674647265562168016932) (lf 10268893331)) (node (lf 101717107859607) (lf 94568200765464) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728659) (lf 1135030259721961512) (lf 1728659) (lf 1728659)) (node (lf 17114718443) (lf 122608701145156) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 11208417415) (lf 17114783975) (lf 1062972120760156228) (lf 11208417415)) (node (lf 1400995) (lf 1080953530431176720) (lf 1153049060304551992) (lf 1400995)) (node (lf 1153027619828400288) (lf 139646432772124) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6241820749) (lf 1008906378532044854) (lf 6241820749) (lf 6241820749))) (node (node (lf 1171471) (lf 1157564758318907584) (lf 1098953083654225928) (lf 1171471)) (node (lf 130303739125901) (lf 475171) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443753096) (lf 954849988058611742) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315726437) (lf 8855355999663247949896) (lf 7315726437) (lf 7315726437))) (node (node (lf 1543675923) (lf 3260711) (lf 140748495519780) (lf 1543675923)) (node (lf 3825639475) (lf 954842291477217296) (lf 3825639475) (lf 3825639475)) (node (lf 53331750412361) (lf 864790088797028392) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727060930637) (lf 122606285062156) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10330573028832560988168) (lf 3539285) (lf 6567806593440074252326) (lf 10330573028832560988168)) (node (lf 35737953542169) (lf 954846689523728408) (lf 35737953542169) (lf 35737953542169)) (node (lf 729111) (lf 1144013272942362676) (lf 729111) (lf 729111)) (node (lf 62129454063665) (lf 1044957720103157796) (lf 62129454063665) (lf 62129454063665))))) (node (node (node (node (lf 1335429) (lf 141303419314385) (lf 122606955511850) (lf 1335429)) (node (lf 3959660571) (lf 3309923) (lf 1153049059096592422) (lf 3959660571)) (node (lf 8254873651) (lf 1134990677303050264) (lf 8254873651) (lf 8254873651)) (node (lf 1630359) (lf 14228488276) (lf 1630359) (lf 1630359))) (node (node (lf 110511187435657) (lf 8389566573) (lf 720657313366704136) (lf 110511187435657)) (node (lf 88859811120682653817520134) (lf 1335324) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 918834384642424860) (lf 125908377247941) (lf 125908377247941)) (node (lf 2089183) (lf 927847081589604410) (lf 2089183) (lf 2089183))) (node (node (lf 13892706439) (lf 3178765) (lf 140748226920460) (lf 13892706439)) (node (lf 16040386703) (lf 1080976073842098252) (lf 16040386703) (lf 16040386703)) (node (lf 59929625468941) (lf 7822239229252087496734) (lf 59929625468941) (lf 59929625468941)) (node (lf 9003074085041038983332) (lf 9371900865823608832078) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46730922074117) (lf 3522871) (lf 1044936279357980728) (lf 46730922074117)) (node (lf 99517816152213) (lf 9371765723749927010320) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085573321) (lf 139646432919592) (lf 123709085573321) (lf 123709085573321)) (node (lf 130307497500845) (lf 1004399483456716814) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 4630585349) (lf 16846315699) (lf 1044957720908464176) (lf 4630585349)) (node (lf 88521357615247) (lf 3482023) (lf 1153022671488221232) (lf 88521357615247)) (node (lf 1423205656265441332) (lf 9371900836136794882072) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 761931) (lf 1008905279020417076) (lf 761931) (lf 761931))) (node (node (lf 11476770955) (lf 69827243663423) (lf 8560027915313891016712) (lf 11476770955)) (node (lf 57727112241161) (lf 105564055535656) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 13422362652) (lf 15503777927) (lf 15503777927)) (node (lf 9445746397716005191840) (lf 14227767354) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 10035389090457605750792) (lf 3227925) (lf 801728704534691860) (lf 10035389090457605750792)) (node (lf 11216124835161333628944) (lf 16913031292) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8117504253868195217548) (lf 9371810767442782191646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870068535266164902) (lf 131956428636256) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 954846693886673028) (lf 3473729) (lf 8560036937906308562980) (lf 954846693886673028)) (node (lf 65424767508531) (lf 112159850332176) (lf 65424767508531) (lf 65424767508531)) (node (lf 8855446076609906966728) (lf 1135019264605519912) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13503521126143666995278) (lf 1044957719029415956) (lf 13503521126143666995278) (lf 13503521126143666995278)))) (node (node (node (lf 13221798021) (lf 134705544077493) (lf 1044957721445335096) (lf 13221798021)) (node (lf 864779649745617040) (lf 3408255) (lf 140749434241074) (lf 864779649745617040)) (node (lf 4362592305) (lf 1144001175226662940) (lf 4362592305) (lf 4362592305)) (node (lf 1728715) (lf 116560312827956) (lf 1728715) (lf 1728715))) (node (node (lf 95117487743115) (lf 141304359002305) (lf 9002803816279254106120) (lf 95117487743115)) (node (lf 1342130966965346338) (lf 864790095440904244) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 128106595147913) (lf 1135030259721961500) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925351) (lf 8855365002464456196160) (lf 1925351) (lf 1925351))) (node (node (lf 114910844559501) (lf 3473695) (lf 9002839851673342902292) (lf 114910844559501)) (node (lf 92487031301390908245950482) (lf 1134986279256293392) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532717199) (lf 9372026940224896368670) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449960523) (lf 122604673810440) (lf 7449960523) (lf 7449960523))) (node (node (lf 10671546515) (lf 3391821) (lf 828752495550857252) (lf 10671546515)) (node (lf 1107986675685277846) (lf 954846689523630104) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 102762089264516544363790356) (lf 17046683688) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040911055) (lf 130856850292846) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 13745036271621) (lf 2056315) (lf 1071979320820219984) (lf 13745036271621)) (node (lf 10773132748219717271556) (lf 1144021517400522768) (lf 140753058463806) (lf 10773132748219717271556)) (node (lf 581699) (lf 109962706092060) (lf 581699) (lf 581699)) (node (lf 6241755165) (lf 105565330604086) (lf 6241755165) (lf 6241755165))) (node (node (lf 43432789811215) (lf 3195139) (lf 8560226073697495678984) (lf 43432789811215)) (node (lf 130303739076749) (lf 138551552344122) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214667) (lf 1134993975837786142) (lf 5302214667) (lf 5302214667)) (node (lf 7852630117) (lf 116561655005256) (lf 7852630117) (lf 7852630117))) (node (node (lf 82814444134824463330082835) (lf 3162411) (lf 936839992696242214) (lf 82814444134824463330082835)) (node (lf 7852171315) (lf 1134986279256391696) (lf 7852171315) (lf 7852171315)) (node (lf 53331750412305) (lf 1135006070465789992) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429788191944845590604) (lf 1004399483322499084) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 101715094462601) (lf 3473751) (lf 6789194543922755797030) (lf 101715094462601)) (node (lf 11511056563710617616424) (lf 1143997876691861528) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 778263) (lf 927841590339813430) (lf 778263) (lf 778263)) (node (lf 132507192107241) (lf 140752454975524) (lf 132507192107241) (lf 132507192107241)))))) (node (node (node (node (node (lf 90117) (lf 132507192074449) (lf 122606687076390) (lf 90117)) (node (lf 101715631349897) (lf 3539291) (lf 7674647266661679644710) (lf 101715631349897)) (node (lf 106115288703129) (lf 11543969816) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827033) (lf 116559775957050) (lf 1827033) (lf 1827033))) (node (node (lf 40134926082057) (lf 8523833459) (lf 140753059438696) (lf 40134926082057)) (node (lf 99517413499013) (lf 13087473688) (lf 1153049061109858372) (lf 99517413499013)) (node (lf 1613893) (lf 1409052) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 113261912113206) (lf 14832804045) (lf 14832804045))) (node (node (lf 87420906365067) (lf 3293443) (lf 8707908112678497615880) (lf 87420906365067)) (node (lf 1062944631225090188) (lf 1080969474624847936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772278987) (lf 954857689606422558) (lf 15772278987) (lf 15772278987)) (node (lf 6778560549) (lf 138551887888456) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013756563) (lf 3178801) (lf 96767761170480) (lf 12013756563)) (node (lf 7852204085) (lf 1144008873016803344) (lf 7852204085) (lf 7852204085)) (node (lf 62128917192781) (lf 1135007169977434152) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127639757) (lf 1004410478438940684) (lf 139104127639757) (lf 139104127639757)))) (node (node (node (lf 1597575) (lf 9445818464107209818288) (lf 1071979318270083114) (lf 1597575)) (node (lf 15944730714125) (lf 3178861) (lf 882798990016888874) (lf 15944730714125)) (node (lf 4362559541) (lf 9371810764144247308312) (lf 4362559541) (lf 4362559541)) (node (lf 5973385289) (lf 1135039059036438640) (lf 5973385289) (lf 5973385289))) (node (node (lf 900803498022609030) (lf 139105067245805) (lf 792721504474628104) (lf 900803498022609030)) (node (lf 127005875298439) (lf 86864103235614) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 105557411708956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 954873077803057210) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 26939175854093) (lf 3162383) (lf 792710504392294412) (lf 26939175854093)) (node (lf 130853696225422) (lf 13825761358) (lf 130853696225422) (lf 130853696225422)) (node (lf 100344827939109294114897932) (lf 864777994169171998) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927719) (lf 139651802185806) (lf 7449927719) (lf 7449927719))) (node (node (lf 83418980840614172431630340) (lf 3178813) (lf 17181179966) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 1143993478645497872) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178595473) (lf 12885426216) (lf 132505178595473) (lf 132505178595473)) (node (lf 9298240007368015970476) (lf 1062972117136277518) (lf 9298240007368015970476) (lf 9298240007368015970476)))) (node (node (node (lf 4630683653) (lf 68727329169461) (lf 1004403883919212594) (lf 4630683653)) (node (lf 999886538786652302) (lf 3277173) (lf 1098975073886781488) (lf 999886538786652302)) (node (lf 35738356211743) (lf 139648178307096) (lf 35738356211743) (lf 35738356211743)) (node (lf 614427) (lf 105565196386356) (lf 614427) (lf 614427))) (node (node (lf 11476885643) (lf 115457101795695841518534718) (lf 6789149491433807593480) (lf 11476885643)) (node (lf 57728185999397) (lf 139651063988264) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 1135019264605519900) (lf 57729259970569) (lf 57729259970569)) (node (lf 942181) (lf 1144037459110920250) (lf 942181) (lf 942181))) (node (node (lf 114908697059469) (lf 3424537) (lf 6567779561946705330196) (lf 114908697059469)) (node (lf 16174817457) (lf 684626312090026000) (lf 16174817457) (lf 16174817457)) (node (lf 1695823) (lf 7822347315643144585246) (lf 1695823) (lf 1695823)) (node (lf 132506789404873) (lf 139654889193596) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1677910035) (lf 3195205) (lf 6567833613938326896676) (lf 1677910035)) (node (lf 93696104730989123407855654) (lf 9371900831738748370960) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8855446076609772716176) (lf 13825065000) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203907735783) (lf 122606553661476) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 2617368583) (lf 1135041811574325428) (lf 122608700391486) (lf 2617368583)) (node (lf 1008911880453030032) (lf 1597475) (lf 882806686598283320) (lf 1008911880453030032)) (node (lf 141300197695665) (lf 112155286634524) (lf 141300197695665) (lf 141300197695665)) (node (lf 2056347) (lf 131953475846196) (lf 2056347) (lf 2056347))) (node (node (lf 112711552868493) (lf 141304224686273) (lf 7674674271766769500168) (lf 112711552868493)) (node (lf 15772000427) (lf 954870335600754742) (lf 15772000427) (lf 15772000427)) (node (lf 128107668971721) (lf 1144052852273938460) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925315) (lf 131954281152576) (lf 1925315) (lf 1925315))) (node (node (lf 6493974569610265067656) (lf 3227941) (lf 792723705108496420) (lf 6493974569610265067656)) (node (lf 133602945163411) (lf 86871082516496) (lf 133602945163411) (lf 133602945163411)) (node (lf 8781650092566125265038) (lf 112161729380392) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943819) (lf 1044957718224109576) (lf 16040943819) (lf 16040943819))) (node (node (lf 6715326495144419672198) (lf 3457359) (lf 140748494716964) (lf 6715326495144419672198)) (node (lf 35737953558581) (lf 7084261376612771282968) (lf 35737953558581) (lf 35737953558581)) (node (lf 8117540287063797563540) (lf 900818893063913524) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946257) (lf 1004396186398179364) (lf 62129856946257) (lf 62129856946257))))) (node (node (node (node (lf 155655) (lf 132507191877809) (lf 1062972118746890278) (lf 155655)) (node (lf 7969714099905612644488) (lf 3440993) (lf 1153022670817132582) (lf 7969714099905612644488)) (node (lf 105565532897432) (lf 819738698957897752) (lf 105565532897432) (lf 105565532897432)) (node (lf 1728711) (lf 139649520484410) (lf 1728711) (lf 1728711))) (node (node (lf 79791760605869320014209028) (lf 16980599027) (lf 140753462091886) (lf 79791760605869320014209028)) (node (lf 1026919682631049378) (lf 98966985670684) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115941660810297348) (lf 927840484519739420) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826911) (lf 9371900852629469298742) (lf 1826911) (lf 1826911))) (node (node (lf 113809185431687) (lf 3514795) (lf 1153052355618258952) (lf 113809185431687)) (node (lf 16040468651) (lf 1144021520621748288) (lf 16040468651) (lf 16040468651)) (node (lf 59928551710789) (lf 6715425577628246376478) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638241445) (lf 116561923440716) (lf 15638241445) (lf 15638241445))) (node (node (lf 29138736029715) (lf 3162419) (lf 140749300826160) (lf 29138736029715)) (node (lf 3557072917) (lf 8855247882485865283600) (lf 3557072917) (lf 3557072917)) (node (lf 53331750363153) (lf 112155286781992) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057823949) (lf 1071979316256817164) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 1335443) (lf 8255348851) (lf 950360688256548912) (lf 1335443)) (node (lf 10478164980977407000588) (lf 3309933) (lf 801737494856351792) (lf 10478164980977407000588)) (node (lf 8389091381) (lf 112160387203096) (lf 8389091381) (lf 8389091381)) (node (lf 5973286937) (lf 7822239241346715402292) (lf 5973286937) (lf 5973286937))) (node (node (lf 2885787659) (lf 9445872513900345131228) (lf 1071944681372106760) (lf 2885787659)) (node (lf 22542605918217) (lf 878307491057238046) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 131948912001052) (lf 5302198343) (lf 5302198343)) (node (lf 141302345474209) (lf 13690830906) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 26939175837705) (lf 3408145) (lf 8560117989505461846028) (lf 26939175837705)) (node (lf 62126769446953) (lf 15033720928) (lf 62126769446953) (lf 62126769446953)) (node (lf 130306155323589) (lf 1080950779504181278) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257863) (lf 9371954912317672259668) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108257235091) (lf 3326269) (lf 1071984265401319528) (lf 117108257235091)) (node (lf 1098979476296319124) (lf 7527172381168909221904) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 132506252353741) (lf 927851479636181032) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856929871) (lf 1004392886789505044) (lf 62129856929871) (lf 62129856929871)))) (node (node (node (lf 11074084997) (lf 13724936101521842143284) (lf 1071979318806954034) (lf 11074084997)) (node (lf 106113677910161) (lf 3187075) (lf 8560226095687728234544) (lf 106113677910161)) (node (lf 69823216705591) (lf 819741997224149020) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810643) (lf 8265060178308352278580) (lf 1810643) (lf 1810643))) (node (node (lf 15944059559947) (lf 9445881521099734106334) (lf 1153012773199069192) (lf 15944059559947)) (node (lf 57727649128457) (lf 13087637562) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527523827993837576) (lf 1144027563506122780) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 942187) (lf 16912449594) (lf 942187) (lf 942187))) (node (node (lf 97317584773263) (lf 3391773) (lf 6567788569145960087572) (lf 97317584773263)) (node (lf 132503030833297) (lf 9297843639466133225488) (lf 132503030833297) (lf 132503030833297)) (node (lf 100949364644900102929465414) (lf 116558836432926) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 128108541542600) (lf 122606285029384) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2080563219) (lf 3342661) (lf 1153018272636338212) (lf 2080563219)) (node (lf 101717107957927) (lf 138548129792016) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 1144030862041055272) (lf 1745107) (lf 1745107)) (node (lf 17114734831) (lf 122607493185586) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 13355786375) (lf 8523800631) (lf 130856849883198) (lf 13355786375)) (node (lf 417827) (lf 89619861815312) (lf 8560172056890246201400) (lf 417827)) (node (lf 140750441873584) (lf 131948911853596) (lf 140750441873584) (lf 140750441873584)) (node (lf 6510321741) (lf 864791188308705334) (lf 6510321741) (lf 6510321741))) (node (node (lf 918828891648401546) (lf 1157564759124345024) (lf 1153022668803866632) (lf 918828891648401546)) (node (lf 130304007577771) (lf 107215269134394) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560226109437932765320) (lf 900806791724859422) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1597603) (lf 9372081002112122585152) (lf 1597603) (lf 1597603))) (node (node (lf 7674638256168252850312) (lf 3162407) (lf 936838893184614436) (lf 7674638256168252850312)) (node (lf 1089970077883973778) (lf 864770297587630096) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53331750412365) (lf 138550008840232) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224444023324234301610) (lf 140752454746120) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330573011789929414664) (lf 3391829) (lf 1153049058962374692) (lf 10330573011789929414664)) (node (lf 35737953558553) (lf 9371657641756916432920) (lf 35737953558553) (lf 35737953558553)) (node (lf 729171) (lf 1080962878159061044) (lf 729171) (lf 729171)) (node (lf 62129856716849) (lf 122606552858660) (lf 62129856716849) (lf 62129856716849))))) (node (node (node (node (lf 1106053) (lf 141303419347153) (lf 1004399485335765034) (lf 1106053)) (node (lf 7969822190145161560200) (lf 3539297) (lf 8560226090190170095654) (lf 7969822190145161560200)) (node (lf 8254906427) (lf 864774695634288664) (lf 8254906427) (lf 8254906427)) (node (lf 2023647) (lf 1144026467081896012) (lf 2023647) (lf 2023647))) (node (node (lf 84122371432581) (lf 1144052860663513322) (lf 7674476113383164837896) (lf 84122371432581)) (node (lf 10846928731713944436742) (lf 116561319460892) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 112713432342661) (lf 1135006070465789980) (lf 112713432342661) (lf 112713432342661)) (node (lf 778271) (lf 138550679928886) (lf 778271) (lf 778271))) (node (node (lf 10671480971) (lf 3211529) (lf 792721504743063564) (lf 10671480971)) (node (lf 11476983951) (lf 1080973874818842696) (lf 11476983951) (lf 11476983951)) (node (lf 44535388872717) (lf 9297969747952281223198) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547845) (lf 138552156323916) (lf 16443547845) (lf 16443547845))) (node (node (lf 29139004497941) (lf 3359031) (lf 1098976176351641650) (lf 29139004497941)) (node (lf 101716973740197) (lf 819734300911386640) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085573325) (lf 131948912001064) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057627309) (lf 1004392886386851854) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 872488965) (lf 16846332147) (lf 950367285326413872) (lf 872488965)) (node (lf 10551960982613777399822) (lf 3375473) (lf 7674674293757002055728) (lf 10551960982613777399822)) (node (lf 8389140509) (lf 8855392002071987912728) (lf 8389140509) (lf 8389140509)) (node (lf 15101272265) (lf 864790088797077556) (lf 15101272265) (lf 15101272265))) (node (node (lf 5033517067) (lf 1139548161054703836) (lf 6789140484234552836104) (lf 5033517067)) (node (lf 57727649128487) (lf 1135014319085289502) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490512007) (lf 12885426204) (lf 13490512007) (lf 13490512007)) (node (lf 141302345375905) (lf 1135020364117164090) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 10035244958226898321416) (lf 3358995) (lf 738678309751390228) (lf 10035244958226898321416)) (node (lf 1369155863667154984) (lf 16107724912) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 121509793800333) (lf 8855301933377975222302) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911015) (lf 138552693194836) (lf 16040911015) (lf 16040911015))) (node (node (lf 117110136316053) (lf 3375425) (lf 6567788577942053109796) (lf 117110136316053)) (node (lf 34638441930803) (lf 109960827043856) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085524113) (lf 927853678659469352) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826438324303) (lf 1004403881905946644) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 13221601413) (lf 139104664461525) (lf 1004410481391730744) (lf 13221601413)) (node (lf 123705863905425) (lf 3416479) (lf 1044932977064656946) (lf 123705863905425)) (node (lf 11732696719620923932726) (lf 1080950779503951900) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1827019) (lf 113261777895476) (lf 1827019) (lf 1827019))) (node (node (lf 9887580933094851559428) (lf 1148555360443678942) (lf 7674638242969750470664) (lf 9887580933094851559428)) (node (lf 89464347826477860678565896) (lf 139649520484387) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595147973) (lf 1135023662652096540) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990885) (lf 109964048269376) (lf 1990885) (lf 1990885))) (node (node (lf 114908697043081) (lf 3359007) (lf 6789203541226405904404) (lf 114908697043081)) (node (lf 32439284441139) (lf 79168729743376) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644899552838074382) (lf 123155906297886) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449976939) (lf 1004399483054063624) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671562903) (lf 3457353) (lf 8560090981101837107236) (lf 10671562903)) (node (lf 135802102669479) (lf 83566776254488) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 1144037459110920232) (lf 1744981) (lf 1744981)) (node (lf 16040943823) (lf 122609506451536) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 13356032135) (lf 17114783927) (lf 1099000917779185732) (lf 13356032135)) (node (lf 1466531) (lf 10939924496) (lf 1044942872669356094) (lf 1466531)) (node (lf 1153027619828400288) (lf 98967589650460) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 8389369941) (lf 12214288438) (lf 8389369941) (lf 8389369941))) (node (node (lf 17043571204107) (lf 1157563658807279808) (lf 140746615668744) (lf 17043571204107)) (node (lf 97318390243469) (lf 1335354) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 1008893184392364062) (lf 1663051) (lf 1663051)) (node (lf 7852597349) (lf 8265069196502723313736) (lf 7852597349) (lf 7852597349))) (node (node (lf 1812111379) (lf 3309863) (lf 792724804620124198) (lf 1812111379)) (node (lf 31339638579237) (lf 1008885487810969616) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434569) (lf 1008905279020367912) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016824881924623630630988) (lf 1004392886252634124) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10330573028832560971784) (lf 3359063) (lf 765703200279183398) (lf 10330573028832560971784)) (node (lf 31339638497305) (lf 1008889885857480728) (lf 31339638497305) (lf 31339638497305)) (node (lf 680007) (lf 100067101327414) (lf 680007) (lf 680007)) (node (lf 13577312605488510795824) (lf 1062972118612672548) (lf 13577312605488510795824) (lf 13577312605488510795824))))) (node (node (node (node (lf 1597573) (lf 141303419314353) (lf 1004410480452206634) (lf 1597573)) (node (lf 3959676955) (lf 3342691) (lf 6567833617236861780010) (lf 3959676955)) (node (lf 3959775259) (lf 1143997876692008984) (lf 3959775259) (lf 3959775259)) (node (lf 2023575) (lf 1144030865128407124) (lf 2023575) (lf 2023575))) (node (node (lf 684626317392527492) (lf 8389566557) (lf 7674512142180183867400) (lf 684626317392527492)) (node (lf 10847144912192639614982) (lf 548892) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289221) (lf 927841584031383580) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826975) (lf 954868679756480570) (lf 1826975) (lf 1826975))) (node (node (lf 13892837519) (lf 3195149) (lf 6494001588452941152268) (lf 13892837519)) (node (lf 96768433111182) (lf 13691805772) (lf 96768433111182) (lf 96768433111182)) (node (lf 100344827939109294114947140) (lf 8264961087021922041886) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1892455) (lf 8855446074954330406990) (lf 1892455) (lf 1892455))) (node (node (lf 46732801155093) (lf 3211577) (lf 140749837697080) (lf 46732801155093)) (node (lf 134702322573477) (lf 927820693310488592) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178595529) (lf 900825483422728232) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104127393965) (lf 1004403881503293454) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 1409392645) (lf 9224480056519836713138) (lf 1062972119417978928) (lf 1409392645)) (node (lf 8191075032088930599054) (lf 3506545) (lf 936845484885524528) (lf 8191075032088930599054)) (node (lf 1423205656265392156) (lf 123155503644696) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 1007709) (lf 12080070708) (lf 1007709) (lf 1007709))) (node (node (lf 13624254603) (lf 14093884496544902529118) (lf 8781388844198808289288) (lf 13624254603)) (node (lf 31339370061861) (lf 116561319460904) (lf 31339370061861) (lf 31339370061861)) (node (lf 8486430125394151096454) (lf 1135017065582231580) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445746397716005126304) (lf 1135023662652096570) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 10035389090457605734408) (lf 3277077) (lf 87970862841876) (lf 10035389090457605734408)) (node (lf 12953460909) (lf 17046986878) (lf 12953460909) (lf 12953460909)) (node (lf 8707800064226900869260) (lf 7822320294045380313118) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908841) (lf 138553498501216) (lf 1908841) (lf 1908841))) (node (node (lf 954862087250813074) (lf 3506497) (lf 8781397866791225835556) (lf 954862087250813074)) (node (lf 34638441930791) (lf 8855364976076177129488) (lf 34638441930791) (lf 34638441930791)) (node (lf 8265082710607389065360) (lf 1144026463994478632) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13503584177088541573198) (lf 1062972117538930708) (lf 13503584177088541573198) (lf 13503584177088541573198)))) (node (node (node (lf 7231862348606289805445) (lf 1135041812513980628) (lf 1062972119954849848) (lf 7231862348606289805445)) (node (lf 1008894837821472912) (lf 3441023) (lf 8560226096787239862322) (lf 1008894837821472912)) (node (lf 35738356228145) (lf 98959536488476) (lf 35738356228145) (lf 35738356228145)) (node (lf 2056403) (lf 9371900851529957670964) (lf 2056403) (lf 2056403))) (node (node (lf 112709673787531) (lf 141304358904033) (lf 1153018270757289992) (lf 112709673787531)) (node (lf 1342130965958639626) (lf 12080930868) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 128107132035269) (lf 16107044892) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990887) (lf 113262583201856) (lf 1990887) (lf 1990887))) (node (node (lf 97317584773257) (lf 3490079) (lf 1153022669609173012) (lf 97317584773257)) (node (lf 92487031319405306755432466) (lf 1143993478645252112) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405532684431) (lf 138549069316126) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449960491) (lf 936823494854443016) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282159251) (lf 3457357) (lf 8560118002699601379364) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 10200776728) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 1144052852273938472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718415) (lf 134155385176180) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 22541129293829) (lf 8523849851) (lf 140752455336016) (lf 22541129293829)) (node (lf 10773348927599102173218) (lf 107212584583192) (lf 1099008059235991614) (lf 10773348927599102173218)) (node (lf 614467) (lf 112161729380380) (lf 614467) (lf 614467)) (node (lf 8389369885) (lf 9371810780636921724982) (lf 8389369885) (lf 8389369885))) (node (node (lf 43432789794827) (lf 3219847) (lf 8707800026287440527368) (lf 43432789794827)) (node (lf 792728653582860428) (lf 139646432919587) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99740291179273090748661770) (lf 1144001175226744862) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693637) (lf 9371900862525073948744) (lf 7315693637) (lf 7315693637))) (node (node (lf 10134659219) (lf 3195179) (lf 1044926383753330726) (lf 10134659219)) (node (lf 29140480991253) (lf 1143993478645350416) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843434513) (lf 100059450884136) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429788193594314358860) (lf 1004400582834143244) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 88520954912905) (lf 3490135) (lf 8560081975002093977638) (lf 88520954912905)) (node (lf 11511056563710483300376) (lf 819749700382408728) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 974919) (lf 1008906383632629814) (lf 974919) (lf 974919)) (node (lf 141303419363565) (lf 1004396186532397094) (lf 141303419363565) (lf 141303419363565)))))) (node (node (node (node (node (lf 155653) (lf 132507192074417) (lf 1004410480183771174) (lf 155653)) (node (lf 119309428072601) (lf 3318163) (lf 8560090982201348735014) (lf 119309428072601)) (node (lf 105565532897460) (lf 1144008873553674264) (lf 105565532897460) (lf 105565532897460)) (node (lf 1777863) (lf 123156845822010) (lf 1777863) (lf 1777863))) (node (node (lf 79791760605864921497911300) (lf 8523833451) (lf 1071986468652433516) (lf 79791760605864921497911300)) (node (lf 125906229502117) (lf 10939072540) (lf 1153049061915164752) (lf 125906229502117)) (node (lf 46734412161093) (lf 98959939239964) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353237) (lf 8265096208204882935862) (lf 16980353237) (lf 16980353237))) (node (node (lf 9731956875) (lf 3318163) (lf 8781695088973470040072) (lf 9731956875)) (node (lf 1062946280693858444) (lf 12886237248) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893197963) (lf 1008900885134966814) (lf 13893197963) (lf 13893197963)) (node (lf 15906709733) (lf 139651399532616) (lf 15906709733) (lf 15906709733))) (node (node (lf 7748434236364146507923) (lf 3211569) (lf 936845490254381104) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 6715425569931664982032) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395921) (lf 1144014369366392872) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127639725) (lf 1004417075508805644) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 1204363) (lf 9445818464106941382832) (lf 1099000916034355242) (lf 1204363)) (node (lf 1946378261) (lf 3195245) (lf 1044928579018145834) (lf 1946378261)) (node (lf 4362559517) (lf 7822320290746845429784) (lf 4362559517) (lf 4362559517)) (node (lf 5973385241) (lf 16912842876) (lf 5973385241) (lf 5973385241))) (node (node (lf 900803498022609028) (lf 141304224719085) (lf 87970057535496) (lf 900803498022609028)) (node (lf 1035927981061849222) (lf 107212987236382) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 112155286781980) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348696) (lf 13422362682) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 44531361898509) (lf 3211535) (lf 7674638245168773726220) (lf 44531361898509)) (node (lf 130853293572238) (lf 13826023502) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912724082885) (lf 900806791725006878) (lf 114912724082885) (lf 114912724082885)) (node (lf 6912794663) (lf 8855446078252865290324) (lf 6912794663) (lf 6912794663))) (node (node (lf 83418980840616371454885892) (lf 3195197) (lf 1071964474192019524) (lf 83418980840616371454885892)) (node (lf 134702322458773) (lf 7379562399781945344016) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 1135012667535654952) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007367613317292) (lf 1071979316391034894) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 4630814725) (lf 13724936101522781798452) (lf 122607492382770) (lf 4630814725)) (node (lf 88521357598865) (lf 3309941) (lf 140749300023344) (lf 88521357598865)) (node (lf 69823350956087) (lf 9372080980121890029592) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007643) (lf 9298023803242437673012) (lf 1007643) (lf 1007643))) (node (node (lf 13624500363) (lf 141304358985975) (lf 7674593206973476683784) (lf 13624500363)) (node (lf 57727112224777) (lf 98967590559796) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 954876376337989660) (lf 57729796874249) (lf 57729796874249)) (node (lf 827427) (lf 16107044922) (lf 827427) (lf 827427))) (node (node (lf 88520417992841) (lf 3473689) (lf 6789140490831622602772) (lf 88520417992841)) (node (lf 16174686353) (lf 7084234350616960499728) (lf 16174686353) (lf 16174686353)) (node (lf 44535523139655) (lf 113260301500446) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789388489) (lf 1004379691844468744) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2080579607) (lf 3227973) (lf 6789194542823244169252) (lf 2080579607)) (node (lf 93696104730989123407855638) (lf 123154966773776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696403) (lf 1135020364117164072) (lf 696403) (lf 696403)) (node (lf 132507192058063) (lf 122606687879206) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 9597689991) (lf 2023543) (lf 122609505796158) (lf 9597689991)) (node (lf 303139) (lf 79167521841168) (lf 936849882932035640) (lf 303139)) (node (lf 141300197695649) (lf 113254932480028) (lf 141300197695649) (lf 141300197695649)) (node (lf 9224371956932425629850) (lf 138550545711156) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112711552835717) (lf 141304224555201) (lf 8560117987306438590472) (lf 112711552835717)) (node (lf 1053936882281627786) (lf 12215148598) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035209) (lf 819741997224230942) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925283) (lf 9372026958916594040896) (lf 1925283) (lf 1925283))) (node (node (lf 7674566190327676371080) (lf 3260709) (lf 801730904363253796) (lf 7674566190327676371080)) (node (lf 819754100241744018) (lf 9371657637358869921808) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8781650092016033906830) (lf 116559775957032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943787) (lf 1062972116733624328) (lf 16040943787) (lf 16040943787))) (node (node (lf 1253401) (lf 3490127) (lf 8560226089090658467876) (lf 1253401)) (node (lf 31339772813353) (lf 7822131139562495524888) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834406036) (lf 918833291573428276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946225) (lf 1004399484933111844) (lf 62129856946225) (lf 62129856946225))))) (node (node (node (node (lf 155659) (lf 141303419347177) (lf 1071979318001647654) (lf 155659)) (node (lf 7969822190145161576596) (lf 3473761) (lf 1044926379994890278) (lf 7969822190145161576596)) (node (lf 105565532881048) (lf 100065759117336) (lf 105565532881048) (lf 105565532881048)) (node (lf 2023635) (lf 12886310976) (lf 2023635) (lf 2023635))) (node (node (lf 84122371432583) (lf 16980599019) (lf 140753864745076) (lf 84122371432583)) (node (lf 1026915284114751620) (lf 107215269134364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943859833552900) (lf 1008905279020367900) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 794719) (lf 123157516910646) (lf 794719) (lf 794719))) (node (node (lf 10671497359) (lf 3547567) (lf 6493920523659648335884) (lf 10671497359)) (node (lf 11879637135) (lf 918844288233209928) (lf 11879637135) (lf 11879637135)) (node (lf 42336231399437) (lf 7822230222052832739358) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443613413) (lf 8855446073854818779212) (lf 16443613413) (lf 16443613413))) (node (node (lf 46730922074131) (lf 3195187) (lf 97867272798258) (lf 46730922074131)) (node (lf 7852171301) (lf 98965710602256) (lf 7852171301) (lf 7852171301)) (node (lf 62127843385361) (lf 113254932627496) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057823917) (lf 1099000914021089292) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 1597587) (lf 7852679219) (lf 1004403883784994864) (lf 1597587)) (node (lf 1302559) (lf 3342701) (lf 8560090987698906873904) (lf 1302559)) (node (lf 8389091357) (lf 7822347312344609701912) (lf 8389091357) (lf 8389091357)) (node (lf 15101272277) (lf 8264961099116549947444) (lf 15101272277) (lf 15101272277))) (node (node (lf 5033271307) (lf 1153060609606975724) (lf 140748226887688) (lf 5033271307)) (node (lf 57727112241189) (lf 954870333990141982) (lf 57727112241189) (lf 57727112241189)) (node (lf 6912860231) (lf 475164) (lf 6912860231) (lf 6912860231)) (node (lf 141302345441489) (lf 1135019264605519930) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 44531361882121) (lf 3440913) (lf 1044912086343729164) (lf 44531361882121)) (node (lf 62125695639569) (lf 15033983072) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912724033677) (lf 10603675678) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257831) (lf 131955623329876) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136283283) (lf 3244351) (lf 140753058922600) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 7600959357463881646096) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709085556881) (lf 954873077803057192) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826572574823) (lf 1004393986301149204) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 13221568645) (lf 139104664576213) (lf 1099000916571226162) (lf 13221568645)) (node (lf 123705863954577) (lf 3219847) (lf 1153035865627951152) (lf 123705863954577)) (node (lf 69823216705567) (lf 864777994168942620) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810635) (lf 112162266251316) (lf 1810635) (lf 1810635))) (node (node (lf 15944059559941) (lf 1153061709118619870) (lf 7674611221371986198536) (lf 15944059559941)) (node (lf 57728185999369) (lf 1409059) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877768) (lf 1008922871206674460) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 106994141370981130044981282) (lf 17046683706) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 114909770817679) (lf 3440925) (lf 747678906165018644) (lf 114909770817679)) (node (lf 132504104607889) (lf 9371630615761105649680) (lf 132504104607889) (lf 132504104607889)) (node (lf 100948774286038799349235726) (lf 9298113863140357341214) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957033582792) (lf 1004392885984198664) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 2080563207) (lf 3375433) (lf 6789203550022498926628) (lf 2080563207)) (node (lf 101717107957911) (lf 139647641436176) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728707) (lf 1080987063388209192) (lf 1728707) (lf 1728707)) (node (lf 16175194319) (lf 122607895838776) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 11208351879) (lf 17114783987) (lf 134155384815678) (lf 11208351879)) (node (lf 1351843) (lf 79169333968912) (lf 1153029269094957112) (lf 1351843)) (node (lf 140750441873568) (lf 327708) (lf 140750441873568) (lf 140750441873568)) (node (lf 8389402717) (lf 918834384642457654) (lf 8389402717) (lf 8389402717))) (node (node (lf 918828891447050372) (lf 1157564759124213952) (lf 936823494652968968) (lf 918828891447050372)) (node (lf 95119232770189) (lf 109964249595962) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262138234951729288) (lf 918821190502776862) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8929278100447367282850) (lf 7600977402648716738632) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7674638256168252833928) (lf 3211559) (lf 1044925284241702948) (lf 7674638256168252833928)) (node (lf 1089971177395601554) (lf 918813493921382416) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843434573) (lf 819754091852234792) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941613) (lf 1004380791624548364) (lf 1941613) (lf 1941613))) (node (node (lf 10330573028832560988180) (lf 3424597) (lf 1153051257985663012) (lf 10330573028832560988180)) (node (lf 31339772715033) (lf 810731499300388888) (lf 31339772715033) (lf 31339772715033)) (node (lf 729159) (lf 12081004596) (lf 729159) (lf 729159)) (node (lf 62129722695729) (lf 1004410480049553444) (lf 62129722695729) (lf 62129722695729))))) (node (node (node (node (lf 1138821) (lf 141303419347121) (lf 1004400584847409194) (lf 1138821)) (node (lf 1269787) (lf 3162467) (lf 8707908129171172032550) (lf 1269787)) (node (lf 3959840811) (lf 1008889885857628184) (lf 3959840811) (lf 3959840811)) (node (lf 1826967) (lf 13825835086) (lf 1826967) (lf 1826967))) (node (node (lf 110510650499205) (lf 2072701) (lf 8559919828922833928200) (lf 110510650499205)) (node (lf 10847144912192706764834) (lf 131952334995484) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125908377215173) (lf 1144013269854748700) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843423) (lf 139650191573046) (lf 1843423) (lf 1843423))) (node (node (lf 13892706443) (lf 3227913) (lf 87970325970956) (lf 13892706443)) (node (lf 16040419495) (lf 13423108168) (lf 16040419495) (lf 16040419495)) (node (lf 51132458639373) (lf 819741997492781086) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443547813) (lf 139651667968076) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190542357) (lf 3424567) (lf 140749435043890) (lf 46731190542357)) (node (lf 101716973740181) (lf 100065222246416) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178595533) (lf 475176) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127590605) (lf 1004393985898496014) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 1409359877) (lf 16443662515) (lf 1004410480854859824) (lf 1409359877)) (node (lf 10551960982613777367054) (lf 3441009) (lf 8560118009296671146032) (lf 10551960982613777367054)) (node (lf 8389042205) (lf 116558433779736) (lf 8389042205) (lf 8389042205)) (node (lf 15101272217) (lf 918833285130829876) (lf 15101272217) (lf 15101272217))) (node (node (lf 9597722763) (lf 1153060609204256988) (lf 738665109840494600) (lf 9597722763)) (node (lf 31338833174537) (lf 10939220008) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503843527) (lf 1144019866924613660) (lf 15503843527) (lf 15503843527)) (node (lf 9445746397716005191888) (lf 1008922871206674490) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 10035389073414974177288) (lf 3424531) (lf 747685509006147604) (lf 10035389073414974177288)) (node (lf 1369155862660448272) (lf 16912449571) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 130305886822541) (lf 105563719991326) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781927) (lf 139652204838996) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283269) (lf 3408193) (lf 6789149506826970382372) (lf 117110136283269)) (node (lf 31339772796967) (lf 7600977371862391160848) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178546321) (lf 1008918473160097832) (lf 132505178546321) (lf 132505178546321)) (node (lf 69826438291535) (lf 122605479116820) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 11074183301) (lf 139104664461493) (lf 936849883133509688) (lf 11074183301)) (node (lf 123708011454617) (lf 3359103) (lf 1062947375842574386) (lf 123708011454617)) (node (lf 1581121) (lf 10603446300) (lf 1581121) (lf 1581121)) (node (lf 2056415) (lf 9298086853637220974644) (lf 2056415) (lf 2056415))) (node (node (lf 9887797105876965343236) (lf 141304359002353) (lf 8560081958509419560968) (lf 9887797105876965343236)) (node (lf 1400875) (lf 139651064365182) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 1144030862041055260) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876163) (lf 7600977398250670227520) (lf 1876163) (lf 1876163))) (node (node (lf 97317584773261) (lf 3408159) (lf 9002812830075578630164) (lf 97317584773261)) (node (lf 92484965266054652776169490) (lf 1080943082922541072) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405666967695) (lf 9371954882630858309662) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315742763) (lf 1004400582565707784) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268893319) (lf 3342667) (lf 9002812838871671652388) (lf 10268893319)) (node (lf 828762948696850582) (lf 900803493189877784) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 64327135043605) (lf 16107044904) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773452495) (lf 127558315409512) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 7305658333200028598407) (lf 16577781943) (lf 140752455237700) (lf 7305658333200028598407)) (node (lf 1351717) (lf 13087408144) (lf 140750642249790) (lf 1351717)) (node (lf 1597507) (lf 100067101294620) (lf 1597507) (lf 1597507)) (node (lf 6241820701) (lf 1135007169977466934) (lf 6241820701) (lf 6241820701))) (node (node (lf 43431850270731) (lf 3162371) (lf 7674728314962298044424) (lf 43431850270731)) (node (lf 130304007577765) (lf 548922) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302231115) (lf 1080950779504033822) (lf 5302231115) (lf 5302231115)) (node (lf 7047258181) (lf 8855365006862502707272) (lf 7047258181) (lf 7047258181))) (node (node (lf 3422724115) (lf 3326247) (lf 801732003874881574) (lf 3422724115)) (node (lf 3557187621) (lf 1080943082922639376) (lf 3557187621) (lf 3557187621)) (node (lf 44535523123217) (lf 1080962874132037672) (lf 44535523123217) (lf 44535523123217)) (node (lf 13429788193594314408036) (lf 1004393985764278284) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 84122774184073) (lf 3408215) (lf 7231889380094826070054) (lf 84122774184073)) (node (lf 35737953443865) (lf 10200875032) (lf 35737953443865) (lf 35737953443865)) (node (lf 974931) (lf 900819992575541302) (lf 974931) (lf 974931)) (node (lf 13577312605488242360368) (lf 1071979317867429924) (lf 13577312605488242360368) (lf 13577312605488242360368))))) (node (node (node (node (lf 1138823) (lf 9445818464107210014928) (lf 1004417077522071594) (lf 1138823)) (node (lf 10671579283) (lf 3178857) (lf 8560081977201117233194) (lf 10671579283)) (node (lf 8254873643) (lf 7527136356769936703512) (lf 8254873643) (lf 8254873643)) (node (lf 9076798002143725928598) (lf 15033794656) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 7379382255801213173892) (lf 14020088513050675347548) (lf 1153002877594271752) (lf 7379382255801213173892)) (node (lf 12282290311) (lf 1597468) (lf 12282290311) (lf 12282290311)) (node (lf 125908377182341) (lf 954863182198259740) (lf 125908377182341) (lf 125908377182341)) (node (lf 1843297) (lf 1080969471201902650) (lf 1843297) (lf 1843297))) (node (node (lf 7600770206283894702214) (lf 3244301) (lf 747674508118507532) (lf 7600770206283894702214)) (node (lf 130853696258214) (lf 1144026463994478627) (lf 130853696258214) (lf 130853696258214)) (node (lf 100344237589254090412032012) (lf 100066161770526) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449944167) (lf 123159127523406) (lf 7449944167) (lf 7449944167))) (node (node (lf 46731190509573) (lf 3227961) (lf 107762877497406) (lf 46731190509573)) (node (lf 134702322573461) (lf 1080943082922786832) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912858284177) (lf 918839882200645672) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298240007368016167116) (lf 122605076463630) (lf 9298240007368016167116) (lf 9298240007368016167116)))) (node (node (node (lf 2483134469) (lf 2007157) (lf 1071979318672736304) (lf 2483134469)) (node (lf 999887088878043286) (lf 3178869) (lf 1044931877553029168) (lf 999887088878043286)) (node (lf 35738356244535) (lf 131951596797976) (lf 35738356244535) (lf 35738356244535)) (node (lf 761883) (lf 1135006070465839156) (lf 761883) (lf 761883))) (node (node (lf 10403045515) (lf 14093884496544902398014) (lf 1153011673687425032) (lf 10403045515)) (node (lf 26940786647049) (lf 123158389325864) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 927853678659469340) (lf 1646665) (lf 1646665)) (node (lf 9445746397715736690848) (lf 1144030862041055290) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 79724190736521) (lf 3293461) (lf 936836693356052500) (lf 79724190736521)) (node (lf 11879686289) (lf 17047249022) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132620) (lf 109961766567966) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129453998121) (lf 139653010145376) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 954862087049461892) (lf 3522881) (lf 1153012775078117412) (lf 954862087049461892)) (node (lf 34638307680295) (lf 113259361976336) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855378520966094717072) (lf 954876376337989672) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203907735787) (lf 1071979316793688084) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 1105927) (lf 1135041812513980596) (lf 1071979319209607224) (lf 1105927)) (node (lf 1008911880453079192) (lf 3473791) (lf 8707800049377184710706) (lf 1008911880453079192)) (node (lf 4362543153) (lf 100059182333980) (lf 4362543153) (lf 4362543153)) (node (lf 1728667) (lf 123157382692916) (lf 1728667) (lf 1728667))) (node (node (lf 112711552835723) (lf 141304358904001) (lf 7674647250169005228040) (lf 112711552835723)) (node (lf 10994736881380117200906) (lf 13087703092) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912455598217) (lf 1144046255204073500) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892547) (lf 9298086860234290741312) (lf 1892547) (lf 1892547))) (node (node (lf 114909770817673) (lf 3522847) (lf 1044916484390240276) (lf 114909770817673)) (node (lf 92487031319406406267060242) (lf 711647908646338576) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8781650092566125297862) (lf 139648580960286) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040960235) (lf 950373879711924232) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671546503) (lf 3359055) (lf 9002839860469435924516) (lf 10671546503)) (node (lf 1107986675685179542) (lf 1134990677302804504) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 134704738771093) (lf 819754099771097140) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372026984762366017742) (lf 17181179987) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 22541666230281) (lf 8389615731) (lf 1062977070374420584) (lf 22541666230281)) (node (lf 10773348921001831055364) (lf 864780748853870616) (lf 1099009158747635774) (lf 10773348921001831055364)) (node (lf 1614019) (lf 113261241024540) (lf 1614019) (lf 1614019)) (node (lf 15101305045) (lf 109963377180726) (lf 15101305045) (lf 15101305045))) (node (node (lf 43432789794823) (lf 3227907) (lf 8781587002582412951560) (lf 43432789794823)) (node (lf 1062946280693907620) (lf 927847087293972544) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893214411) (lf 810742501530304542) (lf 13893214411) (lf 13893214411)) (node (lf 7315693605) (lf 8855446071655795523656) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403094675) (lf 3244331) (lf 140748629737510) (lf 10403094675)) (node (lf 64324987412517) (lf 819749699845537808) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395977) (lf 954863182198259752) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091627) (lf 1004403881369075724) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 101715631349909) (lf 3359067) (lf 1153018272770555942) (lf 101715631349909)) (node (lf 106115288719541) (lf 94568201011224) (lf 106115288719541) (lf 106115288719541)) (node (lf 581655) (lf 12215222326) (lf 581655) (lf 581655)) (node (lf 132507192107217) (lf 1004399485067329574) (lf 132507192107217) (lf 132507192107217)))))) (node (node (node (node (node (lf 548869) (lf 141303419363537) (lf 1004417077253636134) (lf 548869)) (node (lf 119309428007049) (lf 3375457) (lf 828753595062485030) (lf 119309428007049)) (node (lf 864792845495992472) (lf 7822230218754297856024) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2023641) (lf 131952938975290) (lf 2023641) (lf 2023641))) (node (node (lf 79791760605869319544422404) (lf 8523833403) (lf 1099008066416705644) (lf 79791760605869319544422404)) (node (lf 125906229436549) (lf 13086556188) (lf 1153051262549065832) (lf 125906229436549)) (node (lf 55531042086981) (lf 864790088797028380) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980353229) (lf 116560447045686) (lf 16980353229) (lf 16980353229))) (node (node (lf 87420906365063) (lf 3326211) (lf 1153049057083326472) (lf 87420906365063)) (node (lf 11879669927) (lf 13087801408) (lf 11879669927) (lf 11879669927)) (node (lf 8634004080183119200394) (lf 11544018974) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443580645) (lf 8265069198701746569292) (lf 16443580645) (lf 16443580645))) (node (node (lf 1220629) (lf 3244337) (lf 1044931881311469616) (lf 1220629)) (node (lf 64325255864357) (lf 810727101656629264) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418129) (lf 105557411708968) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307900154029) (lf 1044957718492545036) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1335435) (lf 9445818463007429755056) (lf 140752455024682) (lf 1335435)) (node (lf 1946378253) (lf 3244397) (lf 1098971775351898154) (lf 1946378253)) (node (lf 8389140539) (lf 8265042148516679974936) (lf 8389140539) (lf 8389140539)) (node (lf 6510288969) (lf 17047060606) (lf 6510288969) (lf 6510288969))) (node (node (lf 1138699) (lf 141304224719069) (lf 936836692550746120) (lf 1138699)) (node (lf 26940786663461) (lf 810737553727979550) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172895966150788) (lf 113254932627484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457348688) (lf 1135017065582231610) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 26939175854089) (lf 3326223) (lf 8560081960708442816524) (lf 26939175854089)) (node (lf 1450033) (lf 14228676692) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 954849988058759198) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040927463) (lf 123159530176596) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980840616371656237060) (lf 3244349) (lf 1044949473497514064) (lf 83418980840616371656237060)) (node (lf 828761849185206420) (lf 8855301925681393827856) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 132505178579145) (lf 1144019866924613672) (lf 132505178579145) (lf 132505178579145)) (node (lf 1957999) (lf 140752454795278) (lf 1957999) (lf 1957999)))) (node (node (node (lf 9463472261) (lf 13724904574675183108148) (lf 1004410480989077554) (lf 9463472261)) (node (lf 106113677910169) (lf 3252619) (lf 8560172052492199690288) (lf 106113677910169)) (node (lf 69823350956063) (lf 86864103194652) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608356753915930) (lf 109963242962996) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7453250302387237781643) (lf 141304358985967) (lf 8560036922513145774088) (lf 7453250302387237781643)) (node (lf 31339370061833) (lf 100067102187574) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527527676485877828) (lf 13825064988) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 876647) (lf 1135039055815114810) (lf 876647) (lf 876647))) (node (node (lf 97316511015049) (lf 3522841) (lf 9002749779680795328532) (lf 97316511015049)) (node (lf 106114751766673) (lf 7822104113566684741648) (lf 106114751766673) (lf 106114751766673)) (node (lf 61028331806735) (lf 8265096195010743402526) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080992019110461640) (lf 1004380791356112904) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1677910023) (lf 3260741) (lf 792723698531827748) (lf 1677910023)) (node (lf 93696104703966975552176150) (lf 131951059927056) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 942163) (lf 1144027563506122792) (lf 942163) (lf 942163)) (node (lf 16175194343) (lf 122606956314666) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 10134560903) (lf 8523800691) (lf 127558314950718) (lf 10134560903)) (node (lf 319523) (lf 79169333821456) (lf 1044936275599540280) (lf 319523)) (node (lf 141300197630113) (lf 116553870016540) (lf 141300197630113) (lf 141300197630113)) (node (lf 1810525) (lf 139650057355316) (lf 1810525) (lf 1810525))) (node (node (lf 774698310208405636) (lf 141303419248833) (lf 8707691939896383438856) (lf 774698310208405636)) (node (lf 97318390292645) (lf 13087719478) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769540) (lf 86865311236126) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990851) (lf 138551351017536) (lf 1990851) (lf 1990851))) (node (node (lf 7674638247921714299016) (lf 3309861) (lf 828752502127525924) (lf 7674638247921714299016)) (node (lf 1089971177462849698) (lf 810727101253877776) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1712209) (lf 131952938975272) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 1071979315988381704) (lf 16846250155) (lf 16846250155))) (node (node (lf 31337759285257) (lf 3539279) (lf 8707908128071660404772) (lf 31337759285257)) (node (lf 31339772813337) (lf 8855148807692109463576) (lf 31339772813337) (lf 31339772813337)) (node (lf 9002984002601856041108) (lf 927840490828185652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913489) (lf 1004400584444756004) (lf 62129856913489) (lf 62129856913489))))) (node (node (node (node (lf 548875) (lf 132507057856721) (lf 1099000915765919782) (lf 548875)) (node (lf 7969822186296669536392) (lf 3490145) (lf 1098969576328642598) (lf 7969822186296669536392)) (node (lf 4228341811) (lf 9297978751853001097240) (lf 4228341811) (lf 4228341811)) (node (lf 1728663) (lf 13423181896) (lf 1728663) (lf 1728663))) (node (node (lf 110510650499207) (lf 17114816755) (lf 6124949611188743929864) (lf 110510650499207)) (node (lf 1026919682161262724) (lf 112163272884252) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747322053) (lf 1080962874132037660) (lf 117111747322053) (lf 117111747322053)) (node (lf 778319) (lf 9371954895824997842998) (lf 778319) (lf 778319))) (node (node (lf 113810124972175) (lf 3383707) (lf 738678309214519308) (lf 113810124972175)) (node (lf 16040468647) (lf 954873085252239432) (lf 16040468647) (lf 16040468647)) (node (lf 59928551710733) (lf 8264952079822667284510) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676933) (lf 123158993305676) (lf 15906676933) (lf 15906676933))) (node (node (lf 46731190509587) (lf 3227955) (lf 936846589766008882) (lf 46731190509587)) (node (lf 7852171285) (lf 9297969740255699828752) (lf 7852171285) (lf 7852171285)) (node (lf 62128917192721) (lf 116553870164008) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091597) (lf 140752454778892) (lf 139104396091597) (lf 139104396091597)))) (node (node (node (lf 7158066364012550996100) (lf 8255332403) (lf 116010288398384) (lf 7158066364012550996100)) (node (lf 10551960965571011592206) (lf 3162479) (lf 1153019372953288752) (lf 10551960965571011592206)) (node (lf 4362510365) (lf 113259898847256) (lf 4362510365) (lf 4362510365)) (node (lf 14564368585) (lf 100067638165556) (lf 14564368585) (lf 14564368585))) (node (node (lf 2885804043) (lf 1153060609606975708) (lf 6125057697579801018376) (lf 2885804043)) (node (lf 31339370061863) (lf 10940039198) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893181639) (lf 138546787074076) (lf 13893181639) (lf 13893181639)) (node (lf 123709622460577) (lf 1144026463994478650) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 44533509398541) (lf 3457297) (lf 140746884104204) (lf 44533509398541)) (node (lf 62126769446929) (lf 1135030264486920288) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306155323533) (lf 1134993975837933598) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577847527) (lf 9298239993616737894484) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516071190661) (lf 3326271) (lf 6272640672762163413028) (lf 99516071190661)) (node (lf 1098979476296204436) (lf 7822320286348798918672) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 132505178579089) (lf 1008916274136809512) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856897103) (lf 1004396185324437524) (lf 62129856897103) (lf 62129856897103)))) (node (node (node (lf 10000375941) (lf 139104664576181) (lf 140752455090226) (lf 10000375941)) (node (lf 123708011454623) (lf 3375485) (lf 1153055656837546032) (lf 123708011454623)) (node (lf 69823216672799) (lf 927828389891653660) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056413) (lf 9298077846437966217268) (lf 2056413) (lf 2056413))) (node (node (lf 42333143965709) (lf 1153061709118554334) (lf 6789194527430081380360) (lf 42333143965709)) (node (lf 89462576903014139050622984) (lf 1409187) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 99135754527527676485861384) (lf 1080980466318344220) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892581) (lf 1144052852273938490) (lf 1892581) (lf 1892581))) (node (node (lf 88520417976457) (lf 3473693) (lf 765693304674533396) (lf 88520417976457)) (node (lf 1080969475564863632) (lf 711647907975233552) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 100949364644900102929465358) (lf 9371900839435329765406) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957033566408) (lf 1004393985495842824) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 3691241495) (lf 3408201) (lf 801730897786585124) (lf 3691241495)) (node (lf 135802102669491) (lf 83565568294936) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990867) (lf 15033172008) (lf 1990867) (lf 1990867)) (node (lf 140203773485263) (lf 14966587454) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 13355835527) (lf 16577880247) (lf 17181696062) (lf 13355835527)) (node (lf 1368227) (lf 927831143100301328) (lf 8781695115361749106744) (lf 1368227)) (node (lf 140750441808032) (lf 138546786926620) (lf 140750441808032) (lf 140750441808032)) (node (lf 6510321693) (lf 954863182198292534) (lf 6510321693) (lf 6510321693))) (node (node (lf 918828891648401540) (lf 9482770506746634698944) (lf 1044909887320473608) (lf 918828891648401540)) (node (lf 130303739125925) (lf 116561319460922) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 927828389891735582) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1876069) (lf 8265060189303468556360) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 3227943) (lf 1098968479770247204) (lf 1204243)) (node (lf 1482805) (lf 927820693310341136) (lf 1482805) (lf 1482805)) (node (lf 44535523155985) (lf 98959939239976) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727060930661) (lf 1004384090159480844) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 84628054252196339615170568) (lf 3473749) (lf 1153055656032239652) (lf 84628054252196339615170568)) (node (lf 35737953542185) (lf 83566776352792) (lf 35737953542185) (lf 35737953542185)) (node (lf 974937) (lf 1135006073687605300) (lf 974937) (lf 974937)) (node (lf 62129722499121) (lf 1004417077119418404) (lf 62129722499121) (lf 62129722499121))))) (node (node (node (node (lf 1204357) (lf 132507057660081) (lf 1004403883382341674) (lf 1204357)) (node (lf 2080612379) (lf 3228003) (lf 8781695105466144456742) (lf 2080612379)) (node (lf 3959840795) (lf 10201022488) (lf 3959840795) (lf 3959840795)) (node (lf 2023623) (lf 1008922876307046484) (lf 2023623) (lf 2023623))) (node (node (lf 110511187370117) (lf 8389615733) (lf 7674485120582419595272) (lf 110511187370117)) (node (lf 10847144904496058220550) (lf 286748) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111478853765) (lf 100059450884124) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827023) (lf 9372080996614564446262) (lf 1827023) (lf 1827023))) (node (node (lf 10671480967) (lf 3293449) (lf 936836692819181580) (lf 10671480967)) (node (lf 16040419471) (lf 13423370312) (lf 16040419471) (lf 16040419471)) (node (lf 59928551661581) (lf 7084369466302363254814) (lf 59928551661581) (lf 59928551661581)) (node (lf 15369543845) (lf 116562057658446) (lf 15369543845) (lf 15369543845))) (node (node (lf 29138736029701) (lf 3506487) (lf 101165807681592) (lf 29138736029701)) (node (lf 134702591025331) (lf 9297978747454954586128) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912858316945) (lf 138546787074088) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104127590573) (lf 1004396184921784334) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 2483101701) (lf 16577880243) (lf 1004417077924724784) (lf 2483101701)) (node (lf 86441664369572064459407374) (lf 3457393) (lf 8781478938181588418608) (lf 86441664369572064459407374)) (node (lf 1423172670513905692) (lf 9298113859841822457880) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 14564270233) (lf 954862082686664756) (lf 14564270233) (lf 14564270233))) (node (node (lf 10403029131) (lf 2089087) (lf 7674584199774221926408) (lf 10403029131)) (node (lf 57728185999399) (lf 13086703656) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893165191) (lf 1080973869248479260) (lf 13893165191) (lf 13893165191)) (node (lf 8302034753247350751392) (lf 1080980466318344250) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 10035389090457605750796) (lf 3178773) (lf 792721505279934484) (lf 10035389090457605750796)) (node (lf 1369155863667154960) (lf 16912769148) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 8707854109071898132676) (lf 9298023791147809767454) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15503777959) (lf 9372081013107238862932) (lf 15503777959) (lf 15503777959))) (node (node (lf 810731505810817156) (lf 3440961) (lf 7674593222366639472676) (lf 810731505810817156)) (node (lf 31339772796951) (lf 8855355968876922372112) (lf 31339772796951) (lf 31339772796951)) (node (lf 132506252353681) (lf 13690830888) (lf 132506252353681) (lf 132506252353681)) (node (lf 13503584177088541573222) (lf 1004410478975811604) (lf 13503584177088541573222) (lf 13503584177088541573222)))) (node (node (node (lf 13221666949) (lf 139104664330421) (lf 1004417078461595704) (lf 13221666949)) (node (lf 123708011454609) (lf 3383707) (lf 1071954575231533106) (lf 123708011454609)) (node (lf 4362592313) (lf 1134993975837704220) (lf 4362592313) (lf 4362592313)) (node (lf 1826971) (lf 8265096207105371308084) (lf 1826971) (lf 1826971))) (node (node (lf 9887797112474035109892) (lf 141304359002337) (lf 8707655911099364409352) (lf 9887797112474035109892)) (node (lf 1342104577679573002) (lf 98966985719860) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 128107132035271) (lf 15033171996) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876131) (lf 112163071557696) (lf 1876131) (lf 1876131))) (node (node (lf 114909770817677) (lf 3440927) (lf 1153019371074240532) (lf 114909770817677)) (node (lf 92487031319406406334308386) (lf 9663905808) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 113813078204559) (lf 131951999451166) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255299691) (lf 1004403881100640264) (lf 8255299691) (lf 8255299691))) (node (node (lf 12282175639) (lf 3375437) (lf 1153019372147982372) (lf 12282175639)) (node (lf 1107986675685277862) (lf 918817891967795224) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 102762974726248130400632900) (lf 16912449576) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718439) (lf 129757338665068) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1122313) (lf 1144050111280365750) (lf 1062972121565462608) (lf 1122313)) (node (lf 55528894308389) (lf 1144003925214478352) (lf 140751447654462) (lf 55528894308389)) (node (lf 565315) (lf 11543199772) (lf 565315) (lf 565315)) (node (lf 8389369933) (lf 1144014369366425654) (lf 8389369933) (lf 8389369933))) (node (node (lf 43431850270727) (lf 3187075) (lf 1153029265873731592) (lf 43431850270727)) (node (lf 130304007577741) (lf 1597498) (lf 130304007577741) (lf 130304007577741)) (node (lf 7181295691) (lf 10603528222) (lf 7181295691) (lf 7181295691)) (node (lf 7047258149) (lf 8855392028460266979400) (lf 7047258149) (lf 7047258149))) (node (node (lf 3422773267) (lf 3424553) (lf 828753601639153702) (lf 3422773267)) (node (lf 3557187605) (lf 9664004112) (lf 3557187605) (lf 3557187605)) (node (lf 62128917192783) (lf 12080021544) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429734148749317144652) (lf 1004396184787566604) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 101715631349911) (lf 3424599) (lf 8560054953404329705510) (lf 101715631349911)) (node (lf 94298575369917379513745432) (lf 1134990677302902808) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 679959) (lf 918834391085056054) (lf 679959) (lf 679959)) (node (lf 13577312604388730732592) (lf 1099000915631702052) (lf 13577312604388730732592) (lf 13577312604388730732592))))) (node (node (node (node (lf 1204359) (lf 9445818464107210014896) (lf 1044957720505810986) (lf 1204359)) (node (lf 10671579275) (lf 3228009) (lf 8560090984400371990570) (lf 10671579275)) (node (lf 34638576115755) (lf 7600923333064909127704) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 1144037462198173792) (lf 1777753) (lf 1777753))) (node (node (lf 900799099506311300) (lf 141304224768245) (lf 738678308946083848) (lf 900799099506311300)) (node (lf 15503646887) (lf 138551552344092) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172896167502018) (lf 12214255644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332555800657) (lf 12885426234) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1187857) (lf 3260685) (lf 8560036924712169029644) (lf 1187857)) (node (lf 1071953479747289230) (lf 1144026468625399884) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100344827885064449117683724) (lf 9297978755151535980574) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047274535) (lf 131955220676686) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801187861) (lf 3277113) (lf 114359947362366) (lf 46732801187861)) (node (lf 101716973625493) (lf 9664151568) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353743) (lf 927847081589604392) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298240007368016167084) (lf 1004417075643023374) (lf 9298240007368016167084) (lf 9298240007368016167084)))) (node (node (node (lf 4630618117) (lf 68727329415253) (lf 1099000916437008432) (lf 4630618117)) (node (lf 999887088878043278) (lf 3195253) (lf 1062946276330946608) (lf 999887088878043278)) (node (lf 35738356244511) (lf 9372026936926361485336) (lf 35738356244511) (lf 35738356244511)) (node (lf 680011) (lf 8265006135112823734324) (lf 680011) (lf 680011))) (node (node (lf 11476787339) (lf 14093884496544365527102) (lf 6494001586253917896712) (lf 11476787339)) (node (lf 57727649128485) (lf 1335336) (lf 57727649128485) (lf 57727649128485)) (node (lf 40136939708425) (lf 954875276826345500) (lf 40136939708425) (lf 40136939708425)) (node (lf 843877) (lf 15033172026) (lf 843877) (lf 843877))) (node (node (lf 88520417992845) (lf 3375385) (lf 1071944682177413140) (lf 88520417992845)) (node (lf 16174686381) (lf 1144052856904466556) (lf 16174686381) (lf 16174686381)) (node (lf 8707854107422429315212) (lf 7600977379558972555294) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282160193960349040680) (lf 138554572243056) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 954862087250813060) (lf 3547567) (lf 6567806592340562624548) (lf 954862087250813060)) (node (lf 30239992635415) (lf 9371873810140984098832) (lf 30239992635415) (lf 30239992635415)) (node (lf 8855446076609906966672) (lf 1008919572671741992) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192090831) (lf 1099000914557960212) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 1006706695) (lf 1135041812513849524) (lf 1099000916973879352) (lf 1006706695)) (node (lf 1008911880453079184) (lf 3506559) (lf 1153035865762168882) (lf 1008911880453079184)) (node (lf 1441187619047669808) (lf 3892641820) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056395) (lf 9298167918430513791028) (lf 2056395) (lf 2056395))) (node (node (lf 95117487743109) (lf 141304358772929) (lf 8560090965708674318344) (lf 95117487743109)) (node (lf 10994736881380117200906) (lf 100066497347638) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107668906181) (lf 16912449564) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892515) (lf 116561118134336) (lf 1892515) (lf 1892515))) (node (node (lf 114910844559497) (lf 3178789) (lf 9002893894868871446548) (lf 114910844559497)) (node (lf 100617462112403) (lf 711647909854298128) (lf 100617462112403) (lf 100617462112403)) (node (lf 8191291231262545068174) (lf 9372080983420424912926) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726059) (lf 936823495659749384) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282224791) (lf 3408207) (lf 1153022670682914852) (lf 12282224791)) (node (lf 1107986125593821334) (lf 1143997876691763224) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134704470204565) (lf 98967589699636) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974385) (lf 17181696160) (lf 1974385) (lf 1974385)))) (node (node (node (lf 40133852274697) (lf 8389615723) (lf 1071984269629177960) (lf 40133852274697)) (node (lf 88255274414891845003001860) (lf 1008913529116033048) (lf 8560226106682844512324) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 123156845821980) (lf 1630403) (lf 1630403)) (node (lf 15101305037) (lf 112162400469046) (lf 15101305037) (lf 15101305037))) (node (node (lf 9961593089371192508422) (lf 3252619) (lf 9002947931467330224136) (lf 9961593089371192508422)) (node (lf 8707655931444491223180) (lf 954870336271843392) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 819749700785061918) (lf 15772262603) (lf 15772262603)) (node (lf 7852564549) (lf 123158724870216) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013707411) (lf 3260715) (lf 801737501433020464) (lf 12013707411)) (node (lf 3825639461) (lf 94567664140304) (lf 3825639461) (lf 3825639461)) (node (lf 62127843418185) (lf 1008906378532012072) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 116007872479244) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 101715094446217) (lf 3391835) (lf 6789203551122010554406) (lf 101715094446217)) (node (lf 101717107974297) (lf 954857689203769368) (lf 101717107974297) (lf 101717107974297)) (node (lf 974871) (lf 1144014372453990454) (lf 974871) (lf 974871)) (node (lf 132507192107185) (lf 1004400584578973734) (lf 132507192107185) (lf 132507192107185)))))))
set_option maxRecDepth 524288 in
private def p39858 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115c1dd82670836426c98c909304520c2c18490fd212e1c8c031829b12d64c6e47b89a3086d4c6616e835921fe1c54986c26d26194c4616e930521c643b422b90c506b243fc38a82670836426c136841126224c5e11480ab086e0b5c98acdef13454c4e136828ca623424c986c05105190d6686282dd260a438c1ac83bb21d94bd623e80590e2e128a50ec47d00b21c5c2524359a18a106c84d82dd260a438c97f90f508ee1bfc02185d506b243e438f82b725ea212c44a930d12d623dc4e08a1d091a1cfc28487df0ee21e8c87d530da1c60adc38f893d84ce0a52482c90512794bd615b871f04ce28f46b1c8f718f725ac14a435988360b7497f826d0e160a3402883591457424c84d8229145643d21acc2dd25fe43d420d909b0e160d6486e826d05160a340289093045231ec00a86ff1ac6433405593110a121e8436c87489bdf292c4bc4d638ebe0b9263dd09321ea2044515d0fb0a1e145c63d435984ce106c84d82dd260a438c0ba882d076a0d644c588f7147a4bfc87a86ff0baa211a20dc2dd04da015420d90fb0e220a3249bc96d121f29344c6441b80aa0b7498290e304da106c849890f06de0e641d290dd21fe2264135882d0df20a343688845147a23dc4c5892106ae105486680b905c924861d990ec921f015416e854184da0a2220dc41b219a015416e92ff01921db416e826d21ea143c28b828d05ba4c14871870b21f2358c15b83072189106e05593130192015416e930521c609b414887170e2a43d487f8517083514ee30483dc8a1f1504326853a88371db444c83831bde3794343854085bb09b417a82f305ce43ec84990cd261a4bd487a8717051e4bd487a871705ea43ec179909305ce433498680ab0eaa0dbc989909b126e43741cd90ff0df243fc44c909b007608a4055875504d23d7c7ad8f5d262a23dc4bc82dd083a106c28785198ef2035c5158a051241143e114847d0a12146428784a3094e191c31789fd0bca243c342867d140e1a9c66c5315807608a423e8919147a035c28484a70ba6212a49bc03b045211f40558269082a05d416e897911ee246449b80d7034a14242e984a6a6270dbc3aa826907320e9486e90ff082a1be444c882d05ba25e447b8a3d10894bd6179909305ce433405582f521f61d5413486fb0a2e00fc97a931121ba105416e897911ee246451180d70ef208a444c909b074a43fa988c03f08ee0e641cd909b21fe08a42ea80d7091a2474987ca4713894bd61799093007e0bd487d85170df611dc17390cd261a02ac3aa826904da0a3c369871521fe22643bc8a23144e23dc47f8979138a0b7424684150baa437497a909aa61b02ac3aa826904da005c01880590506015487a909b08ee1bec28b822901ae246448e88f711fe25e44e282dd091a10542ea90dd21fe4c1e41a836aa60b09b497f90f5260a00c402880552126426c983828b06de0e4c1d090dd21fe09ac0ba882d0baa08a4985c1a5260624da983c055213601448498031002e11dc13686d30dde1c2c3888715050e43e487d90ff0a2e175424689c1138a23dc47f896b142a24749839309a19a02ac11480d6a60f0c2c184830721fa425c86287530e3a018c13386cd053620b41d8836921b94c1697f90f504da0a24146836f073e0e4c1d086ef0e22426c86e90ff21f605d42ea826b105a22644248a3d260723dc4c5835b2603103c87652ff84da016438b828ca5fb291c4b152fb8dfa010414052f98ed2031417252f7906a0dac00b8290a5eb05fc1b54a1791fe285c36647a58cfa18b435b47a38f461b443d252f384d2018c14b52f192524bbe52b895297771c9c3a34bb58e1e22aa5d8d0b70716426a5d6cbad25de2ed42bf856917752eb69788bb5176215b45d652f1a5e23bc42b78ef4a5e3161c2bd8eeca5df16342c085751e112ede5c68c0900fe391a5dacbb5176e15cc5d552ed80c21c7c14b52eb9ad21cf470752e9906a1c1c42d52e78d2a1ac435788cb0cbe15723a7c74f1a79274e51c89d2a5cb1a5431985b30d6d1d3e67b873d1aad1d363a786cf0e994b8e34a85cb0c5a1872970c2b3054e42e296fc6950b2613f42af52dd8d2e4afa96dc0b905d2039a81ac4df09a61872819d035206618727bfcf7f1f02187296cc7610fb94b5e955824309e3087c01744eb89e21814275476388fa177c38984a68ec31d8c3b08664a5ab18dc10752d38c6e0842968ca09259f294c4f552cd8cea176411589ed93da2536524894ca59719bc11586a32593252c5298a08a58f13d428e52c58a0a15924f2c6990c3a2314332490b921627922fcc5ff0bf222f2961c697095e13f42c8855ea5831a542cc92bf895e158a95ec4af0d2a16642af52bb8d2a169433f86b4a57313f429b52b7a17e433c15b90d4a56b07c4959c95314ae24fa958c6930436221c11992af917a084e4ad8a1114bd0826109860904114ab63aa8774a557076410e8242a5531c1c3a352a78f064a963ca86eca5470cbc2c380cf026d4a76349821725394a863c287970dd94a7e56e8adb0dd94a762219298a5371a3431086690d490f8e1f1929b1cf20f9c72143e3984230341f18c08a5370fc41f58e2ea533073c11852978cd6161428e5295a1fa43ec3f290d2a5271a342c786290d514a4631486a0817702dc05d8664a51f09a420882d8a51b05fc1b4528b84ca09f2944c04f01d1) (ReplayFast.packedGroup 6 0x4cc448f47a38ef64cc416e90d3220224846b090f9101a3d7416e90d3266238d487f892100aa426c02c90f50baa358487c932f212608a442588950ef61c443d182af1acb4cb486247a380aa01643d1828318b51e8e6b287a30d0617a26b0c2c91aee0a0c6b449219c6a43fc3bd8711266209b46b0828f05de43341348d67073243744168415083625f447f898f12420d5a996c72d0e91359e99790930ef6358417790cd04d20b74869845d2662426c48fd339262d24062e985d5094e43d247bc0ab04d2268c4d488f7120225e448f82db01ae1d443ad850921fa1fec3ce484b8ef61c44997909305ba434c22e8e3521fe4cc41368d671096358414782ef0732433484d8269015608a401d843b1346269c4d488f711fe24044bc8a41123e0b6c06b86cb0a1221242e985d521ea4c0623e84a690974cbc84982dd21a6117471a90ff2662016402a90f5213608a42ea884a9acf1dec38883e11c6a09b486e8d671ac20a2c02a83aa9acf09ac3bd82dd21a6117499882ef267a4332515c0730c391dee3bd933500b211f416e90d308ba38d487f90fb113228ac6b386f9265e424c998932d0a12129c2e99343073243744168849148223fc4d3930108714d0e2e990ff11321be484d8229109710ec42589a6a65b1dec99a82dd21a6117471a90ff21f622645158d670df24cbc8499331268643741cc909b045210ec4d4890114524cb29a1c2dd21a6117471a90ff21f622645158d670df24cc44168bbb144e23fc5208844977738d487f90fb11321be416e932d21a51dee16e90d308ba38d487f90fb113228ac6b386f9265e424c87a8477007e145c9a48489097a4d0c4808a290ef61f7c3f69295177643e29a1d0f5265e424c87d8e3521fe1be416e90d308ba22645158d6726624d0c84d826d00aa0a3c1cc90dd105a290c42253499c6a43fc87d88990df20b7486989c511fe289c996d32d0ef54d1e23b848d1092271c9a2ca3114854d0e28b803f08ee226437c82290baa10ec246930f134d28ae99792ff1ac20154515532f85ba434c22e8e3521fe4cc413680511ac20bb417c90cd21f609a444c8d67051e4cbc84d839921ba4cf620a841b262b4c5421c532f85ba434c22e80511ac20be471a90ff21f622646b386f905da43343aa8269265e174c2ea90f508fa129c2848779144623dc4bc933908354cbe16e90d308ba01446b082f91c6a43fc87d88991ace1be417690cd0eaa4cc499782c9055e43e4862933d267f1dd4513884b91fe2904425533d8e5a1f7c3a4532f9c6a43fc87d88990df21d5416e90d3265a35aa6bcc50901d135ae3ba8333268228926b3d0fb26620b74869870b050a43e43f682c91aea35c49978d789ac30b74869845d1c6a43fc136828d0e161c4487c90fb0fda0b2444c8d671ac235ac997c8e3104d28b63aa8269145938d699e871505ba4cfc17782ed265e424c9a18e3526620b7486983a507420e6c84d90e321ba08a401d845d04d605d421b89a3134a269c47b88fb11fe262c4c2893925ee0ccc1f681a09c6b424c87d9331266a43d428785171c694d0e38a826d268a0a3c00b930726854d161cd9343a60243729a0ca4d13094cfe38a933105ba434c136828b051a0e941d0839b00a2426c87190dd212608a422e930104d610dc4d188f71316248497b533d8e2a4cc416e90d304da4334134933d05160a341d283a10736014484d90e321ba424c22e8415262d4cf686682690e2a4cc416e90d304da4cf487d932f0eaa0c0499f805108360a3c4bc897d074a0e841cd88f711fe426c87190dd1306288c4c7817508ba0cdc97b835b0666047c1d883b50d860b24862877721f2142439680e9003a0a9299fd0cd0e2a0b74136841506024374028839b051d4cf6866871504da4cf420a90dd07364c1c00b828ea67b0be484990cd04d24cc416e90d3267a0e941d0909b21c6117498b533d85f2424c86682690e2a4cc416e90d304da0a3c02a909b262e4cee22c90ec945b02ac28b8a2ca67310448764a2d8eee288c47b897905b524264848a2ca66f292c4b5533584da016438b828ea6671be423b803f0a2e12344218778a6634cc487f836f04da0de41c790dd213601540bf828f0da60daa998c36f04da1c54147801700aa426c1bb930721b94cbe87d90d3265b1f7c3f6929521f24cae3938748a6530a5c0319096a64f23fc4b753258d9a242450d532383fa429a2adc47f00de156c39884baa6431d5416c531d86664c6e4b58a4b13050a8e376802f05461bb4017887503c20f72982c8a52201106e1ac82d921261d5417c90fa86b302ac16b42dd85ba4c14871841b21360e041ac531992da4c46526897a86b343b41ac931126364c62988c26926214c6e2089310a633106c84d82dd06b24bfc87a931921fe175437f826d26360054053828d0e2243ec18390cd0eaa0b7c4bc88f7147a2264425531b88360b7497f90f5263243fc136931b00a20a34388931d21f54c7e4c58a4b14794c7684d85d50dfe010c23b88991096290c48089c7091a429c284815501d14c6e20d909b05ba0d6498290e32126115c183931721994c6620d909b05ba4c14871826d0e2a0a3414580510736424c86e822902ea103c1d9845706aa4c6c4c55311860e433297bc17506a90d66876835921fe1c5416e826d2622103c86e839b25ed4c4616e90c521da4c44866930521c6)) (q (ReplayFast.packedGroup 6 0x114020803d21ea426c849847d0bbe0b7226fc2650e020e3413d427fa18a434c1398171216e09944b584df04fe0dbc1ca8397213643fc4248763a19a4ce43b1484982e242dc132804104f2258c5238a270e0221243b2875f124228b2424c171216e0994869804104f2258c52389a7123a258452689851092424c11480d3212e02fc1728305062e43b487e84590e460ccc14b87e9001243e438288fa909305c485b826521a6010413c89651462290c4b18a47144e258452689850e0202e417282f121f62264516831721da425c22c806306620a5c08f86c70d921de442485090baa03a402990f4945b43ec87e9295115b1d4c3ba40d38152048c06944df92f225ac0b890b704ca0ec426f82930d8e1c8c004806321fa425c16d8317219909fe139827f06c91d8e4bc896b05b20b5c3638009052d09fe1398171216e09940128017005a05bc0c1817f213601043b183670da61b844148839106a43fc380839104fe258c4b28a471462289c49d8a43145a0b940b890b707221c0498190fb113222b43bc530382e242dc1c880411eba3d841789093045206942e985d521ea05cc2534a2d82e242dc1328979219a4ce416c476382e242dc4bc896b218a099436382970012018c3b1909691ff099416b476382fe426c01290d304e60d9c369883521fe1d8c87d8171216e0e440b890b700820994360827f12c6291c4d3891d12c229344c2875111f6433499c82d691f705c485b804105ca0bc487690930452116421d80d70666225428487df0f391d8e3aa8753219a0c5c87e44df82e242dc13283b107964314153829489a702ac0b890b721da0994269841105ad134e4af8171216e00f487682651eba3d844be88ff131e1d8c86288fb050209e436186ef0dfa1c0437b8703054e0aa487d90ff21f243d486990e310221d343a484d309be1b6c36f8729082218741b490dd077a0d5a1b4c397079a06041b448fb92fa23fc4c78763218a25ec47d896d12be0b540b890b7007a03248768a2d06054bce81a861d0e561d2a516c36f02e242dc1328a2d21fe4bcc94586bf052a0ec41de90dd04e620d49468bb0a5e71c341b78171216e3d747b082a705520ab486990e321f220445d887490e9a0dd436d86df0e561ca486e928d10c20f346b3c62f0c3928b60b8838d216d1d8e4af82d502e242dc01e80c921da09bc6b390f90e5a1d8c86e8f5f06de4c0c97990f5145a43ec9858705106a4cbc3c8885ca65f1c143a44a2d88ee05c485b803d144627043aa8a2d0a2e4ccc3ef848921fe12f495452f382e24bcc18153238bbe06f2979c72d04de05c485b92f326170e3487f52f38e1211f41b7883525e54c0e1b78171216e1bbc37e87010e0643ec87f90f5106a11f4979d2a110b93d7e396826f02e242dc13282810dde1bf4380870321f643fc87a883508fa1bb43c087488ec7359c87c872d04de257c0b890b7007a099420f8e3505021b0c37786fd0e021c0c1ab835b21f643fc87a83b102ea0a9484d80130ec61e4c3a44e3582e20dd485b4d6792be05c485b803d04ca1bdc945828105863584871407380e60a926b2c0570ec535861b7826f02e242dc5d88375071a437487f83cb106a4a3250fca47143d2eee134841108b24c5a522c00905b5246e526891a9483226487f4a03a1f622643bc494792fa4c9c97949398eb643f2490c89921f523d647a8010923f048c19848f991f20042486c465214d23de52389a6916b099c1dd829505261c8c03190fd062e425a362ca47144d14c640691008a4f174c2ea90f50a2b11f416ec535094d0a2631785e482e714c4293866482e338d487f86c5051200c4028805900aa424c87a909b02e2226487d87111c6a43fc3628289002e438c1368173105220b486e839306d505ce1448055213638d487f805921ea17540289093045200c436290e3266205cc1c990dd04d605d498541739c6a43fc362828900620144849805921ea015484d81712202226487d889504524cc416e90d304da0a2c17790cd11ee05cc87641a79496262a0b9c459082210da0b8c22926620b748698f5f1eb605c499d843a82e3175437f8477134e23fc49c89c5148206940d3848b091a21240b881730c561454286882b0c8e280c3d1c1f1083724344a342899c6a43fc20d90fb11321be43d1909b0d8a438c99882dd21a609b414486cb105a43741c99335051e43d438585d521f21fb499f42899c6a43fc20d90fb11321be43d1909b0d8a438c99882dd21a609b445a90dd07264cd4144828f21ea1c2c2ea8043268e43e442485170fda290484988ff05da289c95690cc916b1e8c84d933104d605d498188b4920b197c29e4901909206944828a44916b38d487f841b21f6226437c87a321364cc45118a3d1092174c2ea90f508fa1c5c25385091775106e3d1909b0d8a438c71a90ff266209b4388828d051e0bbc1c990cd21ba09a420a882d02ea0d6c20d898f148e25f2456c8490a1224023d1c6c521c638d487f933105ba09b41cf828f0e161c4487c90fb11321e8c4138e650d8a438c1cf88e310974c8c20647a3a1f60b7486987ed0d8a438c1cf93311cc51dee456864f11691b1671a90ff26620b74869845d265e424c3bd87110f461b0436186c50de61bfc87c90f525fe4cd417790cd01560b6c4be88ff131e212c84d839921ba10541ab9101076a20346b2484ba126) (q (ReplayFast.packedGroup 6 0x1d8c84b47518536002416f44d382e242dc132840506de0e8c97d909a88b709944b1896f04fa000414941a1a1da116c8628f5f12be292c4bc896b0342438c0b890b709a6434c15d8265077622d414a8293219a1b1c522445ba1da068487184d321a6116c3a88171216e0aec1398265251e43341898315212e4b9c84992f321f64a5437e833325b609ea973c1a121c605c485b84d321a60aec97352f38ebe02e417882e4a51f3d7c4af8a4b12f24bcc18c928ea5e7248487e52e782463d7c19892dba68225827afc1a121c605c485b84d321a60aec1bf8de081df030c33240eb81d600540774a2d860e068c86648f791ee258a269ca0321da134c0d090e308ae3832501d0a708ce440247dc81126451d460d090e302e242dc1c283872136149c87f44d38342438c0b890b704ca0dfc26990cd05d60ba487d87512125149e1398a0289a7068487184d30a4e4312269c1a121c605c485b837f04ca28b416190f9061a425c87680af08ae104416b897d12f2291c52589631346134c47d843921260114020889505ee43d484d90fb0e12226487f8835073a2172516c1a121c605c485b837f1bc2257c5258979061e28b27aec75b139137860b890b704ca378271bc06304ca38dc14b86bf0d8e09ec20389c89c6f09944b5896d149629344af897b04f61b044e4452782e242dc154826521da0eec1bf85271496257c6f0c27b09be09e437e90ff05ba43ea6b1c6050c0e4b9a63dca3113512ec644488ae940705fc1ce9306939302bc16d48fb8342438c0b890b704ca0a0413c86f7055243e47af90c4908f19f42f247518dfa00f4140895f149625ac299c171216e0c1c86290ed055222d2293c96b12f214ca0d1c171216e09940d144a78d8e0a6a203cdef12bd068e49081a305ad0f3650289c884ff4cdc4af41a3815e43f41889096834309fc501827f02e242dc2938273079a0d9c41a90ff06ca05fc84d839104ca1c04020828112ca28c449d818302de0684203822903ca424c25381a2879b0f2c86283cf079a0ec4293827f04e605c485b8f5d1ec231ec87f8835260e05fc84d8bb100821d4447d90f91406211a47dc171216e099437b871f055a23ec1404847881a21744308685108d31ee87683cf079a149c13f8171216e3d841c68c7b1ac643e46f08c85190e10442208427219a325464988890616234a6f0c171216e0e3471b8e331bc2104486682e9212608a4425909a9c6f05c485b838d107a3d747b084252202429c40d874d081a40d431b81fd21ea179c84d85d51c6d35e66b88d6f084a316a6b1c171216e0f2c86283b10e3e0ab426f88fb92be292c47d4c7b84fe280e231910091f705c485b826518f5211e31892f30bc51d460b890b704ca1bbc383828121f2257c38f82ad1ac50686293827302e242dc132836706ca20d40b7817f21fe426c380804107220a044b28a31127606840f284068a4f05c485b839721fe1c041ca909b00820dbc13f827304ca0a044af8a4b12d625e442387510a4e0db41d883cb21da431429990cd01724cc43b2830921fa425c391876380c60a6a299c41105b20b5c36380090535149e0b890b704ca1c041b780410502258c5238a27004a005c853815525b6039c07490cd05ee1d8a253c02d002e00940b890b704ca1c04020828112c6291c5138f5d1ec2174c2ea90f5094e4334293870f21f6429c44c875502aa35e43bc44a785d24cc497c86d10ece129c29986648a4f175487a85d3005a005c0b890b70e02129c29387638a1243ec44c87550ef11d464238171216e09941cb90ff0e020dbc1ca909b00820a044b38a0513922594518893b12c6291c48e8a2712be292c4bc827f04e63d747b090930452280c8628763055a43e499688fb06da005c016816f030206942e985d521ea1d4438484a5206a4ca639486ec8ea31b443a88509094d23ee0b890b7072e43fc3808395213601047ae8f61079a0f3c3a684bd206a23ea501c27f061e0c1c87e90ed124243323b1c395213605c485b8265072e43fc380836f00820a044af8a4b12d609fc3b18a030e460c2c87e4a0382e242dc132830926511d8e0b890b704ca1d8a3a8c75102e242dc38080d7015643343af8a02a6630ba417248ad8fc222b2984c8990ee9211e13f836f072a426c1cb884721fd290e259802e908f20a437086d302e242dc132870100820a044b28a311486258c523891d108a211c44a88990baa440487d90f5102a1e743cf85090a6a0bac9849092a65b05c485b87010fbe201440890fd21f62264456427f84e605c485b82651eba3d84869827f054e0afc86290f907961cb4152801f00e20d941b6836f072a0e5c3698837213643fc02087010502259c3a58a05097a40d44e488fba1ea11dc2ea848a86d3099405782d712fa291c4b1828084ff09fc1b490d304fe0c5487e90ed11f61f7c94a87e921f24c8e382932ca61702bc47f5303921a4402947d097015e21221b4d0cd06d2257c5258979109202bc84b8319145b43f487689218eb64a3a47dc36908b225849a0833281a708a4069484982e242dc99c88fe84ff09fc525895f06d305c485b826509be43fc1cb836921f61bf413d827d176200c4022817f264643d21b4c273106a0da41cb8171216e09947ae8f610e1a0b7413c827d17621c0c37b928d21ea43e41e7847d00ae177c81a84a485bb1c340b890b70062) (ReplayFast.packedGroup 6 0x14ce52b89b2894f075c22dc87307b10dce4a98a5712910da634a87a485bb087c11e427d808a09f213bc683091e178a0d1c08512d6292c48841a18e6e1cd430e407390e62332005c26f0e6e01ca003c1a3000e434c87681a121ba05c485b826505ba002c862827721f20afc6f0895f12c2292c5268979131626141b4835b001a23fc866831521fa1fa422c833286d30b7400390d302e242dc13b90f9057e37844b18a47144e2584526898512be292c517898b12f2002c86281a321da068486e82650d961b2416c90cd062a43f43f487b70666111497b8533213509de16e8171216e09941b982770dde1c24140804521e909de00390d304ee0b741b98de1065a0da487190ed08b2068c0d090dd02e242dc22d909b0ea2129c3b188950872268c4d48a4b146225e451485328ec7068486e8171216e09943b1835b000a0a04381870121ea43fc1d1879e8ec7068486e8829105a43fc1d1885c894f099436086cb094d1d4600390d304ee0b741b98de1065a002c862811f02e242dc1328991146228a44bf85330d820a040188003007a212484990cd0172039c18a82f121fa1d4c87d453385ba002c8628277023e068c00390d302e242dc13282d9219a0c4c84b81232126013c05c80e701d20bc428490fb0a631bf43bb445b85ba0dcc00590c50e5a05c485b826525f643ec298874886e70b7400590c521da001c86984590e5a09bc13b811f0346068486e8171216e09944af89631496291c4bc898b134e10dc21c837308b6426c0ba822925ee0d6c84983b110521b2c15282d90026007401190cd01ce134e17186ec88b744040d182dd21da001c869845912c6291c4d3843906e6225400590c506d2438c3968f610e92203487d889921fe0e8c486876286e71c143838a4121f50da6876800721a6116416e81a121ba05c485b83b3057637844b08a4d13360fe213bc00721a643b422c82768017001c8698171216e0a9c0d090dd21da0ef40d182651bc2257c525896b13160a4c005835484ef068c00390d321da068486e8171216e09941b4909704ee431418c831321fa43343ad82d912f629344c28331066e0afc3ef853284ef0ef41538331130e291c13b845a86d3001c86990ed034243740b890b704ca0da486283bd054e018c198931b05250da61b4837321c644043a88a471ac2134a3cfc7130bbe218a3b1c707080a10343a4886310ba0f4c0fe88010f4a20cc46988ec8ea3068c00390d302e242dc4be898726160cc419b90cd057e1f7c18a8533a1f24c8c94a44d38346001c86981a121ba05c485b826512c6263c6f082bf21f21cb429981a121ba05c485b87070e92203487d86fd09a60ec440d4373800e434c0d090dd02e242dc1b982bb06624b6c6f04533a1fe1c0441684a686d3001c8698171216e0b741b48987148e258c6f082bb2606438a1b4c2dd0346001c8698171216e0cc419b82a7057e1f7c86290f90e5a1d2437787050e124a5487a8315008a0da486642dd834238d486e42958e0e1d220d1d0ed0342103c86e4007a1da068486e840f0342437400390ff105a05c485b870106fa09940d190cd052a431418682dd212e02bc16f897d148e258c4c784a78ec60d6a14ac1a3219a068486e800721fe20b40b890b706fa43b413283bd06ae2644518897112fe0a5484b831121fa1d6c3918750852b02bc03184a705bd068e0d090dd000e43fc4168171216e0df4876826506120c1c1859097218a43f41de80630e460d5c49b829a800f05c485b8533000e1bbc37e86f721f643e440881a305d61d7c982879e834714cc00390ed034243740b890b7219a107c4259097061a43140d183bd12fa291c13b41a3a1da068486e841f034509de36186bf04ca25bc4c7829504ee0d5a425c84b02e242dc29980070dee43e437e90fb01e223ec192484b8a66001c35f90ed034243740b890b704ca0c2c1878311219a431484b841f077a018c057829b26320b7a299d0ed034243740b890b704ca1b1c16e90c5077a14cc87e830b0622433484b841f00c60a6c4b68a4d12f6068a299c1a121ba43b42078171216e099416e90c50d8e068486e90ed077a1d6c8668309212e018c14d896d149a2634365837506ad0b76183830f12724332003d0ed034243740b890b704ca001c38d82dd07620ef41d990c521c60c1c187830d219a43f484b841f0e3a02bc87c82df0e0e25f447d8749148e43ec1a1896309a50b7638d82dd21fa0c3c862871f21f21c1c1aec8050e910b7636490ed034243740b890b704ca1c8c8628307061a433484b841f015e0b7c4be8a47131e0d741ab8a0302ea0dbc1b9909b1096438a003d0ed034243740b890b704ca0b7487d8007143626c44ba89810a6643341848307212e431403183bd0535001e16e90fb21da068486e8171216e001c526896112f6263429990cd081e068486e90ed060e43141de8171216e0dd440dc26506aa1d8e00282808a67099420f9320800f44044b6800721f2206c38390ed034243740b890b704ca1d2439690c5077a0a6c0008762800f25b416e90fb02e242dc132853321c61d8c003804500821b3487a909b10521c4c1d185df10c114ce87681a121ba05c485b826506e614cc16190cd083e4c84203827a8283050407342dd85ba1d8e0d090dd02e242dc1ba90ed081e0994140895f149625ac4bc82d9145a43348628309077a)))) (q (q (ReplayFast.packedGroup 6 0x8ee34d823a847b1a6c11e423f8d3608fa468c69911a128d63198a34a5e709c497952f984e24be295dc63325754aae34d92aaa82b0744105541382224b7a9dfc0a3277d5046064813aa81f077c121c69b04855036258861ca81708bc321854ca8130724948c6290d1a07c486e9290a80f13f429e47a38f46284aa02c29f0e71500e023809aa803057405153ff80ee07ba9fec6db0e9117862e588530bc14fee3be9358a7f31ca43a553f78d2e12bc30e49a1934225529cac20d042206ac9b2498b8d36262a982c077090613a251ac6950cfe169435b49c58d1a0fb49ca46c58d8a27124e8c217219924de3fa8a3513a122d634a9304898f22d426341078d1a24da081c103020e00ba9fac4eb09d21c1c3958748a7e7026427446a58d1a1a929f8c67f0b2614da9b6c3ff03664db29f7c693038a08c29f6c57127614b9e13692e6a7d7061c0f453e98a66117a9f3c88d11161bb29f2ca4913a14f8e86e81e8a7c318ac0f849bf91aa22244b54951937e25429cec681273943ee32890faa7bf1a0499f53dd8f9a4afa9edc8d51112273a9ccc88927314f669ea8e0ca7af1a5434088e10d71295652b869114aa22f299cc6952671273e34c89cea7ab1094704498f948e263a9e9c78f0ef54f464438691089621ac45e53cf8cde221c10c844d0f3f1e7c9e6c5f10bde25329e5c24503a61a6c1a2810d02d608ec0468093043a13c29e4c1d30d361944086823aa67f1a54126933ea66718c499940738d3601ca9e3c9dd13994afe34d92bea78b038401752bf82364afa2ecc5c50bb14f0e34d86810c6a092435c53c1819e161489853bf8e7a43529dec6950d721ad49ddc5b704b14ee633a93b7832a206a9dac08102751b2634986c8a7671d749ac492d93a229244965283890a4a0a9d8c4ab09994dee33c937a946b292451a53af84a64b929d6c3e90656117a9d5c26d07510a361d4828d0755240e0088a0512054ea6337821721ff1a4c87f533390ae4cca9d3c1c503d917962e586850bc94e9604c85b502d537de5be80cf1bed4a66349844f25314e8e2e281870bb50a3602a828ca743082410581d7080903b631b809902da05ac05a80ed00a6013c27490c98c32082a498c9bf126142ee88290bb055a43224eeca5713b94e7e39387dc83e7011c07341e983e617c40f4539d91c24d529ccc69927313d7e2e58f5ea737033c2b7813684ef172c13b539991aa1f2c4674a37947228da9cbc6870f1e22aa9cac1c921c5178624a85e08513172c342885705114e4e36e802ea72326cc22f53478c4a4d1a999c5cb0d0a4cca95bd1fb059a4ada9c7c59b25b94e3642886eca7170ffc25353898b964cca9c3c887255f11344a6c691255d250e33c80cf128625341155385907a22ba9c1d3810756214442c86eca70306d40d6802ea6ff186430b83d8a6fb1a14459537b819e08aa9bcc8e326ef0d0c2355375835600ba9b9c0f1019204d29a0c7cb11e50f5e346866d10f64d021eac3d50c360f5a9b8c8dd08d94abe9578230a6df21cc466536d83ae4dae318820c919b1a6446c88cc8d9308c4364845e931b1944324898ca6d3026496953678d2a239c99f5365812602340175363869a11ca9b0c4010422083402492da9343294c4d0535f8b8a12142eb499394ae264a9aec7d126b14d6e05a802e93e7295c4f98600a6b321b443886eca6af22bc458875d0e1a1e824a5c6451295179631885e4a6ab1a542d886330d6926f64df89bca6a729744f1ca3913c54d463c7934f8b5e14f29a6c771019e1482466c88911994d2e03f81f0a693215c34288aea68f06540f650cd8d26113c8665343880611ca9a0c8bd12f21a9299fc5b70d754cf64729338a677235c99cc6810d714cce0d985e48d43189c2c486a0a663168c2b1532d90f6252a982c67f0b561ad2981c5fd03d54bee03f81eaa5ef1df444688aaa5cf1c2c14552db8d364b6c0328240a5b71a6c4c882dd043a00ba866c87b219a4a6294ac6270b161a8a49bc66f126d4a3e0868262a32f194433188b2908f172c42350ff926e0714509823112bb26fc4ae50fd8cfe16b435b50fb8cc622ba87ac38d23ad43b61e2899594922652871c66f0c5224dc0f690dd9416434e52489429c6b221c71a90cd8426252a299c53314a9431634c823d0cc623324ccc1c9089243124a9c99912a54316314868d04362904118509b9122223c37650978b961a0c2f250938b9617927afc48f0bc138d60e788fe9bc3465c22e91829ac3172c2f04a0f9422283a528c17f06c9291639a894094834acc0f64a2d838a23fa513c6990f962342052c1dd09661872051c0a30026029250dc6991199280e3e887d70dd927ae03f84c8939f1f2c46547c38f7a1f0c37649a987ce0f123cfc6910f3d266652b8a0693231a6c4c6c1df04791e7e3528a0714ae254c52a879e9317087c081823a903718942e2881a930326fc4cc497b90f64a6c4a58979940e25c652b8a549053171441e882892df0484115496b8d0e1e3c45849638d2221ac22288bc92b7281c94d494b8d2221ac22788bc92730a7c1ef49378c521a92488c4af09dd24365298a5091ff1a4c21f821b046123ee26788b593d6294c4e7484b8cea21262e286211053176c968929a9037176c0f687a593d6294c4a0479f846217fc45e476383ae08323a8c0f902711cde508895a8e6b294c4a546c992a6) (q (ReplayFast.packedGroup 6 0x2ffc3148e16980318943108c00a9c301f487147d5939625a23e7c7d50f9e1bb2a6fc70f0945537610b9298a9b727742a654d9842e08c2a6bc4bb0c3950e607c9438a853073ca1454d581f25122a69c86b13aa296aa4bd497045d534625b811925bd533e9cd87e50a41533650b89a6a5531c1c95494cb8db62172964d2c90d49532650786a4906720cc42e54c78f1e1e2425154c5816a039aa61c1d704215306257855ca97f190429054bd941e1a9a9fdc78927f552ee27a89b0a9731e3c2d78826a96f014c25054b58c360832a59c6610a7952c607c8232a95f12ac96d49ef93de176aa56c4a50e1e14f2a55c2432953044c08b802ea87f165427e943ea94f51d445952b98b2a4ae2a52c7a728d5528e4a986a2a943181430c820ea93f13ec008549d8e2e4c02a4dd1a722f20ab48b552e9874e4ba41d7549993c62832a4bc5fd0a9952562b592daa927112410d9416a8230cb4a0854918f6215442a785fd291f190c117548d8e6a08aaa45d0dd25ad522630b8564a90f033ca31548591122354a0d54838cbe22caa40c9e314ba230247dc4850ce223ec2ec547f889a4fba49ac691039221ac49a8a5f117551f62a59353117551ee0e280f903d629268698a48a8f3186c11e5409a812176aa3bd3e509914c0e26784cd0baa4c0a22dc1df08b551d632f853ea8e721cc469498981e2090a481c903131150a610d9428a8e3027400f81b6a8df296c0e489d4a8db278c4ac481b8336206a9d1c83d274551ae43d88baa8d30134023850ea8cf197c29e94658a6e014c25254638cf21cd44ec822b0c861472a30c04f01cd517ea2d945da54e22caa2dc86f06c220eaa2cc6411175515e97789711297252c94c4a4d91ae2224a0d47bf8c5a2932281c6ed0a061efc2ae5455a88e4a02a29c025036d106e20d8a60a8a31b6c42d542d83b650b2524c95713c229223b7c76f113915663b085590a0d513e257855ea89b2224478544b8a0214e2a24c4ab0a99511e02684a094970784525544582221582a21c11102d551060e28217045d50fe3e68560a5a34b442eb543d8cde1a9410b943b940e4bbc117543984560dce1b9822ea86f25e435249efa59e282435249db890a176428d89db13dd28ee2ec92cf14121a8a263c671090a131c2ec490b921628eaa1ac1d9005d50ce43d88bca86319842b2542f8c521aa2a16c35f030950ae38984a290c713f42ae485f90c61b4c42f5429910e11244a654278c861532a12c6a325a2176aa11c1d9030950862f492f5075d507e3b6877a883310644d849f9920627e2a0ec35f005d506e4398a1aa8331c24251540b8fc2152aa04c7a503d54e569bf84e8a6631d94172532180b21c5c14853179112286a976d2ef140e1aa2970c88911954b6e27a854aa5af19bc9ef52cd9ac2424c0da84a2a597015c25152b18f62152a94ac709093d438e1f6940894af012402685e294a70784035861c949b19f435a4a4b83b600ba524c68f2815291e3189394947f077c96d4a398d1a438a134c269262d28c634d92d6945f17149664a258d1a4b2a424c6691091288622692b094331a5c9984a158d1a4a5213ec70304f9029634d80a4915b1bc445649c984ce2722508c2b125c1281615c92ec86b309a41ac4a0184d24c82119c69304650a4e13382928d531a34354435784d60d5a1adc26b06b50d561358354852f099c14b429b84ce0a6a16dc26905b50b5e13482d685b309a416c42df84d20b7a244c4770911122e23b848a891b11dc246427b84ca09ea140c26505011536347854c8bb717142ed45d78b8a175a353c68d0d4d22f634888bc846f1a4c11b422f8d2608ba11ac693046922fe34888be91771a4445d48c38d22230a2a9c68f0aa5154634785508a971a3c2a5454f8d1e153a13cc26504f124d6508893491fb291c47e4915948e24524ceca47133923e652688f893ff293451f49c3949a270a4d2ca4d13492586526896093ef293451249db9472276a497ca39125d275652489d482f329240bc4977949225da4faca5313e9276652989d89363295c4fb490794ae241a27dc9b109f527f64d88a20939726c44e54917940a245a4cfca31133d24ee518893a8d9b292c36648f5949623d24fdca4b145d248e52589228d9b285436649f994321b32323ca010c8d27de4fe864693eb27fc323460193f218024eac9f70c0124d64fd8600926727d430044fb93aa13ea0bcc93502f1241e49981788023241c00848fd91fa0042957c88704364aba14cc26705311a8634686a0a82f073c118c69304614f7e31486a38d1a1a8a7afc62f0d063d7a460c6911181178634285e0a1fb1a5487e53dd91c24f7a9b3c59b27b90b7634d82dca67b095c9b34a5184e6294299dc69926754c1e34a933c9ebb09a47ae52c584e64c1a85bc69725890a461368290851f09b4147449f88fa127a252c47d094920ee2e7883a830b17440c2428b84da0a2a152c26f05491aee34a86ba8d731a5435c46b78d2a1ada35ac6950d6917a62e585e88bc7172c2f145e78b96179a283c4810a0d128623e84a0894711f4251455f8d2e157a35ec6950d7912ee23f84ba85cb09c417245618d2e15822aec6970ab9158e34b85628acb1a5c2b248d38d32234a465c6991195233e34c88ce82e305c485b436b84e60daa1b6c27306d90d96139836486cf09cc1b3528d84e64a32120c69b0481) (ReplayFast.packedGroup 6 0x424017548ba9164d1aac9ca1b2b234d7446755378b1654daac7c6290d4956363a089fd12d1562e125955cab13221c4f855878c12186427653978a6e197c9cb54f9a9f2505aaa3c8d90ef544e689c83772a8d44e689c838b22c956169e88d4eab0708740ec823cab03210c42449ef8cd227baabfc3531a5955f63ea8488aaf716d40b65423843a508a4b7c1c512dd55e6310866f12aa4bbc39a92cf140e08ac2ec85130d454a963ae92a4944b1a1c3cd88b09337188433a8585019e1a8c5128a090c86276496785211336176a2aac5550b7d55de0e48a38aaeb011c074557389ea153aab8c31505f955be3c888b0aadb197c467556b8f622302a75c6812869519e0e49466a86b2334444886d115e53ac458540b83ba50d2958c57f09ea12ac95849db8afe13d4a0589daaad3043411f554f8cfe553aab3ce93108638baab2ce630f62394aab1c4291a5929060ca8625042e2902ab0c429182d457e242915eaabf168435d50c591be4312aaec10d04814316a3c86b90c0e182486254798ca2193ca3c8a1a977f1a443478bbeaab7181c50d55598f96207aa04c67f2811555e31985b30d79555627a89f4a76f19d40e493b6aaa7085c9f755518f221deaaa7c5ad0d75553631985b10d79552e2549304aa93141c3325515aa2a08daaa3c375226529060e78a41282d551644888d2aa872eb42e0925eaa831e44182553f8896113c696417b82f6078a148c715052154f63c882fcaa77071452093eeaa73015c980553780fe4a42a9ac86b181954ce52d93d0aa63073c0e48be8aa57138c26b861c8e571cac394861caa4f19a42ed48fb8afe23ea613d50d0c4218943118c26aa1b30d43148f26a8731c54430526193b214828f7c7072a4d23de13d88f7087543d68f7837921e947be93091eea2df50e48b754ed90d627c64f886a2a8730de4a1c5193839207b28b7d16f2325527e86e86a4a11b422444c908ca8f712142ec5467838a34728b7c37522dd50e61c69164a83f167c35d504da83e41341c68fe6a83f0de41ba8ff6a09f3fe41ba904ea4c30dd4930498193022982a04c5ab0d754f0631986b8a1db1d4c3f28d6a9bf321ac5ffd0ed14b5295698889849387163c353407980f238624b7c193147125ae42a877a902f064ca86407980f2300a065d39d0d0216ac3c7946712d501e67068817049e095c64180791c42547c0658d07138625ba065c24f04ae032c34088e7049e095c6838b8112a220f45d88e26902f205c60149f194aa281a48cc95329f9205ea9089f11906383440b8df8905301f40f448179c3a06545ff86751052205a0dfc6870f1e14da0ddc1bf002e06ea40bd409049624641f0846b0ef6205c3c780eb1c224f045c05409aa62096c9c3c34d08d54e162c280cf14494d5e0ca8a389bf301e47104df782364b0a6fac34d04b52b361f0846a93e301e4706952111c638823c1c5af02cd01e603c8e18838722249ab88cd115e22c43c1870d26b101e67068079049e095c64195210386300c68389c38c4a065447286810cea07145c08e09138651fc7078acd12ad070e0e1896fa6de389a4a8c1c5042e18940ca86752812176c4f489f125de25444b7822e959b434c97d499b907a507a0e1d51f0386300a065cd070c4a065447286810cea085c0e2899b159a032c6fa807f03d6434c4ab94ec959b071410b8625032a19d443594dd089e25544a692cf10f24e142ed499b96fa21ac9c38b7e8387093c0e18d068197071410b86330d6a032c2cc822b133637e20e1c1c50c4a065447286810cea070c6fe89c31c1e01fc0f5893f25de524c70449c3842e18cc95d86b51c22166406794391c29266e07c83728387095c5c040cb9bee19fc95d86b51bea159c2c9807f1bf212aca3d407980f23862056c34104b501e66018e1d190606545ff86752536282496785d908ee176c706952b2a424dbca4f824b1c4e2e0403c80ad070637b2056cacd0cea065494d8a09259e176c2ec86ff1416434c39a8a070d1a0ec41b78e09043208ac06680cf019607ac2ff81c3038e02b2065c07d00fe0fe424489c3133501e61258b8126de389c566929b1416434c5048735140e1a340ca8a3903d217fc0e181c700f2032c704549f99065484a958e1d1c1a4dbc33a9532815b11dc4b886750b8a0864443822b136222ec01f80ad0a1a527aa99cd071c4e53bc704553187c238740ca8a39038a341aa97c07d027154ae641952b180554b605f802eaa5738746fe8195138a35a248cd29b1416434c5c08195123207a2065c9710cea171410c8887045626c445d80cf0196527e3d887a9293d54a637f89f8aa4f1c143bd552589fa548e08d8564aa43320ca8fd51b1c4954762078438aa3710b470455198b3e1f34412551790e6289aa8ad46d0aa1544e3e588ceaa23193435a550f87fa4de2a86c3e703d9542ea2b8a06aa1316542b0550789021992a82c71510b5540e0408138aa03120c29c54ff942624c409c54fd8cd21a8aa7dc7c90ab953e64a9929aa9ef084c460535791124d5c46754f58c36090aa79c29d005d53c694d89978892086c50392ef282d252e4cb89950e6e296c4a554ef84361134443879ea9db51fc6f954eb8e1a2182a74c75d0dd9246603e8d6881af23d448c80d6a91f03e4a47854ea9cf106c0f854e581f204d2a71c0f9045d51fe10d947e98030af491c4bff9802))) (q (ReplayFast.packedGroup 6 0x1e5c3cd8791107a215cae49301097e4cbc16f827105d60bc4950846b07c2100c1d1843b15ce0ef41df86cb11ee2aec53d93b9150d23de15682b3238d1b2e91e915d23c249cc89682a70e0608a447b443ba6de2334436887111b222241a888b1070e2ab43c8932f115e12fc3cb879b10ae233c3ae95c926020dbc44a84550876483490891b9008a1c0c480951c8877222446c8351115e0e1c45882df05d611ac1d188cd10e221b4178936f155a12fc1b7889508aa46f4365896518f610eca8e911d04524532365c6f7050209ec020803d057e443216fd36f119a21b443888d911120d444588387155a1e4499788af097e1e5c3cd8857119e1d74ae4930106de225422a82df0d9647dc8f991af14fe47d2365c8b124520ef42078abc85bf4dbc466886d10e22364444835111620e1c5568791265e22bc25f87970f36215c467875d2b924c041b7889508aa1b2c56f82df15c32b848f042df912a105416f95db15791b2e36591bd05bf1bdc16f46cba4221b2c8dc4ae1a4e61b2e38182df882a10e436589a713464bf46f7828100060b7a56fc41f077a2af656f8ae125412ab613782a500464a82365c6cb0d82105421c89a725fa263c140800506b529fe20784390dee0114480c9a725fa0a0225fc2f5074211aa1a8c38706a2233446c8889119e575425f828526ba0e1c25f88d912020e8423582e715ee103c20a922892030e1c25f88cd10e20a14343868505064c041b788d9112a1dec17a82ef05f21e44997846b073e2bdcafb8a7f081e1bcc41684152242488c8a78229007605d42ea890094ff103c20a9226897f1a141c3835111b2222446788cd097e1d7445487972b925734abf44bf870e233446c8889119e1dec42a84bf0fa2572225fc38711b21dec42a883d06a2575434386810d0a199c46688650c0e2224467936f26020cec237846b05fa0c1420187650f9602e49ac80e90fb6092c0a7815727ea12fc53f8aad1626160c5864aad8b1215f458c4a7f96522c442b98b20897f309c00384bf157a29fc0418b10897f1a343518a0714124bbc9678aad0b8a175c5588ae7039e524c4f984bf15d92ab65718aef29262ab2a12c621284957563438685004e006413682712baa22a417e8303068e03a2aeac26d00560064abfc3a9075a100c0dc4387919a21b446c83870d0a55fc36b886115b609b41a890f4aaff236444488cf0f9655fc466887111b24dbcaf295f32bee575421495d6abef103c20a9224abab236446688712bca55fc1c386870d021a14333886d0c2e181c9b795d52ba639646bb8ded1c9a2b74310873d0b064a84723877b10c21c4c38a84ed09ce0c0c17e807702be03241938b8d0d4604ecafac931142557ce1c386870d021a1446c936f2ba6575c71d8e092be60d1caf155f1848e08f2abfc3870d0e1a0434288d91112233c9b795f108de11acaf18409048e1f2cabf95d32bae10a4af9ceab173e579c75c557f9c5e38ec7318b8d1c9a574cabf8e590b0e524c48cc621123157c646c88890616233aae7c0cf02750e1e466860711b22224467943511621d741c38271276611f42f1830b158f233446c846f08d607f41c44387919a236444488cf11621d743039435176a5734306861b0d320e1c9d98389005212043328221048e11bc1888240870f0e1c46688d91112233c458875d0c0e50d45da95c9004e09b45638ac50f36573a563c8d9111222c49b78ac70f362364a1a88cd0c0e222446788b10eba2ed4ae4936f158e09b401383872b9f03a419d82fa958f2b1c1a98ac8870f233446c8889119e22c43ae8607286a2ed4ae6860d0d320e1c1a3879b08de0944125838904de009c11095cf06350e1e1a088d91112233c458875d286a2334237825107120e1c56255ef8b261ad2af6c255260d57ae3e587a0abd31c5414555e7833e266aaf2d1ef0e91578e237846b04a210229d9c8cd0c0e236444488cf286a22c45da93b2abc302e499855df9c76112468855d1889249121c4c60711121a141c48bb58d0a214c5da8d60871357440148388abbb23644449512abb7478c1de91bcaba31a14444935910a6574445555d9857246c2aebcc91195a0d4c64f55d59d22398c1a98ec4aaff3444abf8d1caba7397475f83531d19571601281bc951301541054391854e35a21c4c6072b9257349ac80232b890e1e564842915110e161c8838523aa0e248a14385870e0e148aa4391a4a2454c1c891ccaba3181cad28d610e1e5732ae7c5590cc95736015802d26b1572e388828aab93006400d9358ab8f19f431686b88e531ca443b55c5836e00bc23e85e2ab8718e435155c1919e2344438909aab7f19ac35155bd8cd6160c35155bb80a656e605a80e8ab6f10b471855b5817203a2a85c05500b2178a645cc8b0aee323a1e3d50b0d4909ae133826b078d56ce6f782d8a4c3498450455b18cda1a8aa46c955019e19e4a4655af8c82152aad6ca5d13c64ac2ad5c70d10b956966b095a52125070e2329399119a22240e1886d10e256a695088b0ab4f424c6b0817f2b4b015c0db54f7889e53dca6e55a3a7ce20caad0c5c12b3216faacfd2ab2b3e090c5188661096e157aacfc61903ba157c282c505005d56762b185610c32566e3308242ab3318bc13b51258b0e033c89244f1809e014c2f14103ab06040c11fd583048208fc0ee84f0ab2f4d644685595820a) (q (ReplayFast.packedGroup 6 0x15f477a41f58eba1e72033c06703ea2ab255dc7c5096a157255ac4990a6d129625487a70ac901362708709009a1292543c56f29c9240698084e8919b189c2b886a28f2b05f405e802e8c1b189cad844bf8c4e1aa21c8c5ed0bfa1a8c4a982308713077c1258240870b15dc3d8830b117617bc2fd86a32932152a185ca5d14be278c507854b0bda1a8a175c7b1256221aca4042df8c62024c0d8820a8387013438484e1094503ae46c8889119e1f2c466886d11b203ac3bd82eb03861b5444488b10d0a2184343868126de0c2c1f0840305bd0c2e235833b15a103ae185868705d6070c36a86e32bba1e8446683850d0211f401680eb10e221b446c8889119e4dbc53d87db067611bc1b682511622550a1c2c30b0d0e0bac0e186e30daa236444488cf2bd60e24185868505d6070c016801b037222a4343868101d6233443688d926de1e441c2846b07c20b7e5738a83164e2c6c5998a9d05be2cb21c2c02d08c20bd41d7836d070a2b721c4c30b0d0a0bac0e1802d003606e445486870dc61b54466886d11b22224467936f08da11bc3ff84090f420bd41aec36d07590c2e1ae82eb03862334444847d0dc61b5430388d9119e0c2ca1a85e307122b1a185c30b06ba0bac0e188890dc61b5446c88cf080611ac1c4c7ff06761e82185c35d11122364457869905d6070c24088cd0c1a199423e801b0dc600b401486d5004603ac438886d0c2e181c467936f06da0c2c1c494352bba1e8425f82a514f608840dc83a70f2a11841c8479588de092c04d84ed0b861f6c5d6925e87130bac0e188cd11121b8c46c934907110efe1df82a90582431a1dfd0e5055648221aec79b06b90e465438ac0870f28dc506435d85d62b440e1430ba60e093c11042eb959e09c41368019004e0c2c1c3830b119a21c446c83492bca0baa185c27104da09bc46c834708de0bec09f831a85d703ac175827104da0064013830b064e0d746b4838785fa0bec3cd80e886bb09b41378273057e0acc8d9430b81d609c4139826d070e0d748e1830b06762b221c3c0eb156a35a41c3827301d6236492c438784e209cc208833b24350d761758271003209bc1398021055a2aec16191f12402026c8ff8411080607fc56f8ad685d709c4139826d04de474c9029253243e10445648ab5054e0cec91641c381d62334438886d11b22224467936f070e11bc2358aed06ba1e543e587db03861a045898b0d162216e417588552bc62eb41b3925a85d72364444835d0f2a233c3e5838708d611bc0e186810fb62334436887115c22bb45898b110b722c341df82eb26de1dec9508901175a492c909839123c9240648095e29623185c3038b1096271c3c389877a961b23641c3846b08de070c3408889119e1f6c3e5835d0f2a2334436887115da185c3038b0d162313b4273815d0b7d2c3646c838708d611bc0e1868111120d743ca88cd119e2b841df82eb26de2c34af1840904062bbc6bb8b7718da36dc6e795e71b912c3646c888906ba233c3e588cd10e221b442a877b25422af2577caef057e0acc16590ae95df2bbc16282ad217d2bbeaec90b095db47bc3e195e4877f21c44368ae30ef61d7495083be95c71c541d0886095c3222446c868526924eca1c3c33b070d2b7e1c5914a870f2364444835d0f2a0d041c347958d0e1e544584abda5d6388255dcabb058a0ab48604abba40a0aac86f4aad80920282543d16522ea0ab48c8438785d60d74aee88d91112233430391ef01d6185c4678387150e2154457877b0d022ab2543d5dd11b222244668607176a47bc0758617119e53ac55d87130e2a2a1a55dc8d9111223343038bb529d647bc0758617119e1dec556c7110e1e2a1e3ed85bf1ad2139c5d6920324b60ab48e8438785d60d74aee88cd10da4dbc1b388d91112233430391ef10da185c467936f10aa22bc3bd86810e220db41c3801f002e0ebc6b4846108061f6c04d85bf09de2eb4a4d4a7f875e0e1e0bf836c86bb233446c88892b210c2e8e78411237d0bae46c8889119e1f44466887110da236444488cf26b20bac950877b0e2a0cecab842eb91b22224467830f11b222244668607176a47bc075887110da185c467936f08de11ac1528013003e01a43e587db03861a04343836d05d615041d087110ef50bae4808d692bc616fc2778bad23a2001c162925a85bf160c0e4948a81d7236444488cf01d60e1c9a482df12020c2c17582df1c110bae1878415081e47ca075c0eb077a4dbc739840f01d70bac1ae80ea94f71fe4997435d91b22224467838726920b7c1b7889508aa2404185835d23de1c443878ae124490d7646688d91112233c3ae82df10e221b43ff87a106ba4cbcafb435d95922b2c95240eb85be0e1c46c888911621a14480834105be236444488b10d0e03ac1c3877b10aa1a1417588cd10e2233c480912f061623dc20a835d2449240622a846f08d6100c03c48f796fe31dc0678e0085d7236416f82eb070e1dec42a8d69056e0ae415691e307424c4c02590e085d7222446c88cf05be0bac3ae88cd077e35a415b82ad23b211848b446cb8a5e16fa21dc2210cc90d460fd809a85d7233416f838711b211ac22a888908de100c17588cf0eba0d441dfc7112b924c4a1a8c8f71ad10bae458868500f10b7e1c3836f119a21c443688d91112233c9b7889508aa0d4445888af0eba) (ReplayFast.packedGroup 6 0x11746d08d9f0ae2366a44dc04314aa3ddc7b883011546226c4bd8b7907323dec20a8d9496f33df47a286950c2a180c7b7820f03ce2f3c5f9866f16f125ee0218f8d1eee0a1414186490c060e4c1cf8f7b1ede424c20a8d8f1b2e17543cd93011f05226e34c8695112a3e3c44d846511d9226e5518f8d11363d147bb86130d32185434d860316f2083c1cc81b31ef60bcc20a8ce71b32363c1ec897b1af52de67be8f770c261a6430a869b16f20e647bd82f3082a339c6cc8bef0c520f1c1ec8d7a96f31a6434a869b1ede079c5f08bf917e653bc5f74aa39e8a3ddc30a860307420e6c1d2820f1efa3dec7b781e7082a2fba52ac0431eee3dc434c86950c2a1a6c30182f51f1224547bd841514aa365c44c8f8f1f1a119c47783a1074a0d2c107825a94ab195434a86150d36192430188b311620e841d28467041e097248acf891e8a195430a86490c060e641cd83931ede22cc7c6820f15463df2179cf770d2a33e47bd40439ee21a5417c82f30086245452a8b791b3a40a467cc4151b212de634d869519e61a5c6df814f16e603e47cc80b52161295617c82f3122a40ec0218f710d2e195434d864914aa36941cd8d9d116640fc0a7889919f22de407c8dc49b4b1a5c814841514ca36345b4815701c640dc6c5c56b1b1536767a9903b0caa1854324860307320e6c1c98fb1116640fc816820f154722646ce4a5585f20bcc48a903b00863dc434b869b1f3204fc05a811d00ba01b47fe8aa31b4a360c6de83b1052625b49888a551401369634b869b19de15e409b8929125e277450686a70d5218e46d24dbda06210446dcc44f1af536760f38bf695470bcc7cc80b5027e0a0c6dc80e894ab113481849159ee2245452a8aa3217e36e46ce8b769b73038c5bb4da58bda15326cec157027e3e7c2b58db695471a546e74a55922a1a5452a8d951b06373c10d844d04664bbc503869714422a8c6e14d838d323762632c62129f92a8e2f785790d512956021869b19ce1a6c17c8c64922b010c17c8f710d3624540a78a5514ca2a8c632cc470d361954324842d19f2104420a88b307364112551c6970d321a5407c8dc71b7e4f3c6324a678d2a1a6c12f4a658d2e1a6c67380f91b19295617c86950d36299c12f4915808602bc17c8f71122a1154551811f14aa0cc43aa89831bde299416b4aa39ee2010c48a8455015e0be41428a67024e3d943aa82db1bde260c19987df0fca1fb47b3932b1ec5299e22a80af14aa1d545b48a65882241a248ac6950d36097c17c82850caa1a6434a869b0c92055c071825d122a0e8445988ed1206116483749158caa18543248603041e0e941cc81b3116654e4481845d20b6410c82f905720a6105444c85111d59240e63083399b4a10b46c3404385f23dc434b86950d3642bc48a80431ea20ce47cb81271206097c6dc815701c6405c80e845d1b42367c2b58d9c9207408432a86150c92180c2018251041e0e9481288b311322de219cd0210d2e195430986950c2a1a6c3248603027e02d408e806d04be3fec2019017041e0e941cc9025116640541ed8899076a360a021c91503ca0be4810828306de1a5c34a869b029e080c0fd825f202e0ce406e804321623e5a021c6970d36010c4818b5d01f62dba481c6970d3603cc07a8cee808711547d786970d2a1a6c32486031206027c02e80691ff6099c1fd8129203a170429687df2036178c19984770086261c55188fd18ca063c6de43fb88aa0cc44c3899d07f5240e7d786970d36180c13b90b516ba299c5b78b5114ca2dc407e818f033a240c19850b58d2e1a6c094901d0b4e139426e901f20361fb423b80431546370219cc14f01d22b5c0538f97067240740948b6c86731a5434d825f08aa3ebc34b86490c0616fc70087df2036178c23b8043217e2a8c5ae8b5114ca0ce45b880fd216942fe34b8dc2954703e407b8aa3188e33c419990b5831e240a6dcd0210caa19241d090251166226480c84591b4924566dc89151f5d42c6032811c96db1a5c34a8b7316de15ac5b6491585f2408434a869b04ba096c22a811f029e055c071813f1ea240747cb805f006a1fbc19c8987122a021425e84c125ea406a6dcc2f920421a5c32a86950d3619241d2825b204a22cc0ab80e3113240746e88dc50ad636e2857c2e720260bcc7bb42e785ce0bb47bc4fdb8c22184c30a86031efd3f2e67a88e319f13efe7df88991f753f1e44c8c6e94ab29541984f71850a3dc417682f905e63f1c7eb8fc9215e3f3422e8fcb1fb23f6c3ef87ed26563f527edcfc91f9a11743aa90b09f971d543f28333130626146f789f705b210547e5839b1fb61be498450b18666260c6f782d908223f3a857cfd71f8e1954324839307423f2c7ed88b3082a22646cb403d807a09e21e1c3c320b240b415f8fe89e1318d435c43c3878640e41618fe487870aec1648ff0859b0b3416182c121dd0b368f082cd21690f061e185ff07813bc686a91050fca440a777c3a90bbe0e9a776c03d2515380626e92f494ab295416d4c77866a4c6c14b4c278d7e1b1c3bb4b299652454c1c591cc96530ddc1ba91449643064c1f98a38963318d412990fc961b12ac2b8854c95db18d412a820c95c3092cab44adf868209442344ad7808e04f4adc4ac7958e3bc42b88f089593160c5644acf8ada15cc7774ac98aee16247764ac78ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x131480c80af1c6e3e74188906a815f267c05782db0eaa3f6c17b9068898b22b44af8def266e13143ad8f5d05b6002435f899f9f3a0c3480143f785e640c2183c069005d0bce173836f05e60fdc17488ad12be4cdc4fb830706123dd47b6806305250fde17982e706de3de4178903b0dfa09ec4af933707ee3ff44cf89f7876225ec4d2c6990d36112c2248cfa933f24f4149872300c640f418b8f9887ef0dbc178903b0dfa09ec4af8965133e25a448489fb017209c418a8313207a3e644d2869713ee0fdc5328d8d16d2151c7e48157206d0fde1d8836f0d2e1a64207902907960d7c816845707ee079450f844d1b8e2b0c07c802f01be2dea50fc6950d3633a45528469005e037c12d49f78ea61a6c152897b0e361cb481c87e10f6e112c2268ce4934b40ec3a986970caa1a64324801f053a25ec207902906da20d481f88b311321dd46ed87b11b8925ee34c869b19ce36e46cc42f385ce010c1b782f31ef20bf4809841112f6257c99b8def124240f416c82d70d8e002405782971f320c647fe497b84ca184430986150c0609f413c84df2066010481f85351aca3ec2179c2e706de25ec17948ad84ca09f413c827b006e010437b87010dfa22b440282f71f063d147b787791f1925ee34c869b0676131420889159b0e339c477c4471b3120167b28fbb210e41c43bcc5df0099131619f833b067a1a5c34a8f7705ee408437e875304f625a448484c50ef21dd428487e30b7e4072262c6990d2a2254477902685e70b9c1b784c5100a0bcc80f86f704f6257c99b83111f2e0c3c39f8ffa9137018c14b42f3913603c471b830f05e60bdc7ba42f385e61d54805489b913624541888fa2922b0bdc1888f6c915b41f417b8f8691371db43aa830f06220bca402cf8b204641fc17b86f70822421413d875511351316173836f100a3e2c81182f7082242143aa86fd0989226ead9895e900b1a5c34c8727100a1f74368874885e70bcc7d186fd0822131616c840704f50bce0578e3705b6402c4be86fd25fa09ea173c0431ee60bcc7f184c505ce3fd444d8fe5067a0c447f58f93082229945b4489b8eee0c9c17e47778e4e1a5c34c875d0ff21f72173cfe30d2e1a647f582e71fca0cfc2088d991b1a1ec46c942e78f4e1a5c34d832706420c7405a806d05ce047235fc723052d131626282f300863f8c34c8d9908223faa262c04305e63f8c7b986bf098a1dda3dcc7870dd9131634b86130c2a1a6c3dc84c511363fac2088ce716d229942278f931af602d408e806d07b9226e1288fc2898b3fc434b86110d2a1a6c3018fc304b6038c0ab814f1fde13bc7a684c51b5e36ac2b58da88f733fc430886950d36180c2018fc304b63fac0ab814f08223fbc2778f4d098a36223bbc0431fe61a6434a8ff911da1bc63c888f08d7f1db47f182fd06763fac35f84111b0d1afe7f1869b1fd610442238ce685e7010c7b982f105d23fcc7f28d8305c60bcc35f84591fd51afe1788ff31fe21bc41748fe50fda0b8c34b86950666261c4c28a1f264e27dc35f87b91fea20843a9871d0eee1d0428484bd0b76037c0a98f4d09863fb425188ad0e2622647fb47b9862e0c547c98fe10e7f018c38f82968d7f3fcc3f68333130e287c378873f0d2e1a6438d871d0fba3fd2179c27106de1a6c1798fe1062a0c4c3968ff51fd63e4c3a987e508b20ccc7fc8983130a27ec4d286bf0f72151c7f78819113610e42268cf491371a6434a889511d11afe199898513ee1a6434a86bf184e35ac284889511323fdc38388e910323fbc2888fed08fa014c9c6930085e71a5c34c889b1f260bcc7fa87270fba20047fc42f38fca1c8c179489b81721a5c34d83171fd63fd422c87e50e460ccc4c39327052e0174030811d027a3d32179c6970d2a018c63b811f024e04a47a68fef09ca170440c8ff885cf04fc7e140438086360a13bc3fd07b9010e02182ed05ce0bbc7c48277122a1a6c171889b1f1e0bcc5b78f8712f61fb44038cf496df1a5c34c869b103233d43f2939f1f150bce34b869b19de194c32482f292f73e2c7c386f11f02110420790ed1ef622641cd8f8c9137184430986150c06226a48ac6110c261a6434a86150d36180c6e98cf3113711347bf42778d2a364402182ed05de09dc7b842f39f0a14f42b58cec84ef09dc17989150d32366434d8ce70c2618547c08447089e361c6bd83fd07b10bce34b869b02ba2da45328f6d017e42c213bc6971b1a194c3248f850a7a362a021cf710d36010c7bb889b00ee09dc0c3839903f63dec179841519ce2fbc0e2862903d6250439a8c5f07f7085c337822a84ef010c44d8f771ee2184430986950c2a1a6c301897b08aa09dc12d811f068e05147bc8f6d015e0cc44c18def05ae10447bf42779ee2010c44d864912f60a0c1b786970ca61a540f2840304a23df413b8f8507f60c041a485bf0b82137429f43fb87f6204c7c743fb8d2e1a6434a85bf0f3623a47c7427792f61a5c1fd833b1ef20c0452a827716da15e42c28db296db1a5c34a8dbf0ade36d2551c5790b1e370213bc5670d2e194c34a86490c061e4c13b8539009a3e1c3f88dcd0af2370252ac6970d2a2dbc5b98b6d0aee1e4c5ba43fb8ace1a5c3298649013e01947b683fb1ef20bd41a4853d17590fee09483fa92f71a5c34a869b04ba097c101809902ba056c7be8f851ef2) (q (ReplayFast.packedGroup 6 0x16fa042c77700ee1a5c30886950c06021419a87df052e038c09f814309de3f4c5648acf1b7d0a5e52a8296810b047c09882970fbe1ff40428332852f1a6c34b80b5023a01743ae86990d2a1f7438d8297200e14bc2aa4261a01a018414b86c704c20b620d2c6970d36069405a806d023a047c18c833108b241aa0d2c1a5080e3e920d2c6970d321d7439987dd0fbe1ff419a812702623e7a094d0230eee407c5028ffb063240647cb8459024e0cc2006c005015e0c9c173804306de069417e82fb001a408c7b382e901623e9471b900d008e04a483f86f704f6257c6f78407a6160986208906a825301a404f84e520f204a452a40b18d2e1a6c058400d8d2e1a6c3bb800d203e3d8c13080b11f4109863bb8e372012101c8338983082237bc985400d8dee09ec4af89611bde26141308f51001a3d1c98584111eb1003634a800d0fbe1fc4003852f02861552006c00d0665098637b827b12c2261434b869b080e131413080b1816a02c2130c6f704f625844c28261083a0cca262c6970d2a14bc3fe81530b7d098637b827b12c226141308335083b1fc480e8f9f1c6e401a203c75d0d2e1a6418c87330fba1f7c3fe8333066a098608f8260834b0014173836f034a0bc47c587771f0e1bdc13d895f266e0fde1fb83151ee90fde38f829700c60c5c7b641a5800a02bc19382e700860dbc18283f712c226141b781a5023e0cd41fb895f266e02cc7b382e9829e3f620d2c36f0d2e1a540d283330fbe0fdc4af933701663d9c84287ed0fde41fc83c84e50b8102ce3ef86970d321d9418a87dd062e1c6c39380310fda3e8c44d900a8063402444d8fa0801b11647ac400586de0b9c05782e90ef20014178800d006202cc19981a588aa116422e81a481671f940598f648063047c01883350fca3d920d2c6950d363f3c7ac81a520a10fde132827d04f209ec26f80410dee1bf41fb426188aa1a5434d845d04c204a47c881a51f35098634a869b1fa6415c0d2c20304c100c608f815300620cd2059c6970d2a1f7c3f287e900621704272907c801b0bc41b78779001a00c419983350262021622c906480631fac3f29076801b0dbc01b827912d224244b38917079a02e41788779001a12f438e80310166047c0a18335010a1f9402f8fa281670dbc01b827912d2242434b86950b7e1f7c19980b30dfa1d4c3ba889508aa1a6434a845911da41ba059d07d10324222018c0370d2e1a6c28480e30a5a00c419a80850fca017402f80b2806300dc34b86950d36049c018825f04b611540f28333010e1f9402e80b3823a3e8a018cfd71fa21bf4244400d8d2e1a5434d800d0a12038c2e087df0666115412f8fd70ea614c2006c6970d2a16ec20385b8800b0dbc17380af05d21de4193804305fa00144af8967266e37bc4fd83cd122e00340d28703008a00c405984c509821454297841c8a2b40744909064898b1a5c34d84890a121074262811f024e04c47cf80b5023a017403686bf200d131619a80850fd6002480e875b05b5107634b86950b721314203c7df023e0cd2059c0770d2e184434a8603097a13a4276852f101e16fc08f81570286021402f8f908063069402287030eda1de405984bd0e3a00c2059c407091214543f580b30a5e038c20e4515880e1a5c34a8335023e131420e85750b163c6c3c98f06898b1a5c34a852f0b75107634b869b0839101e34b86950d3614240598335023e16ec203841da03a3d843ad8f5d05b63e7c05390b0880f1a5c34a85850ade160477940b38d2e1a5434d87df0fd616e480e8f610eb63d7416d8f9f014e02c609e90b08063069425e848b0912171433885090d16101c3ad8f5d05b20b6c05980b100621fac29089d7083a26c2018c68b066a00c429089d713ba26c444387bb0f6e1c842a644079ea2407c272901d0fd60cd4018c58516d90036002836f00a614d438784a3097a101c38e800c800b0dbc13c800504f5003638780530a6a128c018875b0a2a0dbc34a869b12be25946f7893b05b6029c001800d100a06cc074811f06620cd422a87eb04ba3f540e184db1ec1101e1b784bd0e3a00c43ad8037098a101c13c4031a03e1b04018471d8dee1fa438e958d04f5131625e836f006e09e44b38969122e27f426286f70fd21c743a044c5898a407c360c4db203a1fac0988334898b12f402982db014e0024042811f01d1069680d892120c5003602985350a2a128c2e9800d00633d44270901e801b0b6416d80a7001a0694074811f084a0cc2002c7010dee1c0c36186c10dde0dbc0188003000a00dc02084c505b625f44c788ad1f6e41cc1ce9047082a0d6a456c535094620146b2908103863da2402cf4909c23ee23bcc265130e260c97e8def04fa09e413d8003006e010437786c10dee1c0437e83f705e20b6c262d01b1f5e409429a85df2a710fde402907c85d302bc19382e700860dbc18282e90fbe5504262898725fa09e41fb827a898b1a6434a83331f1e115447642e986de1a6434a82e904f6259c4b083cd130a3e3c262845511e1131634b869506660cc43f5811f1f0a17042df852b097a14247c1804509110ba634c86950e023e341748f8e87ef1c047c686f71f0e1c0c7c1803700823d143bc8f6e85e71a6434a88e885d3229447440af8c22184c30a860305e60fdc05782e91efd02be1b782e707ee22b44af8def05e6) (ReplayFast.packedGroup 6 0x195c32986950c2a1a6c301825d04be0a5c10781af005e0b8408280d9018d0a5e32b8653052d245634c8cb51d4210b47754297829e0a5a476c44d19463a6c60981951f5122b634c869b15d62c2c2268aaa87771a6434d83bb115a049c021c0431a7122b61dd86990d36345c73d889b889a39aa402c805205a3f941548ffc900b20147f082bb2001201615782a71fd11fbe8018f590fdb1cb403482a48f773ecc1578fac8ef341fc164905c8e830b2c7a647219f921194820471f835250b238ecfc5055e3f3213bc6130c2a09da37ed05f055e403a360c899207514d636085351ec51b1e7ac82cb20cd1b0616582c720b11afe2a38ffd1ea60aac7f245478a8e0a9c1588f4c8a8f3d3c15e8fe08a6b0b241658f568a631a5434d825c89bf012404f4419a016226480743b5a0fa22648404359882a09a2199c33306b23f8415f900886b30acc1538ff086673f9481c82ad1ff90cc67be82af1ee904c632a86492add00f610988c2800b04c422a800501920dbc3098615067600f417d83312062404c26f841112f609a41ec83991f610cc600280c902620cec01e82fb06020ed4142828304da1154309861506660cc44c18def0a6a0d6420c8105021214c436c86e30eba00bc18e82a506be0f621acc331130637bc80c8359082a41141cc8fb5045231b229ac4df07264064822841506b10ed634b869906360c843ae87330fba1fec3fe846b07fa0ed4152806902cd0cce00280c902620cec01e82fb050a0a0c13683010cae194c08f8123076a0ccc0638f9d06421d74298433382620cec00280c9007a0bec08f83b508d204ac14186990d360ccc80c8f5100ca0d447d7822918be31c42268c46876b1a5434d840309be096c7e74333800a04bc095811f019204c419d803d05f60a0c180845506de1a5c34c86950d3611a423583331eb24194032881306a23ed4ad0822904d231c46348c4704c2319a199c36f0d2e184c34c861508222eec4bd8d991b1a0d641ec83dd1bde0e6418c89831f7a1ec4199403d8a6a0b84098833b08aa00141b786550c920ed4818803d05de0e841cf86bf20d10ed629a82e102620cec00283b5206211541b7803d8d2e1a6c7f5803d12c2261448f83311f3a047c095811d00ca3d621dac53505c20b8c098833b000a0a0c14282ef0caa19242359069076a151c1cc839b0d7f3ed4459906d04523f1a2a3c6130d321a5430a83d90d7e1b042a38dd31b3253c46c246c19b1e35f42978dca8d7f1a6434a854718e2374c9d4822917f206cc7da45478c2618541ec86950a8e14bc6ca45479af635fc9e78c5c8a5f21aca1443b5a0a209c434b86990d2a1a6c6798cef19f6339c552852f19ca4f4452f8a0f253633c42aa9045076a400c18983151f3a41ac2a387b10d4e19b47e545558c92180c1cc839b212514be30986150a5d14d617082e302620cec00280c90aaa14d4182455582620cec26f846b05c609c430986990d2a185434d86bf0d8233ec552844b0aaa3392360c6bf02620cec26f846b05c609c430986990d2a1854224844d158615546c246bf82620cec26f846b05c609c430986990d2a18544bd8ab70aab0f641ee8361053e4a84376878d11d114d6138813105060a1426f85318c261a6430a869b0a6214d467d8aa5089614bc67245358c261a6430a8449089a2b0c2978d848a63184c30a897b156e14be1ec835f06c20a8a26fc3fd12f626946c044198d321a6c5ae8b7b089a2da2098c12902620cf426f413182620014064841920dd145622c84572059137e5338fce88331a6434a88f12a8223b220bc417083113163138ed0883b19b4a7744078e0220b442243bb8d360eec1fbc447088a110468a43bb8d321a6c1dd8e77087e34821ddc6990d3610f42218d30866b0d2c478429987fe0a62174c66f0c4e0f1a173cfc908b23f3a14cc8ed04ba3f7a0d2c0230dd904c60988d870d2a368434c8da70d3633a49e78c608263184c30a869b026206942128c4705320e7c1cc83d885331a5434c860318d231c4a77866d0cd619a46378c6318ce215c84b4297828a4d9417080c684f310b46e842618cd253ba0d2c131084a1a6434d8c4718e238d462e41318252001434c86950d3636446738d99026235ec7e78c5f04ba19bc1e382290c423ed40d98d8e826304a462f86991b321a5c6c6869b19ce1a546c886550c261854324866f2752085c3cf8bef10f60ffc6cb93331b1e4a6c50392ef12e208c42ff88c10f62364c3c888b307360f62094c6990d36245434c869b025233a42268da682531a6434d843f088233ea093c44f0896348a057c6950d360cf412f405d80c21afa021c4491d4100c620f83b306ad00364b0898506690016173804306de02bc1938005001a00dc13c895f12c24cdc6f78985006201741828f8b0eee0fdc7c3405d80860b9c0578005001a0dbc01b827912be4cdc6f78961130a00c417880b900b902ce0308298810b1a6434a88f080bb1a6434a805d06620cd422a87df016623c4845405d8d2e195434d8649023e049c0988085023a0c5c189805d201a41ac14983bd07761164825905d06660e5c3ef88b305e6422a042c6990d2a3e947cf80b3066611547d3880711e100c6193826505fa0bec09481a504c21ddc0428031024e3e845028f9480631d743bb86970d321a5419a87df0fba1c6c0188a050fe2401c2978fc502ae))) (q (ReplayFast.packedGroup 6 0x3384668886b0c42175481993010f360f5c2a2411d84ee0a6422a836f023a0e6c1d28131205a40ec8148fb102ea42bc114869b18aa327c6568449206105d60ba86990d361d5420a82d912fa25fc4c78c7b06aa0d6c21b83b3076e0ee441782251d9a25346964131823a0e6c30a8657074a06140028277050a0a0c13681c302620a5c18082e7151a0cc439682a10e6614d441080dd1c010cc623e83a5000a09dc142828304da1a5430a869b0c060a94376806910a2083c98080e304b61b02173c47d000a1a6434a82e7003a037415293010e5a215c47490610592420a173c2a1005e1d240348534852f04c423e81c3023a0e6c30a8657074a0614142828304da0a6400286990d2a0b8c1708315054200bc23586ed10a2213c3f788e88263070c08e839b0c2a195c1d2818504ee0a14141826d0532001432486030bc604c418082e1062a0a8423582a500d21fbc3a4853482630a64136828504ee04741d2839b0c2a195c0c281c308d2180c32485e305061a5c3088695052e01a40a782a5013e1b6c39682a109ce216c06e85bf11c604c214bc005050a070c30186110a6a1cb43a4874b09d2206483082c71ed5070e08e839b0c2a195c1d28185000a0a1414187bb03860a5c38e89fd05da02c418f87270e92200437e429794ca1dd43298649066214fc28b82291981070e38e87bb13fa09b430a860308fa13840e1874b0e9a083414b87c7013e0b9c03282ed14aa0cc4091822916ad1c7638e82af05623d5a38ed001058e3d3a0e1c6530c9213840e180a30e9a038c9a7411d800a09dc142826d05320dbc32a86130c92180c08e85551ac220ec23e871c8eeb416c157900a8e3b195432488b308aa194c34c869508d623a43ba86ed05c6287a345d03f207622643db9030823b0dbc002829905060a1413b811c8a8b1a5c34586990d2a1a6c7658f431ab63cec7908f332926221c435821b039e19a431085c512aa255c4fa89d50a8a0e4237ed061055e4042360cfcd0e3a0b1c0348f4a823b195432488b308aa1a6434a846b08d223a43ba811d0d821edc818905113ee0abc40087ef20051b0637e86c1207d1bf637e80690fde200429a46fd8dfa106444c82af20b51fbe32986110c92180c034806d0a6a0c8440c874b05da13a429e93008eeb1f7c38d87c70eea1fbc3db88ed1132416c16482af076a1cb480548eda0be1bf4164872d07691ede34c869b0f6e39d4767844f1a5d1fbe82889f7055e1cb480147b78d321a6c3f78e970892357a3bac69b206240fc81d903d11321be43a98775144628a44fd8c7b0f6e10e43f7c44d0896347a08ec2a5023a27f48168ffd056e40e208ec6970ca6184434d86490c06200440c874b063a0c8c17082ed023a14f40a2890084ef0a14141826d0532184c30a827707b211ac14f836106be15541cc839b140a2a3c14c8283050a09dc14e86130c2a0f641b0835f0aaa0e641cd846b140a0dbc22a87ef053e11a413680050d321a5454988ed0dda1e044744a938d2e1a6434d80290dc611f454987490fba14d4190814502392a4e3088603102620343fd853509ce0c840a2809e951f195434c86950c9222cc4748a8d0dda2ce45478a9308222bda549d02511324082547d06d113241a2546c6550ca6287e3e0876a940b09b432a86990d2a1a6c32482e305c20bb417782a31166247c57c8ab3167e2cbc9e78a9e923f3efc324865308fa14fc48f90871f1a41cc28b8229151d247e23e88991f1241c411485d515251fbe13686550c9240c47d8903f0d8e404c85782e305c20bbc11482a3116640ec44c8a9e8d8f10441348f7905f240ec44c8531a62a280214cc53105323f3a298c29920621fbc14c80050caa184c48f826f0a620ffc10186c71eb21cb415e82a51fd6008c036828507260e843a4883b134b1bb417187c10641247e3f78299000a400c1588f59040614c23f7c5310fde247c22e8a1e923f0a6482847ef800a0a6450287ef0c22185434d8603151a2aa455589a5041e299c0d4891f053a042403a49a58d362aac554865703f650b44d247ef8fde40c2546c0050532281450f8a8d0fdf414415782c70fdd2a3600286130c2a2a34139835f20a20f7415d82c7053a3fac7ac855507360e6448f804d15fe41b47da85d520c52a3630986990d2a185430183db04de0a74552820f0352247c5468aeb16164f3c5804aa58c2a184c1ed829d04de195c34c86950c92180c0fd942d123e2bac5858b0129de11f433485e315fd299682982af200929567ca82af1f35287e14c9030940b27dc81849fd93fa4004159905893fb0abc164900893ef41441649066934b0a5c533499f87da290238ec71d1f9125ee7a582bd1f850a8636e82a1005d24567f28f53058a40e2456c04700d2026c15280d92725145639682a487771844301872d101e13a43a542e780d2019418f42998d2a1a6c1dd82990a2a0ffc12e82e685330eec4568915053125a617082fa92770b84a7949158c261854476891507420e5c42a884f07be09bc14f86ed2542248617182fc922b195434c86950c921bc645786f1116523b632a86130c2a19241ee83d904de0a7c1b092a111660e6c42a84d305f90a6634d82991a6e31342168d2285330eec48a86990d2a1a6c14c844d15d222b41dd80050c26185430183dd07b20a741af891f1f923f3415d8fc30aaa0e6410688ec923f) (q (ReplayFast.packedGroup 6 0x54c36541a58f8e1f043764175974611245cc416f8e164c3208ec2bf1ad1034e13f8292818f1c1c3a540af84364fba053c70b00964c4a020c8051ad100ee36c87a0800b11540028031a7b2320a002c00500623f7a002c00506760cfc0424031800a0cec0574005800a0a64018803b014e0e84020897b08ca3dac15e8ff8814f00ec14c803107fa1154002836f02de029c81f80c7073e3ec4345903105de1b1c80940c79ea63f9448a82ab1ffa1a2c0e19040814f00ec14c80310806001434a869b014e031c17d83050a8e09a418981c30e5a1c143a4846f101e059c12d40c78cae029c018839f0c2a0e4c0c286130caa20ec142828304da09d40b7803b0532100c1fe800506de1a5434d80d3023a0c040ba872d018e0a84082822504b609da0bac2a5004601b4376875d0641047617182e1054205d2069c45501a60bbc08e82b108321edc801411d9ed23d147b28f49113208a466f40d381a60ac47a28f511eaa0d647a440d39ff63dd47ff83591f59029e0b7803b053200c41fe8455000a0dbc14b80d304da0a0c1428393073e0bb408e82cb014e0ac47ff8ffb2016105420c8530814f184c32a883b02de0a6401883fd014e42341da82f30e5a2a340bac1a50549029e30a8657030a05bc14c803107fa0dbc3db817520d241b437c80a682eb0a6401883fd0f6e4062053c455014e05d421c40a78eaa268c4d58def1212280416d92ad082a029c3ef904905421d2208ecf691ea23d947aa8899082a14c2069c2fd01a60af47ac8f69023a3d92069c0d31fd50a5e01d829900620ff400286550c26192430182f90a8e09bc134872d0e0a0a943a4801300460eec3c087930dda4c0441d8395212509a61348f63057a3fc2134c2bf0e8105be01882990c9219544578465116600ec0028fc902de070c134827785963d2a134c03b000a089415e8f6283871cb4098416f8c921954459803b000a151c13a81c3044a0acc1658f4e807700ec020c2990e4200c201dc041053200c41fe800500761fb40b78277211a070c134427782de225414c803107fa00ec3f680410cae1854324860305e60a5c406880104da0a0c1c9839f063a0c8c849818505c20bb4032891f005d05be14c803107fa00ec3f6827700821954324816f08ca0b6445981c31f850b6614c803107fa1edc7e7416f853200c41fe80410caa192445787b720dd031e13786570ca61854141839305f2061406382a0807709dc02082990062100c1fe80050cae185411282b300763fac801826d05060e4c1cf8069030a0a9417382e1054100ee13b8041053200c41fe803b0162034c18d832100d2048e39982a481a7195432482ed05e23fdc459811d1fe500ee002804104ee0894159829900620ff422a833104e20b8418383331ee601a41898315054a3e4c7fa86dd02461fa419b8987130a263c48d816f072a0b6401d80d282df3fdc1b783ad1fce0124416840f005e05bc1ad430785c209c4020829900620ff432a86570c2a1924301828307260e7c1779093030a22cc3db8419123e0c1a198c2990062100c1fe836f0cae185417d826d05060e4c1cf818505ce3eb47ba8bbb1ff50b9e03482a501361ccc15081050641089614c803107fa0dbc7f89067073e0b9c7dc82ef05f20892173c6550c920ed445987b684ef001414c803107fa09d4173846504d1010613b803107420a641fe800504d20102173cfc3054e0afc7e287ed1fa90b667d582a7057e3eb43f68fb884ef00c41d186150cae0e5c0c283a10532100c1fe80050c92180c13b88e3052e0ccc1378069115a0a9417d86cf0db61b74170885b14ae00ba14bc7ed101a200418280b1064509de01882990746185432b8397030a0e8420183fd000a0bcc42a88a505fa0c1413880b1115a0ccc995832284d33fe415382bf20221fb4841404180620e8c30a8657072e06141d0829908060ff422a800506de40a47d89031081e01043f68ffd077a39ca020cfe500820ccc81c826f0dee22b41408f7912ca08a463d8436844b407c5dd8f8683870bbc3bb831c823b22643db40318532001432986130c2a192401883c3100a09bc396811d00d20a941ec846b08d20d7c09882fd060a0b84023814f005e027c23e84e50a6e03a2098c80d265d047608e81311fca0b047a94131858e0aec7a6411da05a3fa415e8f5680630a6422a800506de0a0c13b811d05de0be40188131202e3df4055822513fa14d482c8069054a1ccc3bc875b0fd20b6c6f78983066e047c04d8fcd03f63ecc5dd89f6826300c408e82f905de001413b829906de0b2416382af0262070c1349067044b0894235426988d608947c38bbb1f7108963bb880d26460c720e1cf511ff61fb480f41318732047417782770d321a6c0988e731a3a3a54226901902eb105482241318732001401882c7023a0bbc14c86990d360fb409883b32a7e11a47aa81fb188504c680c9045082a32b434d8d2d042e00141f681870d321a5434d8ecd1a5a3afc60b90cd253206cc2a28eb90f3655e47554031823a0be4177829908aa0dbc34c86950d3640b48098f79015604c41cc83a5205240fc416841505ae25f44bf898f18f60d6c0188437087205dc33d88971d9a34b43cf8ebe8263047417c8f7905de404c13b828505060a6422a836f0c22184c34c86950c2a180c7d882690452104420a90290aaa0e6c81f8c9f19ae) (ReplayFast.packedGroup 6 0x39524b2c67f0b2625944314f858b261ada7c1c5b306d13e0631a86b69eff12643014f7da8ee282a7bdc66d0d493de63ed94729eef10cc2138c84886310bc2188423195d3dd68c590ad057a45c2649cc93084a38f244dc44f11353d4e27a8f52896707542594f7390ea50327abc0f909ea3d5a7b8c697095e173c437861c9edf295c1074f6d8e1e127a7b4c34b17e13d9e4fb855c9ecb12bc2ce89da9ec7215442786ec9ec312149364f5d91c2167c3df4f598c66166435a4f4ba5ea3d2c2514f57846a51b47a947698ed2141a7aac56f258d3d4e2b7854c9ea3160427a94d4908f18b44234f4f8c6612bc2cc84e8948711fc5214f4d91c255ba7a5c70f05f9147e241851e9e9324a409b4e35a7ce38d27a3c7a729813d164db845e9db3236c5134ed1a5e204da6b1c8db0f92167ca0f8d630d692a3e34984f501f215bc547822f0be63b3e4fa89549d87120c41e86029d5b16841b44e8f89ea022a73bc8b328b64a82487c96d121e0d6a585c88911aa2c2c9ed4e7590aa213c5014a1b94364d044694e7190a6424a735c8530f2e22ca71bc59d25b938d645888af109a4a82700c4f513ba26c46f7c5f325b5378636b86e910b9376e0288c629ba70e2c8ee4dcd83420a926e3c6d50dba1d22698c6cf1a61371636e86e710ee29526e0c6d50dba1d1a6dfc40108d136f62bf848524fd36e63a691a69b6b075c1ee4db387ba0f54437836a97e30264abd4b4797e202045a34daf92e223026d5c059293936a605190ac9b4f2c4c24f4da5873e368602a828e9b3f252c22783c49b3b1674a214a7f94fe0ea26ccc6d10da6224a6c9c17f06d5363643a886f2541362e395932e9b0b18b4423942b05e512ce25985589b071d7c172452384da09c417d451f8a3e18e42914d7d9afa11342248e8e9afb3b0c2278e709af723646264d6b90ae2b1a26dc4db28312f0e6e5832d1785359e388828e9abf1d7c3ce4d398e0e532c3a44d318db21e72691c34908e5347e303860907b11b8636886e110b9339e07c854c9727339cad5417582ea11342278b9299f3019404d4cf591be506a679c3d507ba076c1b54c5d99ce3172677c1c529c533a643988d099cf1b4c370879c99cb0cec2344cb586162302651c8dd08e131ee03b816a98ef15acadf410b821605aa633c11102d1318e38a828e98bb1c3442d4c4d911222c2613c5a30f9a51125ddc697095e15625d8c4ab151d2eb605f832286b311241ac46fd8dfa289a5bcc34908d52dd614183048f031e04376453b8c0e14ea5b7c34308d124ee191893b06412db646e9516965f0d0c2374b0ba7f622c24eac59b13a92c062b58ed895ff15f424292d10d45170e2b08565095e170a57cc70d03eb07d4aa2879c95df19943b087db0a0d2bb61718acf853e1bb2563d0930c5e5082561c26d074d2ade226958895674e9c555d0dd2b1d2aa652b820a954b07149574a9f888610fc73b490987ee24246984a938c6616644884a8f89ea03e4117946d0a992a3631d94be94f70dac1ef4a6591ae4c5a52ac47f0b9a187251dc6990b961a1444480ba9453036406f802e944718c40d59414943f0c3c469410982120a74360411da3be48e408e9270942307440c24a058c0e52d2500c1d500e927f68799279058a478a4fdc27304de0f6a4fbc60521911b06259807489c3026436084e0921310fc48449db89de13a4384930092170194023809e8117171433889f48113242c3fa40018112000404549d58f9a53024d5c7b111824d4cab949a3875e0e9c41a836c930f0754048820a930b04444c1c59d289d25fe4448a1b2b26181c5da497d8c66166435b497b83be09024b2c6050d6d247e08887db0ac5246e2d086b70c0a18242af866104752466338947a922b1b7c13782710dca1f7418e4909887a110469049078cde0f1a480c8d91761205e0e488168197238406548fb8c4623ea150c26f0541049e222812691db2b2456348ad8aee2b3a417c70726550d460248350903319a4a1241798b9205e227dc5c9120d11ee23d84fa900b21ec4b147ef8e4e29ea3e1c67f2bdd1eee0e995f084fb099413e47b78c4219a451d42f38c5a0bca3bcc6352bd91dd612790c48bc318bc2f047558802075c57647418f6256bc45f45058ac6158425b85048e43283451b87f68e3b237423546fd90e221b484d87c3119d15662e58d6689ab1994060855880d701ac26a84ba870b221c1c246f99bc2115c22c91808d972394ae346c7868211a2360c6dd0daa1d2c1d987488d17100c234465788fa12049f846038c5a19f46b04555890211fc2d081110abd14c629890bb05720b148dd45478f62113ca8a454588fa1b9c36a86310bc635840d9885c8a6b198c4584531a20a485c15591e8876716d41d9439395de0e4c50891b9057a431a270c47d08fe18dc27644c7ab0e4b4a21bc33b08d5106622688bd082b17fc11843c3868e11ca1ddc07d25210ee62d781be86ab21cc1aa43b7889a52c21dac595037f11f424081be876711f423f80990c6e13a21ccc48108fe53ea1c9caef21aa472415591fa86b3086c19b435583ae187219bc91904610cc60ef83dc860f12ac33c862b090a06542ec84c713d227744ed42f38cfa178a173c63526750b6622493a88533041c14bc97927a10a4e31d864521fd09de321879e84d3113c2268df2844b0ebc38683a7106a216a0e1c6970d2a)))) (q (q (ReplayFast.packedGroup 6 0x39a2900c211041a019402487949f3709b47cd828ea3ff012c8fbc70b051d47d61868470a3e7074c1238240955318c40d88aa8a3e320d41b351e983a6562a11bc21b039e112411b51e5911223540394da1874a36828f0d381108d2eb65d682e4a3bb18c49c451d190ae4f4a02dc62f00b51d9e3b382e4a39f473c8ea837f24a1473e1b8837523b93bd62bc8ef4a38f27744b8854ea38b0ff423651c391be571a8dfd451018d46ee1d08c629ddb0afc77640d5815203528d9d1c523b60acc8da51afa2c6459c164916ca3230fcc6015181a3020afc15d9198a303461c1619180a2eb0684a6b516591121a0446b88aea2bb21ac1e45159867e069440f515383a6091c969514f8cd61614353514d8d1e19aca5d48ab8d0a2224455514b82fa06da2a7c5510a9e17eca2c5145821e246c126864d0ca2157c896c6190475438e3e68596a193239caa750c588024da2322c8dd21c5154e2bc9021140e43148644235846a08cc2fe85ff0c8619142a993531185279e27a856f01f219e40678217045e279c4aa895913b224bca67512183a60924120511d89861222886d159071a4512882c1952a75411682283aa96f3238c5bc50bb888e42ea7c6d09b1f1943fe10d8887279a1aa285dc97125de42ea750cea10f623a72810c9dd25de408287cc3292a05432635386a90c72432282ec66d0d4d17b62bc905d140e17b254fd2ed015d242654f89089237093448d502d8c42549a4c3c621205924663118918921704f4485482f8c6e261a400c801105d43b631593028a8f073c2a343078ada0c1a77ac58f0b163bd2871d0730f960d0c513889110461e2c9ac5017a91223421ddc3f307750ede05180068723113410d80f90af20edc1c89016a16317ec461506b89fe1daa20cc21b12e24bbc443841899cf111c3d884148c7b073c83545ed81f215e485886a90c7a18e42f6823328da339a86fcf2328ae3a0a864c5f113cd431631e86a693cf03e44f3854ea03f03e42bc86a7140e234c97789dd0f4e407a860d457211942fe2bc905ca17708cc11a86450bf142d62c584bea16315e4353905d140d42be25884e6882b4bbc4b888bf1182191420a50978602359c17d508d940e1a9a6d6c9530d4d2dc65b8807f1b59421e86e81eaa10b120423e853ea1032ddc03f8db0a0ff1f6c2cb507d87d2117a7cecf9d10891d0646085fb0e8141b649f90d325de282c8364075814601d283cc66d0cd23cca82fc07d20bd41de2c794e0a0e72374a895071941e1cdc836d58f0c7a4fba149c629038a113c43583c7052618f44a6506b90d62532559c629156541a603b8166a0cf52f452f50658f4e4062831c08321c541862548564a0bf0fb40f847138e2614da82ec9dd25de03e411a82330bfa509a82dc8731fb23e3273bc88928e639d43eb8e768213167408450538e8a414a82cc60907bd415e1718320a0a71d0c37646c181221b02825d45f109e412a828c63727ed412e376885528bd41262e69506a08f1e4c29e5045aa0a0e9a821c58f0d5136be6d78a06a07f14fc28784fd0b8140f636a86e710c140ee3c785a70a6d2b0e1398ac2a073025c96a45978222165c81bc4fd0ac140ce3cd88b2a063143c29e85df290540b633485d6a05313f4a84502593ba4bbc3228641292d126e24d85e293ab13f44ea502381f2524280fd01f0af2523a810c0f9291e407e2fe8550942f285c4d6501d8fb6406280dc0810999406627e85912981405e4ac92ef13c6281cae1854ca02b15e433586a3140e4bbc4ee901389ea03e4a4b500f8cbe1592248c4910a6d403627e859529f5402e0ab8155104d3df63439350919b15c47be88cca01343e48f282ab2425287e50f83dca00f19bc96483faa00b0a745005003896a1872800c7b129024b6a7ffc72b0e912c062c18b008bb706542ed4fd781923f5a7fec019005606da7fdc18705111b0e36183569fef424c2f4862f25e93fd638793009fe745c4153917c9fe3038c0b14fef94520c027f6ccab0846323a7f5c5890d512aaea9d93a70c7a2aaa7f4c317104123be21f88ee9fcf178ca1590929fcb53244dd4f978d0e038c3cd8f969fc701542a04fe1a15a45c4155917c9fbf0cf49ec40c18182058a7edc6370362016a7ecc27304de0f7a7ebc16302da03c42b3854c953f111c54f4387870e1fd27eac43f088e3aa27e9c68111c216dc35d4fd190ae211a7e7d33b0c0e29927e6c28305f53f2e158805c821312bc48f408f811e07840844fc9a34611648c54fc7909a3e327e2c8571ebd3e262d48f889ad7215c9be4ca78d0a35aa652cca70ad632924e9c9d314193f0e0c380c907f53efe11491189f7b1e4c1a58304899312ac2b484c89f7701b41524fb98e1e1c346b049e793ce25741174fb7867a058a7daca2905f53ece2248fac9f6356540b14faf838a4ad41174fad8cda43fa7d5c3fd08d12ace3368ab28a3f276428f4fa98b6a13a27d2c1c5039e303a7d1d4ad0a713e8622181cf0d913e7e2d683689f3b1b3451e4ed19da208ca50dc663143502360468a2902d13e6e36a802e943721cc50d4f9990b212642f44f9789fa165c29e4f958cfe16ac35b476387fe1d8a7c9c21b076d3b0e27880e89ac7146c761889c80b7125c52b84f12a16016a3e4cd630f92167c326864f0aba185c4654f918ad252ba7c6ca0328e53e2e071850e9f13038c0b64f878fb6) (q (ReplayFast.packedGroup 6 0x4c105805709ae0d1c06f816d0b3a159c0b180f11ed20154201810b1f120dcc33786490e0a4cbc36d8d31251a2184ac580eb070a1afc8b78e668d7f4f3c8b78e3a8c974f3c6ec4649813218dc128820b03ea015c9b484010026135c02a834707263e2408580df1ed2058c078816d0ace16741b9958b0d7d135e00582a50e5a13b21b9c403080231b41c98d8b0e0a4cbc32585cf0cba34c443089010f7626aa0fac25126d21004201810b01320d1c7c4863703ea135c1b986491fea359c3c684ed0c16002c6c58c6c8c930dcc26b825101320d1c7c4863702163d949b484010806562c32485b5274a20842758317266a0bf2324c3471f12336c3248689993e33046638c55089e21ac33584f50b061ec465a46498c9234e4648464999c203ac66f43738132094408593690c6e082c20181f509ae06f4ac583471f123d943678401003e0a940c38373105e1e74344839323764cd4aa384eb0ace22a4064816301e210042018649157e188440c943d039e559a3cec5b511ba209a344c09904a20d1c7c4810b26d207d426b86371eca100cac58373105e100434491bb266a551c27585670f3a03240b180f10d7f33dc33782170d4e281c977822f039e3602344c09904a20d1c7c4810b26d207d426b86371eca1b44201820b037a009428384c709c2562c1b9882f080205f42e886d3251a061c34e80eb0d12217c38c89e509a21afa417c6cf0802100c31b820b037a007c15285d10da64a346b3870d0f1a362c8b78d7686e707d4367825126d2100420180990c6e082c08581bd003e0a9433784d7068e3e247b2818706e603c40b593a502c6159c064922507090dce33780990c6e3d94128820b030e4da4200864906e6085c064816d0ace1a9c50392ef21be409411785f7039e453473f4649880618dc6a08d4519ee352c27a856b072631949118a070952536a26bc25126d2100c20080990c6e082c0fa86d3251a1b4436783471f12042c7b2818709c21a74263870b0e8a1c1438381bd003e009415285070c9220bc26b816b02da03c406489e52a8e560c55389ab0cde0dcc1c2cd571aba34b46a08d4509ea0e124d5cc5519b6338464f8cc1198e113c43589aa954f2a9c1b98c99194a08dc4ae8a6127a233742bb8cca954f355c2bb85831a7d0dce80385f106e527960b680c90206279464d9253194a10ac64549e5820622a466d8cc119be575c3b8925c915319bc5538f331e163c5c9098f2c905f18dc105817d0ba2100430e87292a8e174434e86890d7f279423746498d321afc3ee864911d2410484590890fca3752324c6550c9222ca0fac25126d2100c04c86370416042c1a38f892a720a3c0fa86db09622184276872d0806100436d928d037a174439586bf209a35da3cec69d243d07d612893690802100c04c86370416042c0de801f054a05fc2e8828f068e3e24a9c818709c2131c45482fd03ea4f9c95087910e92362c27584ed0ace185c41741f584a24da4201828f068e22a417e80990c6e082c08581bd02fa05fc7c49539004a17443ce80c9030e1a7442f81f522a643d4648515390be43d472c91e9154d07d604c8637026213ac27685b50c2e07d447448a984a24da42018099068e3e2431b820b021654e40de80250ba205f40bf879d0192100400f82a5051e3d940c388a91402560c64d8fa99922359666f8d39885632b264dcaa7157f3ccc72c842b1d712a9e310900724a12806471846e915303241288099068e3e2431b820b021654e40c384e10d3a131c3a4839309d613b42b38617243e4f9c41784d290bb085ca7c482f907620f440c8dc88f3b0a3c1288099068e3e2431b810b1eca13842638f69060a425c3a4875f09da141c376879d0c2e1844445883b11521992263c10b04a202641a38f890c6e1b5c36f801900564c042638403054206f410542a1813218dc30c82a12b0d131e04c863725a6131c30c82a19f521d22085c34704a2026408582a11ed24e9406480f1105e2804969820922a607040c381b310ba2a9c1b98a8a940320bc1a3825105424e940788f690192042c201840123d2280242ec6e904e209b436b827305fa1e4442e916e94031ba4372826d0dbe1b5c1398ae5253e2abc54c81cf06e6061c89c482f84a2042c7c18b2a8543042c136826f0dbe1b5c04c83470e920e4c55f410b89c2094404c8a23068e3e2469c80df01b228a4521882f244e178434292171aca026412883471452042c06f80d9148656549d28a0105424f9c45988af0f0a0bc446c87dd0641326664d856b1931494e661856b19910dce10b837307f5042e2ce810aa44f02641288a231a7228a441781b301be07540c383471f12562c6ce959502d64e942b385b3244e49466ad8d11086a3152913d227245b3cec66b9229886a3972913c0c9244e331c66d8cc12436337a913c0c9244b19bc1fd873514121a9a90fcdd71b6e370c6ea8dcf243719dc9094d3984a2026451183471ed2058c90d921f080634e4aca5223a66a0a3c38584ec9a73026431b849705be06c42f38d392b0d487e04c8251068e058c51182090362565290dc09904a20d1c0b18a230d0a3f6caca4d8b8d7e362c1c95217813218dc27484ed0b6a050c3a4872d1401484e27a856b0ee249843535211849a4b92906d14f235f57d409b5181a30246ba16bc2d7263224f2902cc9101d610b47325203885a) (ReplayFast.packedGroup 6 0x255444385f911fd1f56381848b0faa09f292cc447082a4e424f4c9e91231495e471956ea4ab26443319472a4a704344bd4a4188860fac5205251880221cc1ee4fd7895613d47eb92c6a47f12ac2ba8550a457221c45f4d8b9b163192913c8e327a5488eafa90f8a43f222ca2d5217832a1762909c447275136be6d7810680bf017c0e381ea93d327a44ee8f90a40f071410b84471299475e086810309e2295c0b151d5868e473612584688bb719d42ed5017aada405a543c0cf0c9224a454351b78cfa18b42cc897d08ca1ad28c9c1b500b545be023809d22af007407451558cea0654115515391ca1aea8a4c24f260d45163428664a26b01dc96a50138ade404a698c2550c6a100c0d98d31041144ce14286ec9317061c9bd414983a609144c5814926c944768d786a6826703c40994a8d833654ea13bc521151a09da7a2d0d31e89444e1a0846e8a73086c7d640e18cc219442d4849301c214e2888cacd274d443e343879b294d04f627e92c3095e14e409e84e8a21b476490382a7246143fe29695ba847b074c11e4fff8e163ffa6d0c7151b41136630e84d90421437e139826f07a9422637a911ca01342248db82b92011422613a82c5201141e610b80f91f5d3d5e22381c51ead1c8619789c30b1e1c82826c683091e14da81bc11b11a6197c33185650c32090a446c2fb1c191e86ac194a88ebf4f8c35240efa5f21d7c07782e48e1f215c34288e51fa21efc301877b115e06d4387852b111a128c9aa87a09a0310a46804121824207aa812c5bf1ebe17027d0c2171f414086221843f1ce540062e7836a9feb48f492087e1247d3fbe39e918686ab1a641aa4f898e7a2eca577cee71dbe210c721431f84de09c418f48c78d32231c5774dd38c5627924b5c07d0c4a4ad4057438f802e0db21bcd10d071e374a13fc38d239908161bc91ce83ef1e244b540b3840a07dc30e4037806e02cc13f928a9f0b27744b892db1ed317ec45d4f658c520f5a7a4c67f1f0939862c186a69ca3239caa64e4b91ce502271cc607240138b60ef82470f7611a41209201061a181c1ee4da9907a45926cfc593206d08f612486352242480411e4d8ba38e281a299c53327a1354687f8419140d1c4ea7a88d2819716ac3c788e10d0222c43bd80cb0cbe1c4a69fc78b0dd9233631384ab119934c633e8a571b09343e06e80e5005d33761af8fee997f077c5b84baf8ad656fc8a68a0696e308f49478242939310947064947928e27225a3cb4716e2020c03e8bae968f2d1c6124cb58c6a1af21e8c60907a201c2073c7930a1d01c600582a500e2187205bc0e7016e08ea652cca5226e44cc1539134994b3294114910e994b08a488982a72221326e64d838b071a0dd48aa4c9b99360ddc1c791d49937450c1bc91469933007400a809a89c7138c3a64c8b802a0b849894abfab762b5c2744aa783be51cc544c663048527961f5919293571c243a545b38b6618cc35a49018c564d2a454c637148600bc04884e8905f047c03f8da89023113c175414982921fbe10e823a8fcb046c3cec26312f51c16470941e8d7f03e48108f488d130954784464993ba4bbc10b90128bd716848a24547813218dc341848f2b3216a47ed84e90356290c06d944a89c321ac6cf44c790221d321b9c2ab057a47f2150c2a122920ddc8eb42a187160dd48ab41f5896213b20c0c39d2519042e56f8403054207d4128834701323e2408584c70302037c1b995571cb90dce2708401080609440818e4d1cba026431b8f650b66239c46f89db095238bc7338e532bbe398c435856d20010a8612884c715be06041a380991f12042c0fa80df06e60a8478787791d5610ac789437384a207d4aab83728543094420084e102060a841b9c6bf1d7d0a8604c86371eca09443bc85b311ce237c0b589db01e212a41508cdf1d963cfc7498f211ab63d0c10c856d0a8d0a8621a8d38846f35cc2148d90830307d41a38251013205b42d98dcf04a202641a38f89021607d456f84030802058c078816d0b6616741b991e9046e18dc0c085eb08de229418291bb15c64cd438a80550db60a8410542379a1e39447258e571c721a4c11b84f50b8a19c410d895513ea221c0758e6083030d945288181041517ae56f840306e647a404c8251068e05b42ce85b302c63da420081f50c921a2407585eb1aa51afe2148cd68d1318dc3f7831907264cd46b3958715111926aa38301062e17ac68d8d511a52355422586488bd735f42f546498c921a2435f87e506f249f235fc37924851a261bc927a8c93495c91587e524a917ae78e8f392ba63cf43d8925686e70264128834702da16cc56f840303ea48b211bce2d046e38e20bec17d04410d663d891c683eb131c085825101320d1c7c484e103ea07040e981d103aa075c5148f6902c605b407885670b3a0dcc1ac85eb0c92355c6a08d451a9618843518a0713ba55cc3d880eb1ab919260b6856702c603c41c245eb99b61a2426bc0eb19c10dce334866b0cde32fa1acc1c103a6075c1b983591ab50dce83c8372870b085ca1d86a686e703c40eb81d303820dcc1c28d2c86e710b464f837318a90e1675c8cad0c4250f21b9c8810d1a086c11b895525de281c3518c650bd63c2caaa8f1686b33b2c74983591e6507d61288099068e18dc10581f501be01541828637013209449b4840103ea))) (q (ReplayFast.packedGroup 6 0x378e12592529b171a6c0ef8a549903085ca4694d898fb196c32a861c98f7189c9f64c79a35e1a8a29ac6510a6931d621f8ec897f71a146b04bd18cfe1ad23c0c78d0f012ec634086b48a9b21cc4784297852e4a4a0f7c62303de2462264c4ab090a13d426493c70a9924ce10c862b090a033c0ca8a2e83db066c0f6472383664daa300c68f0ad212ac2e28671090a24cc4f9860113b227344f192fc851b4eac146426784ce1c8c9924b7d8f26208a038c69b021a2b84ac5834116fa197410f86090c3601c436c873305ca0c825bec10d15c20d0418d8323043e4cc2524c34104e209bc086831a94830aec8fe4a1b87ca37b24e4c7b11f091c162bb87b11b150d4e225886b06a64f42238ce250e0a11c450d8c8327ba17ac1268a410c6a18b49868e091c42385470c8c03060e3844aa788e513912906986933b260e43f47068e09087a389c7108e1505d6384250dc4710e0a38946418a1b27b24c343ba88e50ef2571c5c08e091c4e300c70c93d10392065452d90d325d9286e12793d893cf0724520447188e231d4382822d08e2389434088e50ef23d749e08bfb261a1c3c4178b7c8e1f4c248a4470588e238943828d07006237f412b8b8113ce38843bc868104ae23949ae870f13ce292410b81cf0ace115403c862d273a22d42cf8a1b1bc637945d88de694371de4340825711ca4d740e7870f13ce29249ce845500f218b445a8217143529265e88c8118e60f9c9ce859f18f2292463e49e78ef2115403c82570e1e1a04472935d1906085c0e7862d0ef223946f689e70b321f0c50dcc031c1e38441f38193128624024f3c1cf0ef223946018e1507ce29244f38a1a98eb4f6463a4a4180fe18ac1f58f4503e1253646b8c4c8e830cbc222874127211c162388e25129a341c5208c7b2a9e3e7c47287051c1931ee5208c031fa6388498686811c2231ec70688e52b8e1aec70c92eb190531ee708930d1482300c3158dfd039e3f4c710844307d63f3c713945705d626cc49f8e1508be07c42d08111064e31ea7e7c8d72b8e1c12520cfd31c4237f498686810ef20b9c31a8b191c1a389c35b8e11148216841758e14929b38942388fcf170237f468386810c6a1adc2b393d70ef23834173930d1482073c6418e211c4e085c217886b28ae4c6c4a68ded13ae385431d86412666164c70c8e11090a033c28e4fcf9c4a11c47e788e5261a12f40758e271a0e42245be882f17f542262278e2511ca468a7e7d30d1c1a3f3c6838e271702300c6fe81c528ae0fac9934a418886111c6ff47059bfa300c6418a411c3113ae27784eb0926290a238ce2508e200c204dca5314ae026a238d35126721154472847126fa01e412b824f0e1e1efc6418ded03262e044728d690e0a426403e915b1c2a43ac2cc9088a6fb2394382919a88e323949a893390d020f849be930d278211c41a0882f17014df69a8933904ae093c3878ded07e635a29b4c74d157a46b297dc11b287d1c3e12c870f25f54d7635d87bf25f54d4699c8c02a69f238445a534b8b021214a2a8006a6830aa491a521f909e487a99cc779006145d62ed92171f3b1bfc7ce4a1ba2ea383a4c0c30d07b9236e0ef8a1b16e10d4e4c083528f93236c3e449a98b6e0da21a9c1c906a626a2995c40115bd496e20094c292b7496c4ad4a1f90e6287a993c93f1201252e0e7894b22b927ae24289eaa64715ec98d474192e227743d8857b0e812a1e2b78a86a637111c11a4e2393ae1482703ce07085a388a11dc10d047508d63d8854f01f208d2986d30d00614c562239104a61b383c6418633260e547a985c42d1c494c26304958aa60707144f352fd899201dc7eb52fb84b2115403c52ed8c564bea975c4850c4a085c0ca8307145e385406785a117013d5e2558f56949303e42ba84ab038a292448044a18942511c1045175a5763842148d50b052128ae5159174932b0fac9db4377819e21aca6e81cf089e25544ab8735132a0fec1bb83810789060641a8180a2f7193c3b55161a2f60b0c8b050b3a19e430c15390b2a5bb1b6c43a836b07b14b661a6824b08e142260249470816b02d49444a45948a4d1a01cc03921111ef63de876a9157215c45552d1a4120afc8fc52c981064f8295ac55b04854ace1a6846e8943015c2505105842e189488252ad8c52417e0e4905ea54b0e842045049805200b41109048871f215c34282890bd23fdca6f838f075946fe38391bea5231b6c3a5528f8b0a53828dbd5cb2bd21dea7aec24f1a0d1c162008c0307fa11546b483e10d02426470a9271170201f438280791eba46dc1968e208e0b1a0499c87050d764f042718abd014642a2938c2572abd42663408c031bda4dbc7139099267a49c43d88e20a133300c6f68d69170201f484c8d07038a320c10b819329c64acc0f450999ad2300c5c0807d1bda45241278c830c6618b40c980a303764262938c2570b66571caa78e0f1c3249c470851b7ab8e1efc8db84610b3e028c3a68abd21a907be3d281eea51b086c7d7527f84a632d293dc2172a7549ceae393bb0f7d49c60cd89e89757199444492d88ee718c46b046c58d8a1dca0a0c0b50281144e289812d175549b61d095caa0fb0ca483e526181920c1292fc24d24a54976a548a30a0d30324834525b888e10522a7c95d14c225644f180f90f62153a47fc6330b325444a6045f994b2) (q (ReplayFast.packedGroup 6 0x311c1248c689ffb3ff415045b38b6609628e8c1df021a090a800c5d1200146e62c984fd28ca501a8dac43308e10e0e1c183811091216e1ff820e844b0ebc45282248b9f173c2e5885aa36701e4234473f85661cfa67cc2c31ad10bfe0a28cf882a7057c0a982fea3630bec6b451aba5ea36846b05147850a0ea22abc62326bd144e326855c89831304289427f8d2e182c2ab8664840b081413f437986f20e041bf8383228d46963ad805d26320b6a0dcc86f265105fe0bf81b887a3186c1e846458496040a1ccc3990c890e1633783849aa310fc6a85037808a40da4acc62112b11ef644887bca27f19ac94750ff91c62cba3eac0450fa9433e0eb9250880f189490b437d86fa101a863c8e323a12bfe3358afe8287050c87f45db8c4a176a2aac5550045246e087891a8ed303143b443998732008a32bc65700450ed61da8022a0971a1c825493b8d0e517a18fc31f12750a8e86f82a2a0631a1481850238af6408a700c68f1c012aae3148aaa89c3073c2704fbd81c63ef281dc68720753fae3138fea927321d449c4f4d8d023d3244dc4471135430e45d9353247d3d763378f5ca167161490650b1a4462852855d2a11b1a419e14f83dc85bf074c16f8102871b011ca624181a3960e341c58375249e45440c0922ea06f1c0cabe827c858b4a1c8f682c52211150602a839f0a81034e004800301a64a2a362c2b1055e42ca24dc68309350ad615a86c5256e0b2416390c68d8b0ad486191f90596482215ac2b50d8a0ac415990e48d8b0ad486782b924690ad615782b7056a4352161c2c30d8a46cc15782b723910b0e81b92d105760b0c8fd5037a36a46c416491b88d8b0a9c1569340891b1bec362848ca02f18dc04b820a9f23077c6d94e0f8da64ff2462c7db206d1c4e3ed811b202e40dc46287129b831f6c0e9811b206e090c6d4c6172861362e07187930b5e039c410804d02cd033633a80cd033a08aa5d5c46908da0d344744b25831223f258dc3a308d12c5e34086bb17622b4631a82588f5f16d43a547ab8f5e1eaca944a799b524eda531c2f30746180a4f7cd61074a178a4acc19513dd088e7c889df13b219e427a868f090a27a404582230a39254e12b9556846b15ec11a403d889e21ac01e94dc8a9f15ec2a74869830e2712371c56b0cd617bc2fd86a329324b6a31cc25d0df1173604c92d489ef01dc46644c38c4e3e444ee9066861719ac27a830b1f0a22ec50385ef0d4511d64a9905c87731ec443588ba87671cf49d84389a752071422b9356837f0fac9ab409d832a2792011c02315ed00b62018ade80472c9437186dd25fa4c340df8b33005a2ac40758b3d0fba221c3d88023165a15dc04e8a7507122a0c1238a9d235219bc2e086a71f9e18dc5038ae71b1625c443288ba871315dc0758b3d0f62221c44a8a6308ea18a49498a07141227744b88f85238e4b3c9e888bb163603c457385fb10d2219c34381df0a962a74121863909ee10a4331917515ba2b4459388572065027659281bf1666008c596857725fa4c340168ab101d62cf43d8809d150618a43548a0712e2471c9e880f107122b9a04ed2fd005a47a45584023964a06fc59992fd261a00b455880eb167a1ec437186dd0fba1de44729149049e18cc6e08b172b8e2c9c23e801b004646948d5848509862c6c855954f013900b654e930d25fa06fc5998b25005a2cb433785770d4e4f3c5038b3d25de4dbc9be402d805200b41168221261a4bf40df8b33164a006c24085cd0dba1a543bc93070d024bac5418b2703722eac59e81950f6251fc89f855104ae29d20dfd30d25fa2c9499c83b315062a741dc8b3d110e51fc4ac92ef13c6281c0df8b2d260e1a049ce8e0f267a29e458d41bf8c524b5c63b8567037e2c6a1dcc3b3150608b485892eb16364e2459643b38ef22cb41d9938d15ce4dbc59e8a9d110e0ecc10d866f253e2c9c2e2862118ca0e445038a75229a0ee458d529f8dc61b9c36e86d526664a7a9c6c779165a086c37186e70dba1b5422481cf066e2c9c9998a9d253f10a494f5339a5fa4c3455893390f761944331925715a14ce697e930d15064e345738a9d08522b4499c8adca71b2c9497e930d153a238c597824f04962cb453a866f0af2538456053898c5231dc50392ef16da4df6a498ae6a6d7095cae343b38af215c453a83b3162d371e31b847d08fe371c2735363a4aa0c6412052eb8d021a543ba92eaa6bb0ff423553518e96207a99cc3fd16f106de342847d003600b40db85e2a40b10a49024b0f8806339253cca7917823d44587496b838a25aa998c6071db13c264738f08a64f0ff438e531b848a074caae52fda5fa2c1a986cb39085a2a720dbc1b71ac14c26ade94991f214c1e23e801b005a0bcc30181b790ae06da97ec42515394bae444904881cf16bc07180e6a4a71a0c2a251fd8b9a11fc3188354a3cb479446d51cf8c621a142f151af848a494a8adc24d1f3d44462db824d06d143f603981df151142c644486990d0e412257fc62115fd154607c88870af6154284cc21b19dd42261a39110a0cf281c63b427fa39e09fc1c191ce9f9f419c9e84f5da94653627a2c25126c529e627a821b0d1e19c40458a8f12aa51fc53c4a8f838a2a3a2a8c95d14c225644f187b1089a42c42a84ec98882384270ac1c929a64f42708c8870f6222fa707c5ab037d) (ReplayFast.packedGroup 6 0x1cb43f68fbb02d50a2e67e87ed1ee909a623f84810aba008a0c0c4550812215c338417b91c6203c3bd85b5004a0d340bd8473254a238c8f7874b1ad21cb467e417b869a203c471877b0b46008c2db91ef004a1154125815d00f21a1442b88b11af631cc1458ac503024f9c39684091ad24584362920a80534254500845500f200943d784090f5e0f844718685212a03ac147936b0b9609a43be8271004a0d340fb8857269240f43bd92f70caa198c3b3838f15c20074014818702f64f9c5d681a10c3e1ff46be8d1b1a52112c6aa47fd8ffa3054654927b1a511ff66fd8d050a5e387a3d7c8e30d0a4254147936b04d21df401287af03ee215c5638a7f036a4c4a3d7cde91c0a10a463f47898f8e1d0c4124269a12a09a4601477d869a238c2d7878f25f2208caf08f7c84d309a484a8c8284d34254134877d0f1209c41a688e308aa4bcc6c18029017e1ff40b488190f5d1ff684a82691b06005400e85b5014209a43fe8567201642546c180c315c202fc979877d0f1e00941a68163175a18a433786a31416434c1f08d83003a115420482a50db601e46b4838f030e4e9c4e28cfe90330a3c03c47af8dda0694191872d104909a64718269212a0d3422a867180f211ba134c671045a1a7484a8271004a0d3447186850ef60a3c6bd885710a60694411856727c231cc1348b208ce319c4471869d212a1a1429a877b1af62b8442b8d0118e519c6471877b069a238c33886d10db21d9441187af103d19c633888e30a6a2b846a54671869a238c41e81951032159c1388025159a402c5738670959b2b349db4671959e3d8c20445578ce2155a84ad00b11c60d342379095004a102284ac8e30f221dec1a681f7109e0e84aa08157104640f613881a4a017238c9c34ffd88523972747c4291a21009601293788e4f1c9c3998cf8959f208c39388268bbb055c805872710450a3e342888b109a22ba06cc47f27da008a012d03d0efa1e243c7879107fa03641a6828f04e2360c0148025109a069474786ec804b4adc01280150d0a56948cc862f29bd0a3e81e878f0f220ff406c8685051e2804125825726de238c2ee88af111631cc87a8d932b4e0dac8cc862f002e537a2eed03d0efa1e243c883fd14020364147824b04ae4dbc1a688e31ffa21345628c73063a0f2c15085dd036e2b3a7fec0d9109a40f43c4879107fa0a3c4718ffca07b0ff450080d9051e0d34471877b10a6213481e82fd212a3ff60d28ac584e63ff4562509590460534190503d84e20694411814d0b6a0c8c14f935081b30a3c500845501b201e2747c29f175903669bc83fd069a238c3c8954105fa036406f877b2016055c13882e3207a47bc0dc88231496218418a883507bd06963e680230349291610b81c5148a4552147d50f051d206e75c8cad0bb6305a401c68f1d1d0a3e47192e70f221dec38a880301be0a3a401c8e3069a2804973879127f61dec38a883d04da095c180933518c6039c00b801b27e205342da85a3258a200c40f87a7062a45649bc888b10de21341f0925707be199c0e090952236206cab08bdaa2373c5c77c8f2709863c2a84ace531c9a39742618e46a11f423c15982b12129423e84782cb223d4246848911b0572449a401c8030e961cb419153f1869a238c9f853fb82ba47fc41353f182ce0c5c41152e791c646da8a2c5cb228928061a68a009fe71ba4437802f06c620ea53dc6db10ea29ea6efcd69231645f467e82b325ce46b267ecff3231531ce6f48df118e6377c9e78cfca7db168c2af40ed8b6a03b2715d4a9047d0a463188290871b0a6471540b7808e0e3405b53e38236008a990c8e52a9d0a46342932105222fea8ccc6850bd145de0eb820f0c0e0f628b6c107182d3426395874a9643342470f8c051ad207145905167802a57128b0d1911ad1452e3679450856f4adc8a59548855b0ab48b09176855b0ab48cc82a922d90ab615682b722cd4f860e286291eb94f4e10681d1134511d62c78474a79b163ca7f9292a6c721cc0ef936307b94f1e2c787f6a0671a1c81953bb8806028a91ac251012608221eac29d07a9143e2d4879b0a1d472691a82c1058e472291ad235057a476a9cfd39f1b294ece20183aaa73f10b463640bd8cba05f405d80bd02c5250e0ca8943268d23e647c8924a727120c887539191aa55429c6c44529d94e26503914e9f3f095c7cf537da6be10bc2118caca6bf32442128e3aa6a7408468e843d1a5946362128c9ea2ff3afc94d8eb888b345fc22c918ca68346941fa83e9181939c63428e70a673077ca555329a702566298cc6032596211a88bc39b18c5429e8c290a70256445a986c36908ca1efa8d2cbf51b460fac6c0403b8d9e00ea055c0ab05564692983c6870a7925f6340897ca5fb1c2c3a452eb90b2424a968c5a128893dfea8686210c4a30ea55ac65f0c9e2ad22dec6031efe12542de528f911e22445019596a3f309bc138831c9a7334e48fc842d251d4ade00a9452a53f075c51583dea51f38ec8fc84351a714a2e2158c90a50f1624831525191ba55627d9c21b1f6534e66488d3923f1493e7dc923f103d47e68fc888919bd1a2646f8688a47f1c243838d60a4471124749521788522e828fcd1f9111248362148ecaa3f7005c04f50c584a2075c86251f99112399250ac66f142933ce376829f19e547b618c8ce8988f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123674494931a990a8e79a8c35020e19c43c38a13126210a434e93cf091a0a8c19d8e18854739641fe845523660ff434e846b11d2487c3cd8f2d1782163c5938dc900fa0cb409d93cd019203c42398301060a4aac170828505060a8a246ce5907fa12323c3cde30ebf3cd43a9d3cf1a9519c60838a0b21a618a4338875317821dfc3af8e8a8eff0a6474347538682562c125810d073207041f081f100e201dc7f8448d84b63394681439986824732014ceb91e161f7c1a180290f96237483988d1111e185c438900d004647e41cc928f0c7e16bc2d392510e121c2c5a380a3217a442c87b9109085a1d4c022848c80533ae478580290efb10b47994767885a35323afd2ad1b9519c63388d19279e3a2a014c02926f20ff41c6c4291cb100a634e802911c61e3c1a18455071a489c29a884f08de4de412d8ae3072e0e8c03c83b52a8254f407280dd04e2502c0c294aa8e4f221c4408f368dc310b461b46c58d0e1e6c6bd438d871a10a472d46bd869211ba338c66f0d4a281c9778971292656121c6c67108520e32338c429180d18fe3bf8d3e8bd303945ba45dd886a38922aac56500451506474846a8a0f03947e644bf8aee471a239c78705c60c020c8c191164902b6474846d015a11aa21dc0db27890fbe34e88e887a714b418242b7888a0fac31482b680bb220c158890f00b90b7e9568dc8857f03ac79a42bb880238b215bc16308be18ec7f2423b849a4cfc2db86510d7a182411d42b5867636fa0f1c7cd11fd043e122810e82c7258c1f593e882a710b479b40bd8d02454a033c2571f0618b433e8f9f00ce029e1f782be80cf0d0412b8f830cfa4cf43a682b502a60da42d0856723863e7c365862d0b961a5403380bd0026005c52b84f102c60b7c15b80c105760f4c05383fd034204340f140c1860a030417d42bb8e9a35a455e91c921aa439415d90b885bf19f431680bd14ae095c2788f83267a1d347cf86cb07260ade8d88d69060a03067dc8d5e817b095c7c18f9f1b0a019c15a867d06d2168436585cb0d2a02f406086e105bd030612b8f831f3e361458d8066817b095c1b485a1238619f4368806710b21b4c7c18f9f1b0a0ad415b40678cfa095c8e1855506d216847cf86cb0c5a3e0c2e58695108e358498c80570da21b5c0338d99020602f433285070176030215bc6cb0b961a5444982b680cf095c1b485a1238619f47cf8f8326321b3c368862d0dae1b4c6b0884700ae0ad42aa86cb0d2a019c050806b25c6007400f88770a0e28fc2e58d9908750fbe97a89ee87a737946f58df11c4a0fbc6f342df90660ada15ac25706d219f499e91c30aaa3e0c3658f9f1a620ad416f81530b4211cc2008e6706d2159c73184bf07a6393225fcd131c9e392472a88111c6111ce12b8f830c5a19f47cf8d31057e4cf436584bf02a611cc6ba8341230111ce12b8f831f3e054c6988e4d04ae3e0c3658f9f23860da42d081531a62399c2b38e6507a70fbc729415388e619f499e8153086a336a053c46907260f4451583d3014d11ce23982572386054c21a8ce0897f19f431692a9247e4c62239c4731f3e095c1b4856702a60fbc21a8cc088e7054c12b83690b4210d466343f1a8fa18fc49a43ef8f6221ec33b877109ea3e144eb8a4f1ac5054e0a982570d960da42b38f831e0619f499e8f3f0b423c848e18f431f3e3c4c95889e127ca31041548dd6871f113470842a98c56020c1d9415384ae1b2c33e933d1e7e470c7a18f9f1e260da42d08f211f063c0c1b782b50552155431682df1ab6204474984010eaa075c92d91ab148e38941708152857f542c8d58c631fed0ad636b8de126310aa63168b931f724c62105c6350492074c105418185160602152c2c3056a012c6b3428b9eee324a0c0ce331c8a10b4643417b8afa12fa0b7c16b008e05a20a6c7cd2b3905161f883ef17e904fe314875e821f043c2d1856114321984896411d91c6009412892b281db34440e78c911c8e397468886271eb9029e4188876805300a41a688e30b5e52e43c78acf014d03663699290814f1a1c3a589ab0e0e4e5a014c025069a09445f8802901c6238c9a185b5218a52e43628dde80530094128834d021603b2012c34d004a00a4a9e826d0f220c0406f88e30ef6029c0ab85dd027e208c06c8c630f823d8a053c34d004a00a4a9e88e30f221dec18080df23760f0a012c8e3004a029c0b78029069a4e1c0c0828f023a10246b481f7029a0e4c67e8145063505366b4834d04de05340348aad054a16d43c4414d869a3dd40d28321029a209208ec17b069a05bc47180a7297200940c0828b081204746b4919114363772145c28f071d060622a80791ad245c48d682bf231505ee1a6816f014e0094471881f104e168c011877b02f6115403c818108e505ee3bd868510a6215c4588ac52b46102439340d9890203620b7c8e3236e07dc989805525fe0d3405394b908aa05bc2398ca700f105be22a83a1233219c2053c8e3069a05ec14580a708aa01e42358685236e150497f83a10bd1029e053816f02d90a2e012834d11c635a414582a900520d3401288e308aa01e420488570ef61fe418e83210e5a3eea160c1a506390aa61a6802511c635a43b382c10fda0aa491c82a724150aa61548a408ecf477c8e582c7055e42f43f691bc85830b0487582bb21b50b061608c008d8b) (ReplayFast.packedGroup 6 0x3adc6a486c5a79e3c92344c0250e1e1de415a80291e1619e43628d271d6a160c3538a0728ae1a22362c0250e1e0ad436287790ea6351a362c70f056a00949e7877904a21b1436346718ce23ada387c77d1d760ad4693802510264334344d32b1cdd130e4c58754856b009401486890ef203ac7958ebd1a9e130c5e0870f0fda0ad470d470f8d1203ac0148f0b004a3af479884c30e1e3bec5e080cf0ef23cac6a78583103211948a787ed244a284c0eb818712624b5403b8bc302752066012868901d600a475e84c30ef23cac6a78bc10fda386c20084368e1f2f04067877901d63cac2c18a15142624c440c44c38ef203ac7958f311e16160c33c82510682130c3878efb0c4e1a8c50392ef1052100436344c3868209443bc80eb1e563cc478585830cf2130c8628a1b9b5a20a2261c0eb1e323cc47858f2b0b0616e477d918509861fa46dc470f81323672253c401094d00960128cd08caf061c0e28c808c93004c8ab42df819e19e427a86491c450afe46f846e804b1a2401282df11ca1a0412793c100523c2c3878bc1019e44648b78a4e804b1a244098eb905be23940148f0b057e4e740128bc10cae2f946128581143630b4075859f1872113493b4a1b97822d1c543465780523c2c15f80251782033c16f939d11ca195c51f8d3b1436350a51fc657057e00945e080291e16033c16f939d11ca22540758a3f110e51fc226895d14c222fc23887a70f220d24411859f1e2d28fe5e08f0b1e323bec50dc59f0b0201fc898916f2201195e15f8025178200a478582df1a961a0444a8679151e21e492b8470857f0b7c34088e500523c2c33c82bf17ca30cc32b8c2d24e23d645e080cf01d630e4226912f22de2d1c87946578d2613d42b680eb1872221c3d8838f14b229744fa89e31bdd0afe16f80291e1628fc52b82df0d02239401482bf1e2e3d6432b8a1b1df1195e16f88e51a962f042268ef900fe195ca0090f294af00a47858a3f178219e456280eb14ad2b164438a8f1a95295e6a793031e6128fe34088e504ae49c415f8f17110e1a4433c84f51a9651fc7ee8ece94373c2c5e080cf00fe44648b790ac94030d24993838c9053353ca498e8a9027085c10c8d268d131a24799477f87e620a23b3c0cf21651d7e869905e82ff013c0bf46e190260c121c6cd3928350b7e75c82df071a334216fc0291e163c9c370875f05be334c0128bc1229e281c4b880eb19aa4f44a878c9c85bf1d7c0148f0b1e4e1b843b3877f140200945e0914f05be30d2500cc371d120a6479b477f87fa4de479947678dc21d9a3afccd1186a3c9c37087670ebe1dfc79a475f8ece00a47858107142624c43af8f2d1c3228042c18bc11b920cb44f74a0184960d1c7d549ef80fa573a3b3c0eb1e651b866688689885a3ae232bcbc100fe3cb42c683b680533ae432b8a1b005218d412a8f951e5900a650d86570052392c667868911ca19c2344ce4b186628d477b954f105e2f02014ccd11436195c12780291e5a239c2d58455019601e43c9834910461e9c3b38887089a22fc52f873728fe1b82014ca1b0052195c66a8f3101961df2014c65700523cb446f9331116900a632b850900523c9466689bf0e29195e66886570d1210b423847278f62430a344c6570a1200a470b46578cae286c33f8b190c6a095435b8a350b2627bc3448bc10ef21c9c7438f351df23c5c43587b1218603c407c91f31a9527be12a82b48d8b100c2148e568caf195c3628a3f0eea237c95d89ef08122804aa793bb149f2d1c8564a018fbe1d34204825727762d1c87991070e9e112474346c58cae1b14284802913de0ff469c8cf5140127be32b8a3f11be27ba51fc5090052195c3628a008caf3cd432b850900523c9c51f8a35149e0f8461a8e871df237240e493d10c56020ca734a4f8a1200a432b8f2719ca28fe1278d4b0a5e3a1a32bca1b0cae0ff451f8a4191ca10da51fc77d19a1286e28480291e4d28066668715885a3ca232bc6571cb214240148715147e19fc0dd8a010f361dec45891f1111650e4150471598623cac1a98e848caf142401486571cb21c5450d954f1e4d286e28480291cb229044728a1a9483280472c471584ae286a32bc1bb0a1200a472c8657143619fc51a8a010f3623943bd88b11116028c5a38861213a1c541c590bc943710a466646579cb206ec2848029143608b412d86950cfe28fc95d8a010f361dec45886570cb6197c44588610d9e1b5c58987150a7e14dc15080e501ba1abc2c992c51496007c25d861d079e10da51fc8e51401286e2148ccd049e3142500c4290856334a4f7c455086e01e42364029805233424f0c9972085275e20c8a07208617c42f792ae921f0b8c8354877ab0652a4120483381ca0a0caa042a38cde270a026c7930b5e0d2c07380e3048a013418040299d7200a4151404d82da05a40268fe88f0f3cdc9e78d4c80533ae43c38028902334e483940299d7200a4408875f23d22f0479a8825848e074c41284010482437c08d80231c5920963378e870ff23cb240ccbc11b962f0c9da48119d7200a43af880f848e1df447184291cb2100c6918e188ffb35246a78d190ff3163c7e747ed8cde4f3c7988e8b0b1e1ebe6d694928f1310049bc40299d7200a4151c4251dbd00a675c8f0b00520a8c3c3c0eb0ef90b7e50590d305be3a1a338c42d1e5d)) (q (ReplayFast.packedGroup 6 0x218a0bbc82d0c4a1a4433a85c522ea21144428a3d1186069c3ac835b02ee191a3c3c0dd01ca502ca554721a5362824967862110923e742ec47159d5e24647544509900629620dfc5ad1f150276312809c80734df40df8639149a00e21cac42d1ab50b7e39e88fa837f109431c850905be00e443981bf0ba645fc7558a1312620e549ed8ec4872b047c95180f111120ffc0eb8455143e0e5437c86510486097a284c63900721a1c0df8455072b222490f81d707fe21cc4fd947327b2206436a8e7685cf39dc70442df942a18e42128e09037e00e457b825da43e22240eb83ff10e627eca398a1f27160f748558714807306fc01c863905ce092412988890d321a0482488d7084a46d48b288b115e634b45cf8a2510aa213c3b687851d560b7c3e78eb0831f1cf426741378656360207bc7990f7100e621280390cea3afc31086a5140e4bbc696929d1ce503d641e8aff1d4900e633a81bf086628043108dc12636074c3528a0914262764967893127aa10945788af51d962e7c7588889273215e4762832f1b2a04dc0c7819d0452447409d80f101ee03d403b8081048623d47528651138218dc01c850909ea14847aa85bf0eda120c9fa88b280733aac3cd88b3107a261c24480390df61c8209bc5790c4219d481685d9107a120c12e824301e24e6c09b83379d560324887425d8ca208544599385072906fe19b81bf0866293412e46398866097222cc42f1c5d0e563cd8eaa866f0df40df843304ba0cdc1c4c4251ce50cde1f58a7885cb19fc2c99406837f0df40df828684bb109476541bf84ba06fc9cc878684bb06fc22a91e5043b08740e483eb04b908768c68e72837f06fc10e82e5066e0e242178e5c866f10bc68842e5885e3022143c45906ad08761438873037e115436287db043a0c3c1ca83e107ba07041728c3b187a2fa46178c17042e15dc21f833685cb0fd41724459884a0e2475f439586fa09740e28357884a34b212ed3571401087614383b108aa06fc12e8fc911e6225410e863906ae44dc0ca837d884a305a1abc36f073e0e8c1ca916323121164212882d06fa4c7c1ab46398c7230f41958bf48c730b941958d5707123ce2172cdcf071233da10ec45504390a1e0df93530ba63dfc172819528ce0a1c93d93571aa50b9661d8be910ba3032143c3eb1d1a0e2468e421d8c7206fe10e8455037e1c3c1438263062225ea143c21d08aa3f7a10ec455037e1c3c0ef88731fb232fc46d88c50fa2194410f8023043a0c5417283311cee103210ec1bf10e623140118455197e194438788db03be3f6410e826312f60c64198840d1cee4f6210ec1bf10e6115446d88c5004632fc10e870f03be3f64086831b053a28c4527937d243e0a1c40c4a4f853a11547da93d88f4b19d49a387a5080d06fe21281be866321cc1984a3f9436560c0118e2a837f39cc60b81bf1d7d286e462811b0c36090250ac425173d280e79d88d1885a3afa362c8d10d8a234a3c2d2e10f0a4d62467c8d1119e186c5444a01884a3afa16fc56f05bd262e8b991870572428a414c01f03a2535a412c2fd1bb60c0240cc7db0046280a409d07f1455203e9cf8dd08ffb067cac042a98ae60aa23f6c5ad17a106fe0e481be8f0f10cc2128c188efb16ac823475590421acc40f47538d4e3b7a039c67f00e61ada38ac29d062a3372387d47319d21b1644488f2892313f480c87d30fb23dc437692a709211ae67b188b28b6716cc9e046af8236566c95e46ad8ab61a9e2128eb881c3077c8e8810d011e0384518468983be39dc3288b708ab7009476f407383be21cc34c85a50d12264492a82410cba198c2ad80730d5a1872344c1df10e6169435986af00e633a433192b518f900960128cd08ce321bc1ec44c384a22eaa15ac22505f900a6ada82fc804b3ae401282b5101e00a20a9c1af246900a615a80291e1619e401281530ef204745e084c31a4e3ad42c280eb1d7a1de475a86a7140e515c3c48e6e8987352c01281530ef20ad408e8bc100523c2c33c84c30f1219c49e78585143519c6742852f1e55130e075815382a63ae2246cf5128da3e4a0a9c813056a00940148f0b02a6123412a88e7196a16dc5e083430ce210b42614671804a10a49a18d0c891b054c45b842d0f0e3ca20a9c2b5004a123431a825511ce1ae4327907302a512363388bc102a60ad438a88dd00523c2c8a78a0725de10b42468a011c4919c60a9802504a20ad48399371080634e215ac6c5056a19c40758f31004a1de47928eb70d1220945e046718ce21b1675c8025056a00a4785868917821df43628779104a3c9a362c0eb0ef2161c0678219048e3cac1518a0914261cd4498937b030e10a472d8403041201dc09d832708d11a2615a91e900490ad601282b50d123adc6a486710ef21b12344c0291e161a245e080cf056a00942c3870f1a4e1d4c3bc8eb5244a453c0c38a071426515c4988e6f0802075c6c7832d027601dc04092d51d451d4e45b8ebb13a239bc701833b080211a4235825511d11c3e0148f0b0d122f042c380cf056a22dc4098679004a1c3c2168d4d0ef2351c8a787fd1412284c20081d70e6a24c49bd818719e20cb409d807701024b5469d470f856a00943878779279e3c9a387c0291e160ad43448bc1085a4f3c40980251e52130e20c852f1292130c7444689856a009438787790d12) (q (ReplayFast.packedGroup 6 0x31043a0c42d182d017660b805d1d99147e9508d6a847b08f428f8425000a1ab43428af315ee0b9c739451f88aa236c1c4423d8c72222400286ad10ae28042128d6b1d8a305c704876d0f3608f40838eab030e08a450485830a3e4662390c5f511791bc65c5842917391ae65b4842916cd1a3e2148d728c8f4f9c7a6464184a63ab2019d29d12aa1cd410b84430c7a18ec115882d12ae434c1f58fa1129607a40308fcb0066068a2f3c32f13cd173619583f50d91168e9f3893a8abf407c7c342698046168c134451d8ad25122282d3651f6113260d8849a892f10fc9d4448788522e4204dc5cb013511764ee8f5288af16544104445885239a219bc4970bcd0ade22095ad1c21062622282ea80bb041c50590d3140e25c44c9862910d611141f581c9056e08f48ae89631b5e0f140f8818900b90a1e2af802284ef12542f3423d87d655da087c26f04e20c6a07fc5b724fd02763118569099100169be823d000a03fc24391b5013a174c31c810f071209dc21282871d8a0cfc9ce88e101963a946d39249090a3aaa143caf715e6487c0eb83ff000a1a0422382170c6a174c9918eb1050e3aac06785871da203c46ca83a71d4a4b0495e87d90fa6197c95086b8850f1a043cd859329a21244a03864701ca0374a0e892c84ef027431c800501fe043c1c483ff0ba609dc9ce88e10196369c212845d1d4a3d847554277865e09aa087c23d01fe121c22394570a5e26cc087423d86ae001404e863503a6092411e8389090e001404e8635049203fc13b86390d024f5c35b84251d8a36541f487411d62164c4be8eab074e3a9213bc09d000a092431a80ff065e18e49eb826b884a3b1211ec3ff132225ec86f811b00464802099c445088239ca04ec36f013a04cc1be42278cfe1df2099c487088e085c07f8675032a25440e29553086632044aa89570e6a4b3c86980cd080e4bb437f8489138e4d14422882b10ce481a04ec37d0c7202741c480ff000a10948da8d2d124a08f40ef81950cea365403e81e912822514967892f0bb6101c41e848302661cd4115937b066d04ce10a82270266090a04ec36f090e02741be4245885e2e3207fd37d142a00148da8425067a03fc31a82530c721a049eb93af1d8a36543a680f51d4903fe2438425086600148da80ff182e4c5411ec3f51b2903fe2438005047a18d412980ff2636094c19e8d5b1aae1a0467b93af06561d343a79186847b0dbc0028c171a5a027492f8e72843b3aac48c8ea4833b0ffc11e40ff8b6e3f4c35b93c91ab50276219809c81eb0cac7f740938f9a069a026c68f29750016002937c807310bc7334005884a38240268a01090e4a6c50489d9140e4bbc2198675000a1ed447a8d2d050e1e7c4ad90bb29b2305c320888511061e9c07881c1039a072c01c8093217e3ac49c790291d4a3aac242826a81270cfc1ff80f10f4e0dbc2e98b9f0126362c1af81a91d560eac2e680f481270cfc07887a715e22bd457b8af30ba62e7c6c58eab033a3ac407f85a31432061c2828093294100e60268425090e28041438c1707fe23d494d8a0725de34b4a6c81c1217603c44ad87a70cea1ed43cf8883110a21e43208e0915e22bd431c8a0913b210cc1b7803908aa23c47628a2519ce1eb47558eb10e42160c0c3822904ee14743b6848511623a9432685cd0b8500160268639243e10947048af715e62804243929b14124b3c503897113ba001401c86750ba6171422a88fb03be08741ff91af21562e7c4928245067e1be437887a708ae491481788a710370cfc0ef921f07fe42ac425881b04861c7ca55811b050620cc3b482fc88af1e9c1ff81df0d22001422b88b9247240ac4fa84f31036229e331889f0e3e1d64a55481b83be487c1ff90ab10961c7c40d484ba43e194411c88b306460c8442a8aec90371994a5588a70eb11bc619f91af173e24941ff81df15ee2bcc37884571182490443287c70f821ee47b187588de348e491b87cd100e3ac42bc9232848b01340ef86391402188421280390cea11544788ec50ef614d42c7883d0486212c078822918f1087640d8cbf107a052632886630de1013650084872536284c4de8a0913b2281c4b889dd0c42109410e8e731c12305c4358445120e230469687a7138219d40268b9f021f41f46ca404d867e2bdc57985d3009a0914086810f27963aac9d28eb10ace052475284851fad27062128487140239cc94d8445142626f476293ad1b2926566e2802e826f04dc748435b86b60ea2496c855228d24961948d9491f72bdc57981df042a190c65f824307fe1c7c078811b29523ac40d78b0d20723a9247ac441088e34b23dac217043234b204ec4250139121e01c84251d99067694d8a0913b219d42b587b501f61c840ce822913f2121c96348f39ada4f446b747a5834a1204a91802284d7033c94b41778b020204ae7409d8d2218942e28995039202741f5886b088a1e9449f894121a627cc23b86ff132625c4967915d04d605dc1e247b38f661ed4992485da54e40fa416c86b29ed1c96071910e82ef1c940bb47cf83a61ee61ec83dd06be0a7492e4759835e1d6207fd29b14124b3c3108675200e21242ec80a90dfe03fc42289ff12491e665c8870517111d6614183ae825b07ac09691548c8f19fc8dc43a78b0e188c040873d090a573c49684ce86b74e8c1d341a78b26) (ReplayFast.packedGroup 6 0x91c0e9936092330d1c234463d889e18f20b1c5cb02c5243e19681768a9f153c3d894e3204617fc4f18a5d28d523ee8fa8f9091eb1cf485448ab91562dac0418ba4915701fc03e8d9a91533a8474c48a791ce4d5243bc87b11023b321f8c5730c5621ac3d884ab07e121be127846e90cf0b8c181485b83a62634417caa90be5142628493d0905b17843178f730bcd206e0118e768fdb214c7e347a182ce097a3acc8a512423d8a393c7270eb252a23c7c1a906be508a393c1d307fe437c90f90ab0d3625ec121865d0cc6052429a885511e2069440d47218ca22aa236ac90f1ec51b26268861c8d7b537c1824657a47e1d22320c8910c9e47f431881b3115118e64448f78897f1ec425f460f8cea19e478545f991c2167c58b4267a50252dc898416b84ce25d2046c08d02d506de0db8f948be7074c43b45e7a7ce147a2e7c07f01022fba185c56b061516ce2c590b0806f0aac01b414d82360532287c8e30d7910c646e92d8851710c4145450381c6143a1e8c60f07a113be23f86d489b3095478441538806054a264c2572641126e38385ce892f0bd493644078cea101a22cc2572191110e37b8eec885f18c426444258c6e13621fbc4bd105d0e263128a8c844715a411140719bc601c21abc62726110bae22685f8827b167409e42b784e21e82135c67d0c5a0c1417e80b91d85093601782e105f901ce43a8072848b290c27741b7867e1e4c3aa416381763b0a099cc1b087e2faa039c61710de140a019c1d710b5001600280330d59017643689ce806718e443381b70c721e3c0b18639006601cc02e842526fa39cc7558ec5182e215c7e88133019e161c19783eb0c06061c22f848328c626d20dbc63910ce017431688d7036e25fc2128af282c718e443380330c72091402e862d269e01cc1268133084a46d49be8ec5182e3b343cd832f02c621e46b5424d80e60e22122c05d00e6219c31688d70f86008c95d934f12fe2bcc5728a8116622c5421e85e6831327444554033942a18e402e862d0066093499d867d2422246c888915b00e606241358073026610947558eb11d4a0bac7664133887a04cc76641899d2239fc7418e7d1d2a0adc7394137821a043c8eb403380ba1154019863911f64ccc1228253135103d65e58039885a2e7a019c05d0c5a01cc07a863900664ccc24b8137048a1904129933b007211642179565105904de999805d0cfa18b40398b631a3a355c3208253275e351499d8d3d031200e2019c05d01ea18e4212845526fa3f442d981871a5a04dc221929d12ae4bbc86989b3182e3b347628dd3275a00ca09bc21700e611546068e9528ce0fdc9a081370d9103d602e863901ea2c64999824481eb18e402e862d00e611543f680f5172a2d8c5e38259179a20b47a487b1177903d602e93d50f3616b407193070cbe35ac9be407380e60014356407381ea0d5c02e862d00e64df42198639036e215c7e881ad084a017457993390cc640cc8da4433836a126a039d25f03be18b412484c922423e5451a8f492b0601cc078802329522bcc5398b3116763f645918b15110e2194393437da012001a07ac35700ba18b422a8639149a4d3c07a84251d8a34b45cf8ecd26463ac47a4886704b1084e109838e86af0d5c2128eaa86af18e4433805d06ae497c2198639149a0df42f9842526fa3b1460b892510ae3f442c38603030e120ca438d95125627ba2f9cbb9173e2f1c5de8bbf179a19e410c88870ada13d43d88ec914b229744fa89e30be6152a1bec63900ba18b41ab811b224206dc212937d15e6046c4bd81df0d5e3f441be81b50d66567a2e6c87311890df633e862d10ae3f4496681b5035a1b5c5da866326710136390804c86af0d5c45b837c86af229c07a843306ae017422a82592b8e23ac212837d26fa2e7c7558c1711ea195c7e844338f1e18e2044c7b101124ac21bec42500ba18e45268ecc81eb246402e867d06fa094c9d7936d0e9a10bc8da84331aee391c19e80f486fb0df41ab87b5123201740e284250c723b145268ecd11ea17346ca491980ba16dc3df88e10c7122ae2168ecc8fdb4cec46b87ed04b116ce42b86031fa206d434088d7115616cca6f48fb91c249ca3c7c05d11c246d43c8937d10ae1dea0a0c33f02811a9e0d881d70f1e21da02ec00500ba1a9a46dc58b1f9d22a697586ec8f1f074c0d881ab03fa497414e8db28a031e3c2d3850120990176453805c9097189c752451d8d2e21d480145018a02566424785a7035622a224bc42f1c9908f627a851c80bb236c02e823d18762fa4621866f109508f602e823d1402484c1ab423d80ba236c79e8d5d092e3b3202ed37d0c72017400286ad047a115465f8663084a35ac3c88e088f4b10a4733405d91b62804212842f00b91b5636a86e70f49236e11e93990c7122e662093a91ab510ce00286ad085e10cc73193331e7d155623f84810aa908f600286ad047a229e31c8867a6664df2415c8890d0a39c47e3909285cf4a3cac9423d85ce08f4500866f10562fa4621884ba9de305a415ca0105ce041c50392ef1056484c5168ecc85cf4df41be8a01000a1ab40838a0725de20ac9d48a2d204218e457b8af30d0a0b9a415c23d06ad017602e8e728f3f38248198eaa847b4df4500823d08aa18e400286ad11e21e7c21284551ce632fc33193488f3f0dbc212805c8efb)))) (q (q (ReplayFast.packedGroup 6 0x2b043e785e7105a465c142874d0146420412183050e32050c00349c98432221c0838a09259e1cd40ca840722aa11ec9bd84830192443c6db473f8e7e389a4adcdd920ee3a5239fc4bf0d3a0a1c704822d110e086423d8d68897f1a7414383d5174e2e0451c8bcd0d3a0a1c1ea8b81174e28e40838a070cde12fa1eac69d07a915b62b689c88a030ac44ad42b385661cfa1dac3b50a0127ee1a189fe939f237c57648ad86962c8a375c3f5150111fe23f88ac8c2b19f44e7449d90a61272148d33305210f4630a83d089df1bac27744918b2212423e7d0df21551a9e0d986a68f730ffc3e7476393f61ee22aac76327a50c7e2aa831e811315b40444501885e14021d3c32d074d20a62e8882887ef07941fb46e78dce3fca5bfd08f212129d60d993b28b7b16f481243e9800a0fa225fc629097e2dfa51ccae12b164754328860903820f8451c9357030e424c01244bfa43e0ff46f181df21be075453a92a1232e090c078811b097e2ef25d3c83d10ae2e9a5c0c0711701168e1fe81df21be07542d143d587aa2fc67668bef885a3d0a1eac3d5050e18a4337951f067623a49ae8bef1d2641dc5d28d9697df041c50590d3085a2a0e6ca8927a55a39ca23dc58f020e284c4988a0b21a6281c4b886290cde1a34196807d279a573c09d80a9045207ac02f85f70bfe26c445d87a90f62040423d892687ab2f0c5e6828715060f525f6c11b004652a25dcc283075e013c17d4a83978619bc541862916ff2e545d28b9e95070cec474935c87ab2f0c9858b7e850f30f41ea8287188619bc4f8c58f17d90a1e1ea866f17a2310c5a4833b04962b84ac586510c1227c20b7c28702de040a4f8c10d2a6a2a0c6068c17177204dc443844b1efe27c25e8c07116910f561fe83d5086e300a1eacbd117de300c62182a3140e0cec0ef83fd03aa437c90f8a8325422fc49558243232e1d64141839b07a92fc6078811b149a30ba5f7cde316912f464748bc30cde2f4419d935d1686163c6218bed981a3f3c60b4be5885a31125f1c1b5075d2d2e07b830496872d2c2168b4297a34c2c5fe4bc38682092c5d54bc1a21e3a02416c5cb243e20b25dfd2c31d552ee62b3858302d2038c6154bab91d211ba5d3c95900492c3631b8b0c893b12748cc4ba5a86e4f424f1c79301c616bc4f14b938a5e3a325c5cc8318060a646fe4b71a7a22dc205bc1d3016e51841044b898ae231ec4e993de96fb437c71c83dc96eb32b44e8ce7313a234b25b8cd1d279e327a5b5cd07279e320a2e1c7db0b852d9e39e808305a12d8613682ac898b18842624b5f8c4e27825aad06109992cc6138952d14612c9e04185890e7a43b2592c6510c1204da58ac2e7162a008a19bc5cb0c6206cc19b8a2a964716bc5be4b21a53642d452b46738b8a19cc4fa4b1b83662c6a3c5c24726c51bf61a1878a8a8b41cc4ff864f0a890cde31783368933126437e49ff8f9647e43c5c8dd0f9641cc51382e70c9e27fa24cc6830f16126442c8ab52ab6358213bc62f04ed2c6e3418f98962b1f6c67443e9993e0fa46364b0d87fe075c0d78097041d2bb6839864f26a9209e94a8f6d104d2b9e43d8887195d2b9678a8c2b1a8251fc7554acd8d5a3342564ccdf000a3b9a562ccc9000a3b724bfcd37000a315a484c97f25bd010e48480428aaf3b5c76985571dbd19de3398676957f42649788750955b14bc62a4a8f8c4a06540f547518af61d42046c33d2b2a0232546cb61000a2d3a49dc21b12752a263488e1495030fb473c49378e7a24dc154489b99c232b42268c5481574394937912b2442476c055920883df020c0f74127a306445409590a48087049c0218e7a824f226c093445d8bf611724f4cce1198232e466388ab13d129e6ac18e2a847f4844769925f07e239e2109c21328fd049e0938d16821f0434527810f01be08fa539c7db198d295e75295991d71293e0868fb6949b15ec1ac43d587aa4972402c69110d651bc40246778cee3c2a289c6b70c32144a50cca1900fa02046144a199766020c5a44a159972020c5ed4a01838a18a4a1e45bb823616ea4ffc607249d258e77188ed800a336a456c8ed1dfa3c342b48f1a8fdf1ab466747859dc2001466b4481a7ce20ec950447f959222b20ecc1d90fdd0a1e23f8481050d13963cb878483f31394a00406980d207e420082071b9901668dd8059074236844b1417d82fa178a4fcc889144927ce5aa8005174d1cfe98e873e93df012c63149058c9e24124f3c64f28e9278e32894b293bf2d9c03f8bec939f18b405349c7895e2afa4e0d40b04850db641c836c9353069c4bfc6050f8525d69cf8c6e92c72b8c8e7840c8b37166c011905292b74c747e5495183fe2ab24a5c315103d144628890368c03188c30048cf8f96233a456c8ad1de615fc78348ef984e04443e68a190c9a18149de48ab99b61ec466345cf8a5e327a223ccf507fa34e2099c4471156173c2208cfb16ca01f409945cf9a4a173c5af48ab91562f8a223c94b11de3f5422380830265252e4558c23089a304a4a2c94b128a31d4772494b9a6635642208d2a928b111c2268e9c8a9713d43d8856d0a9524ee443880314b20e3a495c4191a69152e34889f513be29647b4854a924b05541b44921856246f248dc2470802437c0eb82410c624f8c48d41d590ea419a06dc0db148e07440ea843a9237) (q (ReplayFast.packedGroup 6 0x41c50590d303261dfc2148d9488f7114423d88e307ae041c50593e503be0e5c09183430b761e443bd8535107a2094121895904e20b8c08d8317004a208c40f828f0e76166c7298e47176e31ea2ddc1231bd911ee2dd83d7024608b471d82191cce221c6bb847b1cc516ee1cb8123171911461eb8397024616ec22881071416434c732819308521dfc6cb45bb886a16ea338ce3b174a38ba321d2ad1c5d16ee09183d48b4701f419693cc8ab710b45c34451974210a45c743d7982e10a40918c0887ab10b471d4397872e0e8e00283a308523a7a1d1c123000a390a1cbcde30496048c1a0840908d10ce63cd877a843b00141e88e9e829b001419c41238246001474f83d707aa22241cb83a3029a048c10e88572066001473c840b1b4621a4653421d800a39e4356819504390f5e1d18123072e001477482991cf10e8e0a681230d3a00141eb83a315d62ba4344812307ae0e8c0028c1308a21a740a68149197d1146002883d10ae256474d43a387ae077c0a681230d3a0e8c4398fd9197e1734328881a874708641eb814d02461a7400284510f2232fc19f84ef0cc605246b5883d1efe1ab42e2895914fa308c44383a304c61f9453c8c1f1066156a1d1c6610745156e5d78c1c88a30f5c091869d000a23c465f90fb059230821ebc123000a3a7c1eac12307a310b456443a393c6309c60e8baf183d0e6697a86bc872f048c0028c20859320f442b89590d5908764e28da2829b0014706812382461a74164834909de05bc0a688e326f207dc3c895510a6a213c1d183a1072e5504a9e942304e20b8c3c381a522b23d8c411872d20a616ec191414d82460b2410e83d102de19bc1cc814c87a30874620416f949205ba1ccc66f020e282439a839904323b2a1ccc4ef07fa437c0ef81d5063a1e041a48fab04720a1418280c9045645540c3802510b20eba11cc4ef0f021bb40d282e305fa0c041908283019208e45f6822b030e50b218ec3610ce105be2778349049605bc1ea42c9843a048c002834300e20b247128d6911c64e64597935d1bfe2e0c6028079227e431c70942c982460d0c10e8e2511c64d74164414d9d26375c5e594e10ace15e40a68f2085932e2c704421d824619bc34e834309de087446e9073264e07743e589fb144e233c447889123f23dfc4388fbb063a2eb43c088230ace1a8c505842d21a60a1c60b421d82461d042168629112a21dc7668f7b140e282c4b890d3043a39cc43588bb0f4e0a1c1a184ef00e20434ac5839907b228e4191914b07a108763a0862902460d0c277842d1d9a3dec50989311412276439a8af310ee19bc1d88de303be0ff45cf81d51c12365403e821d004a0f5c1648eab0b0a033c09a80f10486194410a937b030e2b1c42c885113490b265cf8d9500fa2bcc27792fb1d6215e4164885910a2069437682e308e64dcc19042c9973e365403e8f5f1d4a028c5c490d9059243a21ebcb9f1b2a01f4704866f107a22641eb8eab0b0a033c09a852101e2190c121937b0ca2061c56343d7973e365403e92fb0f263d7c7588ea501462e2487382c921ad08763148f7b1416434c50492cf140e25c45788af5045a00140ca85db107e21040f585ff07ae22ec22889af0f663ac497d936704390f66125958b164a2b820b7ca79021a037c14186e102dd0a1e5418b9e83bb237412592b282871614ae74123828603ac0918f3f024610b47624123828603ac09185a303ba163c1fe8c4125ae282c86983d883bb168c1438123028603ac19d82a31416434c50492cf03ba31041ecce93255a375a0eec00510e6077c86f833107b20d7c1b085cd03aa0a74011925d0506077438c855b1882176c41e8bb90ebb0c541898aa68e7f1d349df45a38e82048c2d183fd0e7e10b46ca473f8b1e417450590d3085a249a2d1c7410246163c82e8a131262282c8698287028610b419d8a8310e6077c86f833107b20d7c1b085cd03aa0a74011925d0506365419685a28e3321645f145a39b2a01f409d95cf01922d2c755446786624d8c23391ed21f90a1e7048143026f03ac98541238286048c5c08137173e050c0918b81026e03ac0e0c42d179504de19d958b15c229241258a3923aa18240e08651147e20f41f0801b277204dc35641dd8dda426ca3987650eba0bf2091cc1702862f441438b490676050c075958b15c22924125861b03ba198c51f88d30036037c1418123021e012465284bf885a375a143c0eb1bc62d0a0a1c69d097e050c14381071416434c38c869d0e7e256c14384bf028637540838a1312622e9c03e83fd03be487c19d8b330f9e465c12180f102363c7c2bc81350192033c1828f11050a168a4adc1431c4120b644388ba8e7f12fc0a1869d050e041c50590d311d2381c19d935d0e333a449568dd4897f1a741438143097e041c5d38a0712e21c64748873f14722e749e88bc88e7f01c45e347198286378c5e344bf8d3a2f0c5e343d58496444a0a1c69d07aa0a1c25f873f02861c64337895a8e33163c0838a1312622e9c90f83fd03be2cf46ec87cf00fa0cb48cb89890271050e34e84bf050e08b40a181071416434c5418107140e25c4443821927a211ec6c041438d3a1cfc19d83d5097e0a1c5d383fd03be487c0a18d9515ee01f419687cf279a465c4c4414383be075486f921f0b1e047c34d822d110e08644e486ad08f6) (ReplayFast.packedGroup 6 0x83430b8dc11db609d476b85bf019e3d54982814284eb21c443692a11112289481988c90da9083634e812300d200145828b070402074c05588891dc607cc5d48da3065a0a8c5068a371c1a163c36287a71cea1fcc819876d1dae465c4c4876682ef07cc03480051da62ea477181771b450806034800503e62ea4771858f0cde3ba47e78e790402081e2148e42840301a40028b07160a048c0e9878f1b4605dc7698b0d24ba2fb414e86c082ef0cb41518a131262282c9f2858f00d219bc00286270e7a02040de8177276213343d38ed71db612a4a9240a58d3629545f6925d0486197405241f584e64eaa014c029060907ce98d8122837b1a842c4873d070d02ae1e880698156048c12381d300d21eec32880eb1d962bcc57b8e09037a38ec3fe882f004906f61238b0e826f020475240ab80d248140348123048e2c3c09b406980d2048c0de80ab048e143c70440ab824606f4055824703a63b2c5798e3b15ee1ff40128a790e421eea0dec1230156114403482bb0cde07cc21481bd1ccd07ce0558170837b2e343388adb1c5e18843138fcf004a391c2c283b51c9905c621680b788523992055c0690246091c2018b6e812f3b2c036c4351c7501a605b812300da07fc20182bb048e074c34d87bb2b06090416e865d06ca019403482f5012e118c89c91a3232a45f420783bd1c51025e09180b7080601b4123958303a60b74120806505ea1a6c3dd865d00d20aec1b281ff0156047c34e8171023624545518bed012e17048c79179233e45ac89e83bd06f638ba0b8c123016e100c03682472b06074c16e824100ca0bd434d87bb0cba01a415d82071b8a07fc055811f0d3a090403282dd2b0633f44748ca503e6011c56b879b16620bf2036c123016e091c0e9869b0f76090432e806d08c60c34166917d1fc242b415c81bd235901b609180b708060aec123958306ca1eec33186610cba19440e982dd048202ac08f869b0d3a01b408d8117004624540178aa9004a05c4551820103ea014402a90a7202e17020facaa30046100c08f869d041a17042df8637202e124c27681f5030e013c30b88490a7e20f46b4883b01ed08368c79179233e45ac1de83751c5d08063a68e0f0e5254ac80b804f214d05c6091824703a61eec120811b122a008cac182dd022e00bc05580b700da197415d869b0d3a080408f8275037a014402a898b16fe405c095812f0b8205c2100c6630cba19447ba839311d21d347078729206a18dca95872b27ea4cbc45941bd8e9a18dc7ff406d82461eec32e8651048e074c12095830806047c15d869b0d3a09bc18c806d17da046c28a8dcd155218dc10080251dea170489e91a723524614003819f0fd20b2c6ba40b78576048c12381d30d361eecac1824105ba197410681bd00ca02dc234830d059a0ab417ac04b1f3502de05b874c837b0834091824703a60904ac1821104124b4c318874d037a0154234830d055a0b3619d8d68841b048c12381d3048203c43dd865d05ba560c055811f05761a6c3918469004a0c9c94d8a1312620c34166807700ca04e410684df0ace163c02480b71b8e37545b0802e859b048c12381d3048211a418680ab08da1c8c012929b141a28dc34e88e90f76082496981870e9a212441e9197059a375415682f51c410b363b683270b1e1fdc19d8abc8157048c15d855b08a211ec0e9869b0d7202ac16682071b8a07fc12381d30d361eecac1824105ba1974032802f00d2011c0258ca508c6166a166c0ab02460aec2ad845108f6091c0e9869b2b06090416e8065059a025c31b8994859b02ac091824703a609042ad85bb08a21ae418680650e9a027c02582ac816f383c39484248157048c2ad84510d720e5c12381d30c8602ac23187bb048243ec29a8497061a3f82055c64302460aec2ad84510d721bc412381d304224b4c10486310e9a294401291671f1247cc08d833b06220c3418480f1074602dc7f180ab077e47048e9841f0599190e091855b08a21bc412381d30f76560c120865101e2046c08b8023122a49745548025074610a43cc45bb8246091c234455b8b761144091824703a6100c39180250576100c12381d323e6045cac1855b041b083431b809f002e012c4d145bb8246091c0e984030e46009422882090352156e0d791f3023603c45f68a7714e21c1453743978ab611441cb8435242d166e7df91408ab7048c34e88e90806091c236447b94d210a45354451a3d2048a1d1cba3173a1c145cd42bb824610043c5812305760e8c3c483d7886a48321d1c12305761a740e9824708020e8c48d802507ae048c12389910cc60854310819f085221249c2883d0f3d0f5e15d812323d20f5a15dc1230802437c22884ef05751146091824703a609044c695830802437c2288aa917d9114609184510802091cac190df08f606f400d82ba88f7091c0e982410802560c7c8806d25ba264433182dd041a082431b8d1f06d64b1436986e70e8e012c18691811aed114609181d3048e1004120958321be2fb412381d304823eac0d78401140a26021d1c2412b0623a48e288fa82470e8c09180eb08a10f5e2148b9e872f156c5c7412388f60f5c31481071416434c0918429102e39ca091c66f02460f5c314847b072e041c50389711416434c2cd864311e6399a2cdcb91170a2e945c3447b872e0f5c23d8429173e))) (q (ReplayFast.packedGroup 6 0x61c0d49007026e4982160c62100be2bdc6ca8781208a0d7c09b83af056a4ba4161883d062a0c4c4c3889d063e142c2f48eaa826f1e041428283034a1bb418f82e305820c0414e935a80170d941d9842d026e3b142018025005a10b4704833b077e163c310866f0d4a2824216821713b2281c9778e73039e50f4a7180f11d621f6c19183d1001615921e8c4f309fa4d3475543bf8d3a150209bc025005a0ecc2018365085a1a74704833b086e23a425390cf1d8a0a741af869d11d2075c18e81d5085a19bc31086a514124b3c02f858f0cde1a94509893115ee36541968f8d050a04dc0d7c187035e401c01780c912d104de57b82b5044a0b84182802f01922c3409b813a877b237421b412d832a25544ab873521a604b21d9c0250c4200b41b2929b02423104012802d2536188409087408757306c61f89e118210e8e33793cf078e302a090ca0b21a6282439a8a0725de085c0ca81c5288204848aa43978246341a1b2c1231ab6048c1adc42d1a590c66343945c85eb399c4838e2e8383100c12d40798246356a02fc27304da0d6a016c02d0632204418c802d00be0bd45cf88dd00f200941a681c110f241ca18cc05f005a0c6404b811d173d0c6602f802d004a0bd45cf811d1d9604741a6869d0632100c261431990ee070694d8a07042e18842e2866f0d1a26c450590d314124b3c39a8a0725de085c60b8195038a51048aa840703d603c4064850d00ee1e0c755407988063d1202fc02d06ca0c6402f80eb0381017e18c8365005a009403c88dd1a72506c02f436586ca03ac0168365072e0c64012811d25364f3c50392ef29261e245cc4365872e0c64016802506ca100c46e8f452536281c9779493085a2db45cb436586ca0c621cbc319005a0e5c075811d11c64f3c5a68b83174e55421cbc319005a0d9446e83970d3a048c12d91a308da10b422483fd172d0e5e46e8025069a4c9c94d8a0708d64bbc1f09493085a3e949ab8c0e86cb4f3c5f74319805a048c11c811d16c5070608e93cf090d01e69e78429240500b603c80eb005a070404b424d886a0f520e0c02d03822e7c1288403123238220e0c07901d607040168b9f1d96085c012929b1416434c9f28a09259e1cd450392ef0c421714337868d1c120d1c60b819512b20714a20840722aa07ac44b80f1019201dc4d881670a1a3aac2d4831883830bd4016c07901d600b40b8405fa536281c9779493085256da016c07901d6017c01681c081ab1d343a4932f161a0a14126405f80f203ac1b28025070e4a6c50590d314124b3c39a8a0725de086431085c50cde1a340ca842d27520714a209155080e104c20784fb0152017c01f84771362143406a891d166a23f21c3c42d18810e0e1d783ab050a0a0c1af83612b2a206418f436580f203ac11c430d84a20f0a03cc02500f20c341b28ecd0c42241c94d8a0b21a618845cf8e3b1ce6067c1c193a72656305a1b2c30d00f20d94012437b8d0e21721b2c36f2536282c86993e514124b3c39a8a0713ba4bbc10b86210b8a1a740028ecd15ea2bc47628b9f120e39cc1fe834115be11ac60b88e9032a25640e2944122aa101c44a81eb01e2032437f807702ce159c18c859d0b523ac475587b125b62ebc256843911062214a6643199d8a3a945938d94861b01e417ac1231a5901e603c82dd841a0b369e787a4841b048c747407980f208349e7802d17990b2e3438490858f133c92382c724d5083603c802d02462d8a03cc02502461a7403c929b279e281c9779493041a096c5cc83fd19ca2e0a106c079004a0834165929b1416434c50492cf0e6a281c97793cf043218842e2866f0d1a06549d481c5288245542038ba70826103c27d805f007e02a423b84831362143406a891d11fa2c743928ad285974f3c62142bb81c60ae690f879b08e617a41828301050a0b843768a4b03a9083694d8a0b21a64f3c310869d11d22f940ca9089261501e60918d5d024608e45b180250c42048c3378079041a0ab65d28d1c80f3086433788870d1a00942e2929b140e26c450492cf0e6a048c0028be9174e101c8aa84830a1a01e43928d408473048c1ca420d87fa1b1a0f9c8410edd063e04083b282ef02040c74123808e01a40028e9e815715f4306404780d2001410381f300d20014582804702ee01a4337800501563b7c73c8621174a4e64774404780d200141038123008e00140348b0701232c343c781d30f722fb492e861701224012023c04700d208260028206808f01a40028b05008e07ce034812326660f42023c04700d2001426281770cde07cc3528a09259e38342ab883d272208720f9c06903e608240028069098a19bc3528a091c1a4b3c0918b070f1e0ffc023869d0aae10b441e87271591011e023820d02ed011e03481f3041201a400284c5008e0014337806902ee13bc21681230f1e0ffc3528a090e6a281c4b8821903a6075418e863f1c1a0cfc2f482390ec62fb4a5586d110ca0c7c33187a7209620b4775404782ee011c106c9bf0155011e03481f3008e0826337800517523b4c77488db1cf1011e0348123000a011c97d8176808f0ffc0e980230be625ec4c881af16fa08241868313008e012c4464201907a03249c9417780d20014103812302ee18dc1008069000a07cc5d48ee30546284c4988a0913b238345838b050cde1a746d1832d0156) (q (ReplayFast.packedGroup 6 0x189c50593e502ee365209ec4371c1104ae016811f085a04ac60b81071416434c143412b885a1a74091802d023e096c1fe8ce51c11039e0eb840124a62c6c073410591ba0e3206ec62f2b32123c7af85a9030e0372073c31d01b707547c6408d8c5e123c09e402d801600b404688dd01b62e7c7658af715e616bc21a84991c75036e005802d011a10b459b8b390df90236016808d01b62e7c765825106821a2c03640db801618c42e58123085a2f2c59b8d5b1e7e151c06d8f031d26189c2c481cf08923d7206dc69903ae433c4398812811b00b400585d3024602345cf8ecb1d8a305c6968629038a041ca1e8a09141603c439a90d30682036c52b8ea5030e16a41fd906903d5036e06d8e730cde4a1c6ca40db820e282c8698123086a38ec69681c50c52002c2e983b107fa036c52b8ea5030e18bc2478f5f0b5203760f5839d00ee4e5206dc10714164f9431481231a5a0714a1e93a915e22bd445b800508a641fc4d68eb1133a03f407d82a903220fe4559408d82e200b411c8123011a10b4047d22311710236005868307fa437c2168bcb18822ce479f810714164f9483f8f2100be3c0cacc848f011e4ca42d481ad0876512a02fc2a91bad00b6005802d00be494c06d8bcd1e862cec76685af011a10ac73340db801600b402f9253024603745cf8ecb15e616bc1a68251058210040eb80db148e04140b440dd801600b402f925302464f3c6ad8aaf16c616bc046842b1a210236128842f0c622c6c20181b30e4615540e8808d2625017e5f8802d0246002c02f8b9f182e34b41a68629038a50f407880dd1d4a123c0738e0881bb438c75885af0cde382407180e702ce120c27b405f82464f3c1ca402d97e21a74474812306ca4f3c5cf8ecb0582382421a834726ba38ea005c00b00be238c016811f004a1884091869d03820d0c07580dd21fe4ddc12d8401040607f4095819f05e904ae80391510256427206ec0dd038300b402f800b023e048c34e88e326ee070487f41438d4a281c0a1841928ae39ca0a1c2ad1a5904862c88dc703ae0ad202fc0250c4219bc3528a07001603ac090805f1e821064762405f804a00b4090800b01d6017c2c782170c42050c0cf84291092401c9c287b71d56080470441439cce4f3c71d412180be037609195631a2103366fe83c71c4d017e090840306de002c44a802d004a1884337869d000a1a945038a090e6a4b3c02f8225042e033406e8849200e17649c2883d0192120c37f81430872269c9878489097a0b240758e0b221e1c52164c0c9023e515c1648e6d221e37ca164c4bd0192100c90f81d703aa0b248878eaa8593032447b8acb06f5050e33780250c42100c3528a09259e017c50392ef00164f3ca49814301d62f046ff414388064dbc90f81d703aa050c19d910f163e1f3c15cc30506020a14269414395aa384c95389e70631037615c8ec5001603ac15c8ecd0572089401286210cde1a9450394571ce600b401286210cde1a9415c81870242100c00582c90676075c2c7866f0c422824967805f142624c457b8d95065a037475583a7028644d475242c99c120ae6112866f004a18843528a0725de002c9e7949305723a449b78f4085730094310866f0d4a281c977822529264f3c0c3812105720cec00580eb005a163c33780250c42100c50492cf00be284c4988b3d1d2a075c6ec832d01ba3c541d38143226a3c1215cc00b01d6389a112c225072e04842018436844b0e5c33780250c4200b4352800b024608944248d2d0cde282496786210bb2120c41e87350246086411593850192443c6a04225824634b409182251aad0ad631b82ca844b061c00588d9072e0484016858f0cde009431084030d4a2824967805f142624c40058123156235745d28d1d0676075c67b832d01ba35041d38143226a34f206ed21f03ae1f3c15c85e90192037463c813b01e201dca509177200a5072090c121056a1a74091802d023e096c112800b004a0b245f38be1065a0cec8c542c982460654164899b0ef61e6c6a04225872e04860128621005a19bc3528121056a1a74091811f04b6002c07591c504490ad6016800b004a188433788d90d4a281c50492ef0e6a4b3c15a81950592048420384830746048c3378d2d043208ac9c280c9221e2b921d1c02d004a188433786a5056a04841cb42b58016236401680250c42048c33782b507fa08945f389f117d50ad6016869d0246047c12d8ce5180508961d183aa803f007c8fd400b87ae002a0d7c58f065a020439e81bd094a13320d4c32d2a05002e01680250c42048c33786a5140e4bbc00581a91c7a344c9e794931cd238c469c88730abe51ca0d4c00b085a025a005c00b1d96002c1b283b308060094310866f0d4a281c97793cf292638940d481af077a3a5a0d7cb6d1e8506a600580250c4219bc3528365140e4bbca498e931c4a0cec33780250c4200b43528a09259e0ecc201805f03ae10dc0ea831d0352129c867835f053a19bc3528a1312622ce479f8dd71f1a163c1968285035e2ce415a822505c20c1401780c9161a04ec0408f0283530ecc2018e2507de10da005c3b30806002c216834303521c741dfc12305832dd476641a9804a188433786a506ca002c1d98403085a0d0c5048b6d08d638240eb831d03aa085c3378621259e017c486868d15ee21dc3c086730582) (ReplayFast.packedGroup 6 0x239c7d483fd0f92008c4e790730f963b6423793bb1122223c8fc860710e24d643c088b5050a1d5418281b30c92145219bcfa904ee0cdc437834d19590d966708aad193d0d361fe8343993e2d5c66d8c55065a574219bcfa904ee119446f8cad19c20ff464f8b5719b60c6622582f5865a460a165d183089a112c62542c98856337a15acb4f065a314a13bc33b04ed0a1e3af8a5a84ef0a1c13b8a02850f335c13bc02d04ee337c1fe828684ef00b413b8403051a0ad41648ce319422d645ee93d108364ab2164c02d04ee0ad4201828d0592327c33682ad089621ac7b28bda859300b45ab42b584ee100c016819111ba41cc3e5846f144e198c44791f904b6186c438824309de0b9c08b8fbb0f020a140d9940306090ab65ef8629293e4ab2146cbd316a632bc64b8629255a43747bd4287850e00b49454287805a32b213bc02d1f5109a69458cde847348a476084291cbd064666f866d03222f6a112c8e504ae11ba0f3ccc719b61c14670413f8cde04fa02bc057073106ce0f381b306e62482100c0512aea0e4a0f5d1bb0051079e0d990bd054e432a0d9d0db06e6472a0d7c52b07a5067e5a0910516b904d603e81348323327c66d907716ad05e66708c55193e073c2278df9265905de1498c9e82af35645f58d2120ee2d9209ecdcf024631b2073cdcf19ee35dc636896f17e903466e7800b18d9033633e80670f863ee413540c19d860302047c629038a1e8cac74079980618a4066405f8c520714843958e805b02b403c817701a24f3c073808f0806017c056802d1e263d0c74988dd29263d1497793891795039e047800b027a017c06880ad005a4f3c59f81571c49023e02f80d1015a05e40738105011d05e606880ad011e02b4620802d1e26017c06881230d3a0ff40bc825b17964dc42c28f43089a4f820bcc0ad00be03441a69327035d017e09180ad00be356a0bbc0d1015a02da02fc05f01a202b4016866f1e263cfc74985830f5d017e09180ad00be356a0a7c4131c01017e06880ad00164f3c7a1805f027a02da02fc0ad01a23cfc9e78f43005a3c4c2c182190016048c34e8c410c5210a496b93e11cca281c50583fd25de4f94a2080f11c4a0cec672825b1bae104c0a78f0300be1cf40418f21099a1f6c254900f28e5053e7898f3f0b062cdc59c862f02123c8427a92d7140e4bbca2080f10cde1a344d88e01029e1e9ca3983230c9e2244447829f22660302068cecb015b10b40918d2d085a01b4216800b015a03440bc83430a89034606880ad080600b40bc8177042e19bc34e8ec51ce6160c3b881cf20ba0e145038a0901e24bbc4ee89d915be2e7c06790130a423ac427985c282f30efc068c42d001602b409e802d01a205e4755415783ae100c18e81d506864db412881b31586055c3c08859034a1bb417182fd06020c8414195b882f3075c201831d03aa0d0c00581b30c6200cc03b936d04a22b0c57b8b9f229e16140678a871c12284c758815712621f3442c81350dda03c482b41578806075c0ea81b315860c741a48a75075e0d7c09b413da6da094420190cf03ae0c740d98ac30c621a642e581a10c8251cc019887314a647f406d87db10b209dc19b809e81a302b4201869d11d204f2056c42d01a2067c60b916d005a03447558a0b21a602b473982871d8a36542c1866f20c6271475281091d6208a490d40d1815a048c34e83fd01a21c746fa937081a3305c0bb80ad22da281c977944101e24ea43148a0b27ca0ff443983b1116e0dbc00585d302461a740028af515e23b14704858308a626b4672825b1b2a034475881090fb63a94469873d0106197c5aa40d1a61e263c3b88583140e4bbca2081c514164f9450489d9042e19bc27a921b055203ec07e851b01a2064447e848b0d8605e2056c42d02460b040bb81eb0159053e0648157029e489482a81e71eb507ae1fe916d140e085c00581230cde1a74002834308d2096c0f5916d140e4bbc1008c1710b209a486f944101e20c841918e0905c20a741429381075d08068b68a0725de305c13490df288203c41908323053e0a7470482e305c21bb41b0938283d70ec43d387cd04021bbc0f58fad082a306a100c7cd00461f043e383fd068611ac3fd90df034a214418e836103c2076c1d4828d270628a4645830083d73ac44ee856b292a380423c84ad10f621f443f8afb142e114a056c3fd02461a740564177805a3aaa095c527258a007c107402d82563b2c21a812b005a38ea095c42d005a02da073d3cf088900b60168ecb02ee00b4005812b01ce494c9e7800b13f63d0a0bbc079005b04ac005802d01ce494c091800b036610b42e98b2114ae282c2c593e51c120d243c98177001606cc2e98a570c4e1a0c31885e30906100c56191dd10a22c6c337803300ee069426788cd0e76115c758412b805a039c09581eb1d961a74091811f04b6023c1fe8b6e83d704ac03c419f8016048c57b817793f60b02073c1771d96048c01681770016067c0d995991ab6100c56181af01ce3cfc7818b5f1d2506be0918d5b279e3d0a0cfc177005a048c337819f183234bc7638629020e0714505943d27ca03c407c8eb309fa4b0c75381af1b2d067e0bb802d00f2067c047c123011d067e1fe869d0246047c12d8ce51c4905de016800b0d0604ac31881b30bc6120c216800b2b323b147528b210b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x5d45f4824f229202f49e084e3277630a450c815682eb100c60b83fd0a5e303201ec1930072011c02480eb011e239434083fd08060f845a48b9f178e2e54225803d16c6093c8a480bd2782138c9dd8a191f1243ba01ecb9f110e2e544728681007a05d43d8862b177a3d645d941938072011c02480eb11ca1a041fe83e1032606e403e8f411d2a3b3419681f91aba093c8a480bd2782138c9dd88f51e0907e60e49493157e255c79190d31eb2240478241e7849e4f049dd90ac837300e402380eb0806310a0c9c0eb179905d60ba927b133e04fe0c38fd10049023e01c804911ca011c04783490f223d349ce836d022e032c0fb955111164eec0f583a10036191c8ac872d0365023e01c804911ca1a0402383fd0806023c5ab8bdb00fa32b464f8cdb089604fc62a824f229202f49e084e3277632e40abc73d21dd04fe196807d11ca1a041f0896b157e0094663930d1fa2298c7ac859316264b2a076c33b10dd023e26b80388093011c1fe803907c2012404788e32aa220f442b8025001603b49db8e8c81db215c00584031875023e024804707fa100c01c83e101d6023c07681d3027e055c74680b780fa02dc9e8861f1efe296c342885721a64fac849415787fa048c3378629028504fe5e28123279e2d8a076c403182e30ec09193cf17d1023e01c8047009203ac1fe840307c2310c5e6807d1e7a048c337808f02ad012602383fd080600e402488e306921e440fb95510742215c427953d004a3dfc81e88230ace2f6c5ab8c9f20be434c5058c6519ad01261fe840301d601246708bdb16ae01b405b8c9e80db18a466b404999522d4c6558bd3192e18a495690dd2085011e19d8049007201b4023877911ca21bc07681b911ca1de4437868107c210a46048b8d1cc6399c688947f038a255c2a890d31ca624047ac8e4681db1ed471d8b9f182e34b40c9877f127e2504977873519de51049bd8eb101e22424755404780da012401c83e1027e238c3c8836d0ef6079c07684010f4a10a472e8c09171a2b74023800b0cde18a403e8d110d0a214c1c8928d24ae4f9c72980f10cbe12d43e2856481db01b401c8049027e0db40f388e30f221dec2148e5d15ba38bc023800b2bbe1a14147885324ae4f9c56791590ace1d0c07641e7827e238c3c8877b1d9a38ec5cf8af71d7e002c33780690d0a214c696925727ce2b3c2b381e7182e07141dd41e780d234b400584011ce60ddc0e7844f1d563d741da884a827f0f840f38401027e1e942148e5d171a398c09189d71a2104fe60b8e3b173e3afc0c9807d027d079e0e984291cba2e347318e2f1cce19bc3fc41d39d9a39cc7628b9f1d7e163c091866f218234b20dcc7911e9a1dec412888b022e032c571886103d655048f780151296080208bd39d0f2218b49a7861504d501b6024803907c201b408b868111ca21bc670889b195a2d5c62a8bdb110e0714a3f807d12ae25748698a6103e224042f78cb91186229c7ac88aa822f01b42048039195a045c0e9846f16ae2f6c66b8a99153a077c0f38cdb0f221dec29a882504860c5c1718313104606e440f41e78b460cb407892452556090c20790fb258a48ba0dcd1ef03f206e41ef883506d6005c88b81b283a710240ef88e308ca09040788b5719ae2f6c2d18cda822f01b4024803904b6045c2374125a31645f467e82b113de42b208bc25b11c6226c5ab82f519b501b60248039080201b42328247195a04943c8877b104a0b5444d8116824b0d0c656406d80720124036846e822f3384aeb8c9f18aa221c10d929913421082036c7790802238c03681d32b061eec8f9865101e2045c08d8023122a4974554802503ce335a036ccad00da031e2e78ce080db316415a82ca809303ac01cc33b066e00e403683fd009101b601c80c7066e09dc1f0806d08062f2c7658219024a3d0c7498c41089607241268f3f050e093c6ad94dd220a255c01290d30cfa24049aa8f02850f571c725802512863c4a126c403188201f40e4844b110e0864196824d049e43446ad93bb007a2afc3d388ff1e4109362018c4107c2571c85180252776250c51a8f12824b09dc063803917963b2c47384651e863a4c18c8f3e816f0a1c9e8406d80720cdc024c0b71d9500e619b8039085a0ff40364039866e10b413b8337018e00e443780cc807300e413b8337018e09344738465019a049403e8af715e63b1453c832d0182428c0128049032a44da092c337049a100c60b40c185060054316867d018103364e88ecc807300e419b40c188660302063c2770eea03346ad827711be0dcc2378255019a3b2c1a68bcb18823a4c03e827707c21124a49896b12ae009486993eb018d033613b8775066e03341ad40c791be031c316867d261a298c42392eb08fa0e8417381af004e0302066c337085a09dc46f83731ce609dc46f846f04aa0d340638337173e0dec1f081cf024a0094316930d14c611f457982e7050a216406685bc824b01f410b8625148a250c76290791f5e0494755832d1d62164c926437b91be11bc12a8c1686e70ff41c6436d804e006413682710a4603a43c982fc866f0cec19b40c787fa11bc3e489cf20e61f2c76c8023111e47e4ae0860710e21e0414288b50eaa0c1401480c7009e005c1b683ac869b0e34204433784ee3ea41fe833711ce0d34437836586ca32b21a6c277066e) (q (ReplayFast.packedGroup 6 0xef404b824719ae2d5c64f8cdb18aa0194656416f87e63242082c349264e04120b6c8df086d05a61a48ca282af064466b41178b1a06a2087ccd719be32b462a841d19c1040e0168a0281cf51cc80f8a7281bf203c0168974812f004c67240959a22398c73389d71719023e5c98f3c80cf14bc7a1406588ea524a024cb9f1d62153c76640479032234a009c013008e019c0128257009231b46ca84bf0ef21a04472811d09922fd497292711baa36dc6d883071b850126009804700ce009412b8347011e02540248097068e0894073840304ae0d1c06f8065032a040c2168f3f1e06020c16f40df84320ff412b895325ca28d446f864d130a040c2168e931e86037c7904103885a3c4a073c40301ce04741c340e78806095c61e842d18821a0447284c901d64b949388c2b188630a461788870f62088a032c5ad01c605a40b6806512a2028414185070626329206fc8870a11012604a83fd0806023c009804700ce009412b834717b6327c0e480490d02239426480eb25ca49c46608ce11972331c435860080932f6c64f82570092025e473846e8093337c4408067004a18942e2825719b601246708a890952025c3a68cb90e7a0fc466385a12826510c66094471b79025e033802504ae4b9451a864d0ca233044c28ae1198e24ec62a4095811e004c0238347012a025c1128170812f102422380670376009412b8bdb1922066c04b811d11ce11642db8e5110be337c66088271972210c8af409780ce00940cd825705921a0447284c925ca49c44f44095811e011c3bc817104d1023e009804700ce009412b83e1011e100c1fe8cad182e39cc0ca81c901be3b1404a8ecb0d021324972809681bf095c22c8e51012f3aac0f78ea4812b0f841a38257057e21dc76681c9032a19d42e280951d4a07bc1f88eab1d6216b40718c66812b095c9728a350c9a1944755898515c23ac43da854a811f004c0238347195a089404b404984ae0afa023c0470092023c00983e11e7a3afc7fe840307fa3a3406f9533049630ec0e48b2b165a0d1c86983d914f200947bf809481bf14bc6a9409581be06549ff8a4e808f0124047801308a2011c6ca864b19ed011e047800b00260124023811d08a20f8404a80e707fa0b74076ce3b1a5a25bc60b40e787c2102405680bd2a62039c6ae829917d1039ea49895721a6039c61e8629133207c40c3808305123c02073c66f279e310c94389991ff63c12056cecd1a5a305c1498e72812b11442018401021602b404a40bd9d2a4f3c68e40ad859a3a3a04acecd1a5a3a941748e72811f31b466b8013011e378c024808f08020ff467083e1195a2f6c0368c9118aa226c10d94ef038a41b455583890cd607c40c380251982566450a408f99ae327c0098047023a01240478403068e02541258cad17b601b46708cdb27a2297c50795bd153a2a6466081030f3617a204acbdb19c20a4c62a408f99ae327c009808f23d21022047c049195a0f84aeb8c5519c2226c0e7886b17fe2dc2024c0eb008f011c0168f3b008e00b4468404780263ea402380490073092c1a380388093335c63680131f52011c2018bdb068e092c0ee8a9d1532336c3228a1b07b2043c6638025012a15dc65c8c6513a60aa2023cfa9195a337c66b83fd08062f6c64f8fb318a900f666f95d702f100e60b78baa802700e40098117015900e601e803900260f8404787790092011c05e80e70c5a4c347e88a630d9645241cf8461035e2fd40e48dd9089633dc10c80af12aa1cd45bb813f1b6d039e05e803d0092086401c808f11ca1de400983e1004a039c0e48157089603b488281c9033e4edc4a1883d067233b20abcb7b2772250c41e83391b75039e472877901da2fe4443863d17c102f6075808e808f00e40478779008d023e024803d002612fa024c0131b29011e1d884088073004c01c803d011e36446bf83fd0d1d00e60098049007200f4047804711c61e443bd883d03920ec40f283e108124ee442b8024811f00f4047802c8073004c01c803d011e2fcc6c884030d1d023e02480130016238c3c8877b10ae023a01cc0130071012605e8013009231b4073811787fa3602073c3e1046e079409180e6809302f40f2804900260f841d881170812055c6e781c90246002c33786292a6e55dc3528187140e0a249778d89292633aa0bac8892691055e5b48b7302460b645ae4117817a01240098b5118be31a46359293140e25c407593d118e102f600980ad08062fd2056c01318da023e6ca84291aed0126009803d005a011e13c8d90807b004c63640398072100c5fb8bcf015a2fca01cc039005a08e201ccc5f18de10ac62d40138072011c1fe804911ca00f41a487911e9a4e741b68117019607dcaa881eb11164eec1d080130036456428a81b2807b023c01c804911ca1a0402383fd07c2064c01e815700fa05d47398e91037234741279149017a4f0427193bb11ea39f20dcc44d037251fa0bac08f007a00e402380490326055c03e88e50d020f840fc81e71aae3b14127844b02e9079e1f08039008e01240478193007a055c03e81f911ca1a0419681e7080634b422582010e9a4eec3a790ee84034f0495d84611a8243440678c992aea448a0fcc44f29ba06e68828957004a434c9f58fd082eb4f049dd90a4827f4dec4a1813e82af239434083fd080630f460b8c0d0896) (ReplayFast.packedGroup 6 0x455402892fd01ae28bc4a787630e7a120c49786070c2e3bfc27385670275018e04780950026077c0ea8097048e008c19d822d01ee031c86f8b7900d2336c54e858f2526284c4988063243e1f3c09e82b900fa5042031c0c700d2336c54d8a97045a324409e92931416434c2c7832d0efe05bc0318187033648cc2a195a10049039e42b85e7232e24b4142871906be52aa06bc2ed25fa4874208923c817b1d6406b817f075102a69f395a880c74a4c50989311416434c4bb858f00fa0cb42d180e70efe04ec03180a90202065c0c588f8812b008c047936f012e004c12d81d726f20cec21b90df03aa03d404a87b51d7e354c79e8bc5165a3ce47fe8419089a4ccc90f8949046a00943e782b91e3a19d4064822b030e02f406b8dcf050a0cb437687d31fe9035e3ac83ae817b0a5497e83ae812b023c0eb801303aa437c011833b26f24dbc0058685266618c432b8115012a355c9e78ec4812b4ccc08a80bd0546281c5098a0d25de27744988a3701ae10a404a40d78d0a4ccc07c81d71a5a2bdc6ca902301ae3ac439e810f1d4904563d28ecc821f3f6c0908bbb1b1a00a207cc631266a542c631877281eb335c009808f00464de49b78cad18aa33845ab89d719b502f65b193cf173d02dea8584f10609023e04b808f016e02f41278d1c817b02dc0478d1d1d1a01a464f40b7811e02f404b802301ea02dc1278c551a5a2fa45b18d5d2a6210a410c93d11a22296452d873521a603e41f68cf681f33154472813f1202350495d8d3c816f02f407a808f0046004c07b80f926f2031c0878ebf19ae3cf47fe80b707da373a05bc0b71b9d043e0348cad19c20a5c66d40f99a5a2d8c6a98d5d27a20d4c3148a5f1a22050c507866b0cd24a4c6a08d4b218e355a07bcc3b17d201a45ed40c796ae048c5e2408f818e08b4011801301d60cec04788e508d5031e11680bd012e1a7412d40bd812e008c3bc8247017a354c05e80230ef23a3401180eb017a1de479e852f1d7d02f60248097048e008c3bc88e311b202f4063800b266603dc68a84291a1503de6ab866f16c6163c6ae8fcf03a5031e05e8097048e315205ec02311b2238c05e80f71d2102f607c809700462364123858f018e0a8c50392ef021e02f4739410f8cde4304a498ecc818f008c46c80c681f3008c46c8b570cde2f34a778b9e81ef3d042978ec4818f031c65640f581d6008a066c1e500fa0eda060d0df19e5023e0478ebe814f004c0b4408f811e354a04dc20514a20de2033ca1d0a6e0be47d1405b80b6186425b8a3080b742dc2b286611381008e0118dd700b610b40118d9480cb23a4024405b804625d2024c013086d008e04b8065049e01246ad804901ea029c03e8067012e019412a86950046004c10b81c5019a0cec21b86b10d561acc4738ecb1e7e3d0c1968aa528fe113491d90d110ca17bc096809a8093025c032802301ee008c216806500ce004c21b88e7012e1acc35586b10676008c07a80a701b6085c21a81c50d2619ec03e82551d9a21ec71d8af71d8a0cb4024810f004a030402d87d90cae03e439e8ea5122212bc64c82ff25be3b0c8928eaa81f3492c86a858701460bfc5df405ba1be016c0d680f9063d043e2e28195151e24fc4a089b10e6a4b3c279915526f6101c06495011d55026e04d8024814f019404b82550efa008a02dc2f321be043c08a811900b6292c01781d506be195c777937f1526069c053410f863e1584330942c81f3045408c938080f7004c03d40f581ea008a066c0db00c9019e04b80650046036c03380cd1d25019e03280db012e093c01180671ab603de127835a80cf06240338eca819b093c21680cc81b7004c0b640d581ee17a202dc0a305fe0d4402d40658206008e0098065004601ee47384368047025c032824f04aa008c009833b086e1acc6568bdb16ae01f46708ae719b6315444d832d28fe2afc91d90d112ba331c2c380a314c2330483288be80cb035404b80db00f601945738fa919be096c5ab8cd70676004c86f81df03aa13bc18e87810572032407c80f1023604dc509893117b6043c09a4137a0ba043e2bc8cc681f319b400990df03be0754277831d0f021a4419d82432556085409b830505fa0b8c3768bdb0c523dec5038a0912e24b3c48680f90bd2013c38c83af004a20f433985d7113a142c66040f9a556077c3b1831f10ca5292073c07d07e61dfc1c582ce81b7008c67040d5812e008c06a824f06c9035666b807b0046327c66f8bdb01aa19b43148ba5051903565ad8ce30cda0ab203dc0970046091c08740658676008c00985408047004c0b68065020a025c009807b04b6119c7d483310eba1734011845b03be437c43983610ec6036c141850717721c6462e82fc80f7004c03290df020a21cc04b8247219e075c19d829d053e2d5c66b8a9d19b6315466f8a97153632b4346866d0b1e220410d905d140e28245098a0d25de24c451b80e70cb6198c69c888f0c82426c38f8025050a0354310867300f6331c06b873d20a232e206bc58f065a47249e3813b0eda498203dc58f065a03e480a94e30ea213e463c81cd039601ec06b40e790e6039a032c01302da01940ab817180260ef2032c097048e01945ac8ca1195e315c66c94930892086c2f692ef29f233245038025216a453c3188cbb198612bcacc848f0b2207ec27440658026))) (q (ReplayFast.packedGroup 6 0x1a142e5800105e2000c3b980491e95000e000879b0f2221d436f86dd0026075c31881e50d0a172c45288a3000602ec7b9861d1fce12e40d58a292511000e178871b07623fe482090270036422c3ad80370e5a4044153893d128e25b44b98fa712c24c4448b80b104fa0b6c7b59075000600247a584bd010d00de30888752809006e8208ff90e361ddc39990830666404437b893d006e034c4b68f6b05ae258405881c304f63e9c83d84230fe20aca000c79b0022004c34282fb00ae2294451801b00020c543bb8333025241ba000c68500261e6c17d80571146006c34a88a50f22004431885cb03ae14740f285d3007216fc2dc811f013212f47fc8f8f20823dac15e80010faa244c83a896109b6110c84140578f361e4400881d70c621a142e585e50ee6015c024cf730caa021445740398c62172c0eb851d00264ccc34288a511462ec400d86112082422c83d8ff91f1e1fac23f812f00723f04114838b191d00e631885df27e627ca00dc6310b96075c28e876910ea1b7c36e8f730c3a19947f384b901864dd2009c0390c62006400d868509e2542c0d8849d0bca213402480128073172c999863103ae006400d868509e2542c0d8849d0bca213401c801300be005c53d405f8342012637692a110cd004e34281d7002600f6200803080731a140eb801308022aa434a869b0362179434286311fb610bc12f80310d2e1a5401e8791114a00e201ec6550d321a5434288b1066a02da01cc5b908fe41ea012c039004a4dbc0088e0916d6389a009c631002500e6034801119050096008802d1905008e30b83dc802706c47b740118026008c008811d00be3cec012801300be2342012c05f19ae004e012805f0046004408e8013007a10c401c403d807a008c008811d005a337a01ec02300220474016803d020a035c024403d8046004408e802d007a018c024403d8046004408e802d0cda094408580a700ca0b0462a8c9f19722dc4435862714be2adc5078571007a438c66340658046094400880a7023a00b4670403d997202ac6604025804a00f402f80230022047411c403d804a008c008811d00590096012805f19ad00960118011023a018c0128de301ae012466f40258106008c008811d00be018c06f80250079018e0b8801080bf01ec008404997b6226c62a85391959009664f83e519210046031801100ca01240118347002600949b791cd01ae3ce45968b2b18763afc79e8d5328fe221c20c844d154a25744e685ef0bf629841c788bf1e3a1e9c15d81111c6e3c3c77f805f1b9d009604b801100ca01240128e8d18763afc06d8f3d27a2112c52f87372aa6020c6a9402580c60044032804900460d1c0098251061a4ccc0a9810b11b2009479c8e8d1e7a3afc77f93d10c46296c9f280dd09423c3c3a680d1090a15fc39e82c680c7025c00880650092018a04bc01100ca012466b40658046004c12b88e5078501260088023068e004c03291cd0092487c04b800b0cde4ccc42b87b503ea032c0568d5717d22ac46968107110e281c50487350576329c6a08187036a06b42b6822b2b2a3514064831f0fb24a8415c40ad8022019402480970196002c99993cf182e2bdc056916c8197002c9998023068e004c8e6936f1aba310c59e8107015b280450480f10e6a039a024c01101960124076406581960044032800b024619bc024933301ea03dc0a180ad29de18a45f440f7801603d499981231aba3a5462182d91d9903d646c81748093048c02480f51c764f3c68840f591b2399a076c0cb1921039e009800b10ae07d490f8023068e0aec0738ca70c1207840ed81b517f64e045148399092a0b842f3829f0635039e009800b10ae07d490f8023068e0aec3e781d5194e3f0c15c40dd81c61a1c3cd90852666038c343879b0a460c141808a1d05c21c9429f850507360e943308a1081b703ac008406580ca020c06b8bdb02ee3152041c0830045032e1b780970246032c1068d2c8197025c06b80cb02460dbc9e780ed182e0fcc6ca40cb86de025c00880eb0229025e06b801100460d1c0098065116e47345ed8cdb18aa32b444d94ef20e219ac52f8cc1071e3e5c66340838496025a032c4d70023008c00991d50021017e2bf873d01061332008c01100460d1c00980f500c9004606d801101b6040a008c0cb00460d1c00980d701ce335c66f8cdb18aa2a645ed866d0c523dec50593e501ee3eac4398cad1102086c63680110e9a285465c805f0b121cf41548187099a331c1c184a920fe1f6c48f8af902ba3bc2008c1c50c523dec50392ef045e03c450590d31412243496789d90cda2a6454d8a9700460d1c00984bd0212331c07d80fd021e330407185a901ba059c012807703e6017c0c38199031a0e0c008883d139612244c3410f8aee19b43b884f52436146c8a68e01113a00fc2e385c90f5503de66f8c55193e3ecc65640cb80460d1c00980cb01eb095c23440e7965a00b454e40cb819648b40168c908197032c91640d78046094404b40cb805a359205ecb2906fe0e041b89142812b032c316934e811f1a1471a40639ffa3afa011c02300262904011808f012e004c04a822d048e077c86f80c701ee07540318cd7165a3afc7fe921f0f9e039c66b8ffd0026437c90f8b2d0676077c0ea87cf057203245bc8f39027a0cb403e8219086e3dfc01280bd032a) (q (ReplayFast.packedGroup 6 0x1465e4003911251cc4398699003a12cc0eb8bbb0bc218c48fe8001003652149b780130d0a172c1aa882b0fda206435387731ebe20ec373806b09a228ec00f914509aa0314001401f802621cc34c801d096622248fe8001290a075c5dd87ed0bc251cc40c86e71476172c31883550d0a1dcc268806b107620ac353801b26de1e5406180038006287c3d094c280070f2c0fe831b02ca000c1a7401d8c72000499985cb0c620d54439869903ae20a425d8a2b00de00741988241253e07f496285e4803b172c3188355000212ec4398699003a20a400f91fd0d0a222441587ed28e61dcc1109145118e14a429281732061007e4448631176a2c5200dc8890d0a235c458828f176a53a497040099d3e00146564003a6661a1407c84010002004c0eb86310b96000c00f808f0012425c17e953d1b1a1e6c95088a50082120409880850c3a058c1b187730132134405d82448013000c004885b0002000c00f808f067a007c004800326661a1407c8401000218c4010884d114a1bb4181802b10120214013801b06d100ae3b5906b0ca6058a013cf8d11e10086193801f0012000c999868501f2100400981d7116640cc6c6879100822eec042801b06d223c436287a726fa32cc5d48ed71dc234d476d80cf16021afa00fc6851cd5006e000801303ae18c434285cb00361dcc4598d8d0d92010200dc6850b96213445286ed060602ec0b1906b0a5a05f43b0400980064ccc34280f908020f84000863103fa080c2f285e31ce2213437680a925420bf4181832701920554533816320d614b4acc87a7100220247c6830f0fa60c4447891210d3a0084002801b003e00241be86bf188d00865d489631a6a3b6c2bd86be80074ccc34280f90802075c01882fd11620c0c01c803d0c26000c19f854c800700ac01393330d0a03e42008001002618c447086570006055412481fd02c608842f185292289000e00186e504de00841b4815902c63d2451a87dd013e00ea01ec1d71fb100e637486d720b500c60eb8fd908021e4400186310d0a000432b86e504de1b5c99980f9002621cc01881ff03fa00e402088f112fa1f7401dc531007600145488a950f622a8201dcb0915fa1ec4581403984de3f82018c68504e64ccc07c84010bca22941508ad9000a2a2a017cda3000a31b200dc5671f1a0c9c00280090a860014193801b01c63e3400f857b0aea32da00fc005151a49645ad401b82c6249423f40099996496462740039572001454240018072006c004800309621b6c36e86d90dbe414c00088750d9e00bc00f880b280900be43a87ff2809007e0d2881c80371b6c00080030962002436e86d90dbe414c43a8809280900262e5863103ae000c7b986550d0a021445780090b9618c40eb80031ee6021425e80010db64ccc34285d30036364c2ef907501f23fe482780450e06122c1e689670501006e2e5863103ae3dcc34c86950d3656647e080f900763fe417b838b1f1e08a4644803d189232546468c85190e160c6a840098b9618c40eb80031ee6021432a86851161000e31885cb03ae147443a86db00264ccc342800301f200e402480310012364c1b585e51fce007c511812b0f360f2c12f8695012a4b8c532872b0e62006c01b8531058a27f44a287e100bd006e12f86b3006e01642984009802600c40eb85cb0c6221d434d861d0972000c04f873103421cac024803926661a1407c80010a3a1b7c36e86db1b263f9c105879b067e20ac2e088f1005e35e40048123003500be29882c5005e015a018c039006101661be80570fce1f8c8f392150556440a02bc03d000a390421488a8807b3fb46584009801231a201cc4010071000e00083410d0a1b7c36e80010c62004c01e8fe71632000c1a2882b11e1000e9998631000200f402b80130d0a3f9c2f1887503ae172c00194c7098e1e6c02c861d157a420a02cc0130d0a18c401e81d710ea00047f3933300ae000c3cd829f0b96179445186110e6203bc02c8147064901664fb814b0649000e4588c7d0006241202bc15502a24e8201ed3330d0a075c00088750db618c42e5803d00ae0164458865503420cf4031405980ae00f499988750db601643cd829f00c7075c6c983db03fa4da202fd21923d60aac883405980ae000419e803a80af0d14000403d80020d14000833d0079010634288a50f36128c3b9403d8dba1b6c36781d7007a228401d905b163223c201ec89508e21b7436d86cf03ae1a1401e889f20b623c201ed44d116500be3f087e32509000e0af816113ed00060eb86310b9600041488003053e00bc3958cf8805f0a7c0204003807a000643a86df0dba1b6c36781d70c624ccc34285cb0002000c2f28773116606ac6c9865518fa3dcc0d084b925960f6c6878da50609000e000801110ea1b7c36d86cf0d0a000c30886551162021401c8059060a01241e58057005e02c400880850d2a1a6c31886df0dba1b6c36c801326661a1482985271fce4e84071825e80af01241e583230022021436f86db0d9e0692024c1d7127100e614f88751b6900be0d287388007004c2e5863103ae3dcc43a861d09720684395800100221b7c36e93330d0a000c18282fd017200bc0d58fe701c6027c1c980379af2002400dcc610846317a004c0051ae210a46c34003a6661a1407c4001a6661a1407c879b0f22004400981d70c62) (ReplayFast.packedGroup 6 0x47c0668dd680d3056c0514045808a03da02ac6b515a21aea027c3f517b5010e0028c54806f01fc9a5400d8b3e1f34006811d11ce2384019c0290063087465940299592008e002842719590036073802100aa0c2408d83130222046405f87cd04e2003401192f3005209642cf80d500e60084018809900660d84206853b0a260f72019c10f0a260f7a018c59f096a2aec39c864d101a507a014c59f01aa01cc01e802102361f2434a863503ae0f7c1ee80d107fe02ec800809927ee18741b180d90442546413f86ab009e0e4c0ff8ca5051632ca011c021017e167c3e4869504e2208c41080db11c200a431a81d7006e1aac01180310086185c0d38ad70066083c1e78c9b0301010e0eb83df07ba03441ff900127ee02cc06c827f03060daa018c7070936038403993f68047075c05a81fd0046218a014c02104b2036ca01859f104623844108021017e1f241b48965251256ec7a791bf009e00a40998b47233a44ec2ea91a08053428485182a7213d003601080550612046c08880bf0f9a167c018800d1046208406d88e10052102c021836912ca02d4974404380420962014c59f1046238406d88210c6a00dc355802910c6406495c84b5135500a606d8ec315ae00a494495bb002e3d3c06c91bf06b900de2cf86351f2a1adc56b92890c9a3d9a006c03100420154184811b062604443e6859f0d2a00f406a92f3001a20343df88ff01b24fe43a591bf096a2aec53f864d0cb2102c059941e801b00843e480430b3e1f7c0068037009e0e4c10181ff194a2d5c65983292305013e0a68c6c806f0084161803707d2240a01bd12924624994097814d16a10036010840b058646948ec912924ce48c49328443025e0032018c0210f92046c021805506120c4c08881190f9a167c202803110420a9401b4031817e167c03480db0062013c3199019138d013e06d8021080a03643a58367096a013c0d380e8806301a406d859f1046008420286d30e8a1c1c38483671216026c0278031010618d40e8821100521aac95c4083804210141f191d9221a4384934926524c6277c288406980420374979880d11fe03542cf87bf080a127c3a58abb0c9a1ad431a83e3014604a2027c0210b3e208c06d88e1009e02f40c040558612046c189811102321f342cf87c90fbe02dc07588231042238447380ed05ca04ac2ae864d0cb219840348043010610148fb933523fe01541798f4f10be04a41f48aef21e2483c93e85012485020e07680bf04e203bc01880830c12074412c86b6810702843038729106220dc9fc86b7010606141a889da81431a5430e92e30d6218cc31a8dab0142102c09481270df246943758b4480d3039c2cf83090f9a02fc075882311ce208405b8313023209c403980c101de00c4034835f07bd03068fb933523fe005c7a780d90e96030453d81d7081904a689490e102524992095c6950c0a186430584af1a1104a62609262816f1c4405b411d8ac61584302951080c301840d18fca822b32cc0918ee0821f181c82c40e38ad24a02070c7071a11034641c8892819f1a6c06740bb8a3a174453d40138fbe160c2bb8013160215dc76a408f800a32e2028c629153d012e19581bc808b011402588eb0d0e014490888f080a3014402588f101a20452028c04b143a456c478404b81ba023c070801f01c604342d780e10096043c13680ba809701440258166816f1c2c410405b8236016a005c0b70015009e013800a818b03140054115837e002a033c067001500a6014800a8187030c005410f93c6002a085c8ad001504264fc800a820f052400540b18162002a082c26b0015040e0db800a815702ac00540a7814e002a07ec227001503ee7cb800a81f3140c00540998132002a07bcfbd001501be037800a81eb0c7c005405780ae002a077c283001503b6176800a81cb039400540eb85de002a073c2e30015038e170800a81c30d2c00540df867e002a06ec7930015036e182800a81af1e5c00540d58f1a002a069d033001503463cd800a819f077c7b940cb9626214c301404d92e20132047c0e300150046476800b00223b8a013c027011d030601380c0818b009c06a405b804e016a061c02704e9024601380908177009c4e04073804e01ca05cc02705cd02c6013851e815b009c35340ab804e0972054c0270339029e01384e4813f009c0704099804e1e0204bc0271ec5021e01382b68107009c8f0407b804e414a03cc027209501c60138e7480df009c73b406b804e2c2a034c0271495019601393e680c7009c9ac405f804e426a02cc0271461015e01392a08093009c3764045802201c2020ccdb0e7a32e201ec791001500ee5828005153100e617e800a8063009c138952c805b4d7c721402b993e32b49e88ce0804f009c0108b06804f001454e40258d023d62010c0110015007e180800a803b0c0c005d521001622542388e1c8017320c00e8ded0bba320c0028e0d004a37f400e8ded0246341c00f8c0300160a440108d071bfa001470680eb1c4e113c270837523b245a423291e28043320c0028e0d004a37f400e8ded07ca35a200fc3e712dd007664180051c1a007400f8e1d024607043378d0700424ccc07a8078804300140168e0c803f007c641401d9906007400fd51b08e1007664180051c1a009470e401ba8d213aa001d1fd03ae222401c80028027)))) (q (q (ReplayFast.packedGroup 6 0x37c02e8823103e159c39d91ef00be048c03f806b0126189c0008055021616540638cc7216a12ac0178a0b27ca406a000c02100ba189c0048887022a048c01d866b15fe4e3405a8c9f004e000465f406b80420454004844101be16d4063802f0652491202fc02101be00f440f91ef1046159c01d80490ef620f402e800900f6019401388b1016a017c632884f00d6281a03dc021007a207c3bd87430e5a00bc049807b00aa042c12f918b22fa33f409282af0742466a03dc021107a01740048aff02f602d4503885700d74df4010892b1dd1017e010803d00761a1434380b500aa2bfc049809b00f50176010878480ab008402a4049807a1f2c970806b015a0174438864d23de0124073805e81c7264c1e483c10bea105a04cd0f9005d01e608d80e28047008404c8021000a01e401d8cdf0046335a03cc0210012008434e8005012600ec66f88892732258c075870f0b9a1e9c3e887d7198e0d5c660807926f903ae01080932732258c7f58a13137a001464f843d275a00ba011d1650d02235c011894c81cb459434088d7129a01c405340e3918a1c4c3ed8da881bb15dc7648979285d032e06587bf0c5a2fec3bd852b2631024e01080928037008450380dd12c616d40028cd700763dec94d86a5159202d4335801b198103760028cd7011b0084ade8cc10d524a6c3528577016a199c0468cc681b70084659844d110e085c349823508323b6c4e6892901b203c406d87a7117e296452f8737046217c42fb85fd01ba024c95e92c309e63b5c070c67913e9037639e858d2035036e0108cb31b3e4b0476b890f01250366010841912521134119811714422574049886514c216649fb922b0cb23d1a06ac021002e3b5c69a8ba9273a17e4049848d1db5034e3d883b914b2296c96790d3039217143128407151e552c49a402f804200ba062c4410a6641f2061c0210189026e073809a808f2224069884f10aa030c023404f800a013a068c429196501de03b935f024638fa02ec88f00b901ce0108072819b1a044a640c5884601da056c0df2ab1028605680a10bc9030635990a4817f21344298048817b18a45ed40bb8b4e006e317801b091e1d0c857403f807e1bec28b8518816f23547708cb31a6a4f3c77440b58ea63342051c96301261cf4017405580aa3b5a050c853109a00040244087810e076204ec5db13da4552031c32b065a2ea202fc05f0f7a018c465409b8c9a45ea047c08f26a634d42248e78811f4d4c74f407380e62ea203fcce102463cf203bd35f190d00b6010802c80db01f400790f280471c3405c401b891e3d7c81d85e1109a13fc02440118cd63982007c00507ea117c4d989b7137625c48698a0f003617c42ff88bd0c761a9466b83f508be26cc4b889b721a6006c2f885ff038e07242fe93e512ee1154008800f0046258a007c3f508be26cc4b889b712ee4f9403b90d303d2061c4da801b0be217f42ff81c9038e22f431d8011097a221c44188c10eae50cc4dc892f259e07943ef956b0f5a01fc04d819b0332023c2eb809d108a01b451e800f14da4cdc491829b02020b443f38138813b1c0437982d280db21140368a3d059e0994366408f8eae11dc04786f500da0b3c13286cd12be0a02047c47705a60b44381806d82d60a6a008c8bd110623043ab943307ea079403b80a3023e019c008956b0f5a023c39e8b6709960b4c14d84770e0605aa00dc07707ea07a40c381e503e24b24312809d00da006c051811f00ce004200dc01b00461fba00dc45505e613743df801b12c502762f788c1286618940f287df2ad6026c036c00500d9026e002808f0146026c3d38c55257e22aa04dc4dd0b320bcc662408f811e01fe002845500fe1a049088c5480ff25fc2f58ac480a7047c066401980320312021c573031d00de2b98936803b0084083400d8046019c00d8005002e010c2cf800d006e2f645eb8bd5090a1604133928101923db400e40378086167c01180670036115400b8053159a00dc04940398b3e046c01c40438046019c00280170136028433b8bdb1982001465c84f50ade21ec3488005095618ac03f8f5700862b342e289eb013a20144e680f1193e26c4059c215281d028605080230036001422a80171592002466080931b4e1104242927481430014668409b800a331a00ecdab0039008e011801b0b624e740338005002e330c04d8cc90ade49dc2208cae8137006c0f14095890a038a033c01b00ce01cc11d804280e700145ab4067800a11545ab806719724e740144067800a005c00d80ff0b6e1efc566822d08aa019c4778cc680cf00146608485097a15a41a288272501006e470801a80ab00146604053800a005c66040398f9a047200bc039002e014c0108ba880a719fc99e8039012a00c201cc09500371154014401780724bec0394015802a006400b801a807301cc08f800d13aa008406e805300aa00e4033809a8127023c76940678cfe13f407e80e50b56019c2e580dd25721c5c31a869501261f3430c8d09020501562d5811f0cfe0152029c4fd0cfe16aca1f87cd1352205495c853d00a6050204dc8e70f9a09644b2407380e6026c010842d0011026e0108cb300e6026621380088107331c00280211db501ce04a8f2100e6020c04a8ac8810719fc04a88a71e0501ce33f809500e613645644073812a16ac6208575097a) (q (ReplayFast.packedGroup 6 0x293449440118042002c4b18007000a3ba4008803b0002002400680a9005e018c61081df00b24aac14e80f50636039c00b80830fba00dc39780930c66029200bc6af096e01d2008c02100761e9c3d8805b0105003e0108007000a2ea401d80090002002c4b1800d015230840098ee912f603c408d808306b224a4017802100c654ba006c0210411001e010800b12c62d5c0088013001a32cc670832f005e00841168cb300121104000803b018a327c9be80a917b6003c03e80c1000d004e2c3857b0b1a01540418df7012500460108cb300123384220800b12c62d5c1978c55083226cc22f8011009e00ba008c0211966002c4b1832f19c2002462a937d083228cc49489cd088208d4041852f193e0bac10d88870d22000c44a8001007618d40eb9333005e02d406c80f101e6004495e812109e6022c02a4011812601042c680810c461fd426787f702761ea401f400d804232cc0048ce10882002c4b18b57000600040068b1718aa08d4041937d0b26009402a809300224ccc017874d016a369c0209282802300845ab825907ee2f6a006c0211966002467084410016258c5ab832f0006000411693c317b601b4017400b804200040018009002e23849ce80550126002c08f80110106004c6598ce1091a31549e1800d0196215c9be40138042000400b80550006002c08f939d0126238406f8009000a3ba406a93c3184224cc05a803d0c2a0412008c02111c200e42fc400b8042000c000939d0126005c02a88e101be01cc9ee85b701fe1efc41388ef016a02540338eda80070084019400180420004018802100520006010805d001200ec00089630006001410c866f024634d4a778ee91112002c61093a92b1e10a40478a071c8651cc7bc80470f4e3b6c02a8013029d002e01080050012048c69a866f29de3ba444489630016281c97794931cf251cc7bc87a71db6154c5d480ab040d002e010800500760a8c008929b1fd62ea402a80b50a8e024a001c0210002258c02e8009007632cc00588f10006004402a80470185000e0108a13137a000400588f100ba000c00d8c551966002400f80c7003a327c21e907d005d0076010800100ba000c00588f10036315401d801d00de0244131898c803f008450590d3140e2774000800b11e20174001801b18aa01e466380851966002401d931b17b602f400f843d193e077c387854d197e027c3d3865100aa525403784a90bfa01dc2ac814503da02d200fc02100ba0004001800b11e2006c62a931b017a2f6c08f8a13137a282c8698a07132601e466384bd1966258c34680090076007c64f80c3275a07244f283eb008e061c0f8845f00aa0a2401a866b09ea02d407185c500c2105c37183c4803f008402e80010006002c478801b18aa4c6c659803b197e1944037937c803700844448cb312c6002410d843f0036281c97780af282e2f6c64f94731ef21e9c663855316ae02ac9be401b804232cc004843f00224a6c02a80b5203a123c66380f90bda2d5a005c021000632cc000896300ba00240058c55003633846a894ef13ae106434f8b57140e023200dc02100122224084941b00aa327c4cb80108017008400180010076002c0848079262e02e406b91ef16263134588947880170084001800b196600044b1805d0076338400e801f01224ccc01580b514be25c43108a0f0036270c063401f804232cc02e800917b602f406e8ba5198e327c08d87e5197e19844c1401d80424df4659400b80420174334866b016a015400e8f5e80070084000896300ba000c478800b19c1007642b8026801700840048963012632cc220802f0e9a1cf493c40038042024c313858919660024444802318aa086c21f80510d522f6c50392ef282e327c0019473016a1e9c017866900950006010805d001200f400088d5005a048c08a807f110e002c05a86690c42007402a801f01262bfc2be817b107a4e345039197193e277402f940e803f008408a800900fe110402e812326ce012466380f1021a15ac63b80c72b121174503401d8042017400580b50cd2000401681150012235403f8441110e048c06f92fb008a331c063929b0af23f3c5038c9f12e222fc00e80930b4e00bc194923a803b19a42e2868d003e08544d885490039007ea0780f1003b16cc017400b8042002400088d5005a01fc443805d024600f401d86850016024c00e87a70f821f343e38807198e02fc18588b300aa2ad4032400b80421a1400088d5005a01fc08a805d024600f406f800900764d9c05d862f198e0154005856b0cd60124086811317da03a400f8fcf01ce021c64f80a104c50126010866b02464d9c663856b0012110484680210012221c4b8804d016600aa00ec0210012000446a802d00fe221c08a805d0246037c01d862700920154335857d02f64e345038c9f13ba077c02f824306460c8400e829f01ce02fa02fc0f1023608f466340498042045402e812301be4bec0228cc7018e15c485a8a07142625c4498802b009203c404c404980421e74955842f01e900b601088d500ba002401d802d000a017c6708c55016a53bc6a8866b00aa02ec04985710b16331c8718b56805b008405b4001804200f402e800900761dec02480010f821f1c04b80bf005a02d401380d100bf0014670826118a9009e010937d02290006010803b009200f43bd883d0a6a) (ReplayFast.packedGroup 4 0x17142a58082800f00840058963000600040048007000a3ba45d4800d001e34d4226852f046a106473c8083127e004431a81d701b600ba008c021000a2ea469a8259184225f40e2801325da024a007c021001200040058963000e00340028ee9110e2ea410c8003001e39e49e88a5914b61cd4869801118420724009937b25da015404986330b4a37dc04180d31f8a02d2009c021030e06547e880b480230084004800b000e0014774800f1cf24f4452e892f14b64f9452c800112c600344438ba90432000c34082491f024ccc05a802f00220154401808312fa243c0494011946a164c04980830c46010a007c021000e00145d4803b001200040058963001a02a46108003243e077c0098ee9110e0864340800f005e018c03e8017281e4aac32e86610cc6087c00880190c661abc067808300ae465c29a883d10aa0a543598015148602c427380b5260202740649306802b00848c980b50b8a19d42a5801500a9006603e80930e9a014c034873d0d66441a008c021000e00145d4803b001200040058963001a02a461080030d0200bc031807d002e503c32e921f03be3ba444382190022006404186af0e7e024a00cc0210f6200dc04986332326033c05a80190b8a19d42a58054802f00840058963000e00145d480131dd203c408d81390106))) (q (ReplayFast.packedGroup 3 0x4ebc35b805501261684041802f01460cac044400f80420024006800519c2221c003800b12c600040018681001e020c7648a5f0e6e28b462a925f2422004464f400f80420034004800519c211044438691000e000c000803b022217ac2d08c55043628b4211895512ba14bc9af8a61193e48ac90f80fb0f4e0154968856309e6197c25a808b016202d2006c021000e002c4b1800100061a040048cb31dd208640068691110e003c6108013010617ac69a844d27de2a944aa895d0bea298491587a70b2e4b4402a84f301c1004e0108887042608fc69a401187e2024a007c0210d022c64129933300aa183c7c080b50b42) (q (ReplayFast.packedGroup 1 0x33446b80a700e2390a002c021000a000c00080090076109c9be80e519bd000e010800100061a040058963000e00340028ce1001e2f6c31a8b1904a6) (ReplayFast.packedGroup 0 0x21000a32cc0018001001200ec10e842922ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39858 : (runProg 6 (evenMask 217) (s39858,get4 s39858 0) p39858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 54] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h60 h64 h78 h84 h87 h93 h95 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39858 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2871,Z6364,(R u1 Z3 1)⟩,⟨Z607,Z3737,(R Z7514 u95 95),Z607⟩,⟨Z1445,(R Z4961 u22 22),Z1445,Z1445⟩,⟨(R u43 Z2225 43),(R (R Z5456 u22 22) u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z160,(R u45 Z3115 45),Z6684,Z160⟩,⟨(R Z908 u22 22),(R (R Z4110 u60 60) u124 124),(R Z7822 u64 64),(R Z908 u22 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5098 u22 22) u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2358 109),Z5686,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z326 u23 23),Z3324,(R Z6873 u64 64),(R Z326 u23 23)⟩,⟨(R Z1145 u94 94),Z4572,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 Z1925 109),(R (R Z5211 u22 22) u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2531 49),(R (R Z5811 u60 60) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3525,(R Z7333 u16 16),(R u65 Z446 65)⟩,⟨(R u30 Z1319 30),(R (R (R Z4810 u22 22) u60 60) u124 124),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2062,(R (R (R Z5360 u60 60) u84 84) u124 124),Z2062,Z2062⟩,⟨Z2764,(R Z6072 u95 95),Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2889,Z6436,(R u65 Z26 65)⟩,⟨(R (R Z665 u78 78) u93 93),Z3800,Z7592,(R (R Z665 u78 78) u93 93)⟩,⟨Z1492,(R (R Z5018 u60 60) u124 124),Z1492,Z1492⟩,⟨(R u43 Z2243 43),(R (R (R Z5503 u22 22) u60 60) u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R Z191 u84 84),Z3186,(R Z6765 u16 16),(R Z191 u84 84)⟩,⟨(R u87 Z981 87),(R Z4186 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1779,(R Z5136 u78 78),Z1779,Z1779⟩,⟨(R Z2456 u64 64),(R Z5716 u93 93),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z354,Z3378,(R Z6963 u95 95),Z354⟩,⟨(R (R u87 Z1198 87) u95 95),Z4656,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z1967,Z5257,Z1967,Z1967⟩,⟨(R u49 Z2587 49),(R (R Z5850 u60 60) u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z480,Z3591,(R (R Z7375 u16 16) u95 95),Z480⟩,⟨Z1348,(R Z4857 u93 93),Z1348,Z1348⟩,⟨Z2084,(R Z5377 u84 84),Z2084,Z2084⟩,⟨Z2783,Z6152,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2963,(R Z6492 u64 64),(R u1 Z43 1)⟩,⟨(R Z775 u95 95),Z3845,(R Z7664 u95 95),(R Z775 u95 95)⟩,⟨Z1576,(R (R Z5054 u60 60) u124 124),Z1576,Z1576⟩,⟨(R u45 Z2309 45),Z5613,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3236 u64 64),Z6795,(R u65 Z233 65)⟩,⟨Z1003,(R (R (R Z4304 u60 60) u84 84) u124 124),Z1003,Z1003⟩,⟨Z1850,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1850,Z1850⟩,⟨(R u49 Z2491 49),(R Z5745 u93 93),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z382,Z3433,(R (R Z7187 u16 16) u64 64),Z382⟩,⟨(R u87 Z1235 87),(R Z4735 u84 84),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z1995,(R (R Z5289 u60 60) u124 124),Z1995,Z1995⟩,⟨Z2651,(R (R Z5870 u60 60) u124 124),Z2651,Z2651⟩⟩,⟨⟨Z512,Z3632,Z7418,Z512⟩,⟨Z1381,(R (R Z4891 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2100,(R Z5399 u84 84),Z2100,Z2100⟩,⟨(R u87 Z2817 87),(R Z6232 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z2996 u124 124),(R Z6568 u64 64),(R u1 Z91 1)⟩,⟨Z828,Z3886,(R Z7732 u64 64),Z828⟩,⟨Z1668,(R (R Z5078 u78 78) u84 84),Z1668,Z1668⟩,⟨(R u109 Z2326 109),Z5646,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z286,Z3304,(R Z6840 u95 95),Z286⟩,⟨(R u87 Z1071 87),(R Z4472 u93 93),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1879,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1879,Z1879⟩,⟨(R u113 Z2515 113),(R (R Z5780 u60 60) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z399,Z3489,(R Z7293 u16 16),Z399⟩,⟨Z1284,Z4774,Z1284,Z1284⟩,⟨Z2046,(R (R Z5317 u22 22) u84 84),Z2046,Z2046⟩,⟨(R u113 Z2718 113),Z6008,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3683,(R Z7463 u95 95),(R u107 Z558 107)⟩,⟨Z1413,(R Z4921 u84 84),Z1413,Z1413⟩,⟨Z2202,(R Z5433 u22 22),Z2202,Z2202⟩,⟨Z2841,Z6296,Z2841,Z2841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2875,Z6384,(R u1 Z8 1)⟩,⟨Z612,Z3759,Z7526,Z612⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z4988 u60 60) u124 124),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u107 Z2230 107),(R (R (R (R Z5461 u22 22) u60 60) u93 93) u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z166,(R u109 Z3134 109),(R Z6700 u64 64),Z166⟩,⟨(R Z930 u84 84),(R (R Z4130 u22 22) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1754,(R Z5119 u78 78),Z1754,Z1754⟩,⟨(R Z2381 u78 78),Z5696,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u87 Z332 87),Z3328,(R Z6880 u64 64),(R u87 Z332 87)⟩,⟨(R u87 Z1177 87),Z4586,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1943,(R Z5221 u22 22),Z1943,Z1943⟩,⟨(R u113 Z2551 113),Z5819,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z460,Z3550,(R Z7341 u16 16),Z460⟩,⟨Z1323,Z4831,Z1323,Z1323⟩,⟨Z2066,(R (R Z5364 u84 84) u93 93),Z2066,Z2066⟩,⟨Z2771,Z6088,Z2771,Z2771⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2893,Z6452,(R u65 Z30 65)⟩,⟨(R u30 Z688 30),Z3814,(R (R Z7611 u64 64) u95 95),(R u30 Z688 30)⟩,⟨(R u30 Z1525 30),(R (R Z5026 u60 60) u124 124),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u43 Z2249 43),(R Z5587 u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3201,(R Z6774 u16 16),(R u1 Z195 1)⟩,⟨Z991,Z4214,Z991,Z991⟩,⟨Z1784,(R (R Z5143 u78 78) u93 93),Z1784,Z1784⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5724 u93 93),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z363,Z3392,(R Z6993 u95 95),Z363⟩,⟨Z1218,Z4696,Z1218,Z1218⟩,⟨Z1976,(R Z5263 u93 93),Z1976,Z1976⟩,⟨(R u113 Z2603 113),Z5855,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z488,Z3602,(R Z7385 u16 16),Z488⟩,⟨(R Z1355 u94 94),(R (R Z4865 u60 60) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2088,(R Z5382 u84 84),Z2088,Z2088⟩,⟨Z2789,(R Z6172 u16 16),Z2789,Z2789⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2971,Z6516,(R u65 Z63 65)⟩,⟨Z810,Z3861,(R Z7672 u64 64),Z810⟩,⟨Z1584,(R Z5060 u78 78),Z1584,Z1584⟩,⟨(R u109 Z2313 109),Z5623,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z247,Z3242,Z6803,Z247⟩,⟨Z1007,(R (R Z4326 u22 22) u93 93),Z1007,Z1007⟩,⟨Z1859,(R Z5176 u78 78),Z1859,Z1859⟩,⟨(R u49 Z2496 49),(R Z5749 u93 93),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z386,Z3451,(R Z7201 u64 64),Z386⟩,⟨Z1242,(R (R Z4748 u60 60) u124 124),Z1242,Z1242⟩,⟨Z2012,Z5299,Z2012,Z2012⟩,⟨(R (R Z2676 u84 84) u124 124),Z5964,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u43 Z522 43),Z3639,Z7429,(R u43 Z522 43)⟩,⟨Z1385,Z4900,Z1385,Z1385⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2821,(R Z6248 u16 16),Z2821,Z2821⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u43 Z3016 43),(R Z6616 u95 95),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3998,(R Z7744 u95 95),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1672 u94 94) u95 95),(R (R Z5083 u78 78) u84 84),(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u45 Z2330 45),Z5652,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z295 u78 78),(R Z3311 u124 124),Z6846,(R Z295 u78 78)⟩,⟨Z1124,(R Z4514 u93 93),Z1124,Z1124⟩,⟨Z1885,(R Z5198 u84 84),Z1885,Z1885⟩,⟨(R u113 Z2519 113),(R (R Z5787 u60 60) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z403,Z3496,(R (R Z7299 u16 16) u95 95),Z403⟩,⟨Z1304,(R (R Z4788 u84 84) u93 93),Z1304,Z1304⟩,⟨Z2050,(R (R (R (R Z5324 u22 22) u60 60) u84 84) u124 124),Z2050,Z2050⟩,⟨(R u113 Z2726 113),Z6024,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3707,Z7480,(R Z586 u16 16)⟩,⟨Z1418,(R (R Z4934 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2206,(R Z5438 u22 22),Z2206,Z2206⟩,⟨Z2847,Z6312,Z2847,Z2847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2879,(R Z6400 u64 64),(R u1 Z18 1)⟩,⟨Z616,Z3763,Z7547,Z616⟩,⟨(R u30 Z1468 30),Z5001,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2235 107),(R (R (R Z5485 u22 22) u60 60) u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z176,(R u109 Z3145 109),Z6719,Z176⟩,⟨Z934,(R Z4162 u78 78),Z934,Z934⟩,⟨Z1769,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1769,Z1769⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5702 u60 60) u124 124),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u87 Z336 87),Z3351,(R Z6918 u16 16),(R u87 Z336 87)⟩,⟨(R u87 Z1184 87),Z4604,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1955,(R (R Z5244 u60 60) u124 124),Z1955,Z1955⟩,⟨(R u113 Z2555 113),(R (R Z5832 u60 60) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z470,Z3559,(R Z7348 u16 16),Z470⟩,⟨Z1327,Z4837,Z1327,Z1327⟩,⟨Z2076,(R (R Z5368 u84 84) u93 93),Z2076,Z2076⟩,⟨Z2775,(R Z6108 u16 16),Z2775,Z2775⟩⟩⟩,⟨⟨⟨Z35,(R u113 Z2921 113),(R Z6464 u95 95),Z35⟩,⟨(R Z747 u16 16),Z3823,(R Z7644 u95 95),(R Z747 u16 16)⟩,⟨(R u30 Z1532 30),Z5042,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u107 Z2272 107),Z5596,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u1 Z211 1),(R Z3208 u94 94),Z6781,(R u1 Z211 1)⟩,⟨Z995,(R (R Z4244 u60 60) u124 124),Z995,Z995⟩,⟨(R u107 Z1818 107),(R Z5153 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2480,(R (R (R Z5735 u60 60) u93 93) u124 124),Z2480,Z2480⟩⟩,⟨⟨Z372,Z3399,(R Z7026 u64 64),Z372⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z4710 u60 60) u124 124),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z1986,(R Z5267 u93 93),Z1986,Z1986⟩,⟨(R u113 Z2613 113),Z5859,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z500,Z3613,Z7399,Z500⟩,⟨Z1360,Z4872,Z1360,Z1360⟩,⟨Z2092,(R (R (R Z5387 u60 60) u84 84) u124 124),Z2092,Z2092⟩,⟨Z2795,Z6188,Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2982,(R Z6540 u95 95),(R u65 Z67 65)⟩,⟨Z820,Z3874,Z7695,Z820⟩,⟨(R Z1593 u23 23),(R Z5067 u78 78),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2317 109),Z5633,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z265,(R Z3262 u95 95),(R Z6821 u95 95),Z265⟩,⟨Z1014,(R (R (R Z4360 u22 22) u60 60) u124 124),Z1014,Z1014⟩,⟨Z1864,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2507 113),Z5755,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z391,Z3458,(R Z7237 u64 64),Z391⟩,⟨Z1254,(R (R Z4752 u78 78) u84 84),Z1254,Z1254⟩,⟨Z2021,Z5303,Z2021,Z2021⟩,⟨Z2681,Z5980,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z542 107),Z3654,Z7438,(R u107 Z542 107)⟩,⟨Z1394,(R (R Z4906 u22 22) u78 78),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5410 u84 84),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2828 87),(R Z6268 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u107 Z3042 107),Z6640,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4034,(R Z7762 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1676 u95 95),(R (R Z5087 u78 78) u84 84),(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨(R u45 Z2334 45),(R Z5658 u93 93),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z300,(R Z3315 u124 124),(R Z6861 u95 95),Z300⟩,⟨Z1131,(R (R (R Z4541 u60 60) u93 93) u124 124),Z1131,Z1131⟩,⟨Z1889,(R Z5202 u84 84),Z1889,Z1889⟩,⟨(R u49 Z2523 49),Z5792,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3503,(R (R Z7306 u16 16) u64 64),(R u1 Z408 1)⟩,⟨(R u30 Z1308 30),(R Z4793 u84 84),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2054,(R Z5342 u84 84),Z2054,Z2054⟩,⟨Z2748,(R Z6040 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R Z590 u16 16),Z3715,Z7490,(R Z590 u16 16)⟩,⟨Z1425,(R Z4946 u84 84),Z1425,Z1425⟩,⟨(R u43 Z2214 43),(R Z5442 u22 22),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2859,Z6332,Z2859,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2883,(R Z6420 u95 95),(R u65 Z22 65)⟩,⟨(R u45 Z628 45),Z3773,(R Z7560 u64 64),(R u45 Z628 45)⟩,⟨(R u30 Z1473 30),(R Z5010 u93 93),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2239 107),(R (R (R Z5496 u22 22) u60 60) u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z185,(R u30 Z3176 30),(R Z6748 u16 16),Z185⟩,⟨Z960,(R (R (R Z4178 u60 60) u78 78) u124 124),Z960,Z960⟩,⟨Z1774,(R Z5130 u78 78),Z1774,Z1774⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5710 u93 93),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u87 Z345 87),Z3372,(R (R Z6931 u16 16) u64 64),(R u87 Z345 87)⟩,⟨(R u87 Z1193 87),Z4636,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1963,Z5252,Z1963,Z1963⟩,⟨Z2574,Z5842,Z2574,Z2574⟩⟩,⟨⟨Z474,Z3579,(R Z7357 u16 16),Z474⟩,⟨Z1341,Z4848,Z1341,Z1341⟩,⟨Z2080,(R (R Z5372 u84 84) u93 93),Z2080,Z2080⟩,⟨Z2779,Z6124,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u113 Z2937 113),Z6476,(R u1 Z39 1)⟩,⟨Z752,Z3830,(R Z7651 u64 64),Z752⟩,⟨(R u30 (R Z1541 u22 22) 30),Z5046,(R u30 (R Z1541 u22 22) 30),(R u30 (R Z1541 u22 22) 30)⟩,⟨(R u45 Z2299 45),(R Z5603 u93 93),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3226,Z6788,(R u65 Z226 65)⟩,⟨Z999,(R Z4274 u84 84),Z999,Z999⟩,⟨(R u107 Z1830 107),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2484,(R (R (R Z5740 u60 60) u93 93) u124 124),Z2484,Z2484⟩⟩,⟨⟨(R Z378 u16 16),Z3415,(R Z7177 u16 16),(R Z378 u16 16)⟩,⟨(R Z1227 u22 22),(R (R Z4724 u60 60) u124 124),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z1991,Z5276,Z1991,Z1991⟩,⟨Z2626,(R (R Z5863 u60 60) u124 124),Z2626,Z2626⟩⟩,⟨⟨(R Z507 u78 78),Z3617,Z7406,(R Z507 u78 78)⟩,⟨Z1364,(R (R Z4880 u60 60) u124 124),Z1364,Z1364⟩,⟨Z2096,(R Z5395 u84 84),Z2096,Z2096⟩,⟨(R Z2810 u23 23),Z6216,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2992,Z6552,(R u65 Z71 65)⟩,⟨(R Z824 u78 78),Z3882,(R (R Z7711 u64 64) u95 95),(R Z824 u78 78)⟩,⟨(R u30 Z1627 30),(R Z5072 u78 78),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2322 109),(R (R Z5640 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z276,Z3294,Z6827,Z276⟩,⟨(R (R Z1064 u22 22) u23 23),Z4430,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1873,(R Z5185 u78 78),Z1873,Z1873⟩,⟨(R u113 Z2511 113),Z5770,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z395,Z3464,Z7255,Z395⟩,⟨Z1278,(R Z4766 u78 78),Z1278,Z1278⟩,⟨Z2038,Z5309,Z2038,Z2038⟩,⟨(R u49 Z2693 49),(R Z6000 u95 95),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3672,(R Z7445 u95 95),(R u107 Z551 107)⟩,⟨(R Z1409 u95 95),(R Z4915 u78 78),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨Z2177,(R (R (R Z5416 u60 60) u84 84) u124 124),Z2177,Z2177⟩,⟨(R u87 Z2832 87),(R Z6284 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩⟩,⟨⟨⟨Z152,Z3105,Z6664,Z152⟩,⟨(R Z904 u22 22),Z4048,(R (R Z7811 u64 64) u95 95),(R Z904 u22 22)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5093 u22 22) u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2338 45),(R (R Z5669 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z309,Z3319,Z6869,Z309⟩,⟨Z1140,(R Z4548 u93 93),Z1140,Z1140⟩,⟨(R u45 Z1905 45),(R Z5206 u84 84),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2527 49),(R (R Z5804 u60 60) u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z429,Z3517,(R Z7314 u16 16),Z429⟩,⟨(R u30 Z1314 30),(R Z4797 u84 84),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2058,(R Z5350 u84 84),Z2058,Z2058⟩,⟨(R Z2759 u22 22),Z6056,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z599,Z3721,Z7502,Z599⟩,⟨(R Z1435 u60 60),(R Z4951 u84 84),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2221 43),(R Z5447 u22 22),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2867,(R Z6348 u64 64),Z2867,Z2867⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2872,(R Z6372 u95 95),(R u1 Z4 1)⟩,⟨Z608,Z3741,Z7516,Z608⟩,⟨Z1451,(R (R (R Z4963 u22 22) u60 60) u124 124),Z1451,Z1451⟩,⟨(R u107 Z2227 107),(R (R Z5458 u22 22) u93 93),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z161,(R u45 Z3117 45),(R Z6688 u64 64),Z161⟩,⟨Z926,(R (R Z4112 u60 60) u124 124),(R Z7826 u64 64),Z926⟩,⟨Z1731,(R (R (R (R Z5099 u22 22) u60 60) u78 78) u124 124),Z1731,Z1731⟩,⟨(R u109 Z2360 109),(R (R Z5690 u60 60) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z328,Z3325,Z6874,Z328⟩,⟨(R Z1146 u94 94),Z4574,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z1930 109),(R Z5216 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2532 49),(R (R Z5814 u60 60) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3545,(R (R Z7335 u16 16) u95 95),(R u65 Z449 65)⟩,⟨(R u30 Z1320 30),(R Z4812 u22 22),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2063,(R Z5361 u84 84),Z2063,Z2063⟩,⟨Z2768,Z6076,Z2768,Z2768⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2890,Z6440,(R u65 Z27 65)⟩,⟨Z676,Z3810,(R Z7605 u95 95),Z676⟩,⟨(R u30 Z1520 30),Z5020,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u43 Z2244 43),(R Z5504 u22 22),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R Z192 u84 84),Z3189,(R Z6767 u16 16),(R Z192 u84 84)⟩,⟨Z982,(R Z4189 u84 84),Z982,Z982⟩,⟨Z1780,(R (R Z5138 u78 78) u93 93),Z1780,Z1780⟩,⟨(R Z2457 u16 16),(R Z5719 u93 93),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z356,Z3382,(R Z6974 u95 95),Z356⟩,⟨(R (R u87 Z1199 87) u95 95),(R (R Z4662 u60 60) u124 124),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z1969,(R Z5258 u93 93),Z1969,Z1969⟩,⟨(R u49 Z2588 49),(R (R Z5851 u60 60) u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z483,Z3598,(R (R (R Z7376 u16 16) u64 64) u95 95),Z483⟩,⟨Z1349,(R Z4858 u93 93),Z1349,Z1349⟩,⟨Z2085,(R (R (R Z5379 u60 60) u84 84) u124 124),Z2085,Z2085⟩,⟨Z2784,Z6156,Z2784,Z2784⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2965,Z6496,(R u1 Z44 1)⟩,⟨(R Z776 u95 95),Z3847,(R Z7665 u95 95),(R Z776 u95 95)⟩,⟨Z1578,(R (R Z5055 u60 60) u124 124),Z1578,Z1578⟩,⟨(R u45 Z2310 45),(R (R Z5614 u60 60) u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3237,Z6796,(R u65 Z237 65)⟩,⟨Z1004,(R Z4312 u84 84),Z1004,Z1004⟩,⟨Z1853,(R Z5170 u78 78),Z1853,Z1853⟩,⟨(R u49 Z2492 49),(R Z5746 u93 93),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z383,Z3434,Z7191,Z383⟩,⟨(R u87 Z1236 87),(R Z4740 u93 93),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z1996,Z5292,Z1996,Z1996⟩,⟨Z2660,(R (R Z5872 u60 60) u124 124),Z2660,Z2660⟩⟩,⟨⟨(R u43 Z516 43),Z3633,Z7423,(R u43 Z516 43)⟩,⟨Z1382,Z4893,Z1382,Z1382⟩,⟨Z2101,(R (R (R Z5400 u60 60) u84 84) u124 124),Z2101,Z2101⟩,⟨Z2818,(R Z6236 u16 16),Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z2998 u124 124),(R Z6604 u95 95),(R u1 Z100 1)⟩,⟨(R Z829 u78 78),(R (R Z3962 u60 60) u124 124),(R Z7741 u95 95),(R Z829 u78 78)⟩,⟨Z1669,(R (R Z5080 u78 78) u84 84),Z1669,Z1669⟩,⟨(R u109 Z2327 109),(R (R Z5647 u60 60) u124 124),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z289,Z3305,Z6842,Z289⟩,⟨(R u87 Z1072 87),Z4492,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1880,(R Z5192 u78 78),Z1880,Z1880⟩,⟨(R u113 Z2516 113),(R (R Z5783 u60 60) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z400,Z3491,(R Z7295 u16 16),Z400⟩,⟨Z1296,(R (R Z4781 u60 60) u124 124),Z1296,Z1296⟩,⟨Z2047,(R (R Z5319 u22 22) u84 84),Z2047,Z2047⟩,⟨(R u113 Z2719 113),Z6012,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z559,Z3684,(R (R Z7467 u64 64) u95 95),Z559⟩,⟨Z1414,Z4927,Z1414,Z1414⟩,⟨Z2203,(R Z5434 u22 22),Z2203,Z2203⟩,⟨Z2843,Z6300,Z2843,Z2843⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2876,Z6388,(R u1 Z9 1)⟩,⟨Z613,Z3760,(R Z7530 u64 64),Z613⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z4991 u93 93),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u107 Z2232 107),(R (R Z5463 u22 22) u93 93),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z167,(R u109 Z3137 109),(R Z6708 u64 64),Z167⟩,⟨(R Z931 u84 84),(R Z4138 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1755,(R Z5120 u78 78),Z1755,Z1755⟩,⟨Z2382,Z5697,Z2382,Z2382⟩⟩,⟨⟨Z333,Z3337,(R Z6882 u64 64),Z333⟩,⟨(R u87 Z1178 87),Z4588,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1949,Z5235,Z1949,Z1949⟩,⟨(R u113 Z2552 113),(R (R Z5825 u60 60) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z462,Z3553,(R (R Z7342 u16 16) u64 64),Z462⟩,⟨(R u30 Z1324 30),Z4834,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2067,(R (R Z5365 u84 84) u93 93),Z2067,Z2067⟩,⟨Z2772,Z6092,Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u49 Z2898 49),Z6454,(R u65 Z31 65)⟩,⟨(R Z693 u16 16),Z3816,(R Z7635 u95 95),(R Z693 u16 16)⟩,⟨(R u30 Z1526 30),(R (R Z5033 u60 60) u124 124),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u43 Z2251 43),Z5592,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3205,(R Z6776 u16 16),(R u1 Z200 1)⟩,⟨Z992,Z4216,Z992,Z992⟩,⟨(R u43 Z1789 43),(R (R Z5144 u78 78) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2477,(R (R (R Z5729 u60 60) u93 93) u124 124),Z2477,Z2477⟩⟩,⟨⟨Z365,Z3393,Z6996,Z365⟩,⟨Z1219,(R (R Z4698 u60 60) u124 124),Z1219,Z1219⟩,⟨Z1981,(R Z5264 u93 93),Z1981,Z1981⟩,⟨(R u113 Z2604 113),Z5856,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z489,Z3604,(R Z7389 u16 16),Z489⟩,⟨(R Z1356 u94 94),Z4868,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2089,(R Z5383 u84 84),Z2089,Z2089⟩,⟨Z2790,Z6176,Z2790,Z2790⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2972 u60 60),Z6524,(R u65 Z64 65)⟩,⟨Z811,Z3866,Z7673,Z811⟩,⟨Z1585,(R Z5061 u78 78),Z1585,Z1585⟩,⟨(R u109 Z2314 109),Z5627,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z249,Z3258,(R Z6805 u64 64),Z249⟩,⟨Z1008,(R (R Z4328 u22 22) u93 93),Z1008,Z1008⟩,⟨Z1861,(R Z5177 u78 78),Z1861,Z1861⟩,⟨(R u49 Z2499 49),(R (R (R Z5750 u60 60) u93 93) u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z387,Z3452,Z7204,Z387⟩,⟨Z1243,Z4749,Z1243,Z1243⟩,⟨Z2017,(R (R Z5300 u60 60) u124 124),Z2017,Z2017⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z5968 u16 16),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u43 Z525 43),Z3641,(R Z7433 u64 64),(R u43 Z525 43)⟩,⟨Z1388,(R (R Z4901 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5407 u84 84),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2822 87),(R Z6252 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u43 Z3018 43),(R Z6620 u95 95),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4006 u93 93),Z7749,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1673 u94 94) u95 95),(R (R Z5084 u78 78) u84 84),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u45 Z2331 45),(R Z5653 u93 93),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z297 u78 78),(R Z3312 u124 124),(R Z6847 u64 64),(R Z297 u78 78)⟩,⟨Z1125,(R Z4516 u93 93),Z1125,Z1125⟩,⟨Z1886,(R Z5199 u84 84),Z1886,Z1886⟩,⟨(R u113 Z2520 113),Z5788,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z404,Z3498,(R Z7301 u16 16),Z404⟩,⟨(R Z1305 u93 93),(R Z4789 u84 84),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2051,(R (R Z5325 u22 22) u84 84),Z2051,Z2051⟩,⟨Z2731,(R Z6028 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R Z587 u16 16),Z3708,(R Z7482 u64 64),(R Z587 u16 16)⟩,⟨Z1419,Z4936,Z1419,Z1419⟩,⟨(R u43 Z2210 43),(R Z5439 u22 22),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2850,(R Z6320 u95 95),Z2850,Z2850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2880,Z6404,(R u65 Z19 65)⟩,⟨Z617,Z3764,Z7552,Z617⟩,⟨(R u30 Z1470 30),(R Z5002 u93 93),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2236 107),(R Z5487 u22 22),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z178,(R Z3153 u93 93),Z6725,Z178⟩,⟨(R Z957 u23 23),(R Z4168 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1770,(R Z5125 u78 78),Z1770,Z1770⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5705 u60 60) u124 124),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u87 Z340 87),Z3352,(R Z6920 u16 16),(R u87 Z340 87)⟩,⟨(R u87 Z1186 87),Z4608,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1956,Z5245,Z1956,Z1956⟩,⟨(R u113 Z2556 113),(R (R Z5835 u60 60) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z471,Z3572,(R Z7351 u16 16),Z471⟩,⟨Z1335,(R Z4838 u93 93),Z1335,Z1335⟩,⟨Z2077,(R (R Z5369 u84 84) u93 93),Z2077,Z2077⟩,⟨Z2776,Z6112,Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u113 Z2924 113),Z6466,(R u1 Z36 1)⟩,⟨(R Z748 u16 16),Z3826,Z7646,(R Z748 u16 16)⟩,⟨(R u30 Z1535 30),Z5043,(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u107 Z2273 107),(R Z5598 u93 93),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3209 u94 94),Z6783,(R u1 Z213 1)⟩,⟨Z996,Z4248,Z996,Z996⟩,⟨(R u107 Z1819 107),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2481,(R Z5736 u93 93),Z2481,Z2481⟩⟩,⟨⟨(R Z374 u16 16),Z3401,(R Z7173 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z4712 u60 60) u124 124),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z1987,Z5273,Z1987,Z1987⟩,⟨(R u113 Z2614 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z501,Z3614,Z7400,Z501⟩,⟨Z1361,(R (R Z4873 u60 60) u124 124),Z1361,Z1361⟩,⟨Z2093,(R Z5390 u84 84),Z2093,Z2093⟩,⟨Z2801,Z6196,Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2989,Z6544,(R u65 Z68 65)⟩,⟨Z821,Z3875,(R Z7707 u95 95),Z821⟩,⟨(R Z1594 u23 23),(R Z5069 u78 78),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2319 109),(R (R Z5635 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z268 u22 22),(R Z3263 u95 95),Z6823,(R Z268 u22 22)⟩,⟨Z1015,(R Z4365 u22 22),Z1015,Z1015⟩,⟨Z1866,(R Z5181 u78 78),Z1866,Z1866⟩,⟨(R u113 Z2508 113),(R (R Z5758 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z392,Z3460,Z7238,Z392⟩,⟨Z1255,(R (R Z4757 u78 78) u93 93),Z1255,Z1255⟩,⟨Z2022,(R (R Z5304 u60 60) u124 124),Z2022,Z2022⟩,⟨(R u49 Z2682 49),Z5984,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3656,Z7439,(R u107 Z545 107)⟩,⟨Z1395,(R (R Z4910 u78 78) u93 93),Z1395,Z1395⟩,⟨Z2155,(R Z5411 u84 84),Z2155,Z2155⟩,⟨(R u87 Z2829 87),(R Z6272 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u107 Z3044 107),Z6648,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4038 u60 60) u124 124),(R Z7798 u95 95),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1677 u94 94),(R (R Z5089 u22 22) u78 78),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u45 Z2335 45),(R (R (R Z5660 u60 60) u93 93) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z302,(R Z3316 u124 124),(R (R Z6862 u64 64) u95 95),Z302⟩,⟨Z1133,(R (R (R Z4542 u60 60) u93 93) u124 124),Z1133,Z1133⟩,⟨Z1890,(R Z5203 u84 84),Z1890,Z1890⟩,⟨(R u49 Z2524 49),Z5797,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3505,(R Z7308 u16 16),(R u1 Z411 1)⟩,⟨Z1309,(R Z4794 u84 84),Z1309,Z1309⟩,⟨Z2055,(R Z5347 u84 84),Z2055,Z2055⟩,⟨Z2755,Z6044,Z2755,Z2755⟩⟩,⟨⟨(R Z591 u16 16),Z3716,(R Z7493 u95 95),(R Z591 u16 16)⟩,⟨Z1427,(R Z4947 u84 84),Z1427,Z1427⟩,⟨(R u43 Z2216 43),(R (R Z5443 u22 22) u93 93),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2864 u64 64),Z6336,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2884,Z6424,(R u65 Z23 65)⟩,⟨(R u45 Z634 45),Z3774,Z7567,(R u45 Z634 45)⟩,⟨(R u30 Z1474 30),(R Z5011 u93 93),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2240 107),(R Z5498 u22 22),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z188 u84 84),(R u30 Z3177 30),Z6758,(R Z188 u84 84)⟩,⟨(R Z962 u23 23),(R (R (R Z4179 u60 60) u78 78) u124 124),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1775,(R Z5131 u78 78),Z1775,Z1775⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5711 u93 93),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u87 Z346 87),Z3373,Z6947,(R u87 Z346 87)⟩,⟨(R (R u87 Z1195 87) u95 95),(R (R Z4640 u60 60) u124 124),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z1964,Z5253,Z1964,Z1964⟩,⟨Z2575,Z5843,Z2575,Z2575⟩⟩,⟨⟨Z475,Z3582,(R (R Z7361 u16 16) u64 64),Z475⟩,⟨Z1342,(R Z4852 u93 93),Z1342,Z1342⟩,⟨Z2081,(R Z5373 u84 84),Z2081,Z2081⟩,⟨Z2780,Z6132,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2942,Z6480,(R u1 Z40 1)⟩,⟨Z772,Z3831,(R Z7661 u95 95),Z772⟩,⟨(R u30 (R Z1545 u22 22) 30),(R (R Z5048 u60 60) u124 124),(R u30 (R Z1545 u22 22) 30),(R u30 (R Z1545 u22 22) 30)⟩,⟨(R u45 Z2300 45),(R (R (R Z5605 u60 60) u93 93) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3232 u64 64),Z6790,(R u65 Z227 65)⟩,⟨Z1000,(R Z4292 u84 84),Z1000,Z1000⟩,⟨Z1833,(R Z5163 u78 78),Z1833,Z1833⟩,⟨Z2485,(R Z5741 u93 93),Z2485,Z2485⟩⟩,⟨⟨(R Z379 u16 16),Z3417,(R (R Z7180 u16 16) u95 95),(R Z379 u16 16)⟩,⟨(R u87 Z1229 87),(R (R Z4726 u60 60) u124 124),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z1992,Z5279,Z1992,Z1992⟩,⟨Z2628,(R (R Z5866 u60 60) u124 124),Z2628,Z2628⟩⟩,⟨⟨(R Z508 u78 78),Z3618,Z7408,(R Z508 u78 78)⟩,⟨Z1365,Z4885,Z1365,Z1365⟩,⟨Z2097,(R Z5396 u84 84),Z2097,Z2097⟩,⟨(R Z2811 u23 23),Z6220,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩⟩,⟨⟨⟨Z87,(R Z2993 u124 124),Z6556,Z87⟩,⟨(R Z825 u78 78),Z3883,Z7718,(R Z825 u78 78)⟩,⟨Z1630,(R (R Z5075 u78 78) u84 84),Z1630,Z1630⟩,⟨(R u109 Z2323 109),Z5642,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z277,Z3298,(R Z6828 u64 64),Z277⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z4458 u60 60) u124 124),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1875,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1875,Z1875⟩,⟨(R u113 Z2512 113),(R (R Z5771 u60 60) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z396,Z3465,(R Z7256 u64 64),Z396⟩,⟨Z1279,(R Z4767 u78 78),Z1279,Z1279⟩,⟨Z2041,(R (R Z5310 u60 60) u124 124),Z2041,Z2041⟩,⟨(R u49 Z2694 49),Z6005,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3675,Z7448,(R u107 Z554 107)⟩,⟨Z1410,(R (R (R Z4918 u60 60) u78 78) u124 124),Z1410,Z1410⟩,⟨Z2178,(R Z5417 u84 84),Z2178,Z2178⟩,⟨(R u87 Z2833 87),(R Z6288 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩,⟨⟨⟨Z153,(R u45 Z3108 45),(R Z6672 u64 64),Z153⟩,⟨(R Z905 u22 22),(R Z4060 u84 84),(R Z7813 u95 95),(R Z905 u22 22)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5094 u22 22) u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2339 45),Z5671,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z315,Z3320,Z6870,Z315⟩,⟨(R Z1142 u94 94),(R Z4549 u93 93),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1913,(R Z5207 u84 84),Z1913,Z1913⟩,⟨(R u49 Z2528 49),Z5806,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3519,(R Z7315 u16 16),(R u65 Z434 65)⟩,⟨Z1315,(R Z4798 u84 84),Z1315,Z1315⟩,⟨Z2059,(R (R Z5352 u84 84) u93 93),Z2059,Z2059⟩,⟨(R Z2760 u22 22),Z6060,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z602,Z3722,Z7507,Z602⟩,⟨(R Z1439 u60 60),(R Z4954 u22 22),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2222 43),(R Z5449 u22 22),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2868,Z6352,Z2868,Z2868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2873,Z6376,(R u1 Z5 1)⟩,⟨Z610,Z3756,Z7517,Z610⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z4965 u22 22),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u107 Z2228 107),(R (R Z5459 u22 22) u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z164,(R u45 Z3119 45),Z6692,Z164⟩,⟨Z927,(R (R Z4126 u78 78) u84 84),(R Z7836 u64 64),Z927⟩,⟨Z1742,(R (R Z5116 u78 78) u93 93),Z1742,Z1742⟩,⟨(R u109 Z2361 109),Z5693,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u87 Z329 87),Z3326,Z6875,(R u87 Z329 87)⟩,⟨(R Z1147 u94 94),(R (R Z4578 u60 60) u124 124),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 Z1931 109),(R Z5217 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2549 113),(R (R Z5815 u60 60) u124 124),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z455,Z3546,(R Z7337 u16 16),Z455⟩,⟨Z1321,Z4826,Z1321,Z1321⟩,⟨Z2064,(R Z5362 u84 84),Z2064,Z2064⟩,⟨Z2769,Z6080,Z2769,Z2769⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2891,Z6444,(R u65 Z28 65)⟩,⟨(R u30 Z677 30),Z3811,(R Z7607 u95 95),(R u30 Z677 30)⟩,⟨(R u30 Z1522 30),Z5023,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u43 Z2246 43),(R (R (R Z5506 u22 22) u60 60) u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R Z193 u84 84),Z3195,(R (R Z6771 u16 16) u95 95),(R Z193 u84 84)⟩,⟨(R Z986 u84 84),(R Z4192 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1781,(R (R Z5140 u78 78) u93 93),Z1781,Z1781⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z5722 u60 60) u93 93) u124 124),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z357,Z3384,Z6976,Z357⟩,⟨(R (R u87 Z1200 87) u95 95),(R (R Z4664 u60 60) u124 124),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z1970,(R Z5259 u93 93),Z1970,Z1970⟩,⟨(R u49 Z2591 49),Z5853,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z484,Z3599,(R Z7380 u16 16),Z484⟩,⟨Z1353,Z4859,Z1353,Z1353⟩,⟨Z2086,(R Z5380 u84 84),Z2086,Z2086⟩,⟨Z2786,Z6160,Z2786,Z2786⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2968 u60 60),(R Z6504 u95 95),(R u1 Z45 1)⟩,⟨Z808,Z3848,(R (R Z7666 u64 64) u95 95),Z808⟩,⟨Z1579,Z5056,Z1579,Z1579⟩,⟨(R u45 Z2311 45),Z5615,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3238,Z6800,(R u65 Z239 65)⟩,⟨Z1005,(R Z4318 u22 22),Z1005,Z1005⟩,⟨Z1856,(R Z5172 u78 78),Z1856,Z1856⟩,⟨(R u49 Z2494 49),(R (R (R Z5747 u60 60) u93 93) u124 124),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z384,Z3436,Z7192,Z384⟩,⟨(R u87 Z1237 87),Z4741,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z1997,(R (R Z5295 u60 60) u124 124),Z1997,Z1997⟩,⟨Z2666,Z5956,Z2666,Z2666⟩⟩,⟨⟨(R u43 Z519 43),Z3635,Z7424,(R u43 Z519 43)⟩,⟨Z1383,(R (R Z4895 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5401 u84 84),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2819,(R Z6240 u16 16),Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2999,(R Z6608 u95 95),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z3985 u84 84),(R Z7742 u95 95),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1670,(R (R Z5081 u78 78) u84 84),Z1670,Z1670⟩,⟨(R u109 Z2328 109),(R (R Z5650 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z292,Z3306,Z6843,Z292⟩,⟨(R Z1093 u93 93),(R (R Z4502 u60 60) u124 124),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1882,(R Z5196 u84 84),Z1882,Z1882⟩,⟨(R u113 Z2517 113),Z5785,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z401,Z3493,(R Z7296 u16 16),Z401⟩,⟨(R Z1301 u93 93),Z4783,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2048,(R (R Z5321 u22 22) u84 84),Z2048,Z2048⟩,⟨(R u113 Z2720 113),Z6016,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z565,Z3686,Z7474,Z565⟩,⟨Z1415,Z4931,Z1415,Z1415⟩,⟨Z2204,(R Z5435 u22 22),Z2204,Z2204⟩,⟨Z2844,Z6304,Z2844,Z2844⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2877,Z6392,(R u1 Z12 1)⟩,⟨Z614,Z3761,(R Z7541 u95 95),Z614⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z4999 u60 60) u124 124),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u107 Z2233 107),(R (R (R Z5470 u22 22) u60 60) u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z172,(R u109 Z3139 109),(R Z6712 u64 64),Z172⟩,⟨(R Z932 u84 84),(R Z4152 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1756,(R Z5122 u78 78),Z1756,Z1756⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5699 u60 60) u124 124),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u87 Z334 87),Z3339,Z6905,(R u87 Z334 87)⟩,⟨(R u87 Z1180 87),Z4592,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1950,Z5241,Z1950,Z1950⟩,⟨(R u113 Z2553 113),Z5828,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z463,Z3555,(R (R Z7345 u16 16) u95 95),Z463⟩,⟨(R u30 Z1325 30),(R (R Z4835 u60 60) u124 124),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2068,(R (R Z5366 u84 84) u93 93),Z2068,Z2068⟩,⟨Z2773,Z6096,Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u49 Z2902 49),Z6456,(R u65 Z32 65)⟩,⟨Z724,Z3817,Z7638,Z724⟩,⟨(R u30 Z1529 30),Z5036,(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u107 Z2269 107),Z5593,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3206 u94 94),(R (R Z6778 u16 16) u64 64),(R u1 Z201 1)⟩,⟨Z993,Z4232,Z993,Z993⟩,⟨(R u43 Z1801 43),(R (R (R (R Z5145 u60 60) u78 78) u93 93) u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2478,(R Z5730 u93 93),Z2478,Z2478⟩⟩,⟨⟨Z366,Z3394,(R Z7011 u95 95),Z366⟩,⟨Z1220,(R (R Z4700 u60 60) u124 124),Z1220,Z1220⟩,⟨Z1982,(R (R (R Z5265 u60 60) u93 93) u124 124),Z1982,Z1982⟩,⟨(R u113 Z2605 113),(R (R Z5857 u60 60) u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z495,Z3609,(R (R Z7391 u16 16) u64 64),Z495⟩,⟨(R Z1358 u94 94),Z4869,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2090,(R Z5384 u84 84),Z2090,Z2090⟩,⟨Z2792,Z6180,Z2792,Z2792⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2978,Z6528,(R u65 Z65 65)⟩,⟨Z812,Z3868,(R Z7677 u64 64),Z812⟩,⟨Z1588,(R Z5063 u78 78),Z1588,Z1588⟩,⟨(R u109 Z2315 109),(R (R Z5629 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z258,(R Z3260 u95 95),Z6812,Z258⟩,⟨Z1009,(R (R (R Z4357 u22 22) u60 60) u124 124),Z1009,Z1009⟩,⟨Z1862,(R Z5178 u78 78),Z1862,Z1862⟩,⟨(R u49 Z2505 49),(R (R (R Z5751 u60 60) u93 93) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z388,Z3454,(R Z7207 u95 95),Z388⟩,⟨Z1247,Z4750,Z1247,Z1247⟩,⟨Z2018,Z5301,Z2018,Z2018⟩,⟨(R (R Z2679 u84 84) u124 124),Z5972,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u43 Z530 43),Z3652,Z7434,(R u43 Z530 43)⟩,⟨Z1389,(R (R Z4902 u60 60) u124 124),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5408 u84 84),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2823 87),(R Z6256 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u107 Z3037 107),(R Z6624 u95 95),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4007 u93 93),(R Z7753 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1674 u94 94) u95 95),(R (R (R (R Z5085 u60 60) u78 78) u84 84) u124 124),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u45 Z2332 45),(R Z5655 u93 93),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z298 u78 78),(R Z3313 u124 124),(R Z6857 u95 95),(R Z298 u78 78)⟩,⟨Z1127,(R Z4520 u93 93),Z1127,Z1127⟩,⟨Z1887,(R Z5200 u84 84),Z1887,Z1887⟩,⟨(R u113 Z2521 113),Z5789,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z405,Z3500,(R Z7302 u16 16),Z405⟩,⟨(R Z1306 u93 93),(R Z4791 u84 84),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2052,(R Z5340 u84 84),Z2052,Z2052⟩,⟨Z2734,Z6032,Z2734,Z2734⟩⟩,⟨⟨(R Z588 u16 16),Z3710,(R Z7485 u64 64),(R Z588 u16 16)⟩,⟨Z1421,(R Z4939 u84 84),Z1421,Z1421⟩,⟨(R u43 Z2212 43),(R (R (R Z5440 u22 22) u60 60) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2853,Z6324,Z2853,Z2853⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2881,Z6408,(R u65 Z20 65)⟩,⟨Z618,Z3765,Z7557,Z618⟩,⟨(R u30 Z1471 30),(R Z5007 u93 93),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2237 107),(R (R (R Z5491 u22 22) u60 60) u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z180,Z3158,Z6726,Z180⟩,⟨(R Z958 u23 23),(R Z4174 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1771,(R Z5126 u78 78),Z1771,Z1771⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5706 u60 60) u124 124),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u87 Z342 87),Z3353,(R (R Z6924 u16 16) u95 95),(R u87 Z342 87)⟩,⟨(R u87 Z1187 87),(R (R Z4610 u60 60) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1961,(R Z5247 u93 93),Z1961,Z1961⟩,⟨(R u113 Z2557 113),(R (R Z5836 u60 60) u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z472,Z3575,(R (R Z7352 u16 16) u64 64),Z472⟩,⟨Z1336,(R (R Z4846 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2078,(R (R (R (R Z5370 u60 60) u84 84) u93 93) u124 124),Z2078,Z2078⟩,⟨Z2777,Z6116,Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u113 Z2928 113),Z6468,(R u1 Z37 1)⟩,⟨(R Z749 u16 16),Z3828,Z7647,(R Z749 u16 16)⟩,⟨(R u30 Z1538 30),(R (R Z5044 u60 60) u124 124),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u107 Z2275 107),(R Z5600 u93 93),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3210 u94 94),(R Z6785 u95 95),(R u65 Z221 65)⟩,⟨Z997,(R (R Z4270 u84 84) u93 93),Z997,Z997⟩,⟨(R u107 Z1827 107),(R Z5156 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2482,(R Z5738 u93 93),Z2482,Z2482⟩⟩,⟨⟨(R Z375 u16 16),Z3405,(R Z7174 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1224 u22 22) u23 23),(R (R Z4721 u60 60) u124 124),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z1988,(R (R Z5274 u60 60) u124 124),Z1988,Z1988⟩,⟨(R u113 Z2616 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z505,Z3615,Z7401,Z505⟩,⟨Z1362,Z4876,Z1362,Z1362⟩,⟨Z2094,(R Z5392 u84 84),Z2094,Z2094⟩,⟨Z2804,(R Z6204 u95 95),Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2990,Z6545,(R u65 Z69 65)⟩,⟨Z822,Z3880,(R Z7708 u95 95),Z822⟩,⟨Z1625,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1625,Z1625⟩,⟨(R u109 Z2320 109),Z5636,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z270 u22 22),Z3292,Z6824,(R Z270 u22 22)⟩,⟨Z1042,(R Z4368 u22 22),Z1042,Z1042⟩,⟨Z1867,(R Z5182 u78 78),Z1867,Z1867⟩,⟨(R u113 Z2509 113),Z5761,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z393,Z3462,Z7246,Z393⟩,⟨Z1275,(R Z4764 u78 78),Z1275,Z1275⟩,⟨Z2032,Z5306,Z2032,Z2032⟩,⟨(R u49 Z2688 49),Z5988,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3670,Z7442,(R u107 Z547 107)⟩,⟨(R Z1407 u95 95),(R Z4912 u78 78),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨Z2175,(R (R (R Z5412 u60 60) u84 84) u124 124),Z2175,Z2175⟩,⟨Z2830,(R Z6276 u16 16),Z2830,Z2830⟩⟩⟩,⟨⟨⟨Z139,(R u107 Z3045 107),(R Z6652 u64 64),Z139⟩,⟨Z883,(R (R Z4040 u60 60) u124 124),(R (R Z7802 u64 64) u95 95),Z883⟩,⟨Z1678,(R (R Z5090 u22 22) u78 78),Z1678,Z1678⟩,⟨(R u45 Z2336 45),(R Z5661 u93 93),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z304,Z3317,Z6863,Z304⟩,⟨Z1134,(R (R (R Z4543 u60 60) u93 93) u124 124),Z1134,Z1134⟩,⟨(R u45 Z1892 45),(R Z5204 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2525 49),Z5798,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3506,(R Z7309 u16 16),(R u1 Z414 1)⟩,⟨(R u30 Z1312 30),(R Z4795 u84 84),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2056,(R Z5348 u84 84),Z2056,Z2056⟩,⟨(R Z2756 u22 22),Z6048,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z593,Z3718,Z7494,Z593⟩,⟨Z1430,(R (R (R Z4949 u60 60) u84 84) u124 124),Z1430,Z1430⟩,⟨(R u43 Z2217 43),(R Z5445 u22 22),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2865 u64 64),Z6340,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2887,Z6428,(R u65 Z24 65)⟩,⟨(R u109 Z657 109),Z3793,Z7573,(R u109 Z657 109)⟩,⟨(R u30 Z1475 30),Z5013,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2241 107),(R (R (R Z5500 u22 22) u60 60) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z189,(R Z3179 u64 64),(R Z6763 u64 64),Z189⟩,⟨(R u87 Z979 87),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1777,(R Z5132 u78 78),Z1777,Z1777⟩,⟨Z2435,(R Z5713 u93 93),Z2435,Z2435⟩⟩,⟨⟨Z348,Z3375,(R Z6951 u95 95),Z348⟩,⟨(R (R u87 Z1196 87) u95 95),Z4645,(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z1965,(R (R Z5255 u60 60) u124 124),Z1965,Z1965⟩,⟨(R u49 Z2576 49),(R (R Z5844 u60 60) u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z477,Z3583,(R (R Z7370 u16 16) u95 95),Z477⟩,⟨Z1343,(R Z4855 u93 93),Z1343,Z1343⟩,⟨Z2082,(R Z5374 u84 84),Z2082,Z2082⟩,⟨Z2781,(R Z6140 u95 95),Z2781,Z2781⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2946,Z6484,(R u1 Z41 1)⟩,⟨(R Z773 u95 95),Z3842,(R Z7662 u95 95),(R Z773 u95 95)⟩,⟨Z1573,(R (R Z5051 u60 60) u124 124),Z1573,Z1573⟩,⟨(R u45 Z2301 45),(R Z5606 u93 93),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z231 65),(R Z3234 u64 64),(R Z6792 u64 64),(R u65 Z231 65)⟩,⟨Z1001,(R Z4296 u84 84),Z1001,Z1001⟩,⟨Z1837,(R Z5165 u78 78),Z1837,Z1837⟩,⟨Z2486,(R Z5742 u93 93),Z2486,Z2486⟩⟩,⟨⟨Z380,Z3418,(R Z7182 u16 16),Z380⟩,⟨(R u87 Z1230 87),(R (R Z4728 u60 60) u124 124),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1993,(R (R Z5282 u60 60) u124 124),Z1993,Z1993⟩,⟨Z2647,(R (R Z5867 u60 60) u124 124),Z2647,Z2647⟩⟩,⟨⟨(R Z510 u78 78),Z3619,(R Z7410 u64 64),(R Z510 u78 78)⟩,⟨Z1371,(R (R Z4886 u60 60) u124 124),Z1371,Z1371⟩,⟨Z2098,(R Z5397 u84 84),Z2098,Z2098⟩,⟨Z2815,Z6224,Z2815,Z2815⟩⟩⟩,⟨⟨⟨Z88,(R Z2994 u124 124),Z6560,Z88⟩,⟨(R Z826 u78 78),Z3884,Z7719,(R Z826 u78 78)⟩,⟨(R u30 Z1636 30),(R (R Z5076 u78 78) u84 84),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2324 109),(R (R Z5644 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z283,Z3299,Z6833,Z283⟩,⟨(R Z1067 u22 22),(R (R Z4460 u60 60) u124 124),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1876,(R Z5189 u78 78),Z1876,Z1876⟩,⟨(R u113 Z2513 113),Z5772,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z397,Z3467,(R Z7267 u95 95),Z397⟩,⟨Z1280,(R Z4768 u84 84),Z1280,Z1280⟩,⟨Z2043,(R (R Z5311 u60 60) u124 124),Z2043,Z2043⟩,⟨(R u113 Z2708 113),Z6006,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3680,Z7451,(R u107 Z556 107)⟩,⟨(R Z1411 u95 95),(R Z4919 u78 78),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨Z2197,(R Z5431 u22 22),Z2197,Z2197⟩,⟨Z2834,(R (R Z6289 u16 16) u64 64),Z2834,Z2834⟩⟩⟩,⟨⟨⟨Z158,(R u45 Z3111 45),Z6676,Z158⟩,⟨(R Z906 u22 22),Z4082,(R Z7815 u95 95),(R Z906 u22 22)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5095 u22 22) u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2356 109),(R (R Z5677 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z318,Z3321,Z6871,Z318⟩,⟨(R Z1143 u94 94),Z4562,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1918 109),(R Z5209 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2529 49),Z5807,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3521,(R (R Z7319 u16 16) u64 64),(R u65 Z437 65)⟩,⟨Z1316,(R Z4801 u22 22),Z1316,Z1316⟩,⟨Z2060,(R Z5357 u84 84),Z2060,Z2060⟩,⟨Z2762,Z6064,Z2762,Z2762⟩⟩,⟨⟨Z603,Z3733,(R Z7511 u64 64),Z603⟩,⟨Z1440,(R (R Z4955 u22 22) u93 93),Z1440,Z1440⟩,⟨(R u43 Z2223 43),(R (R (R Z5451 u22 22) u60 60) u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2869,Z6356,Z2869,Z2869⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2874,Z6380,(R u1 Z7 1)⟩,⟨Z611,Z3758,(R Z7523 u95 95),Z611⟩,⟨(R Z1462 u124 124),Z4985,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2229 107),(R (R Z5460 u22 22) u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z165,(R u45 Z3121 45),Z6696,Z165⟩,⟨Z929,(R (R Z4128 u78 78) u84 84),(R Z7845 u64 64),Z929⟩,⟨Z1748,(R Z5117 u78 78),Z1748,Z1748⟩,⟨(R u109 Z2363 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z331,Z3327,(R Z6877 u64 64),Z331⟩,⟨(R u87 Z1175 87),(R (R Z4580 u60 60) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1939,(R (R (R Z5219 u22 22) u60 60) u124 124),Z1939,Z1939⟩,⟨(R u113 Z2550 113),Z5818,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z459,Z3547,(R Z7338 u16 16),Z459⟩,⟨Z1322,(R Z4827 u93 93),Z1322,Z1322⟩,⟨Z2065,(R (R Z5363 u84 84) u93 93),Z2065,Z2065⟩,⟨Z2770,Z6084,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2892,(R Z6448 u64 64),(R u65 Z29 65)⟩,⟨(R u30 Z679 30),Z3813,(R Z7610 u95 95),(R u30 Z679 30)⟩,⟨(R u30 Z1523 30),Z5024,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u43 Z2247 43),(R (R (R Z5507 u22 22) u60 60) u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z194,Z3196,(R Z6773 u16 16),Z194⟩,⟨Z990,Z4202,Z990,Z990⟩,⟨Z1782,(R (R Z5141 u78 78) u93 93),Z1782,Z1782⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5723 u93 93),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z359,Z3390,Z6977,Z359⟩,⟨Z1201,(R (R Z4684 u60 60) u124 124),Z1201,Z1201⟩,⟨Z1975,(R Z5262 u93 93),Z1975,Z1975⟩,⟨(R u113 Z2602 113),(R (R Z5854 u60 60) u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z485,Z3601,(R Z7383 u16 16),Z485⟩,⟨(R Z1354 u94 94),Z4864,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2087,(R Z5381 u84 84),Z2087,Z2087⟩,⟨Z2787,(R Z6168 u64 64),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2970 u60 60),Z6508,(R u65 Z62 65)⟩,⟨Z809,Z3854,Z7668,Z809⟩,⟨Z1582,(R (R Z5057 u78 78) u84 84),Z1582,Z1582⟩,⟨(R u45 Z2312 45),(R (R Z5622 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z244,Z3239,Z6801,Z244⟩,⟨Z1006,(R Z4322 u22 22),Z1006,Z1006⟩,⟨Z1858,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2495 49),(R Z5748 u93 93),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z385,Z3439,Z7200,Z385⟩,⟨Z1241,Z4745,Z1241,Z1241⟩,⟨Z2006,Z5298,Z2006,Z2006⟩,⟨(R Z2675 u124 124),Z5960,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u43 Z521 43),Z3637,(R Z7426 u95 95),(R u43 Z521 43)⟩,⟨Z1384,(R (R Z4898 u60 60) u124 124),Z1384,Z1384⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5402 u84 84),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u87 Z2820 87),(R Z6244 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u43 Z3011 43),(R Z6612 u95 95),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z3987 u84 84),(R Z7743 u95 95),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1671,(R (R Z5082 u78 78) u84 84),Z1671,Z1671⟩,⟨Z2329,(R (R Z5651 u60 60) u124 124),Z2329,Z2329⟩⟩,⟨⟨(R Z294 u78 78),Z3310,Z6844,(R Z294 u78 78)⟩,⟨Z1122,(R (R Z4504 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1884,(R (R Z5197 u84 84) u93 93),Z1884,Z1884⟩,⟨(R u113 Z2518 113),(R (R Z5786 u60 60) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z402,Z3495,(R Z7297 u16 16),Z402⟩,⟨(R Z1302 u93 93),(R Z4786 u84 84),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2049,(R (R Z5323 u22 22) u84 84),Z2049,Z2049⟩,⟨(R u113 Z2725 113),Z6020,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z579,Z3688,Z7479,Z579⟩,⟨Z1416,Z4933,Z1416,Z1416⟩,⟨Z2205,(R Z5436 u22 22),Z2205,Z2205⟩,⟨Z2846,Z6308,Z2846,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2878,Z6396,(R u1 Z14 1)⟩,⟨Z615,Z3762,(R Z7544 u95 95),Z615⟩,⟨(R u30 Z1467 30),Z5000,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2234 107),(R (R (R Z5478 u22 22) u60 60) u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z174,(R u109 Z3143 109),Z6717,Z174⟩,⟨(R Z933 u84 84),(R Z4160 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1768,(R Z5123 u78 78),Z1768,Z1768⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5701,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z335,Z3341,(R Z6917 u16 16),Z335⟩,⟨(R u87 Z1181 87),Z4600,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1953,Z5242,Z1953,Z1953⟩,⟨(R u113 Z2554 113),(R (R Z5829 u60 60) u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z466,Z3557,(R Z7347 u16 16),Z466⟩,⟨(R u30 Z1326 30),Z4836,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2069,(R (R Z5367 u84 84) u93 93),Z2069,Z2069⟩,⟨Z2774,(R Z6100 u64 64),Z2774,Z2774⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u49 Z2911 49),(R Z6462 u95 95),(R u65 Z34 65)⟩,⟨(R Z746 u16 16),Z3818,(R Z7642 u64 64),(R Z746 u16 16)⟩,⟨(R u30 Z1531 30),(R (R Z5039 u60 60) u124 124),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2270 107),(R (R Z5595 u60 60) u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3207 u94 94),Z6779,(R u1 Z206 1)⟩,⟨Z994,(R (R Z4242 u60 60) u124 124),Z994,Z994⟩,⟨(R u107 Z1815 107),(R (R Z5146 u78 78) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2479,(R Z5731 u93 93),Z2479,Z2479⟩⟩,⟨⟨Z369,Z3395,(R (R Z7015 u64 64) u95 95),Z369⟩,⟨Z1221,Z4704,Z1221,Z1221⟩,⟨Z1985,(R Z5266 u93 93),Z1985,Z1985⟩,⟨(R u113 Z2612 113),Z5858,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z499,Z3612,Z7398,Z499⟩,⟨(R Z1359 u94 94),Z4870,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2091,(R Z5385 u84 84),Z2091,Z2091⟩,⟨Z2793,Z6184,Z2793,Z2793⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2979,(R Z6532 u64 64),(R u65 Z66 65)⟩,⟨Z813,Z3873,(R Z7687 u64 64),Z813⟩,⟨Z1591,(R Z5066 u78 78),Z1591,Z1591⟩,⟨(R u109 Z2316 109),Z5630,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z262,(R Z3261 u95 95),Z6819,Z262⟩,⟨Z1010,(R (R (R Z4358 u22 22) u60 60) u124 124),Z1010,Z1010⟩,⟨Z1863,(R Z5179 u78 78),Z1863,Z1863⟩,⟨(R u113 Z2506 113),(R Z5752 u93 93),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z390,Z3455,(R Z7219 u95 95),Z390⟩,⟨(R Z1253 u84 84),(R Z4751 u78 78),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2020,Z5302,Z2020,Z2020⟩,⟨(R (R Z2680 u84 84) u124 124),Z5976,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u43 Z531 43),Z3653,(R Z7436 u95 95),(R u43 Z531 43)⟩,⟨Z1390,(R (R Z4905 u78 78) u84 84),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2827,(R (R Z6264 u16 16) u95 95),Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u107 Z3041 107),(R (R Z6628 u64 64) u95 95),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4022,Z7760,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1675 u94 94) u95 95),(R (R Z5086 u78 78) u84 84),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R u45 Z2333 45),(R Z5657 u93 93),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3314,(R Z6858 u95 95),(R Z299 u78 78)⟩,⟨Z1128,(R Z4532 u93 93),Z1128,Z1128⟩,⟨Z1888,(R Z5201 u84 84),Z1888,Z1888⟩,⟨Z2522,Z5791,Z2522,Z2522⟩⟩,⟨⟨Z406,Z3501,(R Z7305 u16 16),Z406⟩,⟨Z1307,(R Z4792 u84 84),Z1307,Z1307⟩,⟨Z2053,(R (R Z5341 u84 84) u93 93),Z2053,Z2053⟩,⟨Z2745,Z6036,Z2745,Z2745⟩⟩,⟨⟨Z589,Z3712,(R Z7488 u64 64),Z589⟩,⟨Z1424,(R (R Z4941 u84 84) u93 93),Z1424,Z1424⟩,⟨(R u43 Z2213 43),(R Z5441 u22 22),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2856,Z6328,Z2856,Z2856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2882,Z6412,(R u65 Z21 65)⟩,⟨(R u45 Z622 45),Z3769,Z7558,(R u45 Z622 45)⟩,⟨(R u30 Z1472 30),(R (R (R Z5009 u60 60) u93 93) u124 124),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u107 Z2238 107),(R Z5494 u22 22),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z182,(R u30 Z3165 30),Z6742,Z182⟩,⟨(R Z959 u23 23),(R (R (R Z4177 u60 60) u78 78) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1772,(R (R Z5127 u78 78) u93 93),Z1772,Z1772⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5707,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u87 Z343 87),Z3357,(R Z6926 u16 16),(R u87 Z343 87)⟩,⟨(R u87 Z1190 87),(R (R Z4612 u60 60) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1962,Z5248,Z1962,Z1962⟩,⟨(R u113 Z2558 113),(R (R Z5840 u60 60) u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z473,Z3578,(R (R Z7354 u16 16) u95 95),Z473⟩,⟨Z1337,Z4847,Z1337,Z1337⟩,⟨Z2079,(R (R Z5371 u84 84) u93 93),Z2079,Z2079⟩,⟨Z2778,Z6120,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u113 Z2934 113),Z6472,(R u1 Z38 1)⟩,⟨Z750,Z3829,Z7649,Z750⟩,⟨(R u30 (R Z1540 u22 22) 30),Z5045,(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u107 Z2277 107),(R Z5602 u93 93),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3211,Z6787,(R u65 Z225 65)⟩,⟨Z998,(R (R Z4272 u84 84) u93 93),Z998,Z998⟩,⟨(R u107 Z1828 107),(R Z5161 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2483,(R Z5739 u93 93),Z2483,Z2483⟩⟩,⟨⟨(R Z377 u16 16),Z3412,(R Z7176 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1225 u22 22) u23 23),(R (R Z4722 u60 60) u124 124),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z1990,Z5275,Z1990,Z1990⟩,⟨(R u113 Z2617 113),Z5862,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3616,Z7405,(R Z506 u78 78)⟩,⟨Z1363,Z4879,Z1363,Z1363⟩,⟨Z2095,(R (R (R Z5394 u60 60) u84 84) u124 124),Z2095,Z2095⟩,⟨(R Z2809 u23 23),Z6208,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2991,Z6548,(R u65 Z70 65)⟩,⟨Z823,Z3881,(R Z7709 u95 95),Z823⟩,⟨(R u30 Z1626 30),(R Z5071 u78 78),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2321 109),Z5638,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z272 u22 22),Z3293,Z6825,(R Z272 u22 22)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z4426 u93 93),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1869,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1869,Z1869⟩,⟨(R u113 Z2510 113),(R (R Z5765 u60 60) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z394,Z3463,(R Z7247 u64 64),Z394⟩,⟨Z1276,(R (R (R Z4765 u60 60) u78 78) u124 124),Z1276,Z1276⟩,⟨Z2035,(R (R Z5307 u60 60) u124 124),Z2035,Z2035⟩,⟨(R u49 Z2692 49),Z5992,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3671,(R Z7443 u64 64),(R u107 Z548 107)⟩,⟨(R Z1408 u95 95),(R Z4913 u78 78),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨Z2176,(R (R (R Z5415 u60 60) u84 84) u124 124),Z2176,Z2176⟩,⟨(R u87 Z2831 87),(R Z6280 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩,⟨⟨⟨Z141,(R Z3047 u124 124),Z6660,Z141⟩,⟨Z898,Z4046,(R (R Z7807 u64 64) u95 95),Z898⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5091 u22 22) u78 78) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2337 45),(R Z5662 u93 93),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z307,Z3318,(R Z6868 u64 64),Z307⟩,⟨Z1137,(R (R (R Z4544 u60 60) u93 93) u124 124),Z1137,Z1137⟩,⟨(R u45 Z1904 45),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2526 49),Z5803,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3510,(R Z7310 u16 16),(R u1 Z423 1)⟩,⟨(R u30 Z1313 30),(R (R (R Z4796 u60 60) u84 84) u124 124),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2057,(R (R (R Z5349 u60 60) u84 84) u124 124),Z2057,Z2057⟩,⟨(R Z2757 u22 22),Z6052,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z597,Z3719,Z7496,Z597⟩,⟨Z1434,(R Z4950 u84 84),Z1434,Z1434⟩,⟨(R u43 Z2218 43),(R Z5446 u22 22),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2866 u64 64),Z6344,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2888,Z6432,(R u65 Z25 65)⟩,⟨(R u109 Z659 109),Z3795,Z7583,(R u109 Z659 109)⟩,⟨Z1477,Z5014,Z1477,Z1477⟩,⟨Z2242,(R Z5502 u22 22),Z2242,Z2242⟩⟩,⟨⟨(R Z190 u84 84),Z3185,(R Z6764 u16 16),(R Z190 u84 84)⟩,⟨(R u87 Z980 87),(R Z4184 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1778,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1778,Z1778⟩,⟨Z2446,(R (R (R Z5714 u60 60) u93 93) u124 124),Z2446,Z2446⟩⟩,⟨⟨Z353,Z3376,Z6954,Z353⟩,⟨(R u87 Z1197 87),Z4648,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1966,Z5256,Z1966,Z1966⟩,⟨(R u49 Z2579 49),(R (R Z5847 u60 60) u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z478,Z3585,(R (R Z7371 u16 16) u95 95),Z478⟩,⟨Z1347,(R (R (R Z4856 u60 60) u93 93) u124 124),Z1347,Z1347⟩,⟨Z2083,(R Z5375 u84 84),Z2083,Z2083⟩,⟨Z2782,Z6148,Z2782,Z2782⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2952,Z6488,(R u1 Z42 1)⟩,⟨(R Z774 u95 95),Z3843,(R Z7663 u95 95),(R Z774 u95 95)⟩,⟨Z1575,Z5053,Z1575,Z1575⟩,⟨(R u45 Z2306 45),Z5612,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3235 u64 64),Z6794,(R u65 Z232 65)⟩,⟨Z1002,(R (R (R Z4302 u60 60) u84 84) u124 124),Z1002,Z1002⟩,⟨Z1841,(R Z5166 u78 78),Z1841,Z1841⟩,⟨(R u49 Z2490 49),(R (R (R Z5744 u60 60) u93 93) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z381,Z3432,(R Z7185 u16 16),Z381⟩,⟨(R u87 Z1231 87),Z4732,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z1994,Z5285,Z1994,Z1994⟩,⟨(R Z2650 u60 60),(R (R Z5869 u60 60) u124 124),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z511 u78 78),Z3620,Z7412,(R Z511 u78 78)⟩,⟨Z1374,Z4888,Z1374,Z1374⟩,⟨Z2099,(R Z5398 u84 84),Z2099,Z2099⟩,⟨Z2816,Z6228,Z2816,Z2816⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z2995 u124 124),Z6564,(R u1 Z89 1)⟩,⟨(R Z827 u78 78),Z3885,(R Z7722 u64 64),(R Z827 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5077 u78 78) u84 84) u93 93),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2325 109),Z5645,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z285,Z3300,Z6834,Z285⟩,⟨(R Z1068 u23 23),(R Z4470 u93 93),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1877,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1877,Z1877⟩,⟨(R u113 Z2514 113),(R (R Z5776 u60 60) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z398,Z3488,Z7276,Z398⟩,⟨Z1283,(R Z4773 u93 93),Z1283,Z1283⟩,⟨Z2044,Z5312,Z2044,Z2044⟩,⟨(R u113 Z2714 113),Z6007,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3682,(R Z7452 u64 64),(R u107 Z557 107)⟩,⟨(R Z1412 u95 95),(R Z4920 u78 78),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨Z2201,(R (R Z5432 u22 22) u93 93),Z2201,Z2201⟩,⟨Z2840,(R (R Z6292 u16 16) u64 64),Z2840,Z2840⟩⟩⟩,⟨⟨⟨Z159,(R u45 Z3113 45),Z6680,Z159⟩,⟨Z907,Z4104,Z7818,Z907⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5097 u22 22) u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2357 109),(R (R Z5684 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z323 u23 23),Z3322,Z6872,(R Z323 u23 23)⟩,⟨Z1144,Z4568,Z1144,Z1144⟩,⟨(R u109 Z1924 109),(R Z5210 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2530 49),(R (R Z5808 u60 60) u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3522,(R Z7332 u16 16),(R u65 Z440 65)⟩,⟨(R u30 Z1318 30),(R (R Z4802 u22 22) u93 93),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2061,(R Z5358 u84 84),Z2061,Z2061⟩,⟨Z2763,(R Z6070 u95 95),Z2763,Z2763⟩⟩,⟨⟨Z605,Z3735,Z7512,Z605⟩,⟨Z1442,(R Z4960 u22 22),Z1442,Z1442⟩,⟨(R u43 Z2224 43),(R Z5453 u22 22),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2870,Z6360,Z2870,Z2870⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39858 ok39858)
