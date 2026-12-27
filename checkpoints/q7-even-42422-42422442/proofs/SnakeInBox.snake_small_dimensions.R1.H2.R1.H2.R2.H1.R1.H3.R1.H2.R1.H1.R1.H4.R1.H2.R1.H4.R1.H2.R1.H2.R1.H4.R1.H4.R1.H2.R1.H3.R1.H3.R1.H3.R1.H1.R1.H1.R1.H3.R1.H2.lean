import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s36182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 765702099425329164) (lf 57349)) (node (lf 59927477723149) (lf 10201727028) (lf 1062957271447273520) (lf 59927477723149)) (node (lf 61028331806735) (lf 1080963976731164726) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735787) (lf 139646433427508) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 110512261243017) (lf 10940039320) (lf 140753863868428) (lf 110512261243017)) (node (lf 133053122240674) (lf 1080963975791640630) (lf 1153051260938453072) (lf 133053122240674)) (node (lf 9003002017000365523092) (lf 819747494782468136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867061) (lf 954875284074168396) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 1080971124227833896) (lf 1153012775078117412) (lf 1237015)) (node (lf 16913006781) (lf 954857689203769388) (lf 16913006781) (lf 16913006781)) (node (lf 843843) (lf 1135001672419278892) (lf 843843) (lf 843843)) (node (lf 9445872513900345131196) (lf 950352989795991572) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127005338443943) (lf 107214598504502) (lf 7010609516003201613862) (lf 127005338443943)) (node (lf 57729796874309) (lf 1144026465739718732) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 1135002771930955822) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227943) (lf 140753327874156) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3457393) (lf 93461709930508) (lf 1597587)) (node (lf 61026184060971) (lf 10604380218) (lf 7674692309255023198258) (lf 61026184060971)) (node (lf 8191291231262545068174) (lf 116561118740564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855513644349823500462) (lf 1144019870683217974) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5167751181) (lf 116561320018004) (lf 6936714443421567451156) (lf 5167751181)) (node (lf 1499191) (lf 12886081656) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 927833887450021928) (lf 2023635) (lf 2023635)) (node (lf 8121147447) (lf 7600977402648716738632) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563877013) (lf 1080971124496269356) (lf 1098968476816900132) (lf 14563877013)) (node (lf 140200551833775) (lf 100065759117364) (lf 140200551833775) (lf 140200551833775)) (node (lf 1597603) (lf 1135001672419328044) (lf 1597603) (lf 1597603)) (node (lf 141304358887615) (lf 140751649669156) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 26940786647049) (lf 138551552344122) (lf 936842186350526506) (lf 26940786647049)) (node (lf 128107668906181) (lf 774711505488019496) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 9298113871936450363438) (lf 16040960235) (lf 16040960235)) (node (lf 3522869) (lf 8560027915313891016712) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 127550328537100) (lf 13221798021)) (node (lf 91277957943850287122137102) (lf 1144006673993547816) (lf 8781505966376422457404) (lf 91277957943850287122137102)) (node (lf 114912858317001) (lf 113260301844558) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510795824) (lf 1135007169977974838) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 96217938911367) (lf 10940039226) (lf 846758097833033748) (lf 96217938911367)) (node (lf 105015642841239) (lf 138548129792120) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368537) (lf 8855355982071061905448) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 9371900865823608832078) (lf 2056315) (lf 2056315))) (node (node (lf 999886538786652302) (lf 1135002774548742190) (lf 8707718976887310499876) (lf 999886538786652302)) (node (lf 1663171) (lf 954863186761908278) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 9298086849239174463532) (lf 16443613413) (lf 16443613413)) (node (lf 141304291885248) (lf 1062965521945559082) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 25841543503883) (lf 12885884963) (lf 9002857878166480322602) (lf 25841543503883)) (node (lf 13893214411) (lf 819749700785061932) (lf 13893214411) (lf 13893214411)) (node (lf 68726792233005) (lf 112155286782004) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260741) (lf 1044909887320358920) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40134925950981) (lf 100066498052150) (lf 140750105313292) (lf 40134925950981)) (node (lf 26941189365801) (lf 95667176276014) (lf 1153051259596275772) (lf 26941189365801)) (node (lf 1745107) (lf 864785697729773608) (lf 1745107) (lf 1745107)) (node (lf 1153054011597586640) (lf 113257751363642) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3422724115) (lf 774711505823563816) (lf 9002866873271107174420) (lf 3422724115)) (node (lf 94905178124558541550665770) (lf 138549069545596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2056395) (lf 6715398563727063498796) (lf 2056395) (lf 2056395)) (node (lf 141304224768245) (lf 1044957718224109576) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 88255274378863047984037892) (lf 10939727924) (lf 8707628905994274553894) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 113262583808078) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 1080959575597154350) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 140751649783858) (lf 3326221) (lf 3326221))) (node (node (lf 59926672416811) (lf 1135020368882270286) (lf 846774590507466800) (lf 59926672416811)) (node (lf 12249124497688531386380) (lf 10603675700) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104127590573) (lf 1080973869248479284) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424597) (lf 738668406630367244) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 855774093314916364) (lf 1138821)) (node (lf 130304812884139) (lf 109961364504648) (lf 1071971067906097200) (lf 130304812884139)) (node (lf 12322920481182758551566) (lf 12886196282) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507192058063) (lf 954863182198292534) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7379454317793767399558) (lf 95668451606574) (lf 1153014972625010702) (lf 7379454317793767399558)) (node (lf 33538661834773) (lf 12886081594) (lf 1153052362060709992) (lf 33538661834773)) (node (lf 680007) (lf 954855485616848936) (lf 680007) (lf 680007)) (node (lf 68727329169461) (lf 954876383585796174) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671562903) (lf 1144021519011135528) (lf 7010528450110397169700) (lf 10671562903)) (node (lf 34638576148527) (lf 1144008873553674284) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990885) (lf 7822239236948668891180) (lf 1990885) (lf 1990885)) (node (lf 9445872510601273245884) (lf 1004393987374891044) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6715398561535624495238) (lf 13087801402) (lf 1153025969352065062) (lf 6715398561535624495238)) (node (lf 99135754527527676485877828) (lf 1135020365996589134) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388457) (lf 927847088032170030) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195179) (lf 140753864646772) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 882798990016725004) (lf 1409359877)) (node (lf 34637904994319) (lf 10604380280) (lf 1153024870645727282) (lf 34637904994319)) (node (lf 1712209) (lf 139650862923902) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 7822338321638029361206) (lf 1974385) (lf 1974385))) (node (node (lf 9961593105863866925062) (lf 138551552573564) (lf 1153011674492731412) (lf 9961593105863866925062)) (node (lf 11437512784544503578662) (lf 1080973871396290632) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023623) (lf 1134999473396072488) (lf 2023623) (lf 2023623)) (node (lf 17114783987) (lf 8855392028460266979400) (lf 17114783987) (lf 17114783987))) (node (node (lf 483355) (lf 1135014320024813612) (lf 8560090981101837107236) (lf 483355)) (node (lf 1144019871287656622) (lf 112160387203124) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7047258181) (lf 927847087897952300) (lf 7047258181) (lf 7047258181)) (node (lf 140204310388927) (lf 1044957720237375526) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11342766245) (lf 109964048269379) (lf 140748897255466) (lf 11342766245)) (node (lf 128107668906121) (lf 92369580408872) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846282987) (lf 1144009971320422446) (lf 16846282987) (lf 16846282987)) (node (lf 3506487) (lf 747672308155727880) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 17180262412) (lf 2617319431)) (node (lf 105015105904783) (lf 94567664140332) (lf 8707746011679214305340) (lf 105015105904783)) (node (lf 114912858284177) (lf 1135023664934125652) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107217) (lf 113262583201850) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7600770206283894702214) (lf 12886196291) (lf 140747420860436) (lf 7600770206283894702214)) (node (lf 12282306713) (lf 94568604434476) (lf 12282306713) (lf 12282306713)) (node (lf 1007691) (lf 9371873823335123632168) (lf 1007691) (lf 1007691)) (node (lf 8255266875) (lf 9372026969911710318676) (lf 8255266875) (lf 8255266875))) (node (node (lf 8191210140077751713934) (lf 100066497314868) (lf 1153035864822644772) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 1144014371111813174) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1080958476622889004) (lf 16443547813) (lf 16443547813)) (node (lf 3252619) (lf 140752455024682) (lf 3252619) (lf 3252619))) (node (node (lf 90068884532266470469812234) (lf 139650862964862) (lf 9002866885365735079978) (lf 90068884532266470469812234)) (node (lf 13893197963) (lf 1080958479173025836) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091627) (lf 8053538868) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424585) (lf 6936777487219280986120) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1188989886728839172) (lf 12886081571) (lf 140750239547404) (lf 1188989886728839172)) (node (lf 1369121227842879528) (lf 12886081588) (lf 9002947961154144174142) (lf 1369121227842879528)) (node (lf 1744981) (lf 8855211866882985787432) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 1144030862041055290) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 92369915904040) (lf 1153049057888632852) (lf 12013723795)) (node (lf 1548349) (lf 92369177706536) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 783720901215895596) (lf 14832804045) (lf 14832804045)) (node (lf 139105067245757) (lf 122606552645644) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 774711505958748292) (lf 139648916504628) (lf 855775192826642470) (lf 774711505958748292)) (node (lf 6912811079) (lf 138551351246972) (lf 6912811079) (lf 6912811079)) (node (lf 9076870068535266164902) (lf 819750793585803310) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293455) (lf 936852082156765244) (lf 3293455) (lf 3293455))) (node (node (lf 33538124898317) (lf 1135023667417153620) (lf 140749434142768) (lf 33538124898317)) (node (lf 130305886871749) (lf 113260301500468) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167084) (lf 112158239719476) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3490135) (lf 140747017928716) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 1098968476816801804) (lf 1138823)) (node (lf 129753983303844) (lf 131951597060208) (lf 1071986461069115440) (lf 129753983303844)) (node (lf 131405666967751) (lf 116558836432954) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191861423) (lf 1144014369366425654) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 2885804043) (lf 107214598766646) (lf 8707709957593427836942) (lf 2885804043)) (node (lf 64324987412501) (lf 9664659514) (lf 64324987412501) (lf 64324987412501)) (node (lf 974871) (lf 1144006672784982056) (lf 974871) (lf 974871)) (node (lf 1135041812513980628) (lf 1080980471687282772) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12282159251) (lf 878301994438541356) (lf 1153014974101405732) (lf 12282159251)) (node (lf 1432179320012849198) (lf 105564794454062) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1990887) (lf 9371765739143089799212) (lf 1990887) (lf 1990887)) (node (lf 1720444884832075838) (lf 950357388916310052) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 8486322024707295297670) (lf 113262784528442) (lf 1153049059096592422) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 1135023664531472468) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461608) (lf 1135012670891589678) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3178801) (lf 74770012012552) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 1071950177184858124) (lf 4630618117)) (node (lf 25841409253391) (lf 92368640835624) (lf 1153025970157371442) (lf 25841409253391)) (node (lf 5436465225) (lf 1080973872335814728) (lf 5436465225) (lf 5436465225)) (node (lf 62129856913489) (lf 927841586850152502) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87420906365063) (lf 94568940027948) (lf 1153012774004375572) (lf 87420906365063)) (node (lf 12282388647) (lf 1080977169931173966) (lf 12282388647) (lf 12282388647)) (node (lf 1777753) (lf 927847087629516840) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 9372081006510169096264) (lf 16577781943) (lf 16577781943))) (node (node (lf 172045) (lf 95668450836526) (lf 7231970443788607258660) (lf 172045)) (node (lf 1144019320927797406) (lf 10201530420) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7315693605) (lf 1135012670757371948) (lf 7315693605) (lf 7315693605)) (node (lf 9445881518900173848766) (lf 116009885630506) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 128104447402121) (lf 113262583898190) (lf 9002812842170206535722) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 927833892818894888) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 927841584031383604) (lf 15772246187) (lf 15772246187)) (node (lf 3506491) (lf 1153012773199069192) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 10939990160) (lf 1098976173398310924) (lf 11208302727)) (node (lf 131404458746023) (lf 1080958478233501740) (lf 8781587031169715273788) (lf 131404458746023)) (node (lf 132505178579089) (lf 1144046257351671920) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419347177) (lf 138551351017530) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7600842271574514024582) (lf 113262785183822) (lf 9002812830075578630164) (lf 7600842271574514024582)) (node (lf 12215189656) (lf 10604445754) (lf 12215189656) (lf 12215189656)) (node (lf 1810643) (lf 9371900844932887904296) (lf 1810643) (lf 1810643)) (node (lf 17114816755) (lf 1135039055815180400) (lf 17114816755) (lf 17114816755))) (node (node (lf 417827) (lf 12886237236) (lf 9003074047650059616292) (lf 417827)) (node (lf 125908377215173) (lf 113259898847290) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 9372080991117006307372) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 122608297689136) (lf 3178761) (lf 3178761))) (node (node (lf 1053937981860438178) (lf 1135017070347386952) (lf 1153035865225297962) (lf 1053937981860438178)) (node (lf 59928820162635) (lf 95668115243054) (lf 59928820162635) (lf 59928820162635)) (node (lf 130307900154029) (lf 112163071557684) (lf 130307900154029) (lf 130307900154029)) (node (lf 3359055) (lf 1153024867827154952) (lf 3359055) (lf 3359055)))) (node (node (node (lf 84122371432581) (lf 112163273441356) (lf 1071971067906097164) (lf 84122371432581)) (node (lf 1369155862660497448) (lf 116557896908852) (lf 1153052359242137662) (lf 1369155862660497448)) (node (lf 12544308436063486623764) (lf 783718697629237288) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9224480056519836713138) (lf 139646433427514) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704425491) (lf 92369915953192) (lf 1153055654958497812) (lf 5704425491)) (node (lf 4094124077) (lf 1144006674530418728) (lf 4094124077) (lf 4094124077)) (node (lf 1827023) (lf 94561892728876) (lf 1827023) (lf 1827023)) (node (lf 141304224653533) (lf 116011093688332) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1026915284114751620) (lf 107215270101046) (lf 1071947978161651750) (lf 1026915284114751620)) (node (lf 13893181639) (lf 109961364308040) (lf 13893181639) (lf 13893181639)) (node (lf 62129454227529) (lf 8855256906177794457646) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522845) (lf 140751649865788) (lf 3522845) (lf 3522845))) (node (node (lf 26941055082509) (lf 1144046259834699888) (lf 1062952873400696880) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 138549069316148) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007367613317292) (lf 1135020364117164084) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3539291) (lf 81367081844748) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 846767993437601804) (lf 1204363)) (node (lf 1433647) (lf 92369581113384) (lf 140753461166128) (lf 1433647)) (node (lf 113813078204559) (lf 139648580960314) (lf 113813078204559) (lf 113813078204559)) (node (lf 131407143362735) (lf 954868686333313078) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 11476885643) (lf 109964250251336) (lf 6125057704176870785044) (lf 11476885643)) (node (lf 64324987297813) (lf 112163072114764) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777863) (lf 9297978760649094119464) (lf 1777863) (lf 1777863)) (node (lf 1135041812513980628) (lf 131954281218160) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6715326495144419672198) (lf 107215270019116) (lf 936838887815643172) (lf 6715326495144419672198)) (node (lf 106115691307167) (lf 1080959578282000430) (lf 106115691307167) (lf 106115691307167)) (node (lf 1925315) (lf 927836086473277484) (lf 1925315) (lf 1925315)) (node (lf 141304358985967) (lf 1044951123033391140) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 57727112241189) (lf 131954482479162) (lf 801734195516145706) (lf 57727112241189)) (node (lf 114912455614601) (lf 1144046256949018736) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992018976014504) (lf 9371864819434403758126) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3375413) (lf 140746615259144) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074084997) (lf 3375485) (lf 103358119936012) (lf 11074084997)) (node (lf 61026049810447) (lf 900812294115098664) (lf 1153051258925187122) (lf 61026049810447)) (node (lf 62127843418185) (lf 112160790216780) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695729) (lf 9371900852629469298742) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 113810124972175) (lf 10603749428) (lf 7010528441314304147476) (lf 113810124972175)) (node (lf 12819292311) (lf 1144030863249358932) (lf 12819292311) (lf 12819292311)) (node (lf 729161) (lf 1144019869743693864) (lf 729161) (lf 729161)) (node (lf 1693419988264583256) (lf 9371900864724097204300) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1279055281267048460) (lf 954858789453594670) (lf 8781496945983028166692) (lf 1279055281267048460)) (node (lf 140750441922748) (lf 105565331324982) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906709733) (lf 8855337969871575646252) (lf 15906709733) (lf 15906709733)) (node (lf 141304358904001) (lf 950363986388828202) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15637749897) (lf 131954281152547) (lf 7674692304856976687146) (lf 15637749897)) (node (lf 5302231115) (lf 1134999475678314536) (lf 5302231115) (lf 5302231115)) (node (lf 62129722662989) (lf 1135007169977434164) (lf 62129722662989) (lf 62129722662989)) (node (lf 3547567) (lf 8707628889501600137224) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 94568939913260) (lf 1044938474622779404) (lf 11208417415)) (node (lf 1071961176664260774) (lf 95667175718958) (lf 8781695117560772362300) (lf 1071961176664260774)) (node (lf 1080978823360118928) (lf 6420241649148895789096) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1153054011731837160) (lf 1080973869248479290) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 114358941237384) (lf 13087522936) (lf 9002857866071852417044) (lf 114358941237384)) (node (lf 33539064487979) (lf 113260302106702) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056415) (lf 1134999473396580392) (lf 2056415) (lf 2056415)) (node (lf 1711436586065756220) (lf 1004393985495842824) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1466531) (lf 116553870237748) (lf 765703199339659302) (lf 1466531)) (node (lf 125908377182341) (lf 138548666662970) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577798375) (lf 900815587817979950) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 17181597744) (lf 3326217) (lf 3326217))) (node (node (lf 1417261) (lf 1135019269370642508) (lf 9003074050948594499626) (lf 1417261)) (node (lf 59928820162573) (lf 954858789118050350) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091597) (lf 12885884980) (lf 139104396091597) (lf 139104396091597)) (node (lf 3490127) (lf 1153051256106614792) (lf 3490127) (lf 3490127)))) (node (node (node (lf 110512261111941) (lf 138549405024380) (lf 1071986461069115404) (lf 110512261111941)) (node (lf 32439150206995) (lf 139647641436212) (lf 1153051260133146692) (lf 32439150206995)) (node (lf 9003002018649834406084) (lf 7600842277067709333544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306159669) (lf 1080973874617516104) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 83572884127876) (lf 900827139132686376) (lf 7674593222366639472676) (lf 83572884127876)) (node (lf 8389107765) (lf 94568201011244) (lf 8389107765) (lf 8389107765)) (node (lf 23623041104) (lf 927836086473228332) (lf 23623041104) (lf 23623041104)) (node (lf 139104664527037) (lf 17181597708) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88859811120685952419553314) (lf 954870335600754742) (lf 8560090982201348735014) (lf 88859811120685952419553314)) (node (lf 13893165191) (lf 954875281389813836) (lf 13893165191) (lf 13893165191)) (node (lf 66527500509225) (lf 105564793684014) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309861) (lf 140752455188542) (lf 3309861) (lf 3309861))) (node (node (lf 59926672416781) (lf 10604445840) (lf 1062953972912341040) (lf 59926672416781)) (node (lf 1062970472097464516) (lf 900819991636017206) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856700463) (lf 1144030862041055284) (lf 62129856700463) (lf 62129856700463)) (node (lf 3440993) (lf 1044916484389896204) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 90163174998028) (lf 90117)) (node (lf 90673421238059478307651596) (lf 100065759854646) (lf 140750642249776) (lf 90673421238059478307651596)) (node (lf 61028197556239) (lf 100066162311222) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192090831) (lf 1144052852273938484) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6198790635083801870468) (lf 13087522968) (lf 666610813397794830) (lf 6198790635083801870468)) (node (lf 1089971177395601554) (lf 100065222787126) (lf 1153052360450097232) (lf 1089971177395601554)) (node (lf 729171) (lf 92362869473320) (lf 729171) (lf 729171)) (node (lf 66528306045013) (lf 1080976073640771660) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3691175955) (lf 92369916461096) (lf 765702099828031524) (lf 3691175955)) (node (lf 138551351550124) (lf 1080958478770372652) (lf 138551351550124) (lf 138551351550124)) (node (lf 106994141370981130044981282) (lf 1144008871808237612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345000124) (lf 140751649538068) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127005875314855) (lf 1135007172595253302) (lf 8707709970787567370278) (lf 127005875314855)) (node (lf 44535120437257) (lf 954876380901441614) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 1144009971319914542) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309863) (lf 140753461993582) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 801734195516096524) (lf 7158066364012550996100)) (node (lf 34637904994343) (lf 12886196368) (lf 8707709977384637136946) (lf 34637904994343)) (node (lf 8781650092566125297806) (lf 131954281529456) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762365821102) (lf 7822320307239519846454) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 9887797121270128132100) (lf 131954482806896) (lf 8560027921910960783380) (lf 9887797121270128132100)) (node (lf 34638307680295) (lf 138551351181436) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728663) (lf 954855485616898088) (lf 1728663) (lf 1728663)) (node (lf 8523800691) (lf 8855355999663247949896) (lf 8523800691) (lf 8523800691))) (node (node (lf 14563877001) (lf 94568939716652) (lf 140748494602276) (lf 14563877001)) (node (lf 140200551833759) (lf 10201022516) (lf 140200551833759) (lf 140200551833759)) (node (lf 8929278100447367282850) (lf 1144008871808286764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204578889967) (lf 140752454975524) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 57727649128485) (lf 139651063988282) (lf 1044928579018031146) (lf 57727649128485)) (node (lf 128106595131529) (lf 783718704742776872) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 9371900848231422787630) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 8781388844198808289288) (lf 3359031) (lf 3359031)))) (node (node (node (lf 882795696851320965) (lf 3539325) (lf 129749620228108) (lf 882795696851320965)) (node (lf 105015105904807) (lf 783720902826508332) (lf 9002866895261339729980) (lf 105015105904807)) (node (lf 132505178595533) (lf 1135020366399242318) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488242360368) (lf 9372080996614564446262) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 113810124955783) (lf 13087522874) (lf 855765297221992468) (lf 113810124955783)) (node (lf 9076653868811560468630) (lf 139647641436280) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564270233) (lf 918826691014000680) (lf 14564270233) (lf 14564270233)) (node (lf 8523849851) (lf 1135020364117508174) (lf 8523849851) (lf 8523849851))) (node (node (lf 999903581552459926) (lf 1135014320159031342) (lf 8781505953182282924068) (lf 999903581552459926)) (node (lf 1613893) (lf 1080963976328511542) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 8855392013067104190508) (lf 15906676933) (lf 15906676933)) (node (lf 141304291786944) (lf 1071972721200316458) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 32438747488267) (lf 12886237304) (lf 1153024870108856362) (lf 32438747488267)) (node (lf 15772262603) (lf 94568603664428) (lf 15772262603) (lf 15772262603)) (node (lf 110016824881924623630630956) (lf 113254932627508) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3293509) (lf 1062924286098276360) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188972292462395396) (lf 107214598701110) (lf 882809985133166604) (lf 1188972292462395396)) (node (lf 62125695688749) (lf 1144009972528431150) (lf 1153052359107919932) (lf 62125695688749)) (node (lf 1728707) (lf 7379472340983537303592) (lf 1728707) (lf 1728707)) (node (lf 1990771) (lf 1080980466318344250) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 878296496611885096) (lf 1153025968144105492) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 139648581173374) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1663131) (lf 783720897055146028) (lf 1663131) (lf 1663131)) (node (lf 141304224768237) (lf 140751649439752) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88255274414891845003001860) (lf 13087211572) (lf 1153014974235623462) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 116561118691412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 95665565106222) (lf 16040911015) (lf 16040911015)) (node (lf 3162383) (lf 140752455090226) (lf 3162383) (lf 3162383))) (node (node (lf 33538124898341) (lf 1144027568137027662) (lf 855781789896425520) (lf 33538124898341)) (node (lf 12249124497688531337228) (lf 12886196276) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 130307497500845) (lf 109959216431156) (lf 130307497500845) (lf 130307497500845)) (node (lf 3490133) (lf 78068546912268) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3228009) (lf 936838887815544844) (lf 1204357)) (node (lf 130304812884133) (lf 112160387760204) (lf 140751447654448) (lf 130304812884133)) (node (lf 12322920481182758518798) (lf 109961766567994) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507192058031) (lf 1080963973643714614) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7379454317793767399556) (lf 107214061895726) (lf 1062927584633159694) (lf 7379454317793767399556)) (node (lf 64325524299827) (lf 113259361976378) (lf 1153055660595642472) (lf 64325524299827)) (node (lf 974931) (lf 1080956277062271016) (lf 974931) (lf 974931)) (node (lf 112434676543674628493180980) (lf 1080977173152399438) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10268893319) (lf 94568939159596) (lf 7674611236765148987428) (lf 10268893319)) (node (lf 69823216705591) (lf 95667712589870) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876163) (lf 8855256905078282829868) (lf 1876163) (lf 1876163)) (node (lf 2089087) (lf 950352990869733412) (lf 2089087) (lf 2089087))) (node (node (lf 8486322024707362447522) (lf 109962102112314) (lf 8560226090190170095654) (lf 8486322024707362447522)) (node (lf 99135164195684672269221896) (lf 1144027565251346510) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108474212521) (lf 954868685796442158) (lf 128108474212521) (lf 128108474212521)) (node (lf 3375405) (lf 140753864745076) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 936842186350477324) (lf 2483101701)) (node (lf 61027123601455) (lf 138549069480060) (lf 7674701316454277955634) (lf 61027123601455)) (node (lf 44535523156041) (lf 918844285750181960) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946281) (lf 918834387595395126) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87420906365067) (lf 139648916717694) (lf 6567788569145960087572) (lf 87420906365067)) (node (lf 11437512784544503578646) (lf 109960827437128) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1630359) (lf 1144006672785031208) (lf 1630359) (lf 1630359)) (node (lf 16577880247) (lf 954873080219074632) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579283) (lf 95668450787374) (lf 8707664933691781955620) (lf 10671579283)) (node (lf 1144019871287656606) (lf 113259898847284) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7047258149) (lf 954868685662224428) (lf 7047258149) (lf 7047258149)) (node (lf 9445881521099734106334) (lf 140748629106726) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 92919941079177) (lf 109964250579016) (lf 6936777505910978658346) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 105564391850024) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 9372080992216517935150) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 7010510420318724866056) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 3441023) (lf 846774590507466764) (lf 2617368583)) (node (lf 131404458746027) (lf 105564660170796) (lf 1153029269363392572) (lf 131404458746027)) (node (lf 132505178595473) (lf 1144030864188883028) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363561) (lf 116561118134330) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7600842263877932630150) (lf 13087801502) (lf 6936777493816350752788) (lf 7600842263877932630150)) (node (lf 12953395353) (lf 95668116062254) (lf 12953395353) (lf 12953395353)) (node (lf 1007643) (lf 8855392010868080934952) (lf 1007643) (lf 1007643)) (node (lf 17114833147) (lf 1135023662652391508) (lf 17114833147) (lf 17114833147))) (node (node (lf 303139) (lf 107214597963828) (lf 8781695104366632828964) (lf 303139)) (node (lf 97926681115943859833552900) (lf 12886147130) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 9372026947921477763116) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 116011093688368) (lf 3293443) (lf 3293443))) (node (node (lf 96218878664843) (lf 139651064529022) (lf 1153025969620500522) (lf 96218878664843)) (node (lf 15772246155) (lf 94568604172332) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873101) (lf 138546787074100) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391821) (lf 1153019370268934152) (lf 3391821) (lf 3391821)))) (node (node (node (lf 84122371432583) (lf 12886237328) (lf 1062957271447273484) (lf 84122371432583)) (node (lf 11216124826914795126824) (lf 109960827043892) (lf 1153049060707205182) (lf 11216124826914795126824)) (node (lf 64327135043605) (lf 774711502937882664) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 131949449314362) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 107213658423336) (lf 8781713109969049321492) (lf 12013756563)) (node (lf 33539064504365) (lf 92369177755688) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353237) (lf 9297942734051098345516) (lf 16980353237) (lf 16980353237)) (node (lf 139105067180221) (lf 116009885581324) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1026915284316102818) (lf 100066497347638) (lf 936839987327270950) (lf 1026915284316102818)) (node (lf 4899528711) (lf 139650862874750) (lf 4899528711) (lf 4899528711)) (node (lf 1908841) (lf 864791195690647598) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 1062965523153518652) (lf 3375389) (lf 3375389))) (node (node (lf 59927477723179) (lf 1144030866671910996) (lf 882808885621522480) (lf 59927477723179)) (node (lf 130306155323589) (lf 116558836432948) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855504637150434525356) (lf 1135019264605519924) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3359067) (lf 738671705165299724) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 140748494503948) (lf 1204359)) (node (lf 129754989961386) (lf 10201727096) (lf 1099008059235991600) (lf 129754989961386)) (node (lf 114912858267791) (lf 131951999451194) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773485263) (lf 900825490804768822) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10403045515) (lf 10939990074) (lf 9002857862773317533710) (lf 10403045515)) (node (lf 33538661720085) (lf 138548129792058) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419557378146326) (lf 819747495050919976) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 138554908754148) (lf 116561118429268) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10671546503) (lf 94568939208748) (lf 801730896981262372) (lf 10671546503)) (node (lf 106115691372719) (lf 900815593186852910) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892547) (lf 105564659466284) (lf 1892547) (lf 1892547)) (node (lf 1720444884563640382) (lf 950362886474530852) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1384489) (lf 116559171977274) (lf 1153051258119880742) (lf 1384489)) (node (lf 128106595147973) (lf 1144030863786229844) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855486620552901755048) (lf 1144019870146347054) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211569) (lf 846751500762972168) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 1098971775351734284) (lf 2483200005)) (node (lf 61026049810471) (lf 819747500822282280) (lf 1153029268692303922) (lf 61026049810471)) (node (lf 62127843434569) (lf 109961766961224) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913457) (lf 8855392018564662329398) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 96216999387271) (lf 107214061944878) (lf 765693303735009300) (lf 96216999387271)) (node (lf 12282388631) (lf 1135020365459718222) (lf 12282388631) (lf 12282388631)) (node (lf 729173) (lf 954868685393788968) (lf 729173) (lf 729173)) (node (lf 1144050111280365750) (lf 8855365009061525962828) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 499733) (lf 107214061125678) (lf 7674692301558441803812) (lf 499733)) (node (lf 12953575613) (lf 138548666662964) (lf 12953575613) (lf 12953575613)) (node (lf 7852564549) (lf 1144019870012129324) (lf 7852564549) (lf 7852564549)) (node (lf 9408965512754617893054) (lf 950357389318963242) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11342749833) (lf 113262785462350) (lf 1153019372550635562) (lf 11342749833)) (node (lf 8560262142083443769480) (lf 954855490583167016) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9224444023324234301610) (lf 954863182198259764) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522875) (lf 765686706665242632) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355786375) (lf 13087473808) (lf 140749434142732) (lf 13355786375)) (node (lf 131403384938639) (lf 94567664648236) (lf 9002947960054632546364) (lf 131403384938639)) (node (lf 132505178546321) (lf 138549069316216) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057856721) (lf 139650862661690) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114908697059465) (lf 116561320067156) (lf 1153019371074240532) (lf 114908697059465)) (node (lf 12886278296) (lf 12886196376) (lf 12886278296) (lf 12886278296)) (node (lf 1810635) (lf 1080956277599633448) (lf 1810635) (lf 1810635)) (node (lf 17114816747) (lf 1144052852273938552) (lf 17114816747) (lf 17114816747))) (node (node (lf 1351843) (lf 13087801396) (lf 1153051257985663012) (lf 1351843)) (node (lf 117111478853765) (lf 116558433779770) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 819750793317351470) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 127558314950704) (lf 3211529) (lf 3211529))) (node (node (lf 8633859947400709554314) (lf 1144024269602144328) (lf 8707908131370195288106) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 819750800296689710) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091621) (lf 113262583201844) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408207) (lf 8781505937789120135176) (lf 3408207) (lf 3408207)))) (node (node (node (lf 92918464454789) (lf 131954482741360) (lf 140751447654412) (lf 92918464454789)) (node (lf 1369155862660481064) (lf 131951059927092) (lf 1153055657777070142) (lf 1369155862660481064)) (node (lf 119311307415701) (lf 6715398561528040243240) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 918844288031883336) (lf 2007157) (lf 2007157))) (node (node (lf 5704687637) (lf 107213658472488) (lf 747687701318516772) (lf 5704687637)) (node (lf 68723570860077) (lf 783720903363379244) (lf 68723570860077) (lf 68723570860077)) (node (lf 2089183) (lf 105564659417132) (lf 2089183) (lf 2089183)) (node (lf 141304224653501) (lf 122608163454988) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1368103) (lf 927841589735833654) (lf 140748628820006) (lf 1368103)) (node (lf 15503794375) (lf 1135017067461705800) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642313) (lf 819750797746552878) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178789) (lf 140752455172156) (lf 3178789) (lf 3178789))) (node (node (lf 59926672416805) (lf 138551552344184) (lf 1071960072789655600) (lf 59926672416805)) (node (lf 990906280989769924) (lf 139648580960308) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1957999) (lf 1080980466318344244) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 801722100888010764) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335435) (lf 3162479) (lf 1044926379994693644) (lf 1335435)) (node (lf 26941189349415) (lf 95668115996718) (lf 140753863868464) (lf 26941189349415)) (node (lf 131405532717199) (lf 109964048973896) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773255855) (lf 1080969475899916342) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 13624500363) (lf 112163273506892) (lf 6272631656766815633428) (lf 13624500363)) (node (lf 11363464594523139899412) (lf 113262583742542) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 2023641) (lf 9371765736944066543656) (lf 2023641) (lf 2023641)) (node (lf 138554908639444) (lf 1144046259633373296) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 10268893333) (lf 918841537910636588) (lf 1044925280483147812) (lf 10268893333)) (node (lf 140200686117039) (lf 95667713146926) (lf 140200686117039) (lf 140200686117039)) (node (lf 1925283) (lf 954857684640153644) (lf 1925283) (lf 1925283)) (node (lf 141304358985919) (lf 1044957720103157796) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 26940786663433) (lf 10939727930) (lf 846770192460939306) (lf 26940786663433)) (node (lf 128106595147913) (lf 138548666663032) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 927837188803641390) (lf 7449976939) (lf 7449976939)) (node (lf 3391797) (lf 6125057697579801018376) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 104457765781516) (lf 13221568645)) (node (lf 34637770711055) (lf 1080956279210246184) (lf 1153052358436831282) (lf 34637770711055)) (node (lf 7583965261) (lf 1135019266887614540) (lf 7583965261) (lf 7583965261)) (node (lf 62129722499121) (lf 1080963974181027894) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113811198713999) (lf 13087522868) (lf 8707628896098669903892) (lf 113811198713999)) (node (lf 16577454263) (lf 131951059992688) (lf 16577454263) (lf 16577454263)) (node (lf 991321) (lf 7822320299542938452008) (lf 991321) (lf 991321)) (node (lf 13872496543863466164312) (lf 8855392031758801862734) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 87421577519247) (lf 1080971124630487086) (lf 9002857874867945439268) (lf 87421577519247)) (node (lf 565315) (lf 900819991233364022) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 900814491527741484) (lf 16443580645) (lf 16443580645)) (node (lf 141304224686273) (lf 950367284923760682) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1044928033423917192) (lf 131954281570416) (lf 8560136020396645777450) (lf 1044928033423917192)) (node (lf 7181279307) (lf 1144006674933071912) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930637) (lf 1144014369366392884) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178821) (lf 8781415865796572561416) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 107214061830190) (lf 1062952873400696844) (lf 13356032135)) (node (lf 1071952929991475342) (lf 819750799357165614) (lf 9003056046445689634876) (lf 1071952929991475342)) (node (lf 1080978823360086160) (lf 774711498374479912) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1085498367919587536) (lf 954875276826345530) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13959831694) (lf 138549405139068) (lf 1153024868632461332) (lf 13959831694)) (node (lf 34638576115755) (lf 116558836990036) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728715) (lf 1144006672785539112) (lf 1728715) (lf 1728715)) (node (lf 1711436586065690684) (lf 950352988990685192) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1351717) (lf 116561319460916) (lf 6567806593440074252326) (lf 1351717)) (node (lf 8412670172896167502018) (lf 139648178307130) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 918829986595897390) (lf 15638257863) (lf 15638257863)) (node (lf 3195149) (lf 17181696048) (lf 3195149) (lf 3195149))) (node (node (lf 26941055131685) (lf 1144026468625399884) (lf 1153051258388316202) (lf 26941055131685)) (node (lf 59928551661581) (lf 95668115800110) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 138551351017524) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211601) (lf 1153052355618258952) (lf 3211601) (lf 3211601)))) (node (node (node (lf 92919001391241) (lf 138551552508028) (lf 1099008059235991564) (lf 92919001391241)) (node (lf 32439284424723) (lf 100065222279222) (lf 8707908152260916215888) (lf 32439284424723)) (node (lf 8117540287063797563540) (lf 8855220874082240544808) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 64329148440629) (lf 109964048662600) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 116558434312338) (lf 927833893154439208) (lf 8560036937906308562980) (lf 116558434312338)) (node (lf 8389107757) (lf 105564660236332) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 954857684640104492) (lf 843877) (lf 843877)) (node (lf 139104664395965) (lf 17181696012) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88859811084653856798556166) (lf 1080963977066709046) (lf 8707664934791293583398) (lf 88859811084653856798556166)) (node (lf 15503777927) (lf 1080976070956417100) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205487820872) (lf 918829986595946542) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326245) (lf 140752455237700) (lf 3326245) (lf 3326245))) (node (node (lf 33538124849165) (lf 92369178460200) (lf 1071961172301299760) (lf 33538124849165)) (node (lf 1062970472298815684) (lf 918834390145531958) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 69826438324303) (lf 131949449314356) (lf 69826438324303) (lf 69826438324303)) (node (lf 3473761) (lf 1062930883167813644) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 801730896981164044) (lf 77978150488493595035746308)) (node (lf 103915460059301) (lf 10201727034) (lf 1044949469739221040) (lf 103915460059301)) (node (lf 12322920481182758551622) (lf 1135007172259708982) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507192090799) (lf 105565330554934) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7379454313395251101828) (lf 94568939978796) (lf 738668407435853838) (lf 7379454313395251101828)) (node (lf 133052920774802) (lf 1135007171320184886) (lf 1153055658985029712) (lf 133052920774802)) (node (lf 729159) (lf 105564390981672) (lf 729159) (lf 729159)) (node (lf 66528306044981) (lf 112163071918156) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3691175943) (lf 107213658980392) (lf 6567806592340562624548) (lf 3691175943)) (node (lf 16912982188) (lf 94568201519148) (lf 16912982188) (lf 16912982188)) (node (lf 1892581) (lf 819749694074175532) (lf 1892581) (lf 1892581)) (node (lf 9445872513899808129212) (lf 140752454844436) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100617059360903) (lf 1135014320695902262) (lf 1153024869840420902) (lf 100617059360903)) (node (lf 57729259970569) (lf 1080977170468044878) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 900825490267897902) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326247) (lf 140753462091886) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 3506545) (lf 846770192460890124) (lf 1089541)) (node (lf 26941189316623) (lf 116558836924500) (lf 8781496953679609561138) (lf 26941189316623)) (node (lf 8781650092566125265038) (lf 12886196344) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762097385646) (lf 8855337975369133785142) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1171471) (lf 13087473784) (lf 8781388850795878055956) (lf 1171471)) (node (lf 34638307680279) (lf 139650862809214) (lf 34638307680279) (lf 34638307680279)) (node (lf 1827015) (lf 1080956277062320168) (lf 1827015) (lf 1827015)) (node (lf 8523800679) (lf 7822347338732888768584) (lf 8523800679) (lf 8523800679))) (node (node (lf 972861642219094152) (lf 107213927415852) (lf 6936777502612443775012) (lf 972861642219094152)) (node (lf 140200551768223) (lf 12886147124) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876069) (lf 900825490133680172) (lf 1876069) (lf 1876069)) (node (lf 140204578889919) (lf 950352991003951142) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 57727112224777) (lf 109964048269347) (lf 1062942977795948586) (lf 57727112224777)) (node (lf 128107668971721) (lf 92369580359720) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726091) (lf 1080959576134516782) (lf 15906726091) (lf 15906726091)) (node (lf 3408183) (lf 1153011673687425032) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3359103) (lf 130849266073612) (lf 1105927)) (node (lf 96218744414351) (lf 94567664091180) (lf 1153025970828460092) (lf 96218744414351)) (node (lf 114912858316945) (lf 1080980469405581396) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192107241) (lf 109964048269370) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 113811198828687) (lf 12886196259) (lf 1062930883168043028) (lf 113811198828687)) (node (lf 12953510057) (lf 1144052853481914492) (lf 12953510057) (lf 12953510057)) (node (lf 119311240331416) (lf 8855364989270316662824) (lf 119311240331416) (lf 119311240331416)) (node (lf 8389615675) (lf 1080980466855444564) (lf 8389615675) (lf 8389615675))) (node (node (lf 999903581552459918) (lf 1144009973803499566) (lf 1153025969217847332) (lf 999903581552459918)) (node (lf 46734412161093) (lf 100065759658038) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 954857687056285740) (lf 15906676901) (lf 15906676901)) (node (lf 141304157569216) (lf 1098994318964588586) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 58827831894059) (lf 13087801464) (lf 8707718980185845383210) (lf 58827831894059)) (node (lf 13758980235) (lf 105564660285484) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 116553870164020) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3342661) (lf 1071931485487235080) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205152082650513412) (lf 10939924538) (lf 1071961172301299724) (lf 9740205152082650513412)) (node (lf 62125695688745) (lf 100065222246452) (lf 1153055657642852412) (lf 62125695688745)) (node (lf 1990867) (lf 7600833269868454576168) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 116556286296122) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 783718705078321192) (lf 7674728321559367811092) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 774711505085366312) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056347) (lf 864786797509853228) (lf 2056347) (lf 2056347)) (node (lf 141304224768189) (lf 140752454746120) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 88255274414894044026257412) (lf 138549404860468) (lf 801731996492890150) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 131954281480304) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1135002771930906670) (lf 16577781927) (lf 16577781927)) (node (lf 3244303) (lf 855787288863948860) (lf 3244303) (lf 3244303))) (node (node (lf 24741897609229) (lf 1080980471888609364) (lf 1062947375842476080) (lf 24741897609229)) (node (lf 114912724082885) (lf 109961766567988) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 1135017065582231604) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539285) (lf 801718802353078284) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1044925280483049484) (lf 1335429)) (node (lf 103365704237220) (lf 113259899387982) (lf 1062977062656868400) (lf 103365704237220)) (node (lf 12322920480632667160590) (lf 112160789856314) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 140203907735759) (lf 100063611666486) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1006739467) (lf 10939990068) (lf 6936777490517815869454) (lf 1006739467)) (node (lf 29140480991253) (lf 116557896908858) (lf 1153052362329145452) (lf 29140480991253)) (node (lf 974919) (lf 92367030222888) (lf 974919) (lf 974919)) (node (lf 139104664576213) (lf 113262583545934) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282175639) (lf 107213926858796) (lf 8707628904894762926116) (lf 12282175639)) (node (lf 69823216705583) (lf 819750799894036526) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876131) (lf 819749698234925100) (lf 1876131) (lf 1876131)) (node (lf 1720444884832141422) (lf 116009482977316) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 8486285992611741450374) (lf 109964249595962) (lf 8781695105466144456742) (lf 8486285992611741450374)) (node (lf 99135754527527676485877768) (lf 1080980469002928212) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 1080969475363045422) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506477) (lf 747672307484426248) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 1044928579017981964) (lf 4630585349)) (node (lf 61026184060943) (lf 139648581107838) (lf 8707718984583891894322) (lf 61026184060943)) (node (lf 5436465229) (lf 927851485004939336) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946257) (lf 7822347328837284118582) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 96216999387275) (lf 139651064201342) (lf 6936723450620822208532) (lf 96216999387275)) (node (lf 11437512784544503480342) (lf 927853683088670796) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023575) (lf 900825489865244712) (lf 2023575) (lf 2023575)) (node (lf 17114783975) (lf 9298113886230101524552) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579275) (lf 107214061076526) (lf 9002812838871671652388) (lf 10671579275)) (node (lf 1144019871287591070) (lf 116558433779764) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7852630117) (lf 1080969475228827692) (lf 7852630117) (lf 7852630117)) (node (lf 9445881521099733975230) (lf 140751649685542) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128104447402149) (lf 112163072270412) (lf 7010564482205951082538) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 900812295054622760) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943787) (lf 100059450884148) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 8560036922513145774088) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3473791) (lf 855781789896425484) (lf 9597689991)) (node (lf 131403384971407) (lf 900814493138354220) (lf 8560226102284798001212) (lf 131403384971407)) (node (lf 132505178579145) (lf 131951999516784) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 131954281152570) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7600842271574581174410) (lf 109964250300488) (lf 7010564470111323176980) (lf 7600842271574581174410)) (node (lf 12886393000) (lf 10604445748) (lf 12886393000) (lf 12886393000)) (node (lf 1558312546783019034) (lf 954855488033030184) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 16980599027) (lf 1144030862041350228) (lf 16980599027) (lf 16980599027))) (node (node (lf 319523) (lf 10939220020) (lf 9003056033251550101540) (lf 319523)) (node (lf 117111747322053) (lf 109961363914810) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041038983332) (lf 1135001672419835948) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3350935) (lf 122608163455024) (lf 3350935) (lf 3350935))) (node (node (lf 129204361732267) (lf 1080973874818842696) (lf 8707746001783609655338) (lf 129204361732267)) (node (lf 8634004080183119200394) (lf 1135001674701570092) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127639757) (lf 139646432919604) (lf 139104127639757) (lf 139104127639757)) (node (lf 3457357) (lf 8560136001704948105224) (lf 3457357) (lf 3457357)))) (node (node (node (lf 92918464454791) (lf 12886081603) (lf 140750642249740) (lf 92918464454791)) (node (lf 11216124826914795126824) (lf 112159850332212) (lf 1153051259730493502) (lf 11216124826914795126824)) (node (lf 12544308436063486623812) (lf 9297933724652820332584) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577880243) (lf 1135039055815114810) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 819747502097350696) (lf 9003074038853966594068) (lf 7748434236364146507923)) (node (lf 4094124085) (lf 954855490180513832) (lf 4094124085) (lf 4094124085)) (node (lf 16980353229) (lf 9371729710346070769708) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719085) (lf 14160363532) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412490009117514285188) (lf 107214597996598) (lf 1044926379994775590) (lf 8412490009117514285188)) (node (lf 6912860231) (lf 954873082366558280) (lf 6912860231) (lf 6912860231)) (node (lf 66528037642343) (lf 7527091332868290822190) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 1062972120223285308) (lf 3391773) (lf 3391773))) (node (node (lf 59926403964941) (lf 131954482544752) (lf 936852081955274800) (lf 59926403964941)) (node (lf 130306960662733) (lf 131951999451188) (lf 130306960662733) (lf 130306960662733)) (node (lf 9298240007368015970476) (lf 954876376337989684) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3391835) (lf 747678904554258444) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 765703198936973324) (lf 1335431)) (node (lf 1062952877763674276) (lf 138548666826876) (lf 140753326932016) (lf 1062952877763674276)) (node (lf 131405666967695) (lf 10604183610) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773485231) (lf 918839889314283574) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11476787339) (lf 13087473722) (lf 1153024868229808142) (lf 11476787339)) (node (lf 64325524299813) (lf 139647641436218) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777875) (lf 7822239234749645635624) (lf 1777875) (lf 1777875)) (node (lf 138554908754132) (lf 1135023667215827028) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 12282224791) (lf 107213926907948) (lf 846766893926055972) (lf 12282224791)) (node (lf 106115691372703) (lf 927837190951125038) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892515) (lf 900814488306401324) (lf 1892515) (lf 1892515)) (node (lf 14093884496544902529086) (lf 1004406082002976804) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 26940786663461) (lf 116561319460922) (lf 1153052357631524902) (lf 26940786663461)) (node (lf 110514274869385) (lf 131951596863600) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 900815591039369262) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3244337) (lf 1044909887320064008) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 140748897206284) (lf 4630814725)) (node (lf 34637770743823) (lf 92368640884776) (lf 1153035865762168882) (lf 34637770743823)) (node (lf 7583965263) (lf 1135017067864358984) (lf 7583965263) (lf 7583965263)) (node (lf 62129856716849) (lf 954863184614424630) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 113809185431687) (lf 10603626531) (lf 6567806583544469602324) (lf 113809185431687)) (node (lf 16577388723) (lf 116557897203796) (lf 16577388723) (lf 16577388723)) (node (lf 5973385289) (lf 1080969474960392232) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543863466164312) (lf 954875279242330188) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 499725) (lf 105564794544174) (lf 8560136017098110894116) (lf 499725)) (node (lf 17248559295) (lf 139648178307124) (lf 17248559295) (lf 17248559295)) (node (lf 7852564517) (lf 7527172396562072010796) (lf 7852564517) (lf 7852564517)) (node (lf 141304359002353) (lf 846770194004541482) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15637749925) (lf 116561118781524) (lf 7010609518202224869418) (lf 15637749925)) (node (lf 8560262142083443753096) (lf 1080956280149770280) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941613) (lf 1080963973643681844) (lf 1941613) (lf 1941613)) (node (lf 3277119) (lf 6936741458422261956616) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11208351879) (lf 13087522960) (lf 882808885621522444) (lf 11208351879)) (node (lf 131404458745999) (lf 1135001673762045996) (lf 1153035866433257532) (lf 131404458745999)) (node (lf 1080978823360118984) (lf 139648580960376) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419347153) (lf 927851479636181050) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9731948680) (lf 131954482856048) (lf 8560136008302017871892) (lf 9731948680)) (node (lf 34638710399027) (lf 109961767223368) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056413) (lf 9298239969427482083368) (lf 2056413) (lf 2056413)) (node (lf 2072701) (lf 950349690455752712) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 113262784528436) (lf 1153052357497307172) (lf 1368227)) (node (lf 125908377247941) (lf 131951596798010) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 95661404356654) (lf 7449927719) (lf 7449927719)) (node (lf 3227913) (lf 129756532932656) (lf 3227913) (lf 3227913))) (node (node (lf 1053936882281627786) (lf 1080976073842098252) (lf 8781695107665167712298) (lf 1053936882281627786)) (node (lf 59928820162629) (lf 95668115292206) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823949) (lf 116561118134324) (lf 132507057823949) (lf 132507057823949)) (node (lf 3440975) (lf 1153025967338799112) (lf 3440975) (lf 3440975)))) (node (node (node (lf 110510650499205) (lf 10939924600) (lf 1062977062656868364) (lf 110510650499205)) (node (lf 1466419) (lf 9664659508) (lf 1153035866970128452) (lf 1466419)) (node (lf 134704738771093) (lf 783718698031890472) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727597867123) (lf 927851487286640712) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117108257235091) (lf 105564391890984) (lf 6567788577942053109796) (lf 117108257235091)) (node (lf 8389107771) (lf 94568200962092) (lf 8389107771) (lf 8389107771)) (node (lf 1826975) (lf 900814488306352172) (lf 1826975) (lf 1826975)) (node (lf 141304224522429) (lf 129756532932620) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 30239724216359) (lf 927848737836482614) (lf 6936777503711955402790) (lf 30239724216359)) (node (lf 13490512007) (lf 1144024266716463176) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642281) (lf 9297978763947629002798) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 1044957721847988286) (lf 3195173) (lf 3195173))) (node (node (lf 33538393350157) (lf 139651063988344) (lf 1098981670956531760) (lf 33538393350157)) (node (lf 1062963875027697860) (lf 100066161803318) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826572574799) (lf 116556286296116) (lf 69826572574799) (lf 69826572574799)) (node (lf 3375457) (lf 846758097832804364) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 1062940778772611084) (lf 1597579)) (node (lf 34637904994347) (lf 10604380212) (lf 7010609522600271380530) (lf 34637904994347)) (node (lf 131405532684431) (lf 112163072229452) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017742) (lf 105565331062838) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 909820593553129611) (lf 113262785134670) (lf 738671705970737172) (lf 909820593553129611)) (node (lf 11363716799950764785684) (lf 116561118625876) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1777815) (lf 900812289283145768) (lf 1777815) (lf 1777815)) (node (lf 2023543) (lf 138551351017592) (lf 2023543) (lf 2023543))) (node (node (lf 10268893321) (lf 954857689941966892) (lf 1062939679261065252) (lf 10268893321)) (node (lf 140200686117023) (lf 1135002773810544686) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990851) (lf 1080958476085575724) (lf 1990851) (lf 1990851)) (node (lf 141304358953199) (lf 1062972118612672548) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 57727649128487) (lf 13087211578) (lf 855777391849898026) (lf 57727649128487)) (node (lf 128107132035269) (lf 139648178307192) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 8855392014166615818286) (lf 7315742763) (lf 7315742763)) (node (lf 3424565) (lf 738665108900970504) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 107756703318028) (lf 11074183301)) (node (lf 61026049777679) (lf 92368641392680) (lf 1153055656971763762) (lf 61026049777679)) (node (lf 7583965257) (lf 1144026466142371916) (lf 7583965257) (lf 7583965257)) (node (lf 62129454063665) (lf 9298239977124063477814) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 96217938911371) (lf 100066498166838) (lf 9002776801278559600660) (lf 96217938911371)) (node (lf 12282290327) (lf 1135039057157390448) (lf 12282290327) (lf 12282290327)) (node (lf 8120901705) (lf 8855337967672552390696) (lf 8120901705) (lf 8120901705)) (node (lf 1693419988264484952) (lf 954876378753957966) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 105014032031895) (lf 95668451344430) (lf 1153024869706203172) (lf 105014032031895)) (node (lf 1614019) (lf 918834389742878774) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 9298059827641410191404) (lf 15638241477) (lf 15638241477)) (node (lf 141304291885296) (lf 950373881993625642) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1400875) (lf 131954281152579) (lf 8707709972986590625834) (lf 1400875)) (node (lf 5167996939) (lf 783720903766032428) (lf 5167996939) (lf 5167996939)) (node (lf 68727060930605) (lf 12885377076) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195205) (lf 846751500763267080) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7305658333200028598407) (lf 10939924532) (lf 1071960072789655564) (lf 7305658333200028598407)) (node (lf 1071961176664260750) (lf 95667175768110) (lf 1153049060572987452) (lf 1071961176664260750)) (node (lf 1080978823225868432) (lf 6715389554328785485864) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1153054011731837136) (lf 954876376337989690) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114358941237384) (lf 138551552622716) (lf 8707718968091217477652) (lf 114358941237384)) (node (lf 67624193450027) (lf 131951999778928) (lf 67624193450027) (lf 67624193450027)) (node (lf 2056403) (lf 9372080988917983051816) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347516) (lf 122604673695752) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 29140078370853) (lf 131952334995508) (lf 7010528451209908797478) (lf 29140078370853)) (node (lf 7822338331541218279556) (lf 109964048924744) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 927837185984856110) (lf 15638257831) (lf 15638257831)) (node (lf 3244301) (lf 950362887414054962) (lf 3244301) (lf 3244301))) (node (node (lf 33538393350187) (lf 954876383787122766) (lf 9003083058147849257002) (lf 33538393350187)) (node (lf 12249124497688531386436) (lf 1135002774213197870) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507057627309) (lf 139650862661684) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375445) (lf 1153055654153191432) (lf 3375445) (lf 3375445)))) (node (node (node (lf 110511187435657) (lf 139648916652158) (lf 140753326931980) (lf 110511187435657)) (node (lf 133602945163411) (lf 105565331259446) (lf 8781695128555888640080) (lf 133602945163411)) (node (lf 9003002018649834406036) (lf 783718702192640040) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727597867109) (lf 1144024269400817736) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 116558232961156) (lf 927848736896958504) (lf 8781397866791225835556) (lf 116558232961156)) (node (lf 139101174472877) (lf 918828892184739884) (lf 139101174472877) (lf 139101174472877)) (node (lf 876645) (lf 1080958476085526572) (lf 876645) (lf 876645)) (node (lf 139104127525053) (lf 950352989393338382) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88859811120685952352403462) (lf 1080971125167358006) (lf 9002812839971183280166) (lf 88859811120685952352403462)) (node (lf 8486430125394151096454) (lf 112160387563596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487820840) (lf 954858784151781422) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162407) (lf 140752455336016) (lf 3162407) (lf 3162407))) (node (node (lf 59927477723173) (lf 94568201715756) (lf 1098982770468175920) (lf 59927477723173)) (node (lf 1695823) (lf 927841589400289334) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 1135039055815114804) (lf 69826438094895) (lf 69826438094895)) (node (lf 3490145) (lf 140747420631052) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 1106053) (lf 3309923) (lf 846766893925957644) (lf 1106053)) (node (lf 130303739125925) (lf 12886147216) (lf 1062963868517138480) (lf 130303739125925)) (node (lf 12322785372643846045710) (lf 1144014371514466358) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 140203907735783) (lf 927841584031416374) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7379454317793297612932) (lf 107213927677996) (lf 6567806580245934718990) (lf 7379454317793297612932)) (node (lf 33538661834789) (lf 1144014370574942262) (lf 1153051262549065832) (lf 33538661834789)) (node (lf 974937) (lf 900812289283096616) (lf 974937) (lf 974937)) (node (lf 66528305913909) (lf 1144026468424073292) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10268893331) (lf 1134999476013858856) (lf 6936741473815424745508) (lf 10268893331)) (node (lf 1564735) (lf 1135001674298916908) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 864791195556429868) (lf 1925349) (lf 1925349)) (node (lf 9335178535360133824700) (lf 950350791846445092) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 127005875364007) (lf 12886237242) (lf 8560145025396877279270) (lf 127005875364007)) (node (lf 57729796874249) (lf 113259899191374) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388489) (lf 918839888777412654) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162411) (lf 140753863868499) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3277173) (lf 855777391849848844) (lf 872488965)) (node (lf 61026184060967) (lf 131951999713392) (lf 9002857882564526833714) (lf 61026184060967)) (node (lf 8781650092016033906830) (lf 138551351296124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372022478413690945710) (lf 900819989085880374) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1215997189164187654) (lf 138549405089916) (lf 9002749779680795328532) (lf 1215997189164187654)) (node (lf 11437260579116744491030) (lf 918844284810657864) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826967) (lf 92367030272040) (lf 1826967) (lf 1826967)) (node (lf 8523800631) (lf 8855365006862502707272) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 1135001675037114412) (lf 7010564478907416199204) (lf 1269787)) (node (lf 864796144030826654) (lf 109961363914804) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7315726437) (lf 918839888643194924) (lf 7315726437) (lf 7315726437)) (node (lf 140204578824383) (lf 122606686961702) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727649128457) (lf 109964049014856) (lf 1098971775351783466) (lf 57727649128457)) (node (lf 128107132035209) (lf 819747501761806376) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 1135002771931463726) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 6272640657369000624136) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 134148203610124) (lf 1006706695)) (node (lf 131403384971431) (lf 819749699845537836) (lf 7674728343549600366652) (lf 131403384971431)) (node (lf 132505178595529) (lf 116558836727892) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363565) (lf 112163071557690) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6420178585566483398790) (lf 12886237342) (lf 1098959680723877908) (lf 6420178585566483398790)) (node (lf 12953510041) (lf 92369581178920) (lf 12953510041) (lf 12953510041)) (node (lf 1007699) (lf 927833890268758056) (lf 1007699) (lf 1007699)) (node (lf 8523833403) (lf 9298239993616737894484) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552427150) (lf 1144021519413788718) (lf 8560226089090658467876) (lf 999903581552427150)) (node (lf 97926681079912863791333380) (lf 1135007171857055798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 9298113870836938735660) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 140751649718314) (lf 3227907) (lf 3227907))) (node (node (lf 90068884478223274941366282) (lf 138551552901244) (lf 8781505956480817807402) (lf 90068884478223274941366282)) (node (lf 15772278987) (lf 954857689606422572) (lf 15772278987) (lf 15772278987)) (node (lf 110016824868412175078228012) (lf 131948912001076) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3408201) (lf 140746615554056) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1188989886728839174) (lf 13087408186) (lf 1098982770468175884) (lf 1188989886728839174)) (node (lf 62125695672361) (lf 9664151604) (lf 7674728344649111994430) (lf 62125695672361)) (node (lf 1728659) (lf 7822194198753371848744) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 1135023662652096570) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 878297596123529256) (lf 1153029266679037972) (lf 12013707411)) (node (lf 94905178115550791936065562) (lf 783718704340123688) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956932425629850) (lf 8855220876281263800364) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139105067245805) (lf 116009482878988) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 125905692565637) (lf 138551552344116) (lf 846767993437683750) (lf 125905692565637)) (node (lf 5302198343) (lf 12886147192) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 1144009971319865390) (lf 15503777959) (lf 15503777959)) (node (lf 3260687) (lf 1004407183125233724) (lf 3260687) (lf 3260687))) (node (node (lf 59926403964965) (lf 116561319755860) (lf 1098976173398310960) (lf 59926403964965)) (node (lf 130306155323595) (lf 112160789856308) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368016167116) (lf 954875276826345524) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3359063) (lf 855761998686830604) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1062939679260966924) (lf 1597573)) (node (lf 1062952877763674276) (lf 116558434271316) (lf 140753058463792) (lf 1062952877763674276)) (node (lf 131405666967755) (lf 113260301500474) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735727) (lf 1135007169977466934) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2885787659) (lf 13087473716) (lf 7674692289463813898254) (lf 2885787659)) (node (lf 64324987412517) (lf 131951059927098) (lf 1153055660864077932) (lf 64324987412517)) (node (lf 581655) (lf 1134999473396023336) (lf 581655) (lf 581655)) (node (lf 139104664461525) (lf 1144027567935701070) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671546515) (lf 819749701120606252) (lf 9002776810074652622884) (lf 10671546515)) (node (lf 69823216672815) (lf 95667712639022) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925351) (lf 9297978762848117375020) (lf 1925351) (lf 1925351)) (node (lf 1720444884832141374) (lf 122606552743972) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 8486322021408760414342) (lf 113260637044794) (lf 9003056034351061729318) (lf 8486322021408760414342)) (node (lf 99135754527527676485861384) (lf 116558434074708) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992019110461640) (lf 105564794191918) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457327) (lf 765686706262343688) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 1062942977795899404) (lf 2483134469)) (node (lf 34637770743847) (lf 774711504548495400) (lf 9002866889763781591090) (lf 34637770743847)) (node (lf 62127843434573) (lf 954873082769211464) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946225) (lf 8855364996966898057270) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113809185431691) (lf 92369916772392) (lf 8560036929110215540756) (lf 113809185431691)) (node (lf 12819292339) (lf 1080976070419546188) (lf 12819292339) (lf 12819292339)) (node (lf 9076798002143725928598) (lf 918839888374759464) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783927) (lf 1135017065582624840) (lf 17114783927) (lf 17114783927))) (node (node (lf 86871821664394) (lf 819750800632234030) (lf 1153019372147982372) (lf 86871821664394)) (node (lf 9371810785588483047582) (lf 131951596798004) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315693637) (lf 105564659974188) (lf 7315693637) (lf 7315693637)) (node (lf 9445881521099197104318) (lf 140752454991910) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15637749927) (lf 112163273834572) (lf 8707664936990316838954) (lf 15637749927)) (node (lf 8560226109437932765320) (lf 918826693564137512) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846250155) (lf 105565330522164) (lf 16846250155) (lf 16846250155)) (node (lf 3440955) (lf 8781397851398063046664) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 1062947375842476044) (lf 10134560903)) (node (lf 105015105872015) (lf 954857688666898476) (lf 8707800054874742849596) (lf 105015105872015)) (node (lf 114912724066449) (lf 1135039058096914544) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419363537) (lf 12885884986) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7600842271574581174406) (lf 112163273556044) (lf 8707664924895688933396) (lf 7600842271574581174406)) (node (lf 12886392984) (lf 100066162573366) (lf 12886392984) (lf 12886392984)) (node (lf 1827037) (lf 9298113868637915480104) (lf 1827037) (lf 1827037)) (node (lf 16980599019) (lf 9372081013107238862932) (lf 16980599019) (lf 16980599019))) (node (node (lf 352291) (lf 13086703668) (lf 1153049058962374692) (lf 352291)) (node (lf 112713432342661) (lf 112160387203130) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 1144008871808794668) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 116011227922480) (lf 3514795) (lf 3514795))) (node (node (lf 783720904639398026) (lf 109964249989192) (lf 1153029268155433002) (lf 783720904639398026)) (node (lf 1679437) (lf 1144008873956327468) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 109964048269364) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490125) (lf 8707709954294892953608) (lf 3490125) (lf 3490125)))) (node (node (node (lf 110511187370119) (lf 13087801488) (lf 1062963868517138444) (lf 110511187370119)) (node (lf 1369155862660497452) (lf 113259361976372) (lf 9003083069142965534782) (lf 1369155862660497452)) (node (lf 12544182333624451366932) (lf 9371720700947792756776) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16846315699) (lf 138546787582010) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 878301994170105896) (lf 1153051256911921172) (lf 1220629)) (node (lf 68723570860085) (lf 92369178263592) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553297895628) (lf 819749693805723692) (lf 138553297895628) (lf 138553297895628)) (node (lf 141304224719037) (lf 14965669900) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1026913085091496068) (lf 105565331415094) (lf 1062940778772693030) (lf 1026913085091496068)) (node (lf 5302181895) (lf 1080973871933161544) (lf 5302181895) (lf 5302181895)) (node (lf 66527500755017) (lf 7822239238048180518958) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473693) (lf 1098994320172548156) (lf 3473693) (lf 3473693))) (node (node (lf 33538393350181) (lf 1135039060579942512) (lf 1044938474622779440) (lf 33538393350181)) (node (lf 130306960629957) (lf 10604183604) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 113257751363636) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3490139) (lf 765693303332175884) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 91262686642188) (lf 1597575)) (node (lf 129754989961380) (lf 139648178454654) (lf 1099009158747635760) (lf 129754989961380)) (node (lf 131405532717255) (lf 138549069316154) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773452463) (lf 927847088569040950) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13624270987) (lf 13087801496) (lf 1153029266276384782) (lf 13624270987)) (node (lf 64325524299797) (lf 109964048859208) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827033) (lf 819747499211669544) (lf 1827033) (lf 1827033)) (node (lf 134706416615636) (lf 1144030866470584404) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12282159239) (lf 105564660326444) (lf 855774093315014692) (lf 12282159239)) (node (lf 140200686117047) (lf 954858788715397166) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990891) (lf 918828887084318764) (lf 1990891) (lf 1990891)) (node (lf 141304358985975) (lf 1004407181514620964) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 22542605918217) (lf 131952334995514) (lf 1153055656166457382) (lf 22542605918217)) (node (lf 128107132035271) (lf 1135039057694261360) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992019110232232) (lf 918829989548884014) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3309873) (lf 1062924286097981448) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 97859890708492) (lf 10000343173)) (node (lf 61027123585067) (lf 105564391735336) (lf 1153049059901898802) (lf 61027123585067)) (node (lf 5436448841) (lf 954875281792467020) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695761) (lf 9298113876334496874550) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96217938927759) (lf 10940039220) (lf 6936741465019331723284) (lf 96217938927759)) (node (lf 12819292327) (lf 1135023663994601556) (lf 12819292327) (lf 12819292327)) (node (lf 8120901717) (lf 105564391538728) (lf 8120901717) (lf 8120901717)) (node (lf 1693419988264583272) (lf 9298113888429124780108) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 4093812749) (lf 107215270035502) (lf 8707709969688055742500) (lf 4093812749)) (node (lf 17248559293) (lf 100065759150134) (lf 17248559293) (lf 17248559293)) (node (lf 6778560549) (lf 7822320301741961707564) (lf 6778560549) (lf 6778560549)) (node (lf 141304359002305) (lf 950362886877184042) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 128104447385737) (lf 116561320345684) (lf 7231970447087142141994) (lf 128104447385737)) (node (lf 1663051) (lf 92369580916776) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 100063611633716) (lf 62129722712141) (lf 62129722712141)) (node (lf 3350935) (lf 7010528434717234380808) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 107213659177000) (lf 936852081955274764) (lf 13355835527)) (node (lf 855780147877691534) (lf 1144008873016803372) (lf 8707908141265799938108) (lf 855780147877691534)) (node (lf 941365585509941392) (lf 1144052854421438588) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303419314385) (lf 954873077803057210) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114358941237384) (lf 10940039288) (lf 8707709960891962720276) (lf 114358941237384)) (node (lf 34638710399019) (lf 112160790478924) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810587) (lf 9372026945722454507560) (lf 1810587) (lf 1810587)) (node (lf 1711436586065756268) (lf 1004392885984198664) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1400995) (lf 116553870114851) (lf 1153055656032239652) (lf 1400995)) (node (lf 117111747289221) (lf 10201530426) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 105564793634862) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 129757338239024) (lf 3293449) (lf 3293449))) (node (node (lf 1053937981793255562) (lf 112163273244748) (lf 1153049059365027882) (lf 1053937981793255562)) (node (lf 44535388872717) (lf 105564794503214) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823917) (lf 131954281152564) (lf 132507057823917) (lf 132507057823917)) (node (lf 3457359) (lf 8781695088973470040072) (lf 3457359) (lf 3457359)))) (node (node (node (lf 110511187370117) (lf 13087408248) (lf 140753058463756) (lf 110511187370117)) (node (lf 32439284441139) (lf 138548129792052) (lf 1153049061109858372) (lf 32439284441139)) (node (lf 134704470204565) (lf 864786797241417768) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306159701) (lf 954873085050912840) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 117108257235077) (lf 107215269986344) (lf 7010510435711887654948) (lf 117108257235077)) (node (lf 4094074925) (lf 819749700382408748) (lf 4094074925) (lf 4094074925)) (node (lf 729169) (lf 918828887084269612) (lf 729169) (lf 729169)) (node (lf 139104664527069) (lf 17180549132) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88858040197222780681601030) (lf 954863187500105782) (lf 7010564480006927826982) (lf 88858040197222780681601030)) (node (lf 15503843527) (lf 927853683625541708) (lf 15503843527) (lf 15503843527)) (node (lf 62129453998121) (lf 9371765740242601426990) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227941) (lf 140751649882174) (lf 3227941) (lf 3227941))) (node (node (lf 59927477755949) (lf 1144052856904466556) (lf 140750105313328) (lf 59927477755949)) (node (lf 1062970472298815690) (lf 105565331374134) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826572574767) (lf 1135023662652096564) (lf 69826572574767) (lf 69826572574767)) (node (lf 3408225) (lf 855765297221763084) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335443) (lf 3375473) (lf 140748628738060) (lf 1335443)) (node (lf 26941189349391) (lf 100066162507830) (lf 7231970451485188653106) (lf 26941189349391)) (node (lf 8781650092566125297862) (lf 113262583857230) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762366017710) (lf 1135012671428460598) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5167489029) (lf 116559172534356) (lf 6567779561946705330196) (lf 5167489029)) (node (lf 11363716799950764670996) (lf 131954281414768) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1728711) (lf 918826688061063208) (lf 1728711) (lf 1728711)) (node (lf 8523817079) (lf 139650862661752) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268876937) (lf 954870334929666092) (lf 1071946878650023972) (lf 10268876937)) (node (lf 105015642808479) (lf 1144009973065302062) (lf 105015642808479) (lf 105015642808479)) (node (lf 1990819) (lf 94566053527596) (lf 1990819) (lf 1990819)) (node (lf 141304358953151) (lf 1098994318561935396) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 57727112241161) (lf 138549404860474) (lf 882798990016774186) (lf 57727112241161)) (node (lf 114912455598217) (lf 1144052854018785404) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 954858786567913518) (lf 7449960491) (lf 7449960491)) (node (lf 3506485) (lf 6936714436824497684488) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 114354578391052) (lf 13221666949)) (node (lf 61027123585039) (lf 1134999474738790440) (lf 8707718990081450033212) (lf 61027123585039)) (node (lf 12396716465226540220488) (lf 954876381304094798) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13577312605488510992464) (lf 9372026953419035902006) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113810124955787) (lf 107214598815798) (lf 801722100888240148) (lf 113810124955787)) (node (lf 16577388711) (lf 1144046256412147824) (lf 16577388711) (lf 16577388711)) (node (lf 14564368585) (lf 7822338313941447966760) (lf 14564368585) (lf 14564368585)) (node (lf 1693419988130267224) (lf 9298113889528636407886) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 105014032031887) (lf 107214061633582) (lf 7674701308757696561188) (lf 105014032031887)) (node (lf 1630403) (lf 927841588997636150) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 9371846803936382615596) (lf 15638241445) (lf 15638241445)) (node (lf 1157564759124345024) (lf 1044951123436044330) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 32438747504683) (lf 131954483134576) (lf 8781496949281563050026) (lf 32438747504683)) (node (lf 7181295691) (lf 94568603615276) (lf 7181295691) (lf 7181295691)) (node (lf 62129722466349) (lf 109955995090996) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227973) (lf 855758700152225800) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 13087408180) (lf 1098981670956531724) (lf 1122313)) (node (lf 1071961176664227982) (lf 105564794388526) (lf 8781713131959281877052) (lf 1071961176664227982)) (node (lf 696403) (lf 774711498777133096) (lf 696403) (lf 696403)) (node (lf 1153054011731804368) (lf 1080977167783411770) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13959831688) (lf 139651064250494) (lf 8781505944386189901844) (lf 13959831688)) (node (lf 94902964506261946789871642) (lf 10604445816) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728667) (lf 783720896652492844) (lf 1728667) (lf 1728667)) (node (lf 1711436585663037500) (lf 1044951121154342920) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 88253503491431971867082756) (lf 131954482479156) (lf 8560054953404329705510) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 112163072180300) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 954858784151732270) (lf 16577847527) (lf 16577847527)) (node (lf 3293453) (lf 140749434413106) (lf 3293453) (lf 3293453))) (node (node (lf 26941055131661) (lf 113262784872526) (lf 1153055656434892842) (lf 26941055131661)) (node (lf 12248998395249496195084) (lf 100066161770548) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 139104127590605) (lf 954873077803057204) (lf 139104127590605) (lf 139104127590605)) (node (lf 3391829) (lf 666610811518697484) (lf 3391829) (lf 3391829)))) (node (node (node (lf 110512261177481) (lf 139651064135806) (lf 140753461166092) (lf 110512261177481)) (node (lf 100067571941522) (lf 954863186225037366) (lf 1153049061915164752) (lf 100067571941522)) (node (lf 9002984002601856041108) (lf 9371729708147047514152) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727597867093) (lf 927853686309896268) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116558434312324) (lf 1080956280485314600) (lf 9002758795676143108132) (lf 116558434312324)) (node (lf 12886450348) (lf 927836091439497260) (lf 12886450348) (lf 12886450348)) (node (lf 876647) (lf 94566053478444) (lf 876647) (lf 876647)) (node (lf 9445872513900345131228) (lf 950349691261059092) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100617059377319) (lf 100066497855542) (lf 1153019372282200102) (lf 100617059377319)) (node (lf 1646665) (lf 1135019266484961356) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 95665565155374) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211559) (lf 140753059438696) (lf 3211559) (lf 3211559))) (node (node (lf 59926403915789) (lf 95667713343534) (lf 140750239547440) (lf 59926403915789)) (node (lf 61028331806795) (lf 954863187164561462) (lf 61028331806795) (lf 61028331806795)) (node (lf 110620845065368920025317422) (lf 138546787582004) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3514795) (lf 747687700647411724) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p36182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x176437f53af89ce1bfc9c785d907991f6627686fe8f530d4423c47a78f521e9c3ff88310fb2212c20484c90e290ab60ba82aca75b111c959478f90461e3a9d5c6b927434e8441d53a998da1ae29d3c3c109cd4e9607a8022a7471a3429153a1907a20b29cfc6c50d024e6e17786d8a6cf1abc5d0c4f30e6e2e829aac45f0cfe11c29a5c4c126f54a6e05280d498df135c267936698db4b044164c6180e201ac0114ae58d3e4d2a470c8e118c20b1c5724c6b85c631a63d28c67907a1eb23d1c8470f45319630a8c5e98c74d7441547e7908e1f9c2494c5f8d521ab4291447d898211f262ec84d0faf208c3eb4c5b8bb211441fb4ba18d961cb2470c8e117413166350929a945f12dc471c45f0cfe1b64099847091c33174470849d18c2317c09484b1093612646358ae5145e13042618c6718c6117c4718c6f27061cdc39c8c6d18d20bd4362867f26aa4e52471c4f518d61a84363830b0e1e21144248847107a1fd43f684f9099a10a421883b726fa3192470cc6118ba4e6c637831d09ea23844718ae5145e04240a18147267e317c09580b70162073c62c818900460c24038812526de316c13b9177235a4e7610d91e2a73731ac3508c5f0d8e0c2c3878849107a1eb462d939984ee4ab29cbc4bd0ae61af29cac4b9087a13e29c9c0b925694e462258424a71f172436786fe82d714fc0b5538d89ea0c549b4933f0256008a9c5c0bb25694e2614a912ea70f20c43d353858c1a107a9c1c4f3063a1cb42728142a7031b4c3688522a6ff11943688670a6fb02e4210537b88c213a423e537988c211f29bbc34d08f14dd61db83f8a6e7118423c53718ffe1ff2998c5a10c8a4cc29b7c0e704fd4db627983250c1e1cc2045c11306ea12ba044c089000e022a988c5570a724c4230bc6150c2e148a9b5c6010c0e148a9b4c4f5062a4d9e08a8142a6cb04b40558140a6c74d1c3ef53618b4e074a9afc7f526bb211c422535b89da17643825359830e0b0a9abc30924614d5695e86d8a6a720f441d5351907e4d3423847e18fc21b64418883ea69f1f7c41e87c6a69b20c43f0534b8d864d04387934990764d1e41e8848a68b155c39552bda57a20ea3b6c83d0ed94d0e3fe87ff10654d0636186d8a67f04b40a14161806a058299ec4e9069a11ea3bec0650acf1df441a87508acb159c2b284aea67716b430f53398d5e1cb2987c1550ace4c3a991c155059a0afc257856726450a1628b851b01d60a1299bc51b0a1e01440c653358aba4c4a999c53b0b214cc629c85eaa65f09a497cd2f90ee94cb637c85410bdd4cae04c84e687f7158c2d683fb03214ca62a38692a64f155c30f5325812208c40e3532380b606321a5c33b07b60d2a3e1c7f30f854c8629c85eb0a1e164298fc5590a454c761ba8022a63706bc413531981ce4c5e0ac8284a62b12fc25753138a721642988c6450b254c3e02d818e901720a4405475b906e1d6a986c4ed0e054c2e18b861ea6131df441a93078f2209a2982c5450bd105c60a98170a52b4bac13843ef82a64a521f4c3ef07d2139a981c4e107ed4c060a9854502dd1c260a9853f02dd1c0638084d50e11209e2ae859086c70cf41b147c180b612ba345c33b06961a2c3e0881d104d4bfe97c8812a5fb01540c652fb8eb64be641b8792a5ef152440cc15302d51d363a68818902320d43be41c9811e0f6c40881c8a5eb054c020854b02dd4bce296833b00620f6c1a586890b8d1e062ab85908e931d243c052f1867e015c20e856106f94bbe2d185a509cd4bb613592eb8efa20d43c852e98efe1e2641b87888be3054c2f852e7867a01042a5835ea5cb1c843a152e3867a01042a583608f0f20d43c352e189d20fc21fdc01103a50fd61fd84d307e94b7e26183b2902f205c3afc7f30ebd1efe41487bea5bb054c020854b02d91dde4148776a5b714c40198164a5b316c404d81d4a5af19ac14248058e92201428148118b8a1e1c41a88108be309fc140800b0a1205c22f6c5ed0a0e17c27e9c14f009608c40bd4fbf8a7a163a067c5430dfd03360668011019d3eee53a8ab50d122b027dbcfb721460a5c89a4fb7852a0a6486a4d3b8092154c0bd4cd598d615dc69d4ccb99aa334c33f8cca9f573eac7db8fbf046e3f127dbc221043a3f4a7d5cfb31f7608ac7db4fa79f563e9c7d982231f6d3eae96b8fab043a3ea296bc22f04363efa96ac09b09cd4b4e29186090bd54b3e24b84950126025c2734c31812a169c0eb4bada59e2eb4619857518614b465f28bef0ae62fb2967d2cf176e15cc5da52cf8aee15e462645998cae165e2cc85050b2d3e860ce81951f414ace27892b28743091c966439387420e4c25752cd8b5a1882965c5af03a54b269538149258f04b401143b586e60dd40c843af876a12641d752c58b5616a427352c38fee4b0641e87dea57f04b404e52bd907a1fda95dc3b907bd4ae627984af0e2e139a95bc4f3095e1c94273474f8e9e1f6295ac4f106e20f042208420a5670dc421252b185962eda957c66f050918962d681d68c4718942878622a55b04a417682e2a55702640ea47db8f7a20dc3ed52a98b3a170a953c10f02560522952c25303214a8e29d858ea543173494fc5df0a454a762e785e10a454a6e13b82aa8c5b18c43169256a533049403d82cca52f050c09580f8a52b00f40b8529381ce0a0a948c14b02c1) (ReplayFast.packedGroup 6 0x1d2e3a587eea8171abc39654098a7a0d7a9c8c6c505ea1b621c7c573071d4e362d681d4a64b01042a58170a5b71b2c39652d38d961caa964d3ed0e554a961dc8404a52f4dcc7d0c03f06bd34ee1e08420908f17dc187871287cf0f9c273483d9052197a41bc037007611ea41ac1171063014c257482f8222008a23cc46108f120a62d092d2839314bc0e44823822a4e32345c5330d15207627a92c8903713d494b42ad8d4e0ab2409c4f12721058629b8160811713d4045480f829a4c921a5c52f06950fee0ab83fa900f066c7d04803833e34ea3ffc14b25b505de0a681768f730554952417b829a05ea0bec14d02f905e60a68178838f053c0e3434786760d1a1a4c33b069105960a5816488e3117c238446d88be11b20b1c14b02c5057e0a5815e8f671ee43d947a18f721e823f5c7ff0fd5124e3ff8492800b20a4002475590521d523f6c8370fd91ef641b87bc8eeb20dc3ba4801906e204a3e6c8230f991fce418882e8f3b20c43ce4747907a1d1a3e5c83d0f951e6e41e879a8fd3211c3f447ab908e1eaa3dbc7b7101d1f163db87c48ed31fcc3b447578fe61d5a3dac81d0f69140e41a85028fe320d440d4763906a1d8a281c8010a051fbe40385028fdb200c28144cd8fe213323f5c7ef09991fa63f584cc8e8f1fb426644938fd2124a002c7470009501e00c9316a6ef12fc2749376a80b04240a147a989d61ea29a2c4f326894f5626193d4a67f13d499f536f82b24dba97ec15525f930c60ab8c30a5af056496b43b582aa0ed21d0c56307414b2e0ab92caa55f0564957462582ae18920b7c15302dd0d6e19e835a86c30cf41b0467188ca19c2955c157255503b623380ec82db054c0b6416982a605a20c7c155031d06460aa8190839f055c0e7418d82aa06320c5c155031506260aa818889031184240447b88c211ea23fc46108fd0f361a083cc86bb0cf41ae435f867a0d7a210c4f108410df619f837c83af055c0eb41d182ae07420eac15703a9074e0ab81d2884713c4211441f89e2107a212c4f10849109e27884268e6713cc399472b89e61caa397c4f30e5d0a0e0ac828284ff056413f428182b20a02949c1592525051e27a8146828313d40a0414389ea050a396c4f30e591cc62798730a6cf0c5c9b3537f8d524dfa96cc15725b14a9e27a92a6a807041c0925401822a0c7c0a4c4f502914ffe1b984aea7fb0dc422483b2a7f70ee41ee53f9a6ca008a0a2c4f502894fde63186b8a7eb0c8c63753f38a2216429f8c6c327df1a7c69947a988c21a3c3d453458d5a4d129f6c68f0d1a4daa9f5c5c918bd4fa62ac8594a7cf13c41b884aea6cb13d49b253518d124d423e7c7ff0f9d4d4622f82f926a14f963f188408c7f17cc31f53858a7e164a9a8c6d901e64d429a7d34f07111aee63686ba907720ec57d4845815602c4011483b908a34bc3e88d3111c24f9424c84b10982130c6958d250af220ec3a285970606344c17a925c907734c433f845f1a2613cc09482f50d8a1b6441d8839107a211c3fb87eb09f213342148431076e4e1469453cf80fa0eb29e0c4f9278210d452593cf17894f9647087d11a6234bc4228a4b178a344c17a93e50976042468986c50db220ec41e87f709f210a441684f3122e246469986a11a0e0c8c35f8143028e4cfc2b58579025602c46928c6100464f5401f83aea7cb1a046794d33897634ca9f1c6a10d7121164228afaa78b1a7c36182f90d0234ce9d586d891c720b435a47df8d3e1b0c25b867f0d7220b441e87df1076238a422c7d11a5e34c46998d13178a1a7c3618a4b278a1c3c422884710724e7c67953e1887a190a0b5c15302d54f7e25e85790d794f7636786cd0a454f6e26b84e50e0d1f2641887c8a7b3174c9ec47718f721dc29ecc5c90a454f5e22993b8a7ab042403e8124a79b15ac32f53b38d960c949d953cb8e6a1b2c9e553c78d7a20ac9bac847108a1c3a9a3c6c706161a9c38747ada68e1eb28b8c6c706164e62672c10909ea02dc06e814100d601c409592c68fa31f4457d47fd8c7e10142da93748fa32f149e38d330d9634bc9e687351496238469685750976042427a917109c63394692937d1a5210d427c87f50ffa211c3ff87d110664f4435e8d070d3a12341918733028e17cc9e9c0a508154df627a837108924df2672c575097613d49ca843d0ffa1ffc419882527a2341c19186af0e66051c2f980b70c86099467253d18d421af28b8cd2d09ea245c470814302820c8c1928721016202e46838ce5031234a413285f902ea45c29e7c0b91a514f369e38d330d960b3499cc4f506464ce29e5c2ff26b54f261e083f688df117c23753c79a5e344c470869f0d8e4f1c42388450e1e4f1452553c789761a7c41587f50d7a13e421493c714954f1608493c4a78f15e49dc8d24a78b13d4183830d028e02dc672447988f24ddc1a885ea9a7315d42bc8d38871b0d9c1c653c3868a0e229e0c43b087a10d46938d25256a34a29dfc67308f91d2e00287f30e9511f623084eb08f94ef603e845301b94eee092810d05994ee603e80de9f5f12ac09247e38ffe1f8a7d1cfd71f4606647d753b7908e1f4240fc69f103d4d860ab9360855b0c3c156481f8bee190c389935d103d4ece27993b2a76b117c25b80f30d0e11c29bbc46126ed4cf6230933ca7671cd4307872e9043208c41053b189da)) (q (ReplayFast.packedGroup 6 0x4e4c5be4919971e546c48c4b01a95a0b2c1628b012a42545439b9528aa2b0b141659514aa4312ec34393b501e64ea496086a1296220b43fb87390e6e1afc27c8b430d2a18f48634b0185960b1458095212a2b54b425d868701e65452a90c31d15b6545e5678ad1294b1a1c9da80f305da09dca524b01859612eca5682c506722c0434380f32a42545aa99cb4704ee2d62a8bc339058a0b2ca8b8b00aa6315fc032952f8eae2032580cb012a5b2d045c98b532a5745c43d69346960354a45d086cb05fa12b4354872f05022d0456d8b0116a64cfc13b952b2a22283aa95cb53162e1894a74552989762d045c88b530d424eaaa93c41508b15496216952387721022a90d3a921e21a745d08694aa3f176c382551d89c21cbaa8dc0f3171d507e089941eaa3302dc0a249198d2a2e6c3448918aa2f03cc25b8687058a0b2ca8ad4b1275153fe36594feaa2706e47ee5511863202dc0a3550f893612749c1550d842e30c4106550b86720c6c310550989ae135418e94532a0f0c7439655058632051aa81c31d09361cb2a80c60f0cb1528635094a116691aee25b86bb08e153fe3818333174118fe2da863ea9fb1b142dd86daa9f7145c2f554f9879a139aa7bc7eb108153d618481bf239553ce0e781d5049a1b4c39954f188e25296a52829ca46b09dca745149a50a48d41479148a9df09340e754ed8b821b6aa75c1bf221246740f89026a9d30c240df91aca9cf163422983aea9cb1a8434f8e42a7571a049d554e38bb6085aa70d4e129ca538c8cd81fb204153960ed81f103de4092a71c1e303ca40e2a70d4e1222a400c0f49102a9c3538480081f5220d53860ef81dd200d537e2888696a9bb47d482381e9234d536e01e94d98a9205c2a6bcbd3061a2fd2a6ad4d306162f5240fc573103d534e184830f1831534601f8362a99f02ec06e54cd8d4e2d12a50d4a10d79532e389935fa6be13e2a64c3a5072e12baa63c55b0ab212baa62c5490d2d31b66368470a92314eca4854c3829e076c0b054a783c607bc8d45389a94e530c9c49228a9870a2c147913ca94f455ca539264a9831a9c9bad37509f152fe27a84f306612a1e34f86a1150d52f625b8687275152ee3438a76a7ef1a0436193f70e1d52e634f86a11c7152de9b884f8a96b1ae4a59d34309f152c634f86a1169152be00481d2a95b0b2c07d54ab8896037aa54cf231ee60a1c7b154a7850e48f2a52c7e30f3d528e3438681172152866319346a7574eac9cf4c6984ee0c2c353917118d20aaa3c4c7890f25527e3ef8b34a93b0dc422383b2a937183c39854998c1e1cba9bad3750fe903fe27685d907e103ee07f800b01f5525ea32840aa92b19fc35c54938bee1c4aa48c5390e01523e0628426a91b1b0c9a853058b4e4c12a45c6c7061a1c3aa44c4430845521e1a084e6a82b4edca0a54858c1a107aa41c689273552062568148a8970c34a25547fa7021caaa3ec69f0d71162e2c2858b0a4551e62d08522a7371b149cd47ef8fde1f0e3e18346a8c7094c3104d31862e4e043964d2f8f8a1dea689d37926e61bfc07b8d078a860d7a5e2c12d017e050257dd3b7080d292e1be84ae92330be486c49178a221a4a421c7b3108520ee0dc8658877b246448b8afb077a20ec08d811f01ee03d45e28a4b26ca33ce01180b101a920ee1de883b15f61304a3c9463024920ee698883b15f60b246978cf31a0e1a0435082f91a661b1468946698cd21a4aa3dc5d90ba60d7aa3cc7d115f601ec52553c988864f22a3bc371083d0f8626483e0a8eb093496653eb8ba64faaa37c3b90fd151ae24d84ad024950962ec84510cc134b627183f69a570d9c9524d29896610dc1a294249a4f02d40114d2586c2150c1fb40bd817a030401143bda8d6349469584b3077a349c21b834509f21fdc960947508d90ef61de8d2d28d634942ec84ed28de10a421893c91a511ee602a87b8a8df51ac6928d2b096613e43fc87f328de34aca3acd2f0d0e33caa39c57927a10ef6a358d2515f60ef42148431149634a441d807b178a51c605c80dc877b34c4a358d251a5612cc27c87f90fe60ef4a37d46f1a5d0ef633f8d2e87770ef41dd874aa8df2bec35f86b90af21a8447082c91a0d51b6353941aa8d734b441d8a4b28d3114ca1654678a960d8aa32c7d70ff54f0621692a49a5b34ac2598d2d1a5e4f043fb92c1276a33caa31c1091789518622780d8a8bf0dc422c545d8b4217aaa2dc3430ce64dcaa2cc5d9089a0d341fa54578952109aa2ac32302854ea69d484708daf4f9436b5453895a050aa28c4e107f1060e0c186b10ad1513e35783230e65512634f9448a89b4f74273544b8bee1c42a24c5f50e194a8695083c307e1511e264870c80f301e41a983aca88b148ca21c3c70c06107aa20c84926a64e42a1fc59b0a4e15fc2e28801101150f6361943b8d3e1c32a1cc01901f11d3e3a78840a86f1b1ca1ac69f0e1d50ce962841b079950c61e283f28afb15f43f68808a85f15042f4542d80fe037a417c117105d50ae961846ca8531bac273542798ba1012a08c6872821509623792c128471fdc27c534f868a4d3c2375421a536101aa0fc10f0045507634f941b8d861c3aa0cc54706bd505e052941586ce102a34dc5f908151a5634d85090d294be694892f904e5504e33f941189f24b0c238540f821e03b2a06d2c50c41) (q (ReplayFast.packedGroup 6 0x499c16582c516622c8456684bb0d421c3c19a83dd0e722cd43e380790ce61ae49a7882a8f8f0b2c38783dd0e722cd439d8b330d862b341628b2116621a8425d888f111a55549ba4079911e2234214807916524ddc593843114022cac42280b900e6037203cc429111e2234216843716562c9c5008371097e01e442243dd85962cc425d8acd058a2c84597959f0e1e0cd41658acd2a6a0b145908b310d4212ec447888d24ce1cdc59983dd0f8e135426b84e90fea1fe40a2814316524edc3f980a5093a12ac256811308764e5c3998b270be6548c59580bf082a01e4011470f85962b343878b352a120b2c566870f166a0c7495d8b3316620b1459086a10976223c446926707ba2cbcaca8589284613e43fa87f9276e1fcc35c8673295a175c2a2854315ea4dccacb9502a95b196433085f30c1a2caca568b2908a22802a56c3b9080a28041b38453164d508ea56954c87bb12ec3e387f70ff21f2c3f986b9272e19cc59384bf26ee4dcc5948343087616ec1ee83b707722cac9be8a008e1f0b2c1628b2128460b2c95d8b330d862cc41628b210d4212ec566888f111a1f1c27c8b2f0852567419c82e92b421c3caaac30f1616555450055a19092212c9a987f30db61af42da856b0cc1567621486c309760c1c3878b231092212c9a987f30d7a15ac33085b505ea1b6a95dc2cb166212ec56682c51642567459792bb063a567eacf8b34a5770b2c598959d165e0b145908acd2b422cd436592baab4312ecacfd4230f8f1f1c27c559da4ce0b2c5988acd058a2c84447888d2b3a0ce450082fd108a55545918af500122c2c0e794f4ab3b13ac35084bb06660c6418e8b0b16462cd49a3884b0fe61ae4339938f0e02176c57a81d1037e0bc48e1559b89d6174caccc68f0dfd565e26a84e526e60c1424d849d29c24db46188148ab2b565439787310d5a4e02acac6010c0e317c9c09506a93b1634a4e5593863a2112ac8c43b09f1563e3399376ab1b198420a8658ab1705540a981baab1300f4240558797de1a845ef5585807a010423d55838a26146431055818a1a003428f80f90d264de2abfc5070c4155f60c886ad0ac61ccaabdc60d0896197aaa6d54d165152b6446888f295a2cac2188b27140255e61a694e6a95b110ca5652c98e0a4b243814deb9bd616f42dd8cf69bd737ac2df8d00aaef132420255758fe64e5aab9c5410d2555b69b9956d26f155c6140866f0cda1cb2ab7d37926e6039cab6c03f01f155ae229858d076555a622992e68cd34f7433455678792008aab2c4e302914cf625f933caac7143c2c7556189d653fc24d9378aabf135c0a1555586325552aaec739063a0ce2aadc0b901a9509e2fe83670772509c38a4845aa6a2112964c6cb27d64b22aacc5390375211642292c6aaaf035403992c7aa6a051c0a28113258d5556a9a9511016e044c0a280d5025a01cc011555398be1cc2aa8c0ad0166008a036c07300da008aa89c6c50db152b630683c10cbe107c2c18589095251faa50d38118cb1cb4632872ea93f142414054718afe1edc3bd526786ba1a5448c82cb058a2cc45968b21166612ec350867f0d7220b441992c126e211b427c8acd0f8e2cbc9338739293d499e1a18a0129ce2c9c1c083832a264a2a3e3d395087610d45938b290f8e28021aec91905962b34165891916620d7459782c50976499c39b8b35140251c427c9395087610d45938b29165601fc05c9460a8e32c84a11c7f5269f4d749a38b22a4cf0b2c9338b350d960c7495dd5070e5e12b450082cb058a2c849b283392a22189459182fd161653d457a526785962cc459782c516421a843858a0116460c2c36394a126ea15cc21d8435164e2ca43e3d39316550d76165891914020b2c48c8b230e760b2c48c8b3109762cb4566955116521f1c9339469164e0d1495d843721ca01cc595835d089649d295dd2bb21ca2cac2259470a57710a421680dd01722caa933c73b0596028457a82fd0bb6538c32c8213248e06cc06a5247816e02ac31250e5868a4aec3e594228f8f0b2c48c8b31165a0b1459084bb159a554459494ad0ad606e42c4858d164e0d6c21b834521ca112c5958367269e0e243e387cb02624aea872c0dd21ca02dc0998b0b248e0c241999266aaa31ceca1284512a9f06e406f554d885210b421b8b2b164e18342c6865eaa971b1c9ba5549812a1892aa3c7370d9654fca83872f0b42150c62f5545893a12ac1d85543889e0ebaaa0c3f109c24ec2a9fc6cb0e6e542437f553d86f202d4210553b83e64422a9cc5170d2d48861759220a9cf01fca7355378d3e4ea2a9ac12b021e050aa96c277182954a62e092a6aa4334bc1a3551b88a6037aa07c12b281d4a9e35c93a10dbd4a7e2d0929ea19b02dc6184b0189da1794382491985962c04a8d94ad058a2d1456f8919060e0ccc18c831d16362e745ab86a722e21b1c17682770f5e319c86090b9a70e212415482270e29246616582c5168a2e3ca8d94ad1232548485c92a705960b145a2951b295a051c5ab827f095a09dc5d090cd06162e72634c10118d142e616594ad058a2d1448c951b14262e3c05580b7067242e4a90c69517361a2487850b996360bf45828b57039e06fc18490b8aa2b17941fc4919971e12cc19b89190e6e1cec5ce8b952a2a1fd43d5917116ad545627c9395086a10ec5b88a13170e) (ReplayFast.packedGroup 6 0x12ec4884fa79906371c6e18d09897615d421a8911a9661af20b9c1732312063c12391ff000e472c0b481db228905ce0b982d123fe293448881f120d132860c588931942472c16891ff149a076c4884ca18546458c16d9173043a3552449c5ad03a11ae635d885906ba0bf45d087370d961cbc9b3889305a23424307861b149a09dc356869d095a1b2c39786b912221ee40c7814700a2035451046b989760a3c0ae86b9194a32844198435296d34265d082fd11264d9c39b835d10b21aec1688a4d097609dc356869d095a062c488828f02ba1ae447988f110664dc45d48a3509f254d499f842918c2037a488d14505464402449c2cb24ce0d7413b86bb174212b439b86cb0e5e4d9c5688a05112622540a3951111621ee4587860116aa098c8ff82a322e522c627586cb18be1a3c45886fe8d7721645d0849b05fa1a7425687370d961cbc9b3891119e2341448a89131786292457c9535267e051c9239511108a31843dc8ce3024a0b2c077803d01ee3e9c4708d1b02ea1a1c35d81a5034e43ca488c85906ba2e8424d82fd0d3a12b439b86cb0e5e4d9c8118cef1222243c5e08a4715ee54d499f8147248e54444228c610f72338409282cb01de00f407b8fa711c2342434386bb034a069c843c19f21e5408e256849b04ee242c4868bbf148a2bd4a9a933f028e491ca88884518c21ee466f8125061201e401e8fa711c205d48b481a121ed21661ae82fd26ce216468f8d0d04ee33fa42cd36706ba2e8424d82fd095a1cdc365872f204654d499f81470f72421c8b28dc9133626745488b572a2221146308125059600f442c5165a10e4cfc0a394ef04ee25844b1933f2a6a29d4598951118c221146b18125061200f4a755087a67e051ca7795351b6e25fc706898115062d14a888c61108a35cc09281bf059600f464b815d04c2440a811d36707ba0d7242cc2771afe329c0ba815d04c243ca1eecbef2a5a300a1aecba126ce1cdcab882fd094212b4365872f09e60f7496c85ad03aa4aac004933f09ce13ac37e86fb06ba05a442c8923a3d244bc0f9923890b32f2c42c8bbe8bbf177c49191e503b644aa491c1e103ce444a387c01901f9177e8d7919903e644121eec5df17421ab4256849b0e6e1b2c397936707ba1c3c0aa818b031e18540038013002e014462f82d1024a03f427595988e1f0f742ef93670e6e55c417e8ba10e1e29348119105235e46648ad81f31245408e5d082fd149a4d9c39b9571204647948bd912b03b6248a811c2fd149a1cdc89781e711c247a40ca917e949b12b424d8169007200f40924923832a2382387c3dd26ce0b421eec5df1742126c9b387372ae20bf4365872f0596499c27586ff0e1e46b48d7919907ba456c111892287bb06a43dc9105210e07cc11483dc8e1f1cdc9b386cb0e5e55c45d085df095a499c27586ff0d1e0b2c5268219149e05543dc957d028e004c00884a109e61c3c09792c4949f293c10e822f22c9293e8f1821b22ed293639b93670d961cbc17e95711742126c2ef926709d61bfc1658923a99a0f72387c49b2a06247462f80170e1d0f7634784eb0936221457986152a06247462f80f907b9177e9b387372ae2177c8d9491fa6e603f2458c49b1161177e37e86f90e6e1b2c39785a11742126c2ef82cb24ce22c6ab693730a8624722efd3670e6e55c417e8ba10d5a1aa4365872f2a9a177c00d801d253e4fac48c88b08bbf0bf4aa693670dfa1cdc365872f0b4255c45d084a109e6177c48c88b10c1a174c1e6891d09ce04bcaaa89229233293480281db206d22c617e87370d961cbc2d085eb0a724d9cab888e1116233fc67e8575246d22c637c86fd1742126c17e87370d961cbc2d085eb0a864dcc9b3957112322f2c42ccbc70d0e48f22efc2fd2a9a1bf439b86cb0e5e16849b3957117421ab435484a109e6177c48e8859025e139c1a0929f20a6293445848598d961cdc3978ba1095a1ab417e86f9276216842ef891d26ce55c4354814714a2247c94f88592a7e2172526c1e503be444a48fc6fd0df20bf424d833d26e6217ca9f891e923b007c0108c5e92331cdc19c82fd06ba5534365872f0b422e84256933f03aa247448c892da04646640f8910492471cdc19c82fd0d961cbc2d08ba1095a4cfc0ea93670bd6183c8d989232a7e2472491c92318be25244a6890b29d224aa491c94b129e2434a74892c923b54d439b83390df20bf448f8a4d001a24745278922923f003c48f8925149f03f434380f321a1293639b835d06720bf44708ba1095a051c37c849b0d961cbc2d086ad0d3a12a4aa38c5f27d614e45289527075629340798a4e94a3544405c8620949b294c5268a4f14a215dc34386baaaab2e84a9a849b0e6e1bf437c82fd0d961cbc2d084a92ac255b49b9811f01ee0cf42a195472aaa0d7c2f586450c920ecaaaac3eb01be2162a9fc1bd0dfa0bf424d94cd12330bf448c953f03ca077c0f6911323ca55362a28818aa7f246481b86a905fa07840ed954d2a7e5314895554daa9a1514802554d90324012a81c00d001e317aa66d503204640dc0ed81e1200a53348275503aa0607940ef81ed222653348f25503a33207e40f891af220a53362a2958502e152b605081388f73158c3dc54238ab21aca9a7c70b2962533295dcb570d022d623e3ca110876282a387c0f900460f7619e847a80f3)))) (q (q (ReplayFast.packedGroup 6 0x4dca170c67f05c1585e040902aa4f749ec902862f24f95856b0689cc9a7315d469c518d8c3e109a8a5c4e50e0943ee2fc85f5128d3f5e7eb918d032e452a7e0c6a129653eb6229960c900f3e6c7e0880721f606847d6502b867a0cfc26183b083c7078c81540ff88a203fab09c15b22a207f4a6647718ee204e2b08d503041d583e2798463067e42ae35790aa81ff0cf41a080feac1b0cf419f960b80fa130c1d654ef8896446aa09c33d068213b42ec83f8a2370d0419f94849f833e6c7e0911b032e45b2855c10d095d3d5e85f909f032a42aa36bc0af07921082265c4b309f10b8636b847085bf0b8426582de8b53155c2d485229e3b12eca094f15812a53ba787cf151e1e07bc0fe8f569e1f3c3c0fb8f1c9ecf3c5c7b381ef1ea1582630586050a45581e1f592e6ac0b001c00480d0928725044a18522ac073a7c2fe8e8cab4f35442fe8d409edb16cc2914edd8096569a401c14d10053b5e76b8edc9e9b055c0ea851900453c567b68f4d03e63c52b00c2b72bfb15740c54ef39e523bbe4708ee9abfa3bbc77981ef1dd157f6afe8f0f03ea3c52affc1a303e22382afec1f103f63d327a4cf5b1df6077c7a455fb8be6196a7d4cc9f193a329c65180a1097a3ea2afcc53f036e575601c816cab5b06c4aea4f1b8a1e17aa770c1df2b5934d61ed8d349daf3b5c77081a11e353b5e0d18ed69ea7158c0c74edd9e1e3b740d28f52abef15740c755f598420d1460d55d58aba01440c755d38b3a071a76bc1a71dad3c2627984f51e12574caea55f38ac6062a793c05503113c2627a8c089db33b647938edd032e3c3a76cced9032a066c76b4ed99db2068478455f18b361712af7c051031957b602881888f131e241374f29abda57bc78481a31e5157be0ce81951e3557b67878f5303323c9aaf5c4d9099e547a664c4f109e657a463f84f109e657a42fc8cc8abd317dc2fa8c78abcf13c42798cd718f617f466255e5808e018aaf1cbbb061e2e9aaf0c3cf08a9577e01d835eabbb0abc19555db897239daaecc4f51755575e1858c08abab13d45eb55c180925702ae9c30d185157462b1818cab9f13cc3a155bd848e56f2ae6c59f038d572e31985510afd572612780d0ab8f012c11e95c0ab8b0c2c5d355c38aae13c427985a10c8a1872ae0c55502f556fe2cf822101224772adec4f109e616b42b18626ab7701943aa8794ab5715fc3db8784a4df13d456351fd8122087c8eed5ab04d147262b192fc85530aa48fe91a7046e485a248c30d17850aa6154926f04424722154c21d04564772153c2a909220a9aadcc095048a074aadbc1db2b6b00ac94855b380b6015421054718aa251c2ad6c08f2b5951c629594712b61518e2d085630c921054a3155b1805e4a42ad7c39f25cd56b62cf822104da56ae3c481c6ab53012cad452fb84da4bec05155a98aa6569e112826d25d605ea3e2c7c50eb15696047821b038d546618c9518ab4717f43884eb386ce10c42034ea78bf210d42044ea39d4e3a8c2188eb29d4310ec21a843d1d413a9e21684371d4d56862d085e6ab3f18241bb841eab3b13a41e084430baa0d541f8544d89da5132accc3a30a7a00ec1b05597897210c427c559581ca024c011557d897213e2a25c6c72895558602a957caaab045418a8146aa8f10d42fa84850e1a121c24684f928ca1012242c84d109e1f5c9b88405090a13e2a9fc4c100e203dc092552d897210f49ba5527a07244540ff91f0aa07085c0e854eb807614f41d1835ea9d3169c2a282070bd5456e103954ca1cb20843fd4a4f82ae05540ac8a4f235a456c1119198a10f150c2a387009f5310dc8724f9d991615cc6434f9b9f3a068c0ce81a71f353e767ce81a503323ea27ced0871f39442e89181fb2091403689081fb208d35266a4913520b207c48f74d499a9241040f7900c9a9307ec0fa911a9a730c240ba918699ab238469c8cd51a91402e01b808683c7078c89981e520ad078e0f481e3201540ae8dc902b03f6442a8a8d4e922a240940f39006a2a307b48a854e9a0b644dc0f291bca99b53340f481fb2219533681781e3201d52ce25d843b29694a7e3229312a48f091c0c547a18d0e1e828efd4910b2145460ff9106a1ef499c168417382e61cdc19c4ca180f20b425d0ccff04ee347a526c1f9238922c61848bd090b3091c44940cf89d61a3c06793728f434ed407987e50f420a7a35dd10f22a20784890435da02245440fc912082e722c40b986bb10b20d745d082fd0e6e1b2c397869d09424d9c27982d1149a32842d681d51126408c00480190c1e186c27586fd0df603f487b9165051a45ee14790f0a2cb448c80981f922a543de6408db51a1236c2650cba105fa22c49b3873705a229340b986bb06ba12b435c8ca11b5a320416d91a917be299413095111aa5328635c86cb0e5e3284649815d2246444410e82671ad2183c70548b180f205cc35d835d17420bf425087370d961cbc9b384f30596499c27588b12046328459b5023a5b216b47d3d2ab09cd328635c82db2352444414781f323be1be48ed48b189d6126c0a9958502e2141c28588b08d73472c8ff81df20d118560df8263233905ce35c80790d721aec42c835d17420bf439b86cb0e5e1ab434e84ad26ce3284307861b0c2a05cc1518fa705b6408c5d28be91a122fb2811d33f028e07543dc91629223) (ReplayFast.packedGroup 6 0x5b869bb95432e6a14ecb705735898213a499e834d00fa03d41d6931d078a5c72b99c36708560e2ab98c055031d5cbea018022ae5b150c2a09372ae57373c64294731b5d5ca634093e2871b017c1c64ebb8e5a1cac30783269a77111469d4e5f814a036a72cc5730af232d272ace55087a10c472f4e559caa10d472c498b931610c44c74ea59d4a10f42188eba9d4b3aa421a8ea4ae4f01ec06f57258b4e4aaab91c4371ced5c869b895968d370d9c34d571f85e61b6ab8ec44f069a0fcab8dc07301a95c664209717a6e24e52b8ac453075951ce25e9472ae27114406f4d259a4a0fcab88c45107e9205e05188170b895c3e2858022ae1b0f0422283f6a92b12dca4a404386a620dcac280429a5710ac695570b8c2e5bc2b84c5790d6d550e1a6807d2a8552d625d94b4ae0f183cb7841858d5e0612b82c411095d4ca623d932926f15c0e229866096df2e146958b6eae0315cc25e87f30d7e12349cb56ff8d0e37c2b7ec5750ae632b2b7dc10b06e95276040949ca7ff1ac49ff435b8a860d6ab18c371089258c2b7cd23121c60a348a256f7900e23829e1c43927855bd62ba86b6ade716c41e656d78d0219fc6af565dadae59746fe531d867e4c72a2dc34307c51afe3f987c90d7e516c1c456f18d5e0c8439956ef8d5e0c84a4d56ed8d5e1caab75c1db22795ba640180490ef959ce33f86d8ac5f1b2c39a96732c5d53b636294ecadcf1a3c9bc52b388924acab72c60d2d055b8e28696e18a3e1a4ab6fc0df082a0352b6ec5070bae075c10856db8bae152410849178a0a245ab6cc50b0a3a1a4ab6bd65d0d0e3b1ab6ac565031d5b4e28585130b215a8e28296a29a730554474892b129a34e44a456d18a261474359964cad9f142c289858ead9b531c2c7518d8a260cfc28c834123195b2e28685150b215b2605d8454a75312dc9d456c7860e50dab62cc6327c55b0e7918f05051a3d8aa33c04128cd5b06324872aa10f421c1ad56bf807a05bab5ec3a70b2d533e22494cead77092461856b9807a5a22b5bc6b10d564a72b5ad4c726255ace0c4818b00b21592b58c09b03ad0dd61ba9314a9f71424a7d56afa5b2139ab56c5a703a95aae0a9815704195aa69ae9434acff1cdcb3f56a78c5215d47ce5409873a50220c2c18505854d5625b9354acc3139c9629660ad4b14ec48b8590ad47143c2f356a18a0e145c349569fad2255cab4ec31728155a6e350869f193559b6350966cad331b143618caaad2f1abc3985695892e139ab49c5410a861202b48c5090a2e179ab47c3b9085a17f42428712ad1b169c0e8568b885a13e2b44c54502e1349e0578d26ad0f02ec06d56858a9205ba9fbc69f27ed5a0e2258422ad03470c8d481ef222159fe3658704aa531a04a94567d89e20dc498a567b812a097ab3cc4bb0d0e50aab3ac67f0d0236caa76d4ed05e606fcb3a5677861a4dd2a76c6c529d959d642182e4a9db0bcca765673a7d61c12b38c69f291559be2168e8aacdb1a7c71f566b863a02e40a2545f8762517c1d75669830e15a2b33c6c326e91b5e1b886d6a85710dc1a2942b09f159962a48692acc7108c213837108b9598630d83ccacbf12fc9f3565d8cfe1a046f955398a0e54e2554c4371551596e18d8172acb30bacb2bc1bf05c911e638384bf08f1595641b8124aca74e8435b4a398ae615d451c47ed8bf2548a36fd317058516e634085bb0dbd16de2dc85b70fd959462c1858927013886350869f1c4148b691686810cfe3752916cddb0d0e3a5216bc2d7238a48b416c923e85af0b5c8de82d5235d0b5e16d82d72445593e0ea850702e1593619f8463095d500e26080f52805592e1bc8454ac93126c25686af25311aee35d964903e6076c8ec5649a426079c8d35647a08e11ac7f85645ac8a07e40ef91ccac8b48040f6919eac87141c2878594ac83041c076563f82160172b1ec4c300fa4eeab1dd54d1032152437f5639868a15e493b56379faa49ac0d29144949b077c5265635a5b209743088605079958ce8f591f508d643027d7c4991f5d58761ba805ca05701f4b0e902aac630ecc1d6853d06c558be365860f0e6a1caa034c4c3024a020416640679092319c171400180ce000403446b78d6e121c35f4c5d98ba548a170c4b705c122fe45e88bf004558b646d88dd004558ae085806f024958a636583250e59589e35786a905052f262dd85c11791579e08a831f028d56de28a815502ae146c30e8258ab4b0674ad45537897654daa7fc73729fd53ce04a94f2a82312eca084cc99992579a751c1df2b493a867508ea2908f1a9c423410f821e0502a6bc1a12b6d535625d8b8ea8ab535c38594d4a53f155c94f52478ac6491a0b0c11528a9052e0a58160869700c41a543fb848e0feab12c66d0a2e1444310866f0e651ea625f87a8aacf17d4abb8710884b109421183792acd588e35686a927024dac397531588c24c52202c43106ce1012a19c4e7012e50ca1cac053072a0df2b10c3b91d65587e36395469faf0cf419f85130a1612fc7eb491b923624a44ec85bf13dd52dea5b895b0cfe259ab0ec5130a1616547d68590a96f1a1c34089e88fc31a243f050fda96e2102490c4b30cfe1f863f084709237246c2dd85c11241246e4ea85bd12353f5e1d583ad00fe16427d1cfd71f46067c0d290fcac37113cb065619867a147428584c10d26)) (q (ReplayFast.packedGroup 6 0x544405c9583108a00940e18db32cea36c46da9391086a09ee42093710995070e25d82f50d8a1a84bf786750cfa19fcb6b895912ae37b4bce830909f21fd43d593b705ca0b8c20581c5038609ec1b6975aafdf0bd43628d32afdb0bd43628a7114ca19fcbf5c6a11a6537a618e810927061ce40a184e50e6614546f44dff82124e0c39c831d0286139439984df09ae4cfca9a84f50982590425792f10ac24c746f4c51b14a22172156c109063a050c27297eb055a1ce439793390f7236dc1848079191a05d48c442adafd6042418e814309ae0ab46fa845f12c205cc6ff86c512c6049c99f9535014a37ec53a80b918c237bc21a85f909961fd49db946f081637a41b397391bc55fae0848d632a2229d2bf4d391107e1fcca4a570f82a65c3c0b757e7a3fe46240ce819b032a49ac7ea91452fcb00e438457e39abe3714bf0c17506124622befc03d2db95f761828338afb7359c0b98d649f3b02540e74457858e3e7403c8456ad4f119c23080fca8531bf4a14445780aa1ee408484f5031e06242ae9511049e031432f865902860ce426f85650986115c2ec85dd06093e7602a82c70f72042427a97db2a22093c062814309be01e40c7855d0aca130c22d8de12512482c5394de1ad4e3e742bc8de0afb7015416380790311482ebed920f0c62482abedc6350c6649fab0ec3f307f2518c32a87330e790ab61638dc912c2258c08496410982118427a8db714ea54449b288451a620c1c18e806b016201e470096b30d8e0ab4353961d1bf654b46f1565587d6084ab20c4c101ee595262ec4c118b934c626081092a7e31761638023025603d4b2093790f4f19ac14042ad855a0b1c6db42ad9b921b1c08495111ac625844b186a70f4e5f6405280b9055a37bc21893d71bc51e9e2288d311bd10ab6353896112c631746f484512fb202e46f785fd0e2a1e9c42687d708160d9424783671bc6130c03e956b055a323262ec96112c634c4bec80b91bde17f462e8714afb304249b2814101ba04ac6304d318896114c6f78d311bc5566e365873526714e8e275959b27461bfabebc0472fab009c032477f8a52200c1a387bd0efd5aeebea82172d760832beac03d260205bc1098507012a09240eb57a98012032a0fec1fd2f5159ee0e8967b03a9010e25f8042afa716bc0ea522184ee4882175c2eb037e46aabe8d3b726ba5ef2120c17504815f3e20f842306f2031ab27c2052f6e4c5c00c964eaf9b068cad857cb811a028abe4c04b044a05eaa93c0510356021a0fec1fd2a4e07bc0f8905aaa4f07f482181fb2a4d07f60fe81ff03e640e2bd4d7c92f52400c1009526af5307dcbd457c9a23a403c0fa9136af8f159452557c58b5e0742be1c4eb0d961bfabe0c0e501f11a6623084650d31328665082ceaf7f1abc39957bd881610242469446af7712ac0a0578b8c225e2abd8c7392f615ee60848146af670adcbd957b78016002410281d50a2e4c5abdac2072d115ece12781a9031116c62d881d28cf712ec9d545338a6619ec3f750f79ca617d472647eda1ee0b3a217c42f0fd9526618d9498ad6312cc238446d896611b2b15c4c32c55043e095810eab0316c4b5853afa90e4ebaa13c01f2b01344e2758d129a6310aca1341c98d5e34c20a7c14f03915ec618d94990c1e526c369865d0baa317aa2bd4570e615ebe32f83eb0cb10f0e1e185b2af5b1a2473257ab84264c0410657a983f2401a3f0c4b30fc15e9e2a08698af4b0d0419e83f8af471b0c36d57a188ce119414157738c365e2abaad7732eaa39e2bb9c43d2ee5526639c94988daf112436b45818b0e16021c7c345071d5e7e24e82c28b031604291579d9bda10d46f9579b8d0e3592a43c463290d5e660f491a8adff5bfc75f57978eee56c2bc8d791152d4fb636587350e56183430384f308c213049f684af002a0df2bcac43115355b0632a96c0af27142c28e8696af2310f454f578f8bb211341f8578d88ca1a5abc5c0bb088a5e261e08422af0f10c46c45785aa7a008ab3ad6751c6e1a1c6dc571f8d8a16f4b8f5489878252229d3c4f1274d5e0e1ab847a90131ef4404444187821104a3b57818d5e0c5c39854858782110ca42577f88965212bbec7050e06174c34b577b86e25cda64ccc990aea38f2bbcc6872ef1316e2768c5aaef34ed4960882d0d6d1ff62fc87fcaeab10f4baa5777aaa20352babd75710915dd634384b727c620b496093b4aee710d473a5771ae4e0b321bbc377095d52b617b94acaedf00fc1d64c6d89761a1c636576d89f24d0cb7a566f887659babb5d46509f15da636393c6aecf0bc41de57658aea4f42bb1c67329654d6e365873526b55d86006801f01f151f6339947ca54301fcb9c458589da113c03f9377069a1a341d785852542162abafd379090212fc973575dac461cb2badc36f0e955d6621e843b1ce55d5e63382e4aeab10c47455753886e3612ba8c42901b55d3e350939682ef4bac0bb53e18ae64f82a0cc47b28324de29e3c69f278d5d3627685e52e195d2e01e8168ae93035406f844901a15d1e8ff871d23f55d1626180f700855d0e0ac815505855d0606a80df014a10a4203573f8bb60bfab9ed0e50c855cee0cd95c0830b045c0c2570b8d1a5c2ab9cc44f01bd4ec639a86cb27615cde05d8611102531b62ba8c6d0d6d5b86227933d01ee5b82b9ac5dd042d) (q (ReplayFast.packedGroup 6 0x39c01f83b1094a127c25482c7000e0e5c01e88072e7216e407793d701aa037c21484490b6a002c004836305fa0ccc19b82090b465d249c182e12d3233646678c8f29ca52f2170c2e111fe504425d8cd1278a333a2d1c4ef2a2209640978d3928650d8e03e84c3024a039c01f83b106e6129424f84a9058e001c1cb803d100e5ce42dc80ef01aa037c22485b5001600248158363041a169c1e681d72a2204bc6d8929d0d9a0834124827f06721bb43384397a61e063c2ae83b0855b0254bd540e780fa16e41b1902b098604940738507072e03f457d97392c6200641e68505058e004c0c780ef055a13cc3e28c43175e201cb4292f519860ebc21480d5014a168c25d84f90ff21fcc66385752eca1f4c6024c4388a61ce43304baf80fa5ce42dc80e7098658c4283812501fa00641e6836320562bec15684f30f8a039423380ef18865a146618bae988701f4b9c85b901ce130cb188507024a03f400c83cd06c640ac57d82ad09e61f14072846701de36cc5d7c4ef09ce1b046218bb9176a16ec5d74db385fa05cc107831b2a051f1628282c70986049407e8013031e039423380ef0b6a178498085d70f8a36c627784e71a731b0462142e1991e32241708c8c98872ee495882e117650ab60738505058e01f426181250b7203f4009818f072e03bc6218d39100e4bd41d7842908a60ab42ba8cc69a735a6c5d994bd1749331e622941117d9310e0738505058e01f426181250b7203f4009818f072e5ce4b188c43014a4ef46654c4380fa130cb1885a295f70394422814106665aea2d1c4c3187231049588c47077210b440384cb18861fd41b28afa872f0b1c03e84c3024a039c28485070a0a5ce42dc96310a7e161c29c853b0a7a03f40098019031e0f342d18cc7072e037a669c2ad1997334c62642ad9222332c1564cd398aa305461c8c410772587a665c911282252e2663c4c3024a0394233856b01de0b1c1d68429095e1a74a118cc309de139c95b92b90d8254d419c82e912221f865f78c530fc2311a661c2fd0e6e1c022d1c4f31db218742d1873d1eb63e147c58f810c5e332a2d1c4d9099e0bf438340e780fa130c09285b92e7253440b780e706e60ec41d684290aba15ac16380fd08ce531c27a84f31db24ac4b4d891081cf05bc03e9739098604942dc963101fa004c00c846701ca039c17e8333066e54d49eb807d2e7216e427782c7031e130c09294d10b22168c40383b10952129406a82112e92073412683cd0e62139c36088ff09765a6c69848ff99a6330c6638cdb0772551a073c07d098604942dc80fd01ce039423380192e72534447f45a38b22179c1d885a50b46129427348ff82de01f4b9c84c30b7258c4815836327ae085cbd585910b4e0ec41e685230bce12a425286cd0ce21bdc27343638b7201f4b9c84c30a1a1454006801f05960d8c47f80fd024923fe03e84c309565514b8a859091f71a8433d45b9a7ae16e2472c42d0e9d16e62dc851b02a6055428a850d02b201f42618d390212544416582c70b224ff440388fb0c4223a4476890311fe23c447286a109760bb49d582770bf2241c17e92249a7316e40a981550a2a143403e82cb0b22201c45745b98b723176165902a92af15ac48847d3897613e43fc87f30d7a1adc34095868b7301f4a01973909864f5c06a80df085211244ab82cb058e1f4caa88c5d06660cdc13f88450b723c9c9588c0307ba2f6c0ba917e8b73130ca0182cb18ba0ba416380a50b7134c65d28bb927562ea262ed7ab012a4c7462182170b4e179c1a896a326260ec2621d2f502de14fc1d84959812a075a3e9c07d09860d4ca9f80f708fe5a94aa245b98b7225643e98bed12ba313a4acc6a117ba2f4433d8bd48fa71f4c62e8c428fa725744ac8be717c21f4c9a994fc98bb30ec25d976b085d2576350874f8d0252d22dccbfb17fa2f7c6008bd3180a10bc3a785b892b32f9c5e88bed085e2fa24abc07d01aa500c3d484eb2e8a554417e82cb02de54323e2ced92d6a201a33ac529070a00043e2834688af4c041098168855b1a7c3508dba8387042427a831d02e6050c26f82c70cea126c0e182ad2a2229da156c17300f2323c6dc870b2fb65acc184817523121ce46fe826522d1070e15682c7063a042422b81c312ba01e4b658d391297544442e41c385ea1b1433a869d055a042418e814309ae05cc699867f038658644ad41c3855a1b1417a86750d3a34cc33f8079063a05cc1638457129604240a1812709ae4cfc05289572a2202c405c88451a6237b40128df32dae17e40e14957897604245398a3114e25d94b20883318ba4dc406184f9086a29ba4a5c1090286135c4a5445785ea1b1433a869d055a0b1c084831d0286135c0b984571297252c4a48d332cea59044228a6488af0c74084814309ca1ce439785f3267e526431282ad08ae19d434e849b02e6255c03c8c71061246248e5821b2e8d255e17a86c50212050c26b8d330ce619fcbf196412c324de49b989572fc224aa4abc19325ea04240a184e52eba211408f853d2c6e0c2452c46b5886a52d233ec4bb0ae64e549a186b48ceb0ab4163831d0212050c9c1873909c605cc33a8db91bfa12ec33e87f90fe65d9403c8c8e8cfb13e49ca84351bca29dc9be8df08ceb37a46ff831d0212050c27287330be64e0c39c82ad058e049c0b980a52fda) (ReplayFast.packedGroup 6 0xd9c1dc9740a6ab01ec06a50b98bfa1b1c3884e3fa172132a71dc6c7298138be3538db49c3712ec2188e1b2ed63aca712c7f509f1386e25d869f09924dd2705c69f1b6b565c2fe87f5276e4d74a2384049a170c349134b4392f62d0a600c0b7108a20dc06a4a81aa3a515a4bec4eb09cd25ee6da8e3f12f625f46858c01150204240a38e0b060e1b1c71d84bb2cda4dd421497d89ae30424a824d0b9c362a046da8d0b1c7612ecb3684f90fea4d746008db51c7e02dc705948b1ae1342e6858e25086238bc05c8c009a1738ec6da8e3f2cda039c6858e0b0d8e300405b8d71291638f61868e339092319c9134db592f625f460081091c360c7469c8143028e382c71e8e3b09ae36d442093710fc62a04ac980b92c8238bc719959726aa5d1c7125769a98e164a647c10926ca323c6304db5a73e36d22d5c5ab0799441e2169106aeb75d2499e8afb2f815d2627184d7089e0d3c1f9574781de4f545a15715861a17f43638714adaf105431156b597520c345dd4fd38a925afa407c8110f0e3f4c27f880ead4b14e42f356a3a4c6470c1199184aceb0c94062873309c2139421384ab0291598634f94bcacbb1ce4b775659a9c208341de5657817a0924a9a4fa7a5b2169c7d356319b925eb4737562b802a006c06554b7a97652daafbc465262d53360848140a97352ec5f754b7a9722fc2a40d4b7290152eea5d8c530d12311aa5dc6810d0e3122a5cc67f17d542ae27990aa955715dc555534383da440a7ddcfbb2686283a1ccd22d1d3a3a4c3448dd880a70e64029837ca903279c4b1868913e551fe33f868117d53b46b2e8ed11bf61a247625477adae5e6c6d0543185b608bc1518d68a7cb04340848326a77b13cc38c9660a68719fca5d5323af8a224c395524d8ab20e4c2cb462da64618b4926862b249d4c8e92892590c6e497a95cc0b92aa94a3633f939127ca4d52301c60328ed48be035807d023a292a55cc1af2bed2adeb5982bd26452ad629881ff2b6112369db935d254a12343864a9d8d3e19f2546c03701f929fe9a494fc94e30c6419c4a258af210c44884a0f944a2a741638a0e944b29c45468a7f144a04a41768ab5153a23ec55b8d3915721b1c185806784ee019c9a3522782520bc4b2b4f779eee5acc8c442f38d8a0bccb2b521d8d8a0bd409482e2a2d30ccc19b91fea20f17f41dc84852b45436699c90cb89ca0582206c7470fae1224206405b80b60632860c2550cbd42e6be887f4a15b520439945d58baa148a853c8372831427e1869768a03310b427c946f0fe91fbe19d87ee9fdb1c8412a86229bff09142ae92fc813b0f2c2d984e5013937f629e83609bdb07642f54de9893a0af46d84db38bba0fd26d8d30f031e0164257429385260a5c09881332032065481c429385263fac09a90a085270a4c09a90c1032a42b2149cff1032a3fb2144c289052636c414a828721a10a5e0988133200d0a266d9828922760a44892428985120a5c8964db3a13e428414590a69b630a4c865828f21b10a4e14c8293051a489a66cc0110012020a669c12b01d933368a894cd040207ac8004cc38c5e57c20b1c535053200cc0b14aef89ca0522482c60d18be51fa481c53d0b2901be261931d004601bc1d642eb95de2edc51e82eb196e0424a888c7d194e240c48282c7192e0c2466c8c8d04ee330c66d831d2b2654d4a9f827f199a1a54344922e99870b1c64b8ca719a62124633917085d728f45db8cb719860424a888c7d194e34e466d830d0d8e04a41758cd305fa21244708c8d18ce596269cc31d02e5334e9a38ca6999702e422597d8998f1fd49ae944a85d70a84084951118fa329c9b28c8d05da09dc66388e1039e06fc17585f105024dbc883866b216e0a648e04cc7991a0a84084951118fa329c9b28cc7050209fc2848517001605bc0eb820c998f09dc1768309243a478418e8cdb0d8e1a9c8b887af18ce42e2661c2c7192d323e0698c43825605025d7c10b0162050257dc07d098613a41a6933d089e5d141d680f528624c7247fc333059d1a2e23586650d151f96157827e8fc3065c0d091728fa71f4c3f090a9051244ba3f0c293050e434a3e9d13d21b60a3491447c59fa20e1492547718a761a4a2dcc0130032032a2d1c6330c724a32156c00905590e5e003801301fa58aa1b1c7710fc90b8613f936f01d20492072c0e5025d039e2dc92670b7201f4b9c80e702124f5c06a80df014a10a4224836305c2313461c8c41188e12cc27c87f5276e10bca918bdb0bea596c62a4363897601f42dc80e701be10a49eb810d021213e43fb87f925821fcc1b193b517da2e94bb28bde86c712ec5d98bff2eca3112170c10918a604246268c150d8a04a417a8c391882311ca7e83b908be53da073c5b900fa5ce42618125058e039c0038009007a00fc9eb80d501be10a4224839705c2085c10882e905fa0ccc19b807d0986049407782c706c6075c31285070a1e16bc2c8872f100e168c47f969919b1168e25d969b0b46322466793ab1945168e78e9411191d0d8e03e84c3024a03bc1639511049a0d8c25d84f9198e1fe43f985a30d425d9469845a397be2e9c6368bfe86c7332c39786c10fc10b86261807d058e039c09280df089210a406a93d7007a002407785b92e720b842b593130a1e5a8c17e820d03ae5444124817319a50b8603e84c3024a))))) (q (q (q (ReplayFast.packedGroup 6 0x13642574d1b899e1344a634d1980ea037a68bcd1703e207948ce4d17a076076c8134d158b4e56e2688c4d72295340e74785f91b2533e6ac2870899d313ac9b94ce38d5e1d0a669d24b21ce04dc8364a6383665a1213dc27b2905251607e80072f51019e0338319128a297252dd41d0cfe5102033c945062a0c6418e830714c6296c0338a58928b334c4a28319063a0c1c5878b1f00ce2c2a669c945062a0c645864945928a0c6418e8cd31b0635fc6808d5499a7251418a8319063a0c1c6698d771ae6354c36393b52d521f72669c31919a6358c18e83191b520c1c0334cd3928a334c18c831d1ace1a8425b8315268e212c3f982cb0d7a31c42ba85791ac25fcc6ac4cd3a94a251618a8319063a0c1c27a833506660b2c671846109825acc67c8cd3128a33a44984cf99ad235dc6b98c731aa61b1c25d82ed278e47dc0ce918499a713d4084831d062a0c1c18c8ce309825b44a9f8333066a4d9467c8d831afe355435384bb278a36042758cd301ea008c5d780b109ca5f6438184290ce652d2669c4c102124d946694cf9860e0c7418c82cb19f233a46d48d6711f636aa67cc2cb06320c54183831d19c6118427a84c12d660424b68833326ca13ac67c8d6718fe09dc1768cfd19a704949bc8c610f4e334a67ec11f26de3f248f0819b22e933e61838319059633a69a380671096358c63887f3097651ccbb28d5927ae3582671cd6f1b4635f40338d5e99ab527c0b74b0989664dd248ac4f5016e5464a88891309be04b424e84ad1b62143c2b181d504b9244e05b951904ae097c096938c854b0a9415082d08b5300e4043449382ae055405b831904ad0b660ba830922fe458c8c482d905df0ccc8c242a599aa4f5c2d488e102125444584817505de1a8466a82a109ea338c48a891319e234546659473097a3464415883306ce1e8c67482a527ee348c39c831d2a1e3dda152c91305420c1cbfe82a52fde348c24987391e5533a648982a1054e0c1cbfe95352fde348c13f873922fd338e6718175061233e413b8ce899f333d425e909f1a061ce418e81c32fe133a615387a518ce4872177cd1f061204a41774ce38af2345447d8cf499ab238408495110b522c240ba86d526ca073c1508ce319aa4f549b78ce922fe458c182918505b20be46784ce9821254445849365039e0cd419b8147017233a48ae938699d3347468f8d190aea1a8421a891099ab165c66a915f23220cd48c3821d22d9338e08495110542337e79395ed01a92c266718ce911f6337a2d4c1092a22249c69c8b090b522384bfe8cf9097633f42ba9765278e20ac363935d108e338a67eccfd00ce347267ccd1f00ce33fa676c13502663fe2634c0b90c45243627693a68b5316a41de82a116122434bfe8af900ce2bd2486cc69161116a649383bd0e762c2435381092a225ff4676890d1216337c6658cf92d1e36d467b8cf509da17642d493d515f61bfc0778cfb0ce654dc67f4cedaffa1a9c03389151226338c6658d192d1e36d468b8d1527aa2bec0778d1b1252347a033c1290d8e0bb40334b09924e35346a58b0919da0b2c1de4ced9aa23444584810911c21f44a888d2319da340c184817504ee0a9c3d1882b1a9e51cc9eb8d3e9aa32c2416482c70fa135365848d4d1a2213d408483bd2a22348c67683090596238413281751aa24e5469f84c300fa45a468182e105da09dc7ae96b322e935463fa87a31a463444084951119da0c240ba82a704ee340a6a6cb09058e0ef26a3c5f91a83565c1b394969a7b10d42fa8e3e8b5311442ec84ed09c21b341f886610cba14f42d44d21861e5a3a687c14109c64df23ebc84d0fae34aa219c367086617d4abb943a9a0303ccb304ceb861a49c25e6c4e307e12c1e004817094ab519c0dd4927960e29544938bcc92531a1c35093a8924f0ef44948927021254446908ceb1a1e354418e959300e2340469e84c3058e0b2cbf782e12fc62382680c109077a343c6a8831d028e02e46a08929124e564ca9f8d471a9a565c3fb92c1276a3402687c3bd1a42569c95c8d0f268e212463391711a01569e1de8d2102125444675830d0e16569c1638d0f0e2a3402c03c3252f7302dcbdc54f7a9ee53f2c02c1090286050405b8328b0070c8cb4b5801ab0a5362be3c6970dfd418e3e097c68f5b0d1483147158d4e1b1c8b887ad0e295ffe18995eeaffb0c3c1858ce2a61b1b3498694faaff71aa414057f98c0216ca0e4c3172d2e181c0e4515d82ea0c248ae82d923014e1e0ba9386afc7343c68081752fc557ce12895f2afef0adcaf957f587d6341a634caf713fa2bd457c8c692a2145dea9a827f22ed5fce9eb82d097430c74a4c936d09ca514a177cd1f0d8a33fc5d082ef18d731ac15357f1828e051425684e52a0d5fbe0c58f270312144c00392c6afdb130427a81091ae25904b6880bcafc709dc9c3c30922ed1ebe3d79387054d521e00e8021025e521abf0c5110b295f6eaa692f70e01206e25f937326f20d4c40d52c9a5ee547c0b4480989d61b2c96446318a7219142f4457b8a520e043188347101215eabd6c0f92f3713049b9576b833e56ae2a98385005a14bc3bf88030b7e56aaba3c4e92a3d5d060508a0aacdb145c2f75589817a2072697c537069234bc0a5551f80825622a8ec73b05fa547aa82c16109ca513aa60c0b72bcd515ea0f84aea88f) (ReplayFast.packedGroup 6 0x3eb44e743ab81fe27cc17a8129113a0eac34889cb13ae120ea7e8d4d1082120c42bd3712b211a4607f88a4875703fc4f989e70d8a12cc9a8896281ff227447b84bb10ae10d427c87f526ba21cc07f83ab115a34e444143ab81fe227425d8857086a13e43fb9353075622a49c8867f11410eae44e885701fe12ec21a84f90fee4d4c1d588a905ea53f444d43ab886a22a427484bb09f21fdc9a986c505ea1b6c2da97a481ff227442b84bb086a13e43fa935d10e61fdc9a983ab01fe27dc47e9391139627a207fc3ab113a23dc07f84bb10ae10d427c87f726a64b0443888a313962264b0d89cb05965b3c28e850b0d22240448d948124b5246e17682f512cd228e43883ab113a23dc07f84bb10ae10d427c87f726a64b0428c851d00420074289850b0bce26cc084831d058e50140a3828309ae586444c88bf14a2075c16b891b01ce5b3c22a927b05962402438c3ab113a23dc42b8871127612ec21a84f90fee4d4c3fa93b70a321474289850b1366042445f831d280a051c26b80a52c32228c4ec842f128524ee25d843509f21fdc9a987f5276e146428e85130a16272cb0d88a313a223741b38109117e0c744a181470bf24f4a451d481272121c61d5889d10ae10d417484bb09f21fdc9a992c110e2272c44cc87b141e1b14517487190f653f443843ab91ee22646bb889d10ae12ec21a84f90fea4d74439889910fd0206261833d067e0eac1d680812da5226647b8c5d1132227447b80ff10ae12ec21a84f90fea4d74439845509da234445189d291a313cc4ad48a3913a23dc07f84bb10ae10d427c857306ce5b3c3fa935d10e61fec41093b70a32144c30e88a3117e237a451c519003a075c87d89470c86102c10f91d4913323dc44e80ff10ae12ec21a84f90fea4d7443985190a265834b6788990ae649fc39b861d11be49f4084951121f52266b0688d11a722332439c6c72891215e44e88f701fe12ec42b889910e6213c9b884f92b2e10a4b0a8d7290e723540848d3913e21a7cb8a893b2a2221ca44cc0ff1145215e07f889d13de226442b89d4913312ecb4587f726a64e7c4af485781fe228c07f89ef05ea1b1447b82c713962d0c4f297ea81ff215c47b889d130a226407f84bb1106226c69c842d115a1b1c34f937511f20c2c44594c11121226625d88a90d8a0bd444c889b2d161fdc9a9939f111d226645484bb08a2276c3fb95971132345c4509351111d345e007802101f24cf24edc33d06824b049a986db145e16d497088a0930b215c429495b9a72345a473c4eb067a003c01080f908f5234e34f88f8917f0424a88485790ae23dc44e88d311ce22fc34f88de917f3eb416388df0976003c010801d002e1b1c46688bf0862276c9ba48e791ee0b1c42b88f70212544427a889d11a63eb447396d092131b1c185937491f312ec363967691cf005c2898191001e142c16581230b2a05bc40388f91212239cb4d8db491a713cc39c82c711a6042469c831d2a12543cb2697f12c321a740e1895b0cf652944c248d389e625d435088bb294a234c33d88dd0d9613aca43485790aa23dc6c0810909ea003c289850b002e0b2c163816f2da2063c26181230b2a215a6c0c01d002e1ce46c04d3f9a7e360e18e940490af201c42b4d81863a2e8406597f09aef34e442a4d3fa6d234fa4f5d2670b292736a7096f6920327342b98579120127364e6857511f127a64f5867f13ed27964f2867f13dd256e4f4897911f6256a6b9c43510e53586164902a9aa3130c8554d4fab2251946954d4d8d8a0ee4a7b4d3f82125b42666d1c323ee078493049e388a236ca4e5c4e92c3110ae231833f098242aa11cc42b07720d9c6958239080d23de47b886e92e319fcbf448f793c6227447b89cb12e2232a4e5c4311a7d25c64e289cb0d3e1b1c25d937506160c346a648f7938a12ec4f188f7113a33344df8435119613e43fc87f32eca25c428c851329821884a824ccd9196333469fc9ab2056225a666c9c5086233344e38d4f2af93336acd82cc93c7271444e886f112e33344f14239847a08b411c9158999b0cf4a7389ab086212ec46584f90fea33349ae89cb268e34fc6a6c971298224da666c33d29ce26ac46582c90a26005c3fa87f7276e4d4c6a689c7276624dc0c8836701fe1cd44d793c12c4208f4116917293c7232c666889d137e10d46a889e3138d33364e289bf097633326a8c9c5097613e46a7c7f726a635369cf895293c7227444b8d4f137e10d44e289e31a9a126c96996292b05353e4df8435138a278c3a18d4d098226dc26587f725824ed44a94d4d867e118c85589711a971a844884d3f8d8e1a7c2fe870c9a2f1b2ca434ccd913a10d44e289cb0d8e17d49af943a91c71b649a988e293c715ac2b9961713552786259942a93bf584c66649dd9a2e445c88481df2011276e18588de9367233c46e899185ea53f24bac00f0042007400b88be91fb10d44ed89f711fa04a417a946f29fa120c87e495589ca1bfa47ec6c70d8a27da468c87f2c1a274a44ec9b312aa264447e89dd11a222744ba48d191a25b644ef48d191a234e44f149df93be1a8419e867b13c213ac9b9849b29fe278ea9589e291fb008428e93171322277c00785130a16005c23486872f2622744ba827724ce23f40c7816f1a4745f4896819523cd2276163889c9a3f06dcbf24d1d89ba)) (q (ReplayFast.packedGroup 6 0xd40a549db804e57924ecc2050f69275e2278d188e2b0c2c38a49d58da65fe24e9c7391741274618e97f0939f00d469749b38d5e4c8a4d1c1f12f99053e0f6814e84f3078413c49a1840e4c124cec2512fed18c62d0863093330abc1404603878e180a4c6c0392a4d26160d796008ee3199c3b84185864206124c0d18d01fd25b601c8a6292cf0824b92496381365bca2d8c09b0b61257e88d80fe92b753bc07f46bf848a4bf428795b8897b12f435f447989d611e21c7c4b7071d251e2608d12829f16740a7491389da5e3a47ec07f2ad51ffe274971c8f83190c87284ca80b352fc0c880590f8106c62ae81b12ffe56b23e1c1092a7e21120a5c5372a42052a129c253239109e610f80912ba505de07592d682cb0a14962414da3c6449c0f8904c82770a341489156811313a4bc14005800a05dc0c987b5000a0ccc49981cf03aa16b412f80c50b4e145c28785071226086445280252fa60cdc09d817702ae09e404488fd232645cc29881f302ca46543ba862f0299022619b8025032614040cb8195242a14c482490c91f8e07fc01d80890ffe480c1bf877907b61f0a280d0a90262404a188c3110a0244640ce91468a0306640ca92048623462c8b581a321f109e600780070666064c27a8109280a140413c84df100e0df40918310927702dc7ce48fd91fa4262452c1572a6a24cc7a681cf002e0304963413b800a05dc0c987b525b2055c27a88a508c20ccc49981cf2fa6075448985190b5a097c182965709d6139c02196430276201cb2080889237169c99648a5800a246c0bb81930f6a0cdc49d894712860a3445249479eae348c14c912e928745ec854493f885a2ac249dc005066624cca9c81d49267055c004801d012a4b1a48dc1571236073c0ea83190a2e2496a9a9316923700440048019003a208c13f47b5903205a4283800903a905f67ce81cf025a05120bbc005066605dc7ce80b702fa1ed418248f7967a2d3ca958b808f6b05cc03c82cb058a1ed2454c5312b691ed65028767942e54ac5014765ac861962280c10904f216520bec00502ee02540ea85a70a2e141c19995351f3a03047a697d302fa0424a0284d72c820cdcbe38304862312bc19b82c718ca1aca13cc4c300ee04920bec00502ee3e7405b89fa82ef0ccc00284f5028a135c26f84e5025a408c12f81ce82c70fdc22d834f07f1057e0af81f303fe405c822823d1fc5057e0af916f242208f4845415f83e240741139078806700cc880822722a900ce879911f047a4212002c15702be24040028163006605dc3128009003a0ccc9634177840a076410c83192bce35c4a9a817703260b420bbc27f02624024801900502ee3f82019c163000a057c0ec833300662404a9a8145028e04b408481150c4a09fc10c813102fa09e481d903705460a345904279832a09a43ca87770e924a4427d97c882fb3f8c7f38fe5032a0a8c14680791901058e47b8004829b1e4c137400582be082410281d912360ccc0a689012a6a05140a3812d022a189413f821902c63fc484e90c52106430c85f802f0a62023402582a3014e1d943b387770e921ed40b2817d062209e4280800482c722a40ca81631fee3fcc7ef81778546012c0bb826882c7065401782690f2a1ddc9488ab509f6058a480c24d2a91057e0af890112370cdc858490182be23da47ec1311ffd23de0988337203d228e199953482bf057c19b90c9026241220afc209040a07640af8223044e0ccc832813121bd057e03388a502be228c83c813121d5228e0ca88a3265e2ad2451c33720fd057e0ca95350aaa4cbc0af81630c5e2ad44518ff705420a8c13f8ff282c7065486e8ffb2b6209a429a879521da1d2496b81790546433a0afc1950066058c0af9291051a14c4098904f25ae41ea461c0b704bd229645288a9866e42a2452c131066e404a451c26b25d605e244ed535007a227426b97c101fa048416592f52d0a4dca44ec03d2a6a501407c489b8a124fca44cc61b2ce921de192861b018a2a04b3a8717215921c636587350e5d1f5621a8e2c8d6b2ffc5ef869189664d42246c21903164e1a219c80710e10eae3ea884b086503fe24684f501fe1474289869110ee042444d8899131a130cb2683ab0d66358443343ab81fe21dc1d584f5113622644c684c31a7e135c44e8d39134258644ca867f11461ad44cc48a39f5a360244dc3ab01fe1a84163896c913303fc43b889912660eac44e8431021212ec27c8db50fea1fdc4d193b725824d4c18e8d39280a051c4d084d7014a58647598995099228ba44cc87701fe22fc433487781fe2252439c0f9090121c60fe88e08f5b0cf4007802101f25b6423f469181fe2622246c0ff118512161dc8485091a1c343fa848709f10fc61dc86c32a8d0eae4ce80ff81fe21dc45280ff07e227b447b83ab11b234e44fa86c7113a22fc49f944b061a441c42789d726e2586cacb89ce87e323dc1d580ff113a236427a8d3913ea1a4408482c713025b4418584c30982273c4f383f100ce17f438a896287e30cf4a0284d709ca5474492941313ae02843d643ab81fe23dc44e83ab13da22941f884c12c32133c26b8d3f11b10fc64f988a510e20bd409486c5067a0d044f3845f0966132c80c87f50fee275c3d593530db616d446c8877117e11444f1893f07e2249417984d7060e5012438c43110ee) (q (ReplayFast.packedGroup 6 0x5cb467e8c4f1b571964698c53d0a764dca67ed23b247218bc8f447a58d96301435084bb09ba13cc38b82cb066e046c69884af261e33f2080cda90d9613945ac8b6915c20c745cd8dab168e36cc3d28143142a0404a8c8c5906122c726d9c6cb16b22b8427286c118ce37f49cc4dab8d96432c57047238d9637a457086d109ca1c8c0b082808e4737a46d987230e4e36a436584e51d1e2d1ca998daa9d1f04541618149058a094a6d5c6cb1bd22e6c5ac8da91b661c6439386d109aa52945c8950f13a254d499489012ada36acb3285410bbe08444934dfd86122c74a8c8a149bd31c9c6d984e5280a1b2c1638c050d961c9c2729405182e1b2c6d487271b661394a0282c70da20a0439184dd09aa13cc13b88db11ba314c25d94a50d4231242608d7701ee03d451582cb0236047c69884af0ac21234bbb8bdc9b671c9c36584e516d250146134db184ee0c248d6939d22ed0d4628284dd09aa55b49b9801301c60d445254dab89aa1b2ca1387ad0e461b4434993812ada15840718d1c9b531b2c2728da917e250145994da98d96376c18e8bf080b3159402c47af8e36499211ec23d0f5d368e63081249b2715841be4d8188220df26bbc4c1265135ce34086891c6935863dc91849a7f1394a024d358a8a5562697c2c9156d348e38d8142847b08f41198d19a11a25648d54d1788ce57da248c491179d33c61248f9c997f09146184cbb83f23daa0b6c16d00125ab22ccc3a70b31321e317859b07b6171262ecc5d0346068476f4c5d9daa069c78c4439832a10e255dc19d0afd2ac6125820511252a3600886248ef710543278fec849f0adc1278f26893f158c1288190892b06acaf74439833a3c6216ac2212b9909b61368f0b0872347c1368f0b087200e479884db08ca118423384d11e7e0b5479d8eeb12da3d1454681b31e024c042358f4107f20f6c65f8de7033a0a447928f3305620a0a16ac46104da3c2c9718439073e519c16a84db09a20fdc105932488730b54798826d1e16136c232846109a23b6c24f8f3f092a069c1058eeb1e8218e421c8f3b28ce4b8c1fb844d089e531455d8a73141e1a1c7a2443987b610e224fc26d1e160b5476d8f3109b61184268853f13ca06d42318f4502d64bd4b5f80071dd6082c79d83f91e023d041ed846b197e379c0cd82911e4a3ccc1588ab8892b3cfc1368f0b05aa3b6c24f8495264a3cec1d8838515621a64b5c8f450ef63c02558cf3b1dd63cc426d84d11e820fe40fc8d348ef73b6c1368f0b264a3cec1c28f31034e11842358cbb24ce39da16ac2d51dd5118e0da870885ab09b478582d51db600e40d9845685ab09b478582d51e4a06a4231803d2f565d2a231cf37026e3c0216acf3708ca119c98b8f3304da3c2c23082d5051653147a242d59e62066c02f826d1e16118424f849505aa118c933877b28ce4b8c992965507651dee79f805f093e125479d83b1070a373a231cf3f00be09b4785849f092a4bd479d83b1070a321a16ac26d1e16118429f8463036a2794b5f8f3b19120b547a2446384da3c2c0a9846508c61184a3392e3264a4bd42c585d1042515fe2a997c8850f14ac0cc85530afd09b61368a8d1e0204c4775426d9e623b6c015828703b2068462e87730ef61dd440887b70f2633c479e8ab11e8618d4689826d1e4a08641158f39130a3cfc29583872b952ac676d8cf11e7a00ac0d08c5d0eea1e4c14381d915623cfc31e827295633b6c6788f3d0056068462e87790eae11842ab8d17156205540068f25009201941bf83831bfa3cea68bc28702b60842678cedb0056068462e87790eae33c4af28efc99e33b6c6918cf11e7e345c01581a118ba1de43ab8d191e4a01240314d179db6348c6788f3f06fe345c7a14d239db600ac0d08c5d0ef21d5c143815b15023bf4108806500923c946918f3f0a72194c98d4d239e620a1c0ec815b1dd60844a318f430c6651c2678c28702b633c41084d19835e094a68bc02b034231743ba87930ee6204414381d91a263c940d7855d0b263d04317826d043208b497e8efc8b2714e432985929a27089cb9d4cf188c20dfc1c28f3b07d60d6a62ec28703b24a4429a852b1e8a279479f4a8d88c2119c5464675870a19d25d0c46508c21a5a4f2c46508c22792143cf31050e07c477542d588d63c02143cf31050e3d1c19b83bc850f0a1c79f81a31e6e07bc23082d4850f3cdc0f78461050e3c940ca82d591c2499c1de42879e6e07bc0d788e103423b6cad682b705623ce4799828705aa33c2558c46508c614e4a3c4a81808e019234cc6f90d311f6e24a9694887f0d1c3ed843e94c713a41fb4a2f83ba416a4fbcf8f03c23e5a4fad01503c240720f5c9f513ee40840f5903893ef08040f6919a93eb410c8d281e923e127ce4f981f103f2077c88649f393e6403c0ed902e93e707840f9900093e34b9c7e993728d33150434c49efa32e4a2c0cf8fdc818f005c00e80c693d327a4836927507b249e24f6c4f1093e106427349e993d24a041eb907c93d30f541ed907293cf0c9cb76832c93cb14ec34b495f8e9220522cfc74d0b8d071e2cf82332b824ba40e349378d564c7a459d6472079222e25d935f2879216e49b88b310b603fc05c8067028e04244454349870a0d223bfc4ad1bd11a2e4af97b08ceb00b43bf4439805a19d21c7c2910d15052e21c838e806b) (ReplayFast.packedGroup 6 0x58a38bc05902264abc07482c50da24c6436595730b6a1abc07f8921018e1ad40808d9105ea1b4c36084dd09aa13cc36d88410fc6058cab7969309021264291924d2cd1058e4a98059018e1ad46c8810109ca1e9434093b515d90516272814502c21b2c368957300b2044c18d86b50e461fb20a2ceeb09ca044c02c831b1dfa432c272811300b203fc490831b0d6a13540a19535028a127405e8163066e1fb4ac2821682c7044c27280590636051407f89212a6a02f438b86d121960a047759519018e1ad40808d9105ea1b2c27084d5060a53cc12c82d705a206a450891510b76058c57e4efda8a61cc2775c05902260c6c38c83391dd6240408986d1124203fc30b86cb060a3bf402c811306361ad436886cb0e4659942a082109dfb1ad427281610fd93bae08984e500b20c6c0a24aed971a2e3c9cf883f0fe65bd49338aec99fb1b4436986172aa5248635a805902261394440951910a1044e35a8d9102021b044a9811312421a445a088fb171d248608989530d6a04046c882f509ca1b0467e80f312421e9267ec4e502c22b6a173c7ab05cd044e0898953018e1ad40808d9105ea138456e8adf09764e7c70f884113f22b5c9b893950ffe2b52089c059063a1ad436886cb2196139426a81432a6a1c8c24e8113122e1a4cb32853b2652064407c883719f9254e77586b509ca254a775c6b5159922c64588bde9dbf28445638edb142518b63168a109db71a042ba8dfc9b671a0456f4dab854a2bda063c6b500b21b4436584e509aa1ce4063831d1b56432ca878143028a12b408987310c1a36cc06587af26521fb26d5c0590d6a59746d587ec9dab05540ab82589b57016439c80c726da126c272887701fe1ad436584d5284e36aa699c6d10da64dacaa940c7818e1ad46c881011a663ace56f88fb159d34ce35a80c719412ede13b8c6a818f1ad444080c68baf175c098905120ce0b6c81945d7a1c242f416d90d0818f1b4402c87392f021384b2e80c70bae4daa46ec6810f49175e35a8acd00b21ce418b86b50202364436588dd0d0227e41628339060a175c5638dfd0ad615e4b818ad491bb1ad427287a48d6b3acc6c8810105ea34cc02c86b51daa09dc368828111f613946c18bb717b61b4c76d872711b93b6e6c881011a66016435a8ed50da20a0447d84e51b062edc5ed87391a7d2ede0808d9105ea01642728d830d6a34cc76a88fb176e235c46c87390da61b2c18d860f1a46554c2eb97dc976f235c46c82770e7204a436886d30d961b0426a85812ca230cc5db84b918d62f6c18d860f2936554c24d823d188e52ec07994f098d70c240ba8c6a9dab13946c18c0309761a049cf8841107e287c9b887f309f210a4b9393d7174e5c245fc4d3380b213946c188bb0202364402c84e51b061ad439c88b705ea1b2c36084dd09e63acc5ef958717de01e45d28d33296e13046d596b317a222c40ba82ef2fcd3ace16380589d1f17741fb4dfdaca64e426bbc11f01a91ad66fe84e500b2360c6c881010d6a313445ec8fb058e2d0a35ac1011b2201646fe84e51b061b4436582c70d821a4426a82810d6a23ec6238d7701ea03dc51482770982236446b82f5025222f461993950fea1fdc3d59353243a0b9cb8f95130db60c240de8bcb0ce616d45ed93732aa208449aa92f4917b235c57d80e718720c142f685bb24451ad617a88bd18061ad425d939f1c3e210450f8bfb26e22bec9ca8bf89c3f10ec87e94fc9bfb01642728d8317da016416384e51b0604046c88bdf17de561c50e84bb00f22e94bb28575105a24449a9843d2e3e2f940738bbe9ad7165c92e495382c2328202cc05909ca254c15082ce92a72b4c0b08b388f5f0024a1c4725859228da02cc7af09aa1b2c3688d7701ee03d4260961912a60c040808d9100b2288c6128681273e23ec41f8bf70fe60b245d597092dea306c9eb8c2280b30bd436984e509c2137426a84f302120584a0281410e361c9c3928325256e01644ac80571ad62a844e193f89ad723ecb518d6a8f5f254c36583010202364417a84e50d820e6434a87af184a3084079892092a71b2c4a983990d2a1b2c18081011b220bd42728be30f5f1ebca02495392a2254c36886cb09ca13546bb80f501ee2f8c5348de982122ebc9fc4db3863a1ce436886d30d96139426a81612a32543ca9a89d106721fb4ab68959060a5b6c3494dab8e721b4c26a831b0c1e08f4aa940c7867e03fc4ad80c70c1a109a6d4c17522e5364608084e50d8236447278dbd0d020be436c883f0fe6302425d972902c238126c8c4e51b2236a46c18be09b532c8c6c8c1011b222d5c17c84e50d821a0425d86d9107e2b443f981612e522cda6c8c4e51b0636a41638d909b530be436086d90d0230526c8c83f0fe6305425d972917e934fe13b93569a471ce4a804d19a4e60cdc9214cfd83760b423d2c16115bd1c8e27284d5028654d424e956c847b5cb46d5410189ca04043d28d8302021e9408484e51a4636a43658e5105da0c043d287230da21b4c36098030502387c13b922519fa0c1c19292ad047a364267ec7a51a7e04023d2c7231b521b4436986cb184e305c17687a5062e0c6c1408c0517ba09dc46ec333244a4784110822d1a311e966d486cb182e0bb446e8c2711b6040439186d10da6135462982c705023014a528277189213046bb87a52aa6)))) (q (q (ReplayFast.packedGroup 6 0xd3c4b489610d3e244c4a5892a92271b1c0df830d2eae522a3d2c0ff0172217a1a7cc890212050c27181472a6a34e44a78d551b820a849a3884f26e238fc3d29511018a02f45378431085a10d45358a6d14e60d3c48947a58542296442280b91aba10c42168d592e921e9271fc4cb1c7e358c25d84f89c7f04240a184d72a6a5444bf68a0e9b8332240848e3f2a22370271fc2c71aa537061638a649aab359ca888a78991304244a78d39267e0bf410c81cf037e0cdc16391cb29ea32246dd494f929a253c5f08d391b9a299c59188bf021235546e4869f0666050c0a388450f86029405c8dc51b8636d42fe8dbf1c7e5d242168dc09d672f3c1858bc29bfb0c2c5f04db189d64c94c008ce89b3313ac2404d91807206ac0b44d7ba16607e47f74d6da34e40cc0fc91d89ab7356c0ef81ed2189356e7f881e11ff52c1e0e881cf0a0e2c1a66dd80126e533660ed81e122a5327e0ed81f12069325e89191a903ca412264ac5a10c8a4c9a35ac6b5192a07fc9a14c95a006079c8104c93991235541858d5299130c341878dac98fb31f488b4c83a022077c8874c81a98e165263ed1f903ce4672387c0090e1d31d6809912303be4442578cd1715e131ce2838509280e0752638cc712282076c8e24c7183c254ea5eac03902d12f26140827f0a2e00640ea4afd899e136437f4af182ee139a576d16503e607c483e4ae78616296a53fc7af2f8253e2531c6a10cf9297629f859092a72bc4573830d15d5033602680cd019604b4a028cd8928b14e4bb44921ad6a2e8a479c8f318e631d41858c7e91e723cc1868309193523ce649830f195523c6af18ba291df4d1c17a8a7e91d723ac4778ca719b6325ca958c8c91d723bc25d88f111d6326c47d8c9091d723bc25d88f12d3623ac9d58c8091d7237408488ef097623c409482f52d3213d447d830b268e23a44758a3114b62124a888c8918ce31c423084c10f860b94b598333066a461410d91f691e3320c9e28caa91df23746c1892105d623bc64988f311e2320c65286a10d0219f4a598953193a327cba4959291df042418e814705d61b140e188fb0d2223bc4768a330f863252490c8dd02120c740a38d83025604b427289d30e7255849c1872f0d3a1aa43128283128a24844a9c9311469251646e8d8309ca0c7439c872f0c1a03fc095810927061aa414189d3025a189434e81472ac21b540588339060a248449888f12c46008c0b396dc9263042418e81470cf6070a490cca7192e31f46d88c8c88e303cc23848dd97562b1c36a92b1174a2ea45d388fb177121de26193fc90b717744f184512e6a084c971958114c516e62dc89448f4b35ec6cc8d6d2a56356a38bcb0f0e2e35fa3cec4e309ae111405c83f30076035a3bfc0752a351c8e05c80da8e2f297438b8d7d1262216c6bc8bd500ce1f0a38bcd5501e635e438b89291ad11c5e1638b0e8dbb1a7ca5a46d380ce50121d5c69f2aea0eaa360c15d01f7440c889900303da1ad437c91212ada0a4407d909c8d6b27cc88e91a503ca410a349d65b03a1159e95596ae8a9b2f5c5fb83091811151eb5996f6829350cc0a4447389d65b9a16bc24d009a105406982d687df18acaf843518c5650fa16bc09501950a7603185672b81071e29581a52521065e3aa97d4830b141478d4163833e08cc0884145811e065c0f281c6822713b41fb4111804e5ba2080c4ed07e5031e07f86212942187202cc54504160fba029c4e50202364435a80c70226014c43b805905ea12ec4fc8add2ee6387c56b40598226014c27288770d6a2b7a029c9530d6a364408081451d66254c02c80c70d6a364408086d10d96139436084d5058a014c08881850f4a1a040b1418589aa1b2c36886b500b20b14029814512a6031c6c8810109ca4ca425f87a50d022eb46fe4163a6a22bb2088c4b12652020e25994d480a71ad407d86d1263203bc08886af01fe254c490805902260c6c063810109ca014c24e84bf08e611d41618597030e4e042a6815b11ba254c0808d9105ea0a7c3ce883f2a25014e35a80fb0da24c6435780ff12420164089831b0da61b2c26a84f302c60d44b3281011b22016435a80c702260c6c0a286d12632135407d86cb0da6248407f86af02c634c427983510a8e1414088895309ba0a743bf9063095e135436586d30da21ad408980590636248407f86af2632058c27980fb06a2151c28281850222051427083f90d2620dc029808305ae091406d469389c2135408886cb0da61b4435a811300b20c6c49080ff0d5e4c640b184f301f60d442a383f91a620514063945f05ae091406a42d78da24c6402c81130636031c35a81011b221b2c108830505ae277c5e48afc853b1ebc07f82c3105e00dcaa284e109aa0fe422a80df1dbd058e07d85230d26061cab680e30585044635780ff12a6248402c811306361ad436886d30d961354ab9871702c6148c30b9553030e0b0c12c82c5066e1274088915b051255b407d416382261c5c0c286cb0da255cc2da86af028a254c02c831b018e1ad40808d9105ea139436084f3058a058c07780fb06a2127425f82c320161e9476f868101be035436e8455048a20fc2f1879d060a0a7492182db2381058e2da84d502c51c5e2da80ff1242044c36884d526321c5c30b8163ad26254c35a81011b220bd427286c10f4a1a0436e88410fc6) (ReplayFast.packedGroup 6 0x160e2c1910b03de07d48094583a0c244f40f891f689471ebc00c800909d655b46cc84bf1a0d0c4e0ac890b2ec21f4a16dc61101fe582215fc44b10790af6a6e82bd20be077c8e042bd83ea077481942ad8b064f7212ec25d033a066c7ca425d9f1a069c80d41eb9f22405c0cf9040822f0364480865c81a307ac068811703be28ba08bc0d1237a07d481740d183ee07e40f09024803f007c19980d1003e045c39d825d0bb61c0413ec96d01a9045e08b873b058a007c18981d904ba07646e094e081a3007c06881d904fa33c419994e084fb1cec12e4237aa9a05ac40c86592b1a1414283862681a3007c18983150e76045c11b85db05fa1c0416282ad12da5a1400394ab01a108de11b801e84bb0ccc16297da822f007c1898117046f0c5456441178e76176c17e95eb1a221c0410796112a72560436780fb88c225f200fc73b06720bf41628605003e03ec32c865d02d6114c225964301fe045c35a8ac909ea4da46378115298202ac05884e309ca09f437f800d0a762bc449b85950aba0b0a08bc73b058a0ce417e801f01f619640b5860526ce555412e8d9081f7007c39d833905fa0b1430293672a9a03ecaaa825d15922b2c39d8339069e09744ee892102ba098488f823f210903ee39d83390dd61be400f82fd058a181408b823701f62b2495c80b1015609f607f80d1110a208a11bc0ad017602cc12c80ff02aa061c13e93d881f71cec19c82fd058a553430285d9022e27741a786f90dfa0ba49b382370ca6037c026808729d6254c1d4815d19d21824a9a92b9015603fc011815901f609846418b1b0d0e24e211bc73b06720d3c08b82fd058a553437586fd003e18149b3865f08a6112c06980ff13ba254c4038ed702aa0af415882bf00aa21140688019259e418c62e86c0822f1cec19c82fd058a553400f86050946045c0c3855d0cbe034c16d88e115e658dc7d58237034a06849074237a2aa08dc88842db86720bf4162954d26ce0d3c4ee895302ba31d208bc4a300161cec19c82fd058a1be437e801f0c0a0ba412c86df093a0454ab682db15922b7c1a7815d022d128e007800d0ba61cec19c86eb0df2007c16293d90d5619c415884a301a601d42ca865e8947007c39d833905fa0b1430282592a9a0b6c2518af32fce3eac3f091010446448a251c34f02ba3e94880819b22450b6e19c82fd058a4d9c47089530d71007e39d833905b6007c308860b015a02cc07f84a30df21bac32485ab2ec24f6406f803704f916ae66c873b06720b14443801f0c160b6c056861101fe128c2ec85ab0c92174c37586f90dfa02cc1a782e9094e18240ae926f0eca09f445793d884fb147c355827d00451d96006800b27b204bc23294288c13045c56f44a7a6f2366406f84bf2bbd128e66c873b0672221c1a782fd058a181417486b502b64c9497b974b15be366408bc7a115b502be14782912151007e66c888705b61cec162833905fa4d9c08b844b015e007c4a7816b0cc1007e30484f10dfa1be437585d90ba6521c00f812f2866128468b876509465d0a00fc01f10521aac13ec27d0ce1045e9b3873b058a221c66c8d5d05b6094c19c82fd0c4e14142ab8819284a253c37e86eb022e1b7c009801901a1045e25184a7022e50cc04980d09abb1cec19c82fd0a0e172440c894e99b3221c39d82c505b6094c19c82fd0c0a4d9c27a953526d231bc08a94c12572137c36f862702ca4e3ca9c82c309363572443c73b058a0b6c129833905fa4d9c4708ac92a6a4da4637811529824ae444384e52c7633649c786270dbf144435886de99b3530408a8c6f2a6a4b5c161849b0d62189c283851b2a7221143bf88370b2a201a16dc73b06720bf416293672aaa0b6c6388cd91b232b244a7c73b06720bf44a7834e99b3192406d494f8c0a253a638c169007203524a7cc7119b2248216dd5550e760ce417e82c50c0a095c308860b02aa0ac415f80ff0eca253c564834f18e2177c6c882db222246a40f991da9b232ea466cc15d22223364891494f9b2203523b2c6f90dd6253a302cc891b82036c775845300125ab40ea86050ec9322604a89012d5a32240ea4eeb9b82036c06a8453010e004402881d50c0a097a6e0c1cf1f3a036c06a80110012114c0434d5d89d60bf46d8956d0df21ad248ac44b0841124e05b95110926245424e926711ce555a583c00d003e03f24a7c67127b10d3e583834f159a3bac19b8dc1129e20ac3fa807906660b1c5d28bdf17de12ec27c86b92fce4f4421492472799253e9ae834f129e3baca1b8bee960f0d3c6ae8bec8067596c0b9936719e21a4cb468893039e2c1c2878011032200ca775c9f31dd5057e009800701f900ce0af80329dd70d3c5f9436381e60d8c9da4edf817a4b1a71fd4c1122a02dcb8d4c7d898236c2638cc7118f935761a78acd13e62fcc6ae8dc19bfa0b1c5ef4d5d869e27cc5f9894f0d8e2b3450e812905d22fbc34f84bb122654b49ba8bd117ca10d403e94cf17d13566b2d81730e6e46a45838cf10d265a34449912326aa035499b815e9aab01f4b9c4c898cba1964229964293e70ccc0b9434f93e60d3c50094c1194127ce1a78d39129e0ba459a8b0b12c22cc24b4c0b92d051ad64f986b4869f0ccc1a7496182521a7c489494b8252244a495c1cf1f3a1e9604c8140869f042469c894f05d2050c0a381270f4a)) (q (ReplayFast.packedGroup 6 0x2be17e85ad248e1ed45e4834f046e05747948313015e0d7437486fb0ace3c1c21c8f0c8627401488981f9225508de071892281371cec00f82fd01361aec32c86c1066605cc22582cb0c521b5441e80d50f7224b41a786b5264a4bdc0b485f1046e009410c834b0afe24846b683132c8a46648d290b307b60e3a496c8e12fce201c11b8919917e0ab241ec11d00e2048c0698169028e1ad45df85d72f420a043d3866d0a222bf491746c1858e007a35dc01f058e1cec00f82fd0596026c326814f0d760cccb218c892cf656b406a46bb8e76007c17e82cb02d6053c35a85df85fa0b2c0b5833302e613845df85d705021424bf045d7855a5be2270c8bf02fa0a9441e8ce08137007c16582fd029e1cec330865d0c121b040b585952c861424285850d0a760ccc163817309c20a0404d88e12fce0ab429acccb117e189a156ceb317810aa62768595120614ecaa0414fa7ae007a071cba904ee2e9a04dc34f0bbe02bc35d401f803e0bf404d85db0425007e04d801f0e7618a436a80e3029e0aa457a85d7055a2b240c988a3236644bc8f482730f2a1e4c3bb88010a6a530ca6b9291255248cc7e58025247201fca3d45358a6214d491c923d0bb2172499648a3914609fa2ebcaf904ee2bda154c0e3029e026c35a85d90b924cb41a7801f0e760aa49b781e5894e175c48c81e518e9246663a828f03b6411a2ebcc75051e40cc0f8828f234d129e48c892c8553038c0a7809b0d6a17642e4932d129e499c2518461066651a437586fd0ba6064c1a7801f0e7618a49bc8d99094e125c24e8d070896192400593af04fe04bca8882a91232254a154ca2f0552175c38b4a2f851e0a447f5909b213a3b8485249f781fe16ac27880b9290d27d606f88070c9209644794953a20a46c414c90b4929f007c168414f81c6026c00f873b0c524c942f8814f25ee05ac0b4954d18e25d2c01c865904a60ccc0b9823704320ab41a7834b0afe35b4490831323320a44859492184ba40821a5cd5b069619a40f08f91202e40f482081eb2b5519a683d8291209d0d2e0ef81ed23ca0a44909414f81c6499c39d81b5284a19a40d980d5066601e40d4801f0be24c9404d862906962bdc56480b715e620ec69f90492352480c0a792148697038c933873b036a50943348333035206cc0c99325013618a41a5857e8cd313ac2e49689265a547a2bfc57f2c8a00c418991a523463ecc8ac852f070a0462189c1f9149a474c8b08fb904460c4a2bfd021205e40b47c790152052409c11195aa8697038c1999267035206cc0da801f0be24c940a9809b0e7618a42bf8d990df21524346865905b619a449089f703c227d41a590749243405c81b9431207519a60ef81ed23f245bca1891e48aff038c39d80590afe41f40f090488aff077c0f6921488eb067413ec22504f90c4e0d383128697069c10d8313a52a200a13ed2950afd046602485532a61038e13e809b003e1cec1a594e11242253c302929312a601e418987af27121a3c23a88e702321b9c334855f0cb2038c2b1813d80da06ea08cc73b0696026ca708921003e09f44a786052526254c03c94a9271211d4473868f0f5e0c4c2758461284a1c142e482bf27b20f3453f84e7000e002c03981bb0aca046409e83388abf1b9c33486590ac2157c68e4953803e0d2c04d94e10559248604d834b29c2007c39d8921129f499c15649218c0a0a043e98ca086971cec4a9809b01a2253ca6d93251242064c314926700f211a466989eb04e61e543df834b05da2be21a5d061069649824f5d1f712fb04cc8644953929e15240b88039001e24840a9827d0e76172406f9267035219243028db10a46126424d8568929f4c9439d87012d72248449ccd9924cd16ae1a085aa92431cecbed4915a34641040f491ee915f47ac81e81e9233d221e0ef81f5237509f613e88af110d242e48591c303ea40d2485c1df03ba4182457d5f901bd221e04d801f29c2221c156483d843257f441e488784fa553a41ec83b235245cc11791fe907720ec8c4821d22c520ee10d8223239520a640787908ecb02a43b487968bff13f42ff44e18aba56b4b9880dc89275a0424996eb23ed124ea5381dd2245107e19f8341083e03fa156cdab159109f6329844b01fe026c00f80d104fa06d4168427d8e761fb4a4884eb0e0a0b4418982ac813709f400f873b013620ec275938f0d264aac0e895191109026e13e809b25b21d9439d86f90dd21bec3608453092616b444981d504961384933882889271cec13e809b0df21b0422986fb0dd24b643b286590a76124c28794df09c20752249c09b04fa1bec374876525b21cec37c86c108a6196441e84e1039e596c00f8333092622165668ae3159e54ac568483d8a761cec13e809b0df21b0422989ea8137026c275883b803e1fb204dc73b1076026c382483b813609f4be9809500120044be2873b0672036c06a824b08a620ec0434765a5b2316a04dc27d0bb217240ea80950136036c229876524ce13ac25186e709c120a62d68f1503aa002477548238312201a3b2c1d50022002404a808701a91b0632e8f1501b5138600480990f5e1f6ca0c427d803e0b4439d82fd0672176c380815724ce13ac347951d09c21b3c13e8249049616ac156865884fb58444ac827c8c1319742ab86608c0b13ac366868d0e0516ae19f891501fd) (q (ReplayFast.packedGroup 6 0x4e54ba48b6c9087210c58b48a3a896522c34f8ec490ef1b1c3628ece90872e345c9944b15b6213c08a831526e2020c27c8435028e283c05c8b82907b1fb42f88b63103e208e35783170e72014c396481f97261b1c58b8b8f165a0c34a1a8849141e4d4c00f939f1721204e22889e3284a566406f470585ea3a5237bc30d1d2d1b3eb8f884305e51b365c78b41165a23ec5c88d3915b51b0627682fd0bca59fa308c309244d17c65a986110be11aeea608a0e8c2330443048e4a8c1711446724609917e283a2f8cb53092217c4725460788a2211403880de8be330442f88e631cca12ec30384f90ff21fcc30482c71c11182625d976524ce328a303c43d086a283c72b93931cb917c660882c71cca04246be8e090be239a469c831d1b061ce4733814709ca55849338ca31b8a1a540ba8681232d17c625d814d1cce4f146e2414d829a283a2efcc2f086a4e2c61f45d58b9617522ebc9e325ea5cd22e8c43d103d15fe350947f0cfa156c617455f8976211c42587f32eca499c5d9455b9aaa283a2a3c5fd287914d621a97d089c317440e68212894f275c422449189223a02250c0c52aca598a248cb790922129c2508eb8899f006c50744a7986e3a0472d8d391d6e3ad42538e2911f6379a253c2c716f1128672d952b1bcd12461638e28887301f443b438fae42213a1aec31510890d6eac289f12d0a5d7a1a5d4e1041a2382198cdbd05ea376a16cc949129a0b6447442bf80da0372156c60d0135038e05c844b01b5026e05c844b0846204c27197ba8037038c00d86530136037a0a7d21b22ae06847ee409b8036007c04d82cb029e038c2e985950ab614449f4814d0e7601c408f811d0246346c68e94192ef9006e07185db003e0b2c39d954d00360ab4840921b22ae57fc94542ad81c6176c156801f0596053c163814d11c20afc1988cf719ea33bc21b85791a950cc639d801f029e026c16582c701c6176caa6801b055a0afc47093890d0e4dbc1408fb70c0a15e469b42bf9a1a0a945e542ad81c6176c00f809b05961cecaa6858283cb079415681ef03e2417a156d00d23e9079689d912103ea404200dc0e30bb6007c04d82cb0e7655342e485d3029a0b1c19c814f0dee006c28885130a2a1a5c15f818b03ca3b5c77741e5a806130423085150a26037c06a864903ca03dcaa881d129c2151a0f2c4c128323ebca358125000e00242b481092b91062e26081e48037038c37b801f0ba605340a7818b0c92006c34b84c101be079608f90a68037062c39d801f0136038c2e4801b0c9207943088339058e147c28e85350661079619c86272182036a0c5c0e30dce1bdc2ed801f01360b2c39d954d0b92174c0a682c70cbe112c07f818b02ae07544b1852300220264232818f1de6139a0c5c01f0136038c2ed82cb2a9a062c0f242a9892623820c5c2c7059622fc0c594e111c2201c08f829283cb1cec32f801b003e026c16380e30bb60b2caa6833906620794b98818f00d603520f2c25b01a6273200dc73b2af6038c2e4801f01361cec4ad8d39067213cc2e986f7029a053c0f292d3093612b425084a927d6247400d83cd025e4ada0f2c2c706720ab40f2811f024608dc853978c83cb192406f40e3803e026c16382cb0e760ce438080e30cc21964225899d01fe079415484cf09a213aca9c82ad046e035412a86271a722564b0297ab01a2115cb7b42ad8e52199c35942a9803e1cec04d8339058e038c330844b01fe079432c87052cfe137426c86cd0d9e189c359825501aa08de091922e83cb1cec32c87010a0a144428a860b0c0e1a5c27584c10e0a0cc4084855e81c71cec04d8701003e0b1c1658339029e52449f4859529be156c27584c119f21c143d38d1d0236047408494e301c61f4c5df414d803e0b2c0a7873b08a250942ec86090551026e0a7873b003e026c22894250bb218242ec873b05960aa2071c0d519e21ad204dc09b05fa1cec00f833305960b1c08d811f02e65d2c07188e1029a22fc27081470162208a0a6c2ad1faa45a40d0914481c71cec00f809b05fa0b2cba5811f01c6035464486b481c7026c17e814f0e76007c2e4932d0dd65ae44a3870f03aa0b1c9b780e303ca0d3a071c01f01360bf439d811f01be194c06a82c7066605cc16596b911c224b4b1b891919bd026e00f82c7013502be14c91e68137026c2e485d905fa4cb400f814f0e761bac4a382cb2a9a02bc1a78237066605cc071815d215204ec89740e385960d2c45f835b1912036c22580e3029a2ec47d495c517750d6e07184a68697074447989dc86273bfc78882911e3d08de00f809b0dd60bf4165873b2a9a1bf42e485d9265a02bc1a78bc904fe004c1408511031e0ccc33694ff13ee05640a785d30b2a27744fa812300162114075810700325e847a48c75095e48bca14815d13da58d447840af81361bf437582fd003e0b2c39d954d0bb2053c47085df046e02bc19997a1050219b413f88a302e614440098019020e03ac0c788072fce3ca40918491095e48bca148bbd13da58d211bc2fd0bb21724996873b0dd6251c1ad8cf719f633d4b1c8cfe815f1cec00f814f0bbe0bf404d86fd0dd627dc165954d0b920ccc0b996f90bae22fc0849535054a4d940e88cdf121e31844fa409b803e0b2c17e873b0d761964360809b1792224c3da965b117e092c05785d7177d) (ReplayFast.packedGroup 6 0x1fdc9db935313221a6a1dcc12912561b3c35d8614871b3114608801f07720dbc248843b188e1b1c25d869f26ea0b1c1c643b9988a0ee41b78491189610ec9b38bff24ce2ecc62385751a95080e05082f10b7e06fc13182030f161e343d587cf07c218421dcca0f18220ee42038c448d770bd4244c4bb1c3d101e00f82c70d760dbc2488c4917fe2f6417a8407061253b461780e7178d0ee61dc965b18950ee65078c49003e0dbc1dc86cd0922304417a848918891b3603e94ce891353f442093711c3e4e5425d8eaa880f5c64a7e43b9987e312435d8491080e01f4608842d05ea31141dc94fd1a9a20e424493b72841101e35d84551822124421682f5188a0ee4a7e8d4d107212249db8e5f080d10361dc85fd2b462124206884c8d7704a460846418d4e34822ead66308b11286029969c803f2d4c25085d51722007c50744a18baa020c1b78491171e2e345c895910fea4d743208b930d8e4d1ca1b944b289250ec56d8b41060e2c5c5c185f3022a53042504641a6ce1b322eac5d516a508fe114823f0c81175637b836f0922020c3628a0f0d761ce43d98adb171e2d045c994b10baa0c2c58b9375220e10a43918b828f67207ca608ada8d77020c35d46f78daa020c1b7849116a61a5409486c5141e1fb45c78b2d0d022b6c7c392b920322e0a35dc2f51c3e2e32089c3b70225181e0ec83048be334ccbae44cd818a051a263ce3d28950e361858bfe86df0f3c0a6c5f1092205341c6884306de131c266455b8bca1b2ca27832302121abcba184ed26ca601cbd2860702c1133608489b5136e3a442ad84cd077a1aec19186cb1d26513c25d85f3141e204c4228161028e13e4ba4879d014a1fd473b94151d111aee7488e970d8e283ca608d8b0dee38cca25455b8ab6058427287452671156e74a8e911d2e283c40994c11b1617dc4458e92899b1334191855b136e26d408486cb289e0c8c2f284ed02c24cfc507860789c6189442283f92e921aea266ce911d2e13343fa935d2896362c18f855baf72283a266d3951cee133450744c786de0534421838d0be212442ad9767136a26dc1de84c70f660c8c3038a0e8f673a5436281291d2e22846c586f705e6319c42487112b4617cc744809b141d131e094959b1d2e22846c589130d3e3a4a253c45101be047c3ea43ffaa6a02f40a3436f90860e340a685f109220ffc1b797671c32042474883bd141e204c25398071b1624ac13181bf05fe466a253c4a71d2e1b1c353937509763a4a1b7c3ff0be20e342488e910f66283a082c4c70d921d2c082836f0fcd1ece70c87b31d2a3a4c47d8dd4902710f421a8e7727263a223d9d74d1d1210d474984bb0d4213e43fc87f32eca32cc9508705a72e39da266c5e52e9a113c0898e89076e587a1ffc5f1071a210c0a684910ab604a470c88130e0a0c0c0848e95077a1b144508d8b06120bcc0df889f0f621ecc74b93711d2612ec27c8a0f1256470c8da8f350e42133404d91bf07fe3a22450c9b7136a23aa2adc4910ab605323eac5dd08a2278c9ea87d48ab71774507845113c6156c9eb86ba9027504c70c8129136a204cbb388a111d7182c50748a1877a362c44f93cb1d2d227e3538912902726d4a0985d91026283c39a84510c16044c19484e32809204e4098a0e90870e3461047d58ab61aea2afd4771b3d156e06f80db2b32240432d44a786163a5a1c6c14d0be21244253855f071a156a30ace371d8e249c6d083090c291b3e71a8ec51a8a3b2c6cf83090d9d156e084831d028e283c05c88bf014a34e42ad8ea50afe12ec27c87f50fee4edc9a9869b273e070a34dcec71b423afc34d8eac8aff3a947628d9f1d7a351c755455f892217c40a684a7058e0e345078c45188e2ffc2af857f1891157eb2d86c117b22f1c13181bf1ab10e3639c855f063a34e4507838d2fb9157e163855e871b0e34b89455f941e311c5ff801b189223ec5f544a7892217c40a684a70abe283c08488bf058e1f547648e391d9a12ec42184f90ff21fcc425d76524ce3342421cec9085210d44218ec08fab22fc08485df09761a2c427937109f210a43ea8843a6ca0f0405c953d13020504210978902561e742b0861f0a36008a3ead79d2a561f545a1468ba68e228c6b745df9c6a54ac6fa455f89220b1c5078c45188e312c5ff84bb0d3e157c363830b2a5a2f642ef9374894f283c0a682c70be2006c43b8491029a129c345883d9d9e38e476688fb1bf11a2e45f868b12ee25e471a8d6f19961a7c7168db50ab6388a345c01b08a204a4185952b268e21243b68c6726a61a2c0778df705ea1b6c17281390b6a06f40f693d72e4e5c4415286bba5c60842345d34710961fcca95801b05964f5434588eb1bea51cc6ef468b9d963ab4a398cce894f2ffc625952b17d50e3622885dd13c65664330414d96c620f42f88491029a283c5c688a1113e1a2cbb98b83086a020c5c78adb09f202dc25387f916da1f2406a857307191a2e56d86bb0bab2e4c3638842894f0c64253414d907a12440a687390636183c39884a9290a03fc356869d29321b4444f8b8f0d16175421489571a45053641e814d0d762b6a0a6c5f1092220f40a688771087020c5a08b93269e2b6c1859375141e10a405b80da907b2d8c3f685f1107a12444218b8d171e2cb49b38b911142227c9cf8adb1082283c0b0937106ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c5e0ce81950336497458b913c988b0c6c19c4af78436087c1108af69887169cac0932b03ad0a1614284e6987f142428b85e8986f24ccb564c2f8e261c4434f86c71c9d3046afa8c1c9803392c727867f1ca12ffe86d813120c12ff60cd910097d707641a7830497b305741339114978f1424b364bc582ba0a7a5dec4c1264a6004bcd45c1977a2e5c2e08b7a977b16f42df8b7e97671a24a518b9a87c70f8c3b74bb187224c525c9c1d905fd0eae6128c1f18360eac611497992f25eaa5c8ca8713e12e3e2ba909e971b2e342fb85f51b112e3674585fd1b192e0e480926296f317dc6754b6d950a54ac5494b538d861b147384b41aa562a423ebc30d0fad0906132824092ef18141409228888f111c4bb967c87ff1b149a8431f863e0424637964107fd2cb664c9778903f2fdca958c28890f5234a418487103e20e258bcd1f1fa107fe0ff9214905f20bcb3e4afd8d1e5c2a0a4c4f502912bde9318d6121292bce029970695e31a7ca498c632ec92bbe8f4828d22452606235836e8b5703fc05c85ab13012b6ea9f972e957f4f5407a931c94ff341c10b4a7388c20dd4b2584ae94ab54fca018cf2949b1304a9f88e501ea047c6794a4b9a6216420e2c6c9038a0b92517c4290cc114d62fa853493ef53242c749f594320b2450f49f181e652f21f1c7cd07c527761e0837728991216216848493a752dca5c4425883e1092293c2db19c90fbe29383ee869314a41a449cd99e253ca16dc33f05b5071e01581c69237082448d405580aa5eca4d1c52b1345022626080888c07111c3014533867614ca4dbcf791eed26d60c997e6933b12e46a7499582aa5fba4c9d30d0e01072639c81c886a315441a8497ba1aa04c482c4979ab0a08324bbc4a90d5651124b4d6a10c41255ea958ac292a71aa475d494f864a228a4a4c3271a7d20f605b883d180124c6698858e925b54149788146924717e47d143ff821a0c7c1ff4921a81e147248ec55d1db10dde27886b106ed2466291868f06aa5e6a487d585042101be1e2933d069a113407a806e8a3b04249b28da285b7142c28e82da91f35cfc9d148f198820d9c61948098e6a2022475cd2f05852396084929891bb1b2c27584732e164de2451ccfd18c9228605e95e6913f2d0c5398abf2a562a3a44ccd27256521de21495fa878716cc1e184d3252e4de2044c0f70111189e123862690af1eac8b84617a6fe185a05ec0f501ee02f23ebc5fd0fae568a425c5f312d1210e21080fe907b05540ab8256903f4d74a0d458d81fe55421dac07b11fa539c2c683b4902704a460a47e78986527216dc2db0682523c07f407381aa4afc039806d283e310a02dc4af0aca016a3ecc3712c151f562c697028f9f129c17f47b38c1a4eb23d2c543075d1e36192878d2a6a03fc76f478d864a226406284ad028d1e2e104968c8e631bcc3a247238d5e0c8c1dc4717921647da1dcc73107721cca382d2d30b9e317a37bc7310e5e12b457746cf8c4a24043d246bba27a47dc0ca91848d37004c0838a4a876b0ed452a457b8aa215ea345c32315a515fe288857e8c2f186c07f86168c2b10d45fe461189be0502304d0c926de47a22efc8dd177115fe28b86208abf17943ec44cf817234ea266c5770c85124605c8146880f137c55b43f1978a030c011436f86de007c748436f803e0dbc74943e18646051a02ec0b100b90ee6365874486df007c1b78e97029a12ecac887f526ba0ee46c5944b1c950ee600f814d06de3a5c25d95910fea4d74141838d141e5ee4b638e4a86df0dbc141801f0772362c6108a0f0212053425d95910ff21fcc3fa93b70d96007c4db89b507c23864350976519660fc474480b92fb2112438243f180f60534ac887f5276e4a6c21743e18646513c0a385f3014a02e4a928e8887730a0c1c69807141d0e3600f8c2086df007c74a814d097656443fb93531322392a141cb63003f0e3426782831cce0dbc248801f071a0ee44ca89931cca0f8470486a107e239a43048d7d1a4239746658a0e87e3360c39c831d09ca1cbc3068dc511ca3972141c38d099e0f8400f838d07720a0c1b78491141e22fc9eb8877107a101c18683f0880f35bca958d5e87e3441c1f886a72a5637d46ef843711f10fc64bb8979199638b21f0c2c7003d0a0e0848d830e720b1c09593830d520a0c39c831d02124e0c34e89d1058e274c34a81c307c234fc13b855f24790f8671b89311c690ee61c684cf1822283c1c6801f06de12449eb83b9188e12ec27c87f726a631249cf8bea877310dc617438d941e0ee4731838d07c234e476486c7003e04241b784912a22367476288a3061a1a7c47c8849086e319c754922701ce350a1f0c3b91cc63b1c00f8ec5058e25ec47d8df287730e341dc83f1141e007c69c8e6906de124421d81092a221c5c73285f709761a7cac894cb0fea0c1c9db83e1028d0fc61b7849107720e3400f8e67021210ec2038e6907e239742bf8067099a35f22bfc5f711163992203c109063a39940a384bb2b221fd49db8a0f07c30294a8880b90e2e10bc72e43b9941e007c1dc838d021254441b78491058e1a2c2ef884f0976215a1dcc36f0922007c1dc838d1a723b3425d95910ff21fcc163884b1c710ee600f838d058e0dbc24883b9063a3b3c35d8ecc877310ec0849511028e029405c83b901ce15fc25d95910fea) (ReplayFast.packedGroup 6 0xc67248a9a12a46148fb82251fa2015469a8193130a2aa445492631a2620443c8826903b25a344074b0186fe0e74540802d249522a62d08c950aae163c31092b5089256844548172955342544c2918523ee08947e880551a6a064c0248aa90b4231142ab858f0c3a0dfc95a839d0bd6492c0ec802d2b7609a2554d095230a47dc9318d1313b71e0c830875713b526168c291f7044a3f440c9805524ba06ec830880f022253a41f587c4901f08948e1890b101d093e12783389207081c68a423d893608f2128c5632be609449854843886e10b473a4349805a0d22400c56302aa186c66941ab83560352393d7531b0d119623286d10a561cb2382c61b01fe055c697463b8072037a295c4f30e4e1bda063c5a102a6151406340e981d209fa1f7d3dd0ce24a721a8c52b00564be216ac33f0682210a135c00b04fd05b6103816c83cf3c4c7a581f11de106c67fa905508d6417a031c5e10e09015603181e70352018c0d88a8d00c6079c0d8805524c2498c16a835104d6425412292fd0a1e2562135d1f70c5e08b4135435180c606c40f391f706a242541228dff25fa497428281a71fa20e7e01c816e86a3079c930926320c247dc11592f5249508ae297822d0c5e07e464392ff04dd015654691f724c2498c31782d506a20e7c6c6822b045a491402a9094873f41840ec926123ee498c31782d5196a08641378793100233d492e81a707de3f441e7839f18950d4693091f71a9a0ef216ad26123ee498c31786590cba37fc6a69095045a418413787950f261d2440082d51fa2240c1e78cb285ab0e9c55441e78362018c0f3820f848e16b4a8141e7842e018c0d8913d24c247dc0f9820f03ce498c31781af0cb233c4673822d1f3a42520bfc17f048a090c5a192451c9a0c2c1a88c22841f44f493091f703e606c4031820f19d509ae6788c7a841f079c89e91f70346261492e41e7a27a49848fb81f3042e0ef20d8d26100c606c431481e723ee18e467b925c83cf06c431491c324c2018c89e81e723ee083c31d863924aa49740d788e103425af47e841b180c606c40d481b10326311c93091c300c644f40f3853123ee09ac580926284d7088413587950f221ddc3c382d49603064c58082c50f72425240bc7950eee535a0d8d261238606c46668213102d322625c901898c7014408e82c702465b5240bc59d25ba492c2979061011e0f6c01888168363311c93091c300c644f40f391f7041e23840d081a31fa249740d88338988f333410983bc9707090c6234b178ac6091c99d4ab599de44547de81a523dd2a361238a8c930b261419c4aa9835a2aa2031c063032649848c291f7170641840fc8c6324ba18e4ad49095162e2ad2631d26123ee41840c98c63212a06d455ad26123ee41840fc913d042e2ad478a877524c61e4c317822704d5318e0fc8193044a09a43ca8777156a26025c1d1f7230a498403181932386333410d859d20c2023c8ee4b178366569484a8fd119e62e0a580d1f724c2470c666859d23f926060da913c9153019c50d4831a52a344a407c80f260d1bde27380990c490f5604697d701460dfc1e7845c87531b2c58043518dee3a6a16bc557082a4b32031d261230a47dc03183a924ba18e40ce8831115200e41ea88e120c2084c4c095a5212a0b5c644926306fe0e7c1a84981a3ee067483092610c7222a492a83d919820fd42a58d44915347dc0ce8c6324c120c68fb819d24c218e47e883d511c222a493182132b4a330a1ead1f71a9a49821d4d18500c649848fb83a90b2e20c47e896bd07464954925863b07aa0fd466048318b2e0dfc93091f71a9a0ea44188d2124c622a63178cf290630124930913d005622a43bc875700c90ea60ca819b227a3f4429f896d2d7e436c932859707460ea4925847f1301013e027883080c718a48fb9261162e497433086590aa60674031906103f2238410982d71dba4252031c629162e49748fb819d1fa201249309061004e07e413987950eaa018a6a7c6752495318e89e81f319d52c5e8fb9261162e318c7e8926123ee353468f8ceb842e2382631cd4d0c520124679926304e61e543bb88a9227a318c67590609a9b07e48304b17962e47da6a3c0392d092f3626b8bcc9a8b5afc09890da9a8720640b48507295d34ee26a93029a6f1354a284297852e4282696c4d71a592a362b18a8d031934ce1e095b29a5f092c4514d238b5a4b3436b81d6810f004400480869a4314fc3c04cff89ea515a1fdc9b307f533f612a833898c7155c63146278b5a158c3134cfb80820fe267cc3212d2d33de0da8cf58a7e209a554c53f155133ce689822725d933c6121833899df33bc7cf81a7226933be0d181a11f992616121898499d70dfc0cb4ce5808e02a2670c1d902d132260268c8899b306d42cb4cd384a2031a661c9012129240e6618d1307de14bc8c2925d249615740d6839d1205334604a96ac999f06bc8c24cb387b6492c1ce92e6994718f413e42d585aa000c9484aaf9fa2492c3e28aae99331924a2e4aaf805a14a4540952f2b9524fe49f8aae9913034c0424aa98aba1652553caa708762aa2641c1d9038d2a9e557843d154d31962bb8d6a98c714fc2ca47a58bce5a943d24c4ba4c2085c1ed8c4a873f0f641ed9255073e492a62dc55d2709312e973924a98931054a3a4c47951a127a2d7c5af12b1)) (q (ReplayFast.packedGroup 6 0x13fc3c38ea320c1031e048819323ee000c02a80c728c6498c0bf925d0c662a7c8308ee1184643348e1417f812201540638cbf018e06b40019658818f02440c991f71fa201548c28049018e49740dd855302fe0254a74820726c20f3c1f582191a9d05fe8e1821b121605ea063cfd1230a012402a8091032647dc00180a924c61554113817b03b233440da8492815316842ab84150c42312412a80c72cb102468fb80030152497404892550c7a036454f4091815249748fb8fd1212a011c0c9805502fe498c319822d155e09c42a183eb0f2a1e443bb876304a2470c04880a682ff05fc054925d23ee3f4484a804703263dc402a81c7048e2c5c1d083fb07fa103c83081d9040e009c57b913d0452268c9228779056e14ac3af8757093e0fb41ea97d7000e112468387c4838f158c02a85a123ee011c0c991c302da087c2a288a907fa1874400862082ff02a492e91f71fa24254023819300aa461469a822504fa328c2a9863324aa05ec93181d908425172054d095032647dc0018fd10152498c1168197035a05b40e392550c6a05fc6c641c7a27a00ac8fb804720c2160c046826915ee1e543c983fd0eaa1d6c58095e10145065e84a92631fa246144ed95c6815302a4667416da27a47dc8e18493043e47f413484fd102d02a62ab80550b4214e48fb8fd1212a011c0c9822502da0b540cb81570152148c318933113264a8c0e892b50e0a18720cbc80f23ed05b68fb855700aa14e47e887510b1d02a602a81d9040e05ec1349061227a13ecbcb879480073f4402a91f7032e000c0d0913d0a8a5afc5ff4003832e000c054824f212902a60cb816d0c5247dc0018fd100aa0884931822d048a09c43ca87910eee1d543b180a924ba2abc18b913d1052071a18bc20725b902a602380550ca6495420080a9011a4182110c0470c520154324864524aa49741c387490eae1e5c1388273043e076442c91c2832f0c5c93180030442064c0b6862923ee3f4402a878524ba065c4054317844217fc0014221832605b431491f700063f4484a81af24ba0884931822d04e21e543bb81a9227a268c8304221a12a47dc0d7925d032618a402a864924aa0e1c11091c320c25f5c3ab879704e6076442c4221a12a47dc0d7925d00aa192492a8387032618a410f82710f2a1d54540802b035244f20b6c0030442093c11091f71fa2164492e81a70006015484a816d24c618cc557822d147609c42a187950eee091412883eb01b109465c18054848b47dc8e181979dc241820b6d1f7008e069c02a85a10ac62a341288197238602443de91f700aa1514063816d07fa1d92110c003062e3f442c8925d23ee01542ff92630c66069c12287b90442202e8e187f19a2a240c0ec835122791ee61658b18848b47dc0d38219048a09c43ca81a90eee44f424981c68bff0b143dc4317a3ee3f442c8925d034e000c84a883124c615443198aaf045a09c43ca879110161fc418b9255070e10042ff95ca862f47dc0d3822d0c6609c43ca877700aa150c1f583171707169ca7485eb190644f218bc1a9062d20c68fb8fd1212a164400180550b4220c40cbc563043208a410f861f032e4912418c56300aa16848fb804724ba069c41886210c3e0ff445483fb20c2076457bc08d0ecb1d9413448a9a3ee470c04880a90ec61e444858268906347dc92e81a7048e06a43dec493227a4cbc0e3459180aa14e4001855d0b221e160d78002862f47dc8e184932b7d065e8e183171705000e0018629230a3f448fb819b032e498c1138830832f46147e8800323ee1e1492e819b0c52012402a864924aa0e1c13e90951152065a3c2c19b00aa19143299263130a4952001c003230a3f4402a91f703361ef493182270aaa344c3c287b715ee49743198cf302da14942a187c52b952bde8fb819b0092015429c817b02db05b402a47bda30a000c3de8fd123ee30c492e85531152066c024817b15ee01520bdd30902f530c68fb819b00920154988837f15521d243ab879704d22bde10c89808f7b3f448fb819b00aa42541128af724ba14e43de92631a2620443c8826902db1c5c0b6858295ef47dc1128fd103362aec3c188110eae1e44134882983b23f4483085832fae4b743e247bda53e01523a8c37f044a066c02a839d1602492c3a887530eae00b440887bd0f2e5f2413484fb03b20d1c1e793308e935f5483040038006064c7e89185009247dc4149255130a498c554874924ba18f41c3819784e641840cb8794930b089c4c24749a3ee015467e8aa90e92260610d8c3123851d268fb8193009209a43ca87770e9205ec27d95b513012aa68fb88a983b23c54485482980aa34d48fb8003032646147e8882924ba562c16282cb1152498c1138d130c664a52454d1f720c201542d0841501fe200cb6b8c5f00a6541c61891c315ee2b7c58c85730221200e8fb8219049a200c38b9308905347dc02a882924c6089c68988110f2247dc0c98269036a160a414c5a1082a155ca85861c88430f3c1f58d4e800742540c991851fa201548fb8d35044a22a492a898524c61684651925d0aae000c310858f256a0dc42f5842103b2560413488292385000e8c28193212a47dc7e888a924aa328c92e8225130a498c02a8d350005261631a88308007168462285570c3a163c1fe837f256a17ac0ec82690f2a1e443aa87631502) (q (ReplayFast.packedGroup 6 0x4acc26984db076e138c1e387470282187c22f849d095a14542ab801f19fe20dc9fe45f58a6a1e3c42387c52a562cfc2fa8b448a6b4da409394c12572188c12083150a6a2cbc5cc8b1916aa2e145ca82ed061a17f434f891324820bf45814535aaaa0294a60936925720c5444a884d112217dc938830d0a69225658f8b3511562e2c5ce85f9086a12ec27c87f50fee4edc960842f08164ed45c08367003e5d6c5ba4891aaaa029495c94c1108e2244176853596ae14d45a84891a9824ae4aaa80a5109a225444885f7062a0bf492091f3058a0c341328aea912b17dc131833723e5224657c8aff0bea2c12426cb15163614d621a853509763892423cb0b16462cac59885f5886a234a120c5f50db2090405b889101b6225421488ac8db3228c5a142418bea09045cf8b5b16922cd4243c8fb173909062fa878f0482121c353952b1152211c5ac88490d860be49a986912a5a05b436c801f10e2563c5a744878f1e2cdc3a884868f1f2274586424196422c2c5918b3319261a9c2fb884711de1b1ca96884d165221c43c7844f2542036c1208ae88beb1cf418a94c12572188c2fa8b2f17322e545cb8b1916aa252e34082f9061a2b922fac94b0bea2e7c5ad8b8b173a10d4445c4bb21fa4e7a2fac5f50bee49c41868b5916a2222c5ab45f5963a2c5458d85f5111710d4445494b96162c8c5bc8b34915b2e7c5ad8b35115a252a44ac9612a562d6444a86c30b221a4400f49618d4e02dc06d8429111e2c8c2c8830b0d8e2c2400f4891816e036c2148b47166e2244590894b84f6164400f490396460bd45994487968e2cdc5a18b491642512c2438849109e007c9a9937113224e449ca8b3d0ce64ddc59d48a9861e0c245ad48a3965e2e64a958b54913b2c2c58f952b161d21c65938b75167654ac5a6485985ea3a72341c0a5017254945b0467794be234c5524555939226b44e18935137610ec46943df96ce2dac5b28b110976331c1b443bb93c60d3442d436ba5ce29fa1b4d3950aa903c66948345086e27841b4836b01e20f7c33b86830775212e2ec87072f8a034241ecb0d167e2cf42fe84848b230c64a8885912a3120c65a28309163520be2f993e0844318a411048298596318a40bc19b19e512d625a93c2901f11a45d9406f868201ba290c6c71a150b5e12682d686b31a3c1ac42db8a420b6a1e1c50707850ed616483b48d370c6471f448d83261232233c335113901be044806e84bb119c34d4119833e04620b2cd1702c907ae12e81ea8c170b6c3054111833e0442405d4e12d5a07f2401c0a5018a14d45064801885a2e123f8c12905e2244a3ebca9505e2295a3e3ca1311a610a43e385e51a5a4da23e2d34f0bee2d5c59b84bb061e532c21a843b087a2d445a7939316991f065028a17032e27fa0e8c4ed25b25a340e8479d87821114a9e93a7025a04ac3ce802285ab0c3416a41d183a2073c04c83f90a0e002407d83608f7b12b49f2872c86b30d646cc47b988525d5405c83c101ae01c469247b18f6210f472247b1886a10ec72493931c8d1e566c281bf1c891e4e21484311362149a3c3ce8d1c9e3a7c70e84311c751d26bdc8307298239ec4d38e451cfa388429386c70e911556ac885548f0b1cd436589e710e11de654489611541122e0df86c7061a04a44a582d509161a7c3d88c671cf64dc43f588492b2e0edc388884b1d19080e21d82028eef17743b2c4511a59151e9a485468ec74d1ca1b8c0283ff2bb48b281ff20911d6e64b8c9f18e91d56b4595971702275c5ba475186160c34586474988524dd2389d3650b5631822aacb5f0aaa2d72210c26508411916862920108d6484a318c26304ce31da2ffc4b32bb51716b91814c84830294120459189ae127441e455589f2281c21a939316c1108621a85f90f810eae1d5842101fd14ae21e8573122113feacb8b5c8607076418144fd8172133c255814689f7183432e431b8c1e0c6c76a823d8e72183ca4c831b2936228c26a823c898f077c8ed44218c3633e21fdd04907f64852206c6c502521fa21fdc3db24050f564b180fa862f1a8418b43ab8642228a1a8c55713ed0c5e33f94952742544a172c7110e261b0c36386a71c1d0b5636382e484fb0eac6144269aaa2036a128c6c70fad093e1868bd6848b141cab14221971a340a0bfc17f1851071e36b882e835b54d476f41978d8e131a0bfd5d717ed05b62dd97a2818f04a4186840c8153580c6c740918b3a171202ac43b1531011e04891f700063f440238055230a094c93180a924ba069c3198cb48153024402a817f23090156023809123ee000c7e88055033632d4054925d0c66498c401898118ed02a600180911fa247dc0cd804700aa02a492a8985253e498a054c055146e47dc0549263044e2eac05b8c76808f02448fb80031fa2015484a8047018e065c92e81a7196a18cc93185a1151a158c8e1816d043e151463b880120c2242c30e83fd15ed065e063809102ff4cd402a40c79fa24254023809123ee46140cd8225018e497455d85530f0605ec3ab8828818f3f448fb91850336024402a929f032d0246048819323ee3f4402a80c724aa06b492e863d02fe1fc40bf80c724aa47dc0d6925d0c7a064c7e881a9227a124c1a841ad835e05fe06392550122064c8fb8fd1230a26149318aa902fe24048e1417f8092086c134817b0f22) (ReplayFast.packedGroup 6 0xd76182800306ba0bec17b82f11b950d7649382a505f20bd46d64357826604d47fe435390ba0c5e43e88652a562182055c4b301550c565b68ac485e721fc431952b10cd0b9654a8a8f1a7a2a2a09ec1c314cd031e163804281570ffca468a94808702ac0218a06810716bcac0895901f654e2021c0ab140a020c0218d39018e02ac50a8a1311f6280a041c0ab140a010c029969d0e721abc08a80ab018e34e4041846114222854509939f097621049b884f9272a10d4504965f1419020e00f8083269a20fc50294831429010e0558a05018e02ac3b380ab142612ec50b86c710a2214c08a813d05ca13ac094846109ea4da427282f3141212fc9ff87a900861ceca8e844728b227f4506974114163bdc80c4043827a02ac17284eb142e284c1798a09097e13d4230811527fe214c3d48851062a206c34685231422010c4fe929d0f8e27fc0d681cd121d010e09e82e509d6045418a80ab142e284c1798a09103619cc0a3885110a6031c17687c1035a0b14401804313f61e640778bc485e74da42728115062a051c34f80ab05e62844a8e89fd0fe227fc16280c513f6289450642f38d8e4e54a9687f5061a200c4ff42e5818e0bb40558a15142e284c34086c527dd04f600f80c70156285c6808a12818f2804055c0ab059e031c191811501562d2c172813d09222d8209ec0ab16ce04f425d80c72b362d941b487f725824ed45b187f5276e014ca278323022a1abc21a8147112e17cc08a9743014a1a0c169840b16be16141b38b5c85cb02ac5b38897018e0c8c08a86af2e86014ca279339027a1d145b4860d273e2d8442088450efe4dc427f424186460454357974302c2051cbad92f0827b2c94055c0c704820c74a9a8d3900a6256ca4c87392a125a74a8389d12a1e0b443f686a901565584ab694272cca1dc409e424185ca031c18e8d390fda1184120966b0172135c271812d028e127425584ad0f5a509c67f8427106e5b7a120c0c71a72090417287ed077603fc179831706ae0f7c1ae835316aa2d5c95d8fc086a709040638d3902520bb41a98b9511f62e5a1a9c4bf063a54d469c8483114e2e6cac986a106a601d448894b50ad619ccaa2955f2ad90f7e5a18b47168a2cdc17c84888777031c18e84fd05ca54d469c87ed062e4ddc99e834d097e113cb7180f9006e0eb4bad84ab02850c5e07f82e50482031c69c831707762e545cb88fb16a90eee0638d3904821fb41dd8b572576298c5a643bb8482031c69c83bb272a1fd43fc87ab0fe60f7cba78b9a87bf090413b88fb243a164441843bb96e223ec5b9435d96a22e2447d8b86862f2d0c5a38b45166e2cecb8c939e85cb0904063831d1a72014c27a94c1022a4ce4357816127ea5414aaa92b909be0b94179831706ae0d7425f881b27fe25a21aec0a50be64bc425784b109f21fd43fb93b726a6548c5b78b5113222e221abcb4f16fa222c5bf4317803e020c96184ca85e70bcc21d880085e72dec21a8b7685cb4ae407f81152e860d74aaa84e309be54d427a974925e212bc262835707f258742d086df14a10906063805304822cbc39c969d194109061208b21018e34e45998b3109762234447959300a6240c5918e1f16520c5c00f846106ae13a43ce8b2b086a13e43fa87fb13ae16449db8821164e2c2c2b983670ff909060638d3916662cc425d888d111e564c0b095052aaa4ae42f98903164602945958e1f086a2ca427c97490fea505459340c7818e2dac592824107bd0b561768e5084830b940638b2516960bb45b586c70252090407194c116c22c442fe830d0e221214424884f16be319c9b885d90a420b54acb83bd037a2d744f1821125424bd2172c0c716d62d2c3638129164a09045b483010d222d8c5a586c701c653045b08b110bfa0c34388848510922d7c63383bb05e60ef2063c24101c603fc06382e5016e53042c880db003e114c22880f310e234a447b42e5818e0904071847100360b945cf8b5b090e2d22172c01b05ca2d645ab848f89764f12172c78f09b617f43a886c70e2a0b9441e8b471092213c348935326e2007c9cd95970ce6123a26dcb3f2a562d42238c5ab018e090400d92b908e22e7c5ad88ab173a2e2c1ae84bb273e4af43aa4471a572006c26d853508e22d6495d8b5705f2151c9a04471862a31bc00d86c7061a568c424884f25824d4c9b89597010611c425f877f284e0d72238cb71273e2dca041c01f0106203c238453580364ae426d8889163a2c6c587835d273e21043bf93712b2e2c4a26dcb1517122d444a58b86818f2cd406394c112c22c82063cb3504822c2c0638b2100362ccc187946d10924d4c3618903268219cc5989673003e136c0718b2a89b72cd459086a70c8236d4594848fa6ee21c2063c01b16661b0caaa92b926d22c8c0528b2b061a568c06388491652319c3bb852115e90f1e6de944b1aad09061208b2516d60f1c1efcb392a562d2a1e3d4c104820f7c5a542418a6a09041e39511093a1fb44738590878f14d436c853504820f1c5a48b35091e02e40878b9d0d425dd400f84eb0a5621c495a84bf17025d8cab6448f96b62cd45a4878f06122e2c2fc8435173a12ec350977509f22444a5a801f0fea15cc33987a3276e21c462c9377091e4f045c043c78a6a1e3c2d585f501724d3c3e2948b02521d4436388492a5a21c49be83710dae)))) (q (q (ReplayFast.packedGroup 6 0xaa4184833506660d7400180e702660bd41768965018903f625980fd01e607ac49486872a6e38420f5c2a51cdd03f66e58dc90fbe3732006c0430212051c05888bf018e0b2c4ca9535003e12cc2d59365026a0aa4006884501fa5c3c2868515149e4f542ca8277100e23a2006c043007600349eb8043018e0b2c45f801f096604d415483090d2a00ec07180c5026603cc68c81eb0d4219fcb7f8e031b6a3792154c2a907fe5dd46d342a99ac6359c3ef8d64826b04d4154830d1b760ffc72142f3aeea2a420d6c31903590b962478a9485530aa41728db929ca27c2172c3ff14b636ea154cdb707fe3902152cdc916a64d42062c0430b56332c15280c509f210a406e80a505525dd46f88e031c363792154ceaf2b2e3b0a152c3ff251a07ae6f18e011c5e37ba09acd751aa60ffc6b440c58fea1fe49ae87f3268e3b4c66e94731d61030601c970e8077010c165803a80ef0bcc42f406797d6291201dc043018e059c1a9889f021213d40ed803b023e048cb68807700ce0cd4199826513d501de08f810909ea5014a9a8147267e135c26f827f009a008c414964100ee00e400f859701820aa41498337136a46441519236818328e4555403b818e059c0ed889f00760a9417e80c100ce0cd41328003026a4122060c03b054a0bf402180c702ce076c44f8109280a54d40a384d7014a07ac06280c101fe56dcac49641003e0b9418b80f3067231b45414339aeea255a18bca791a7a29ba0f5d40509be135c0ed810903d6265419c810903b6227c2cb880708ce049425884c1003e0aa418b977516822b0a18bc4c514f229d45788a5885532a0c5328a392ef10a960b3803b018e010c08482a506320cd4199892b00065f6c24987d7148a2924a958a46854b010c063816703b6227c01d810909ea5014a9a814709ae137c272831704fe029415280c5018203fcadb95892c82007c17282a909865b5440394c726264ccc9ed83370dfd0aa62cb845b100e5b54129973102421414288869705520cdc55a828905e22912154d20b24323f6c0d09154854b501426f84d70212121c2cb81eb898612ac09241db946228d4519952b1481059e02182cb018e010c0b3807d00e201ac0849365023e048c1ef82d900ce0cd4199847082cf010c0b380c716860eec45f803b03b60bf40738597054a0cd40f58002854b22fc0849405028e265426b84e301720aa440341db8086031c45f816716860eec01d810912560a9427f9405090e137c0ed44ff866a0cccbed8492890f50144ca8317100d0eee6458cd72a5632920b3c0430596010c08493650076031c0b382fd01ce0eec0358071023e048c1ef82d900ce0cd423843bb82ce010c01d82fd090e0cd41dd800283d7337c09a81ea890f039c17e88bf021250140a384d709c602e4a8682a9a5ea037ca8a845482cf010c063816700fa2f5408f812307be0b640c4c067066a0ccc0c44167808622fc084892b0076031c0b3848700ce0cd419980032fb60aa408484f504ca25f409084ad100e165c44d91df2846531c1b98d1b1a3a27943814487917e042449594052a6a265426f831704fe076c40388e118fe324464d92351955076e08484f50b2e130c2434167808622fc084892b0076031c0b38067066a0cccbed8493054a23846868d0509762e3a0b3c043117e0424495803b018e13d4a028147132a137c05280b90c460c5c0b38121090e201c47988e12bd247ec8e381db2285121e2cb889b298e1acca6480de82cf010c45f80c702124f5409285970982007c69e880711e623840b38c78862f139426b963b25ee553419b870682cf098c0cb8ca70ba2327205ec13520e100ee0638043021213d439e816709b602f408f82cb02461224b68831712da4bd423f801f1f763e248789265105203cc199803b098a26d218bc0c70086042427a80bd02465b440b382cb09121cf418b803b84321b4c27184d7063254d46b880c1018a1cf408495b72b12590403b803b1f761a5422d83f3154e4a1218bc04302460b2c06384db021212b418b83330d750c5e0218109018e0b2c09184ad280a54d40a380cd136a135c2628315062e02ac1f89641003d02f602180c702ce136c39e810900060b2c24380bd0911136e26d8a7705ea299a26dc2f9062913166498a78895b13d479386112d6502f608484f502425b441658333280a54d40a384d709be124425580c52b6e02f47dd8695029d12aea9a8491028e13d44ca88070b2e226ca638a4b0d664f9c2dc44919fa64bd401e891e891328c451a8a33147a23ec51f4487824a1304261801f1f761a542cb90f1251603cc6f08a7482cf1cf4063804302124d940b3806b00e201ec03e811f02460f7c033833305b211c6b87818885b3042427a812b281e050414080b90a2219b412e4189917e01ec0358189021209fc38987d302ae0b621efc071117e16ac08484f5280a051c42284df0172145428f86b3046d059e021873d018e0b2c1ae816700060ce41ddc35706d35aec06a41678596039c2cb81d902124d9445f83332a6a051c4ca80b10172188c1b48121077623cc40396bf02ce5c3a1ddd26b136e3f548b492710c66205a1b4c8bf0212051c05c8623016254d413f940509ca138c4ca80e70b2e16ac9b2812528d600147d784c10ad21a54338836902a6082cb8781671ed90da62cb880711e649acb7c8de105d5) (ReplayFast.packedGroup 6 0xbb4198403b954a4d1c53e4035801a010c08493650076019cc0386cb1386271474c8d8f018e38746ec82ed04ee0b340c980cd1cf64f5426180ef26de013474685f9006a3a4c23087c32a7e2afc67f871f0e5248ea01ac4b304ee0c2421a84f90fea1fdc3d187ab276e1e6c96082a705be0a6c2378231037e10bc01a40cd808601ec13b82ed061200349ca843d0fea1e8c3d593b7054e4e6416f823304621324204955b1d190176011931d00b9031e0219807001a363c4e289c113860424191944f028e21143e18dd90be6029405c80251d263a3425980f3086a13e43fa87f7276e4b04753840b2a465ac423783bf06ce0db429940ab82124d942b092f1028204ac630851d02be360406b4077a72a10f42bb973c80cf00344e1800d1d3e019c70e952b1bb1019e0068e9f1d3227143a1804302124d94a608d8f061a17dca25884f26e24e5473d93d50592130c03e8cb700ce0aec15b807702822ebc05280b915b63a3469e8e9280ef13d426b84df025604fc9f3849101ae188ca648fa280cf051c6349270809b02e4687403b8086003418088590e8a011c03d807d1d3239ec63282ea801b003403b80431b06139418e87390e5e183407f95070d3a543c0638109028e526401d812d09ae34e405580672c56032c2f8804d024a057cb968d31019a2a4c517874e819b010c00680770076031c0558067021203f2033cd8309ca0c7439c872f0c1a541c34e8d392aba0c1407380671316267c3a7894c8157360c272831d0e721cbc084814712025264ab08e0d1afe20ec1658da9194d01de01d800d018e010c03b80ab024e04d400f88650212360c26b96411a725864260831d028e04b409584df09ea1e341f880230596033402b84af0d3a1ab4525813d0e9e24447368575195104f621483b31ca904d6bba8a7a824f01dc0218109001a03f618e813d028d02ae03b803b152101de01d80430212003418e81471a7202e407f807701561a8407e9775003e1f0c4cb899f131e10d43a740fd929a04240a380b901fe1f0c6e58dc31b8e007c21a8f1d0cfe03bc33e93d51b7d02ae0218109001a0c740a380b901fe00ec69c899b1cd639843e184351b92007cb1880f309964b0cb58407780860424006831d028e02e407f803b018e2d0c706896b1c0e1f0c21a8dad003e03cca084067863a360c272872f0c1a03fca4c950f025a04acac9851d2fbe17c201dc0430212003418e81471b0604ac27284d71a72031c165803b00ce526439c95612a0e543c397860d0c0203fcb1580cd18be51ac2dc8491091234c440340678076010c084800d063a051c0e18d830256135c06382cb1a72019c03b84892eea23ec350801f157a21ec43c96410aea0fc44888435156501de0218109001a0c740a381c304ee00ec17682cb1b06049c26b8d3905d62b0443a86c50d2231ac00f8a612c821e32033c03b00860424006831d028e070c1658d39018e2d0c54184891db62a1201dc043001a360c09580c704fe042418e8147038613940938d39117e02e401d87392aba1cbc18286cf01ce1ddc033827700ee34fc9188f5f2366366c6ca8d9705ba3222033c043001a360c01d8d392aba0c143bb80e709ca1ce4a83869d02120c740a380b901fe070c06380670cf627c44c187c3003d019e0848147017203fc4bf8e411c4e38ac3e18d7313c2007a01dc043001a360c27280c702120c740a388bf2ac2070c095827f059634e4033803b00ef010c084800d063a051c0e18277017203fc45f8d830256031c13f82cb1a725dd447d801f0f8614544a0848d120d00ee13b8109028e02e407f88bf05d64e1c49e8d9b1b4e00ec6d2406780860424006831d028e02e407f88bf0386031c1658d391686019c25d8077003e1f0c28a851b2dc6260c476892f12e6294434082650bf2485a03bc3ff1659019e0848147017203fc4bf8e311c8200ee3e1843504f6007a006c03b018e010c08482cb001a006c39d835300ee02ac08f806709d611f4b2086730f4e351ca0780fd06661f4c0608a6681fb06b40a383f10199030653c8a7514ca4d1c25d96c480cf00ec006801b018e007c07e801f0076003400d80c70182007c259804305960034055811f018e00ec00d81db0e7629e453a8a650d4e1b1c1859375278e10a42b585790cbe198453585db2a9a0e5c0338f53052502ae02180c70076006c0ed807706a61cec08484f50156118426084eb28060494b208491035a5acc7cd8807298e34c49ee951d12561d6c5298a4314ae2924099c4bb213d02ae00d81db0e76007c05580fd94f60bcc53340ab896602ac060cb91018902ae53c8a7514ca1a9c363830b26ea4f1c214856b0af2197c3308a6b0bb655341cb8f9b093e58da006c043059600ec063800d03b6136c055801f018204a407e8a7914ea299453b86c30d4e4d1c18593f10976212442793750ce64f1c9a984290ad615e436d8a6b0b6a4ddc3308a6d066e0cd41e88f650fd503f618a80c5150e19ea062cac32a562a0a060ca9314ce0b9454840ab818202ac18a40c194f229d43ef8a76801b010c16580c702124d94006811f024601ac03e83df05b203040c4400d80860424165803b018e00342608125018a0cd4199836906b90316260846101c622fc2d5810909ea051c3e180b10a2a147c35984af27ae0df2006c043117e0b2c01d80c7003e12cc07e8135001a)) (q (ReplayFast.packedGroup 6 0x39cc73f8e871b0e10c446940ab8976210c27c87f725824ed46e78dd31aae09446ee409f8602019c04f40a9808600d4071803b001a042422884a70c160ef417f9767125602a49ad922d0d2a494c8e08795037e5e1a054c043021200d4253892b001a5d9c17f83bd08a200ec04f972709da176442592f713bd027e91686950e82499202ece731c2a39fc7438431121101162e28d8b11a63a5a01dc04302124d9401a800d00763eb422984c327aa01f4022953f01ea270c02ac7c30a4e2afc02e88fd056e12b2022c0430076130c01a8453001a270c7498527096637641ff8e9d008a566c39a82cd0faa17641da40458086003401a803b08a6270c2938d8f021201347468e9f01521b1c1868c2f090a21247428c67094e14841de403b8086042401a800d007654fc07180ff138639ec6ec8e8d108a12e41769597060e1fd43d187ab276e4d740228e1d0f0e09dc9cc9807054e0b7c2648d8f04661012022c30729820c8c6c790b91d3d00ee01a800d008617fc01d80451cf63a4c70e80f307fe54ac6948e9d1d3e3a143e7935a808b00346ec403b801a17fc01a80432982363c73d8e931bb20bb407983ff1a523a74742959b094e3a7c24583bc806b003401d8a9f001a00ec4df89bb1bae00d4021810909ea4d940228b432a565dd474d836f08c213043e188e5060e03bc08f8adb01622ebc271809f03b6015204fc379095e1ca421340559cf21a8413b82ed137a26e425d81292eaa3a2c27c94b512221fd43fb86850cf215bc3d187ab0eda1e6c62c939905be04e414d8103011e00bc0824045808604249b2800d0076375c17689bf137600d427a94c1008a130c9ea807d009a0b2407781c31d1632d402a84612a7e03d455b805c80ab0034021836f0d0e50443d09537085a057474d81271d05011601d800d008653046c68dd7137e26ec01a84bb018601143e182c90646033484f8e9a808b003473c804306de59e40798e83282213b43dc403b801a04a401a8045015604f40c484bb0086015427c87f70eda1fe43f980bf05da07ac9a9939f0f361fd49ae87ab10da21a44358a9914fa00ec55182770d425d949f184eb122219cc34286792e8a15b423e80ef027252b414d809f25221e343b98a5f0a060c240e241eb89764ddc33993e314f9062609e80ab006a00341b7815f94d25dd453e413d80860b2401a84bb0086003402280ab027a0dbc02a84f90ff21fcc3fb9353098613d4084846127fe02fc9cf815f10de21ac51b8aa3114215d4b7a84eb14be24443398a4b26e60994902869d1761057e0068043146e2a8c9df96f4817f00340558a6880ab015499e808901ea02fa09ec0ab006a00340218a6901e631b439240ab808a00d425d800d0086042427a936500fa013407f80ab059a04f41b7815f09f21fe43f981890d7a15acac581db8212013407f807d26ca29520e1c3010e8a011a0c4c07d0d3a1a841ba896f15b5057e21d843513622bec73f413d806a0114055804327aa03bc084804d00fa130c25d800d01fa10d427c94110fea1fdc3fc8daf276e4d7496087f30d424d1c23786bd1bba0d0c2b5980707620ebc6ab8365089e17e49e08dd081fb374cbba8e168157010c084804d01fe01f49ea9365098612ec00684f529820b2405584f90fee4b0407e836f08c254fc07a93ff156e01740a9851b2d9623d44d889350c42248a07ed3b5190a374c6ab8575084102ae02193d501de0424026800d087610d46e989b11cfe32c457d8c6d06dd011601a84bb001a010c022979109f21fe409e815f0ae602ac1b784c101fa13acb8040fd8602019c3a280fd0372011a055c035008a02aa0afc00d152d04f600680350b2e033407e84bb008a5e4427c87f9008602ac1b784c109d65c040068045152d03f618080670e8a4972055c00d09765e4427c87f725824ed45344045806a12ec094800d008604249b280c301fa04f403d80ab06de1304a9f84eb28062394077815f09f21fd43fb87f90f461eac3b6879b0fe65c044d289a91356269c6e78e1300461f0c17693e30cf21a1413b86a1008a0c1c09c829b05560b8c15382df0d7a00bc08186c90aa6023c3a5415f88525d54bac843d078226ac4d39784815700d407e800d097611a405584f90fee1fe496087f3276a36bcba78dce8157003402184292eaa5d6421e80b90782108c26789ab134e1264055413d801a0b3209ac7f70ff24b043f993b52e5503f602182c901f9049e2ad83bc81fb010ca60800d006a030c0848597019a03f4077813506de130407a8127027a5d640af83230d5e583cba187c282bf0424a9f84c129824d9427a87430b56155493f87c300460aec539413d89821184a60974d027a1c8c12090aa827b1d0c31182212511049e17f8126826b003409a93951b9e31b465640fd801a033402184bb021213d407e836f08c21304a9f847d09d611cc339941908f61adc19e883326e213e49ca9755134e2774272879c81fb00340668597298204d4265939501fa373c07990e8826b00343fa87f70ff64d749608821276a32146e783c71aae3774132882f0e45030e18080670e8a011c03d8597019a497205fc86b086a015405f8a9b01864ad205fc429086a01540408a9b004602fc95a4127877a5d9c31891ee81fb10a4baa975901720f0421192e509f90336b7e8e591cf100d600680351541031e0068aa080cf) (q (ReplayFast.packedGroup 6 0x2f040df8263006646a2078c03b01e22f7a05fc2fd01ce499c2cb80be81e300ec5e88bbf17d606fc101800323862f9c03e81d081c7007c01d89d301c628ac6298bf101e631b4a088bb908525c9a071c4b300760ffc9c88a1d10824dc43f184f9272a11b4214843517ca0d0c3ec8be8819b019c00f803b0156030c06393672a2e2b32063c03b15c1030e259803b07fe2b3205fc00324ba02c603e8bac80cf019c00f809f807630545f0977517ea0b1c5684067803e019c01d809f01622fccbba82c7180d02c604f803b0d3e02c44f88bec8163027c033803b017e02c40618a1d01e65dd463689f481871a7c259803b058e1b3406180f32eea1854a0840c397be2fa46fe84352a9502c601d80c3143a02c450d40c38076039c16394550ec6212496093b517a2065c5df40bf813e019c163869f0d8e00ec05f8a9d2a5a1a1c1858bde817f2f94bba8bf881634ed49b1944a813f019c259803b14523154163809e80cf019c037804d015602c401d8acd01e631b4a088ac7085250b2058c03b159a2b543438a9c815700ec56f409f8d8e00ec6268c030d4e0c2caa5952d086a10ec6198c411872039c9c5809e815310ec616974d1855027e6268bdb032e2f2a030c5750ff21f243fb87cb029634a425a8061026e03c204dc03b15a1022e5f8952b180901be01d89f880cf00ec571404d80762b72021cad9007701740268015001a394c01d8e490c1a026c544403b802a00340268e5300a636f4727804300ce017425d8989130e18a401d8a891c8a1f0cacb83230ff238143f9972927c6394433987352762251a033c05d002a003403380552b36393c7258e052eea36f2033c015001a2a2400a800d18020c047288e4b009a394c727805d055a39246de869501e65dd417c8f1d1c0a4994214842d2a0a058472386471a59017602a8015001a39345448015001a393c25d8989130e010c3d884f90ff21fcc02e87c306463814350939703b6391202ec015001a393c25d87b109f21fdc9608e4b276a36f202ac00d009a0054729403b930e393401d8a88809b00540068e4f0d3e12ec4c3870b00ba262402181091512019c3e1830700aa013401d8e491c9a43dc3d894ca80ab261c2758e4f0d3e39142958e4d01c6392402a95970c161fd4723818b276e511a033c015001a393c7258d011b79017600a800d1ca600540068e511c9e123c6de40559af2393c7228e0b1c9100d621b957c802b003400a886b008600d400a805d00aa019c037800d10de29a454c808b14fa23ec350952b04ee2a8c55288090e6a0bfc2ed97c30ce61e9ca5a905307b248e2045c015001a13d4021803500ba0154033806f153221bc23084bb098604249ff808b15461ea4acd8447154a2a6c216968b0cee1fe445087f328fa11f2045c015001a29a4033846100aa12ec02e8043273e21049b8968b15364f141b88d51154901be22684e9069a01bc1f9406780aa0054006806702be283a033c05500ba005401a800d008602a4033959b0252283c5348aa51532117c17680f3276a0d8c36394110fba0f4c3f4406789860424180922d013e019c34a84ef00a62bcc35783231ede513c04593e7029247d4096862501964704849821f14bd02a602a805d002a00d400683cf089a0534054959b0bb2117c0948a69154a4ed436387dd02261fa2054c3cf029a12ec55183ff14d1017600a800d10d602ac02a8015006a0034021810910de29a453e80a92a5623ec35084c1154a2a8c02987351012033c17f85db2f8619cc9f694b50952317c214944300b902ae02180ab0982118408480b1064624b485540b1802a0034055804310de0c7c52f8a6905da2a5c02a8035154a19dc3bc8429086e01741de8a99078213a474740ab80aa005401a800d015312ec5348a97141e59e41ff80f315322a8ca0884ed0bb24f2402ed795152d01560638015806a010c9eb8014808b01f4b89403ba7aa03d403e84531f5a0424a9f84c126ca015200ac03b097600d400680e3002a01140aa8157134e26b44d8968b0fea4edcb108d2b014a17cc12d823912690116021803501c603fc022810926ca00343e1805d0646293202ec043008a00d407180ff0f86005401d800d00ba0b34194807b016e035202ec0ff0f860c1c08493650982118425d84f529820b2415782bb124212bc08f836515b62ebc26b80bf108613e43fa87f926ba50dc73e8cb90af212f200ac043006a038c02284c108c200ec006810909ea017400a8515134e26c41be9597095e1fe434e87f327be23d403d971280bb00d4228804301c603fc022810926ca00343e180a906460b3403d805c8153010c022803501c603fc3e184510a4e04249b284c1001a0ca41578921023e017656d80b101ad0116021803527ae00d40068043008a129c05482ff02b214340a9851f12a22c1c34b8288808b010c01a80e3007612ec0068109008a601c02e80ab1c32171473b814d1d1237546c5827709f20bb418487f50f461eac9db82a705be08cc69540ab8086038c25d800d01fa02acb4587f50fee04d49db92c100f64ed4a238dce81573854bba8dd080bb014cacd83232a0a4ce41808067245a1a5492186cf0c9e47d492991c1043a1c9a022c03b001a01746ea8e97008a54aca608e1880bb010c01a80e3007612ec00680ab29825ee43a487931c42017418396792a963772055c0ab017f) (ReplayFast.packedGroup 6 0x5e6a073c2650999031605d858c8183226407f8449083d02ae2248fd68117022c51640a989824bd4ac296852f35022e50d830f143d020e7a88f4f00b5010e00d8060802b005493382cb00f20b1403082fd00762b4456782ed2a5609dc4bb873715c5005600a808300c2006c0b38043158e0b1c5d48ba5177654ac5d34043802a020c030801b02ce022c56f801500c2020c045801b02ce2b742ba8ae30d3e3424488804308765d3407e408b8036059c16380e7011630546018bef2a563152045c0ab0152022c5f640a98152301c5fc869f0a5502a62ba86a11222342429580a881572fd460986a10a56302a041c03300c21cdcb2d86c10d9613cc00a82fd08c213acb3f8c430206039c260835b041901761358cd4802b003400a82cb13f100560068a19010602ac030810501060bf402e80c50e76176c38087a7018248a400a83dc818b003460a405d80ba02ae16380aa81830bb453a405d80ba031453a405d80ba2882041c03b13f2041403082fd02261cec2ed95eb0e02344410980c1021205045388082818301840828113058e288417e873b0bb61c043398a2d00ce0302089c2c70076288451686c7113e15d425d93c70616287a082c0610e6e064c08180330d96596c27982fd08c213ac260967f188625e2081c4a105a103c685490c9034643a203ac07501aa037c2249604807f00fc1b540cd81e203343f08bfc81e303347d281951f6103367e387e12245031e0a7853f13dd02fe6d98ae080df37846468dfb0aee378a030c03b00c201bc05f8c3b18a603340638c0514564f5c61a84370d4224442bc82cb177102fe03780610076031c61d8c53189e12ecac887f90fe602fc16580cc818f01bc16380c6819b00ec570806f80c200ec078810300de0b1c089806f024e0334163803b27ae041401a87f70ff24d4c3f9939f17be51cc03c8ba4824f01bc25d82f50076033470f88bd17d90336037803b17ce23ec1638bfa80df12ec17a803b01fa2b340378e1f273e23ec56e883910822b3c9ae937110460334b458ae315b21a7cbbd948b1595040e019803b15be13045148bef11b2235c0308c3901e21b1417a8129020631349eb8c33006a1fd43d582c7180654ac9cc8c55061208f45ed410397de10ec2418e1f188212e461982c700fa039c2248c0305c20c149108bca81e3018401d8c0d182a2f843408ad1144203c45fa86a10e9e52cc21b8c1327ae302a07ec03b15ad03c6163809a819b2b5c01a8ad481172d0ca958c5080c3018401980cd01e212ec01d8a21182e230457d8c0b0116304c2288be105f21a041638bf5091e1a8460c874f254e1ce421885b509f6303a045c03b0066230457d8c0b098213a4081939480c300cc06680f113961304230803b01fa28ac0458bf105da0b1c0308c0509e61ce418d8bdd06120b2c096408b91b62bec61a84c109d2313c0458103887a5c043fc40fd81e2033401d80fd0206044c019803b2dc20414093939f0d0223ec41f87f32e120b2c5d34127807600cc4e596e1020a130417a846117be561c0938bf309e61ce418d88b117a201e4096c5df2d6605d417789b4824f00ec36282f5097613a49a3830b1092552c9a984310db62fa42da970c81fb03c4066803b020603f4089ca1f11f6287207ec0330d8a0bd44e5803b2dc2041407e939f11f62104b8b8b4281fb022426084bb09d22fb496888b72b0e4e5421e88e30ff21fec33987c910425e6c9bd834301ea0e2407e836717d104165fc88fb17c9040e16380f180762b4401d8ae101e20334019803b13f2040c082803b159e23ec566410580762b544fc803b1102220c0198acd273e20e4420935d26e2565c021978b2b3a2b2c0e4967115c5040e99e834d2af24ddc4f18fd3060a2b243ff92d929c103c601d80f115a103f61e084452e1a349c31f842281e300ec57080f109e6033401984e9007601bc0299487009a12ec019803b159a22049cf88fb10822b3c9b886af272a13e456a843513ae071c02140f1819a00ec57084bb00762b349e28ae2819b00ec60a803301e2033401d80ab13960c6c4098c5317b60bd436282c718062fbc5db92b081e300ec0558c150076314c36282f5006613a401d8c4d11ae28a457d8c3309724e5421e87f50fee1fe49db93530f924e4436d86730b6a5e6c1a1970d188223c41c5838900be18aca0b80d4819b00ec62a803b019a3052071c0ad01b50336055803b17de54ac1638c02818707e48f640bf989e301462997651771027e08f80de8117313c9ca8c348067007c019808b096600ec510801b182e027c60c873917c2014c07986892d3a5ac45fa92c1105a5ca460a409f8076006c60b84b3291a2f82045c033003e00ec045801b143a28a4a528a1f058e27e2045c033003e022c39c80532d3a12cc01d809f017e2fc4bba8c04817f00ec259809f07fe561c4b8408b896600ec045809f058e01841ff8bf315ce2f7a04fcbef07fe314a045c06f0186006c0634067aa56287a030c08b18ad00ce00f809f00ce007c259803b00662fb41ff8c4f26ce2d0cbba8c4c80670334033801f0076038c9b3803314522874bba8a1e8067007c259803b00660bb41788bef117222d45df86c101ce499c5f38be5174a0184ac84033a6ce1cdcb2d805309e6007c01d80bf01e203cc9b387372cb600ccbba827717b62f2c131860880674d9c39b965b17a6))))) (q (q (q (ReplayFast.packedGroup 6 0x42ac02b84eb085600fc06780970132016c3908093010a5e6c1c886af021a59f41ca80d6812f033c02d872106421abc02b87a9098210ac01f86cb02c2118485584f301f6560404e931d012e0f2c04281790a45027608680f5055e03b202dc6cb2f7e1abc2798057021a59f4260842b007e057c9b384eb08c242ac02d88dd15fa2284bcd9377072a0e4404e9433033102760b086af09e6015cb7d86cb085600fc0af810d2cfa016c57e8461098242ac275979b07220e5446e88a126ce56540cc405b8d965efc01f84eb09e618840b2813680af033c260842b007e065c0af86cb26ce05842758461215613cc086805706f2053402d87210c36104420b84e7026e027407581c2813b13cc23086cb09d6139c07a80e501324b5c98c979b0a1202747d04137a6ce1abc279810d09821184475409d89d60fdc1aa86f3026e31f41de81e3087a306a02dc0cf00ae04342158461098242ac0b09367007e057c1bc814d038a1b2c27584f300b603d401184250792139c04c80852f365fd4275842b007e033c02b810d08c21304855816126ce057c1bc814d038a016c07a802309e61b2c1e484e701320214bcd8425013a14247d08445144502769b3816108c21304855805706f210ac01f80cf021a057c0a681c500b603d401184f30d9613ac1e484e70132021438382ff07865e6c291854b04210216347868d0dda0274291405b819e015c086842b08c21304855816126ce00fc0af8379029a0714275893109e611f416494190dde1bb40549789088a021410b805a838b058423084c121560de4365803f09d610ac20e8413083227b4aca80932de25f3c23e847328321a34376974d0a46073c2d9414d8e460c8c978881c80af00fc23084c1215604341be805707c205320e1d2d708f9053623084c1215600fc1be80570d5e13cc41a801104ba033c21584eb0d964d9c0a68afd2de25e6c09780fb277a0f940ccc0d71445053623084c1215600fc1be801109e61abc12e80cf0856057c36584eb025e03ecac0940d029a0f3448c8461098242ac01f837d002213cc36586af04ba04bc215815f09d65034399868d02f30abc338414d89e61b2c35784c108c242ac01f837d106a0434275893108564d9c0b092ef07861bbc1649685029a016a067c6cb09d61abc969842b08c21304855803f26ce057c06783ab02f2168437f86730c264ce40cb82c9033106961ca93ba8333307c6128bab086a12ecbb641798c420dc40bc4197885600fc0af9367031700ec61141798982033c29186050d1a0bfc2af894682bf1b2c9b3959b0e6a5c1c3c288090c0223e20a6c2c902c25eaa09bc4eb0dda17941af979a81073c8c7bf81a51dc900fe2608461021a0ddc35885150a2614140b084eb007e0b1c16480a901064ffca638565095e15841bd813708fa5e6c07a811f1f42008c40383c502f2053406f80d507d602540af417989d6118437286f309ce02640afc21105fd0536bd7845b196a482c90c92890c7a4a0a09bc10d08c213043588083095e15842b294c709d60b2405482c7007e1bbc37c8659026e448c90c9173241e48540cc862b196904de086846109821ac404184af0ac200fc37792d3058e531c37c865906f615949ff84eb059202a40b08137196a168c943862f251104de16382c90982118408683770a2a144c403811f010a04dc49082af0f8504de32c827c810713ac16480a9058e00fc2a782a10daa020c37786f9026e05342ab8f811eb63c8c7978f850a6218bc2cd81f3044e06542e1895f02f1053679495d8826f158c2ae86591eb604dc791408389d60b2405482c708fa047c0af95d8807f00fc63e86b1021a130423082c7059205342b281870aba0adc7848f1701063d9c7ba81a311c1053616482c7007e31f426084eb029a065c0c581c31db23ca408f83a308f5070e01f8c7d05923bbc0a6418b98fa3bbc2758ed91e52062c2ec8596832f3c3c1de414d85920b1c01f8c7d029a07f43e84189a29e483c0ca9190829b00fc16382c908c2130408694c7029a1b9c63e84eb08c23e9ca7087d0829b31f423e811f100e23840fe834b029a160a0c1c07b144500fe01f821709d6059a01fc4eb007e059e16480a8826f3e1425286b1030615a47bf81870346332201fc5e5002a0584275820d007e1b9c0b381372b7a570c79482c92bb104de27581610bca083401f86e702ce1bb42ed801503b21304230810d06ee11a409b845908aa01f41bf8f231df63d6c77281a10002273c3a98f7b0eea50244d18f7e807f17942ed8015021a1304275846108fa5e6c01f93ff09b2573c381413789821184086837702c213ac37686e702ce12947ad8f851efa3dcc77d86351d42062409b8f048313130423b93cf153d059e2608461021a0ddc4b186b10a2a144c9ff84af09ce50641bd80992749016e37686e108c21d0c6718afd00b610ca0b0c4eb021a59020afc91d1dad05660ee8fef08d640a20a7c1f503d242cc235919e82970184163814b002a0034564414b858a0b1c01984eb002a4b2401d814f0e760cdc0a5414f806613ac00a92c90076160c5f5814f003627e20a7c03b158e2b740ae82672245053627584610dc63ba47d3414b959a0bdc56e8bd9158d05261009214827b02542d892cb09cd04e69929710826b07b48d4412daa3e21ca093d32519b5044e274972c820b00ec442410389d2) (ReplayFast.packedGroup 6 0x26c00b82d08137052c128801500b60cdc50c809b17921d6a04dc01500b60d3c0ae8337039207fc04d86eb0df21bf4b568fa700125a9c1894251802a016c1a7825125ba553440c81692e964bdc3da8d990a12002c00f9317010219140e281990cd20a440ef8d6c84a3005402d8337014207fc00a8c3706321e2a127cd430039015e2d6806e801f003c02b41ad801e06b2120c00f04d108f600783ee8473003c15f4233801e253a039c00f00e5018e00780628463003c3e1422f801e24da036c00f00d908860078808843b003c6474217801e507a10ac00f1209084e00785808407003cb17419f801e5ada0c2c00f0b15040e00793dc81fb003c63040d1801e317a063c00f27010216007929c80df003c2914023801e008a021c0fd002f0b2c037804300c200cc00b803b010a0b1c5d38bbb2a562ea2042d367174e596c5d18173060e4d9c39b8ba9002a016c17b8277176a098c042406f802a016c0378203069e0574021800d018e173437e86eb0326553419b8f211e46159c3ad40c780de0cdc00a805b03fe010c163806f030a0054006833701a2064c02d92dd25ee31c45ea881902061414b9880c71da2099c7e39173033e483a0c2c337001a064c00a84ed030a4b7469b963a840704dc03740d1827e064c0b5859700fa2bec1cb8ab9019901be0218193002a01bc2cb807d01a25ce499040d1802a064c037816b01a101be1018193002a1ed410180430326005402d8d4900de201c35f80d480df064c03e811f00de057417b82968407064c00a805b003a53820fed20d23de080482041f3802a160c02d41eb842e03420f1c733081e58920edc24f185107460868ad283933c8c77d81f11eb506961368f5903be3be2082c4e92ae61202041cd17050900360d2801500b6020c00682cb0b8100360418333059605cc0064083802a0414ba581c9034a4c94041805b03a2007c4ec808083a3366423f84c10b8102060408d6d02be11ac6bd408183c207b4459400d834a020400a805b029600320e4c105002a4bdc165805b034a17040408333058a05cc006c8f70b7e003456e4005802a4bdc0d4926729b2002c00494db25b20754be980052d421bec6d8812f0fb5071eb2281df23f245bc7e1920d045e04420e1d1a5239a47148b08fb923a6070c8174111870a04420e2d1e5209e077c8d741a5820a020c19b801500b60ccc90a926d038a1ed40d241c5802a4c9493c81b5036606a483e8fd9250e464c0e1c385044604420d2c4c720f906666ad90ba8103020c0828081066e005402d834f1bd6485483e81df23b6005402d921504ce06642d1928700f205aa0ccc0151e2a01e46388a3082fb00540be869b1149061600a805b066e07fa082c337002a020c0ff805a81430cdc04dc0150eb6016a041c14b0332005402d85ed069e1be437e85b5014200cc01d8083168610ec5fa8129159e11f4bcd80ef06860f8ca564083802a17b437c814b00660ccc0b9808301de11f40824083802a17b437c81990dfa00cc0e1833302e610ec01d805b01420d3c2da8083025254aca568ae30ede5e6c3e6945a810700542f686f929f6052c37e8033034a0ccc0b9846100761bac19b818501362884165847d128e5e6c2608ba92626046c08f93b907221acc04184ae8387005402d834f066600ec019801500b605cc0e281c301de11f456e41c58076304a0e1c03b025252b43b5885718a1069602c975e833306640a5803b17f5066600a85ed033200ec6064199802a016c1a7952b13e600ec61e4197927e10d421d8aac82f345640fc901482bf59148144037806e5dba0a6c5db00b504fe01d80ff81fe231a09dc13b1285035e0ab81532d56035a07fc0ff066e005402d815702a61d6a09bc015060903fe0ab8153002a035ea70805a81571414abf408180762fb2010c379016a58fa00ed54d019d005e1658017003a169c0ab801500b60d3c00d80332a9a13ac260972d0bd62bec2cb806f1a91007600b801500b60d3c165954d29c1005e00a805b069e00cc2608db103f9003e09f801709d60cf400e979b0ce600ec09b88d1001e053446f88d50d3e2a74a5a88cd0852020200ec03b1105003e19f80ff0682003cbbf97370b56005c00d88ca801f007400b800f0dd203fc09f84eb09e200eca43400f827e005c275833d001e0084bd68d98803b02ac00e82db10a9007628c801d03ad02ae4378017002a016c39d80ec802f005c43780ab067e03fc1a0977f2e6e16ac00b88ca8157035c00b814d0a32144c28585e702be02ac2c789ab138e26bc4df85730b761d1494340ab827e02ac07f415f802e21ba06bc017027e272c44b4017801e008400e801701ae00ecb1640d7802a04fc07f833d06821464285815f09d2035a0afc14b0076005402d82fb029a12ec4ba88cf11761a84a94414d80762362076c0ed0e2d04fe01981378076232a076c90b2f32412206bd7a507e6110c2f440d183fa016a067c0d10426016a062d11322420a4484e409d842a277c02d4097818a0352042d16912ed016e1de803b0066052c5e08bbf00b602145e7952b178502165df8bc1077a05cc39b8bc305da09dc199897680b701841de40579bd204fc422403f8d5e04349b3803f2e860c8c463403fa6ce00fc2758461098242ac357810d00ae59f402d8323012e0214072847b05920692042c05b06464d9c51184610982)) (q (ReplayFast.packedGroup 6 0x1d2a105d6650dde4122104c1b30671076e4b682f31f225dac81e41d185ee0bc46de4199854e036a0c4c53b1901060e0cc8d92828b0b34167811f037500be017853725f1004e1ca8012820f076c60440c5818a02be05790bf051e431a057c28d015d004e01d801280c726644924013802a2b4c1c480630026082c00a8107028a060c5d54145824604741b68193031201fc0a281d10d32288c03e823c8313064c1048a2300fa062211ec5010326068c0ca8f2f128a46420c4c1930b2e2eb40c44209856257b20e8c36d00fe5b0c37c8699156e130434a4107820e018c09284c309820db400a8391183a306c1c6819781e634a2083c10d020e09fc1c4806304160db40cb807e80c7018c00a80bb80762b4a031c063002a0b2405d818780762eaa05dc01500c61cc4090811f0592046c009820b019a0ac415b80bb144613d420394048177082c00a8731019a004c1b680d5032e4bf40c380bb0aba31742b24063802a1cc400a80630df20c020cbc6f907225a7a031c01500c60c0205dd12324360a3c8f44063832e048408d820b027e0db400a936f03a2061c031803b0175018e142825d00c603442578561047907461b68d171ec23c841478f88833f34cc0c8419989e25c120cbc015059d061e7b18f23051e3e2a0c2c3ed07cd05fe075827e80270e44009414595de4322009c395002504ee00a8ad2819303542ea40858d5e0b0a009c01306c501fe09d912f076648f2009c0130076065c105813f06da005437c825d0de603248a480bb033e08f4042861908aa11640a2807f01a9051600a836d041600ec37c86f3027e032405d825503a20eba042c01506da082c01d80130df21bcc09f80c9017609740cf823d030e065c8a48209010a096c2b48373033102ee0bf832b24e645141479230810b0db4105819700261be43799149027e0324142825d0076082400a80bb010a08f444d86ab035e0cac12c40bb827e14442ae80bb04b60cac15c8199030a0e9c1d280cd2bb24ffc1368f2d1f063be479081451dc50666b64845c8193097430b80628177155c2ae8258802700ec105813f002a345c009827f0502006407596910cde1bf4379819906560a62009c03b032e0824105813f002a0c0412e86f3050a0eac37e86eb055e0ac412b825915a60ac415782b31a2e0b2494f80bb0c3a1b7c009801901d60324a1995d90622034c403419989e6018c30d819885334dbc3d3836d2ae205fc93991450532438a05dc0bb14450ece14c90d2876349a489f828f24550ebe0cf825d26b208f21cac015029a0c020cbc0150602065c09f801503d21bcc031839508760ea601d8c1c832f065c2149687072f0054133c03b1445065e0cb839104ce0d8c1cac14d00f1099e00a862904cd0e460f48362832f183c0cb8389802a1cc2119c23304cf59bc21a8e7e846759bc74141978c1e186c2d08429002a08cc13383891d42065c03fc07f00fa0b4a119c60f0c3604fc00a82330717307c21a8c228713099c12e87a51d410df65fb977518490dee87f9099052243d21bcc0f500450dde03d8096810f113c043437585e60fe21b6c03b06d72f8c50e801715990da600a8c76821f0344396406d80da0d6207ec10f01f90d960d98358842f0cdc001c003002907168cc81c503da40da0a0c21702810d8e00a830086bf18ec15f41198a520e1408c435da0a63ff41489080849f00ec6134079849e015403c8adc849f015461141d983b2093a1adc1d9178d00760ec801c827b076409e413983b2202a093c1d90271016e0ec8126802b005402d423d847a016a1acc1d92ba90d561d4805a86a7076461f434f83b22ef21a5c1d918f90d060ec8c98867f076461b406380c6016a19ec1d926c10ce60ec8bd48647138402d43218bae016a18fc1d918e50c760ec869286375d3402d431790b6016a18ac1d91b610c4e0ec8566861b07647d3430b83b224ea184c1d92d590c160ec974a82d707640b542ff83b24bda17ec1d926590bce0ec932485df07644d942eb83b25f4a172c1d92f890b8e0ec967a85bf07647ce42dd83b216c216dd73500b50b660ec94d885a30764a1742c783b211e215fc1d92d110af60ec96b8855b0764b46419f833e016a155c1d92bf10aa60ec8892854f076478a42a583b25532150c1d913990a5e0ec94da8527076496e428983b24b62042c08500b50a162e7805a8417082c02d417183b205c213ec1d925550826104805a840f081c02d4205840a016a0e6c1cd00b5072e0e5805a839f07640e7427b8bba016a135c1d90bd909a60ec85ee83ab07640ea41d383b2074a108c21100b5099e2f1805a84bb178402d420d841a016a128c1d90bd107a62f2805a83630c84a05419989ce4bbc1e6417d8076308c03cc017144d000e0da81b30596499c03c82c50332000a096c2232ed5000e03081d900060cd40968737110904b66d884bf093a13ac39d9325028e050ca9a84e3025a1bb406783f902fa3c5422e862c83330bdc03c418f83ee41d2001c2f7000505a656f857515b9053e0a781f503ba3e3a0accf9920da407c33a9076829f3e440f48fb281370af404d814f02b222ca04dd6330362077c09890b681030054aa6805d0f6a033a02ec01500b60d3c0a5809b25ba55340b5881917aa05a4ba592f70f6a0174282800706b2063c00f80810332191419986690387077c0e1409b8296) (q (ReplayFast.packedGroup 6 0x266447f811126de1444034858e813f008419b87451a2e1bd43a180532b9e001c09f85570e3a1e0497281650b1e06e403780e90c420dc407584e703c6106c06e8d170e86027c6a88a0681d7001c2ab858f00420cdcae787450dea02140b280e90c420dc401e87310e86014c68b811509c603ac0bf812f1aa24df450340e9807a0cdc39887450dea1d0c0298021010a345cae780070f02045409f80e901d605fc09782c9056603e450380b7047103a619b8743007a1cc43a286f500a600840428d172b9e001c3c081150372155c2c793bd038e2404a3083370e6200f400380210aae163c0e38901013e5004511409f859e4dbc0748068810b0cdc5c940218042018e19b82668043057419b809f0e86008416982cf035e1a2c0314021866e027cae787430e6200f40038085023e048408d80210b1e0914b66855908c21c3c0e380d503da075a010c007066e027c3a195cf0e8a02140b081af0236048437a805302a200f409f836d0ad600ec0b984612c8203d4bcd937700420e4c1ce82330e3e1c741208157076105862b58781059a00fc3918172810b0cdc04f874502a211f42b5808506dd027e19b809f0e6a0c0204fc33700762b4c19b81510cae1d0401d856b013e11f40b9415d82a20cdc003813f0a2e4dfc3a087430dca195c338822f04ce5dc41674151866e1bbc180411583de084207cc4f50cae1d0c6718351289d00de21d8c1c80431b5c1b88449027e00dc07c80210045044616080e881171cccbdf97fa807b0cdc1808337036a0b4c16684630ad6058401e40078ad60cdc003808588d200f2031cad300c604540424007866e044429e853b0a12022c1698589035e1d0c3a286f502a24b94141848126e64c6400341518e462b4a045c3370a7a14ec2b5808b0601044629e853b0ad60cdc16682cf0b121d14045c6f52f3600f601d8172804b2bb401e802520fa05440fb907f20c20a9c55880051fd241a4179824d047a08a483681710a7e41dc10481a901163e6201ec1f903ea077c93091db06da00149478111007a5edc0ae411183f20bcc93c817119c214fc943820903523f64088919282a32bb4012907d0c5e166c0fb906106da0014179908120da14b419d824d032608f40b885090a7e593c83b90530aa20544332857d0a0606cc34387bb06923e6211ec36d007a08f2126c36d19c20c1411ed7b706b907ee33a917283e71c1439541ef81324b520f6c249049a0ee20f3c0d51445077606a806682af0c1cbdf854c82a7054c0ab809c83b7181c1b14169818e2754068872a82bb48e414890ee80cf019c552414ba3d63ef48f7867522cd00be01781e703ea07ec786406783da052c1b6803b00cd052e01d814b144504de09b8ef11dea07dc7764137826e32ec7a5413783ea08047aa41118222098c08c402f805e079a02cd02d04da4162021c04303ba4164319905c808740c4319902c805f3bb40f78ee68007005402c826b0006169c13486290a8a150c09b87390c8e19542a08539066e07946a4836d0a4a005418f80150086057414a828f20964784017921e808700540219113224a07d4802404382a20a2c3329139226644c48038551070200c41eb87ef087e15ec34080430bf62b1209bc16900b204da0b4c0030b4e005402c82690a8a160a02cc00300b200340f980150006169c02c8ded0a7253a400681db1a9208f40b48299867e0c64156416982d2005c140423d802a3ba437186f124ce118418641f3a9d207ca0e2c93313f1016600185a7047a016400485d301421cec0f940599236017416584a324cd000e02c8015038a000c15241c580b2070a050c1710029016614c8015014201642e4860680b3071400a80590a8a0a94179893904d10a6600a800d04d6070c07685450de21bb40b881c3002a547c020803d0136007a0b4c169158d097616e825d06e90a1604089a0850328a450c857500f109fe00481d284db077482041cf85ba0b9499581ce84bb0cf400497b4829347dc0a4904884b7345c2574257885a4fea0f8d717104900be0f8802e84ab005cc02423d83aa0052106c4570385082e00b9648823300b408c4207851200520f6c03b1441015e0ab8056804301ac01041e18c9a0b5a0edc31d0029071e35a8210838b0bf400941c3a9c208320e0c24b0ded05e6354846482ef033c15e94e082e730941c6977917c5057e1848206828741bc0fb903e825b07a41fa40e180921df468940cb80763092045d76b203d00160028b92804b40d40f0907c800f126cbcf400585fe001c00282d9007219cc93383330c0e0c540b9849d028627e456f80df08521b74571400785fe0b2c5c9400585b2002400382f305fe135c27184e5000a1be44b396650cce0d6c1a983f32d821954324845108860c0c19981a9058a499c12c805b019612740a3808b0d71001617f8b9305962e4c0e0862905b2135c2718cfb02ee001416c8039004a0bcc17f81a9058a06d419980e1038604b47cb906b203a046483a412d83c205e40af9027205a04b47c740e185b200e417980e1038a59140e381ed03b646720e3c1c72349076e0f6817907b60a8c59e41c383f2070a0e0c2d909ae138c67d800d1725015e2ab805681c30b6401c8f91052e3fc4012800905fe0bcc81e833b208614bc10585170cc619ac81b815101c206d40d49041202e076c02485530432074c810859d0382) (ReplayFast.packedGroup 6 0x54003836d2d8603a403f8a2300fa0622033c10b023a048c08f805d00660054166803b007a0814003836d2bba0cb415d80f92d8603a412584af01e60e6c0c4405d807a042c01981db0026005409f800701ee044402e81b900ce03ac12a80d50652256404082312a710176085803d01ee042402e80f281ef00f40858033002a0db46048c292a560b245fb4069806600540c3403d8216043c01e810900bb24040a3824b0d9d00f607d805d0a1200f401981db021e1b2c279810b040a0054003836d01ee045c40382cd023e1abc0d892db2b02266403486fb01d2070207bc0fb007a00cc0858205002a03da07dc05d0a0a043c12386250022064408895d080bb043c2d680070e0a0404312801100ba5744088849e80bb042c0ed86cb000e00cc00a810f0e0a1ef42d6810100ba03ec367832681f7001c86c8111022d017608a803303b6043c00387050c4a560436584f3013203ec3878019007a08141b6805d00d1045601981db021e001c38286250d9613cc10280130df62e8408a4117806600545d541118592042a01ec11b0222076c36580330026001c01e86ff09a2043c2ab810b09e6005416686af0362288c090860d0c9a08dc08b41218aae348c2cb411b822200cc0878901002a06e40f34111800e00cc0ed803d00260204085810f1202533201ec10f0b5a076c365813f000e1bec29d80d10079043e00381db0d965bb4019872f002a0b3408781b90222092406a8266822300cc0ed8007002a1b2c088872e821f001c0ed86cb00660054397810f022300ec4f3410f800e076c36596ed021600cc00a872b0e5e08141928243028a082c511410b8076042a079c0330026001c32c80f300f1042e019813a81f3001c1b682af00fd03ce0799289250e18bc907406184522f5a02ec0072c4e1f943964033972600cc07c805d057a001c0e480f9000613a4230810f0619017607c810f00ba499c030810a821f1bac0ed40618006125c9bd86f900c1042e2d3800309d211841894101827e001c029810e81f3001c0ed805d06660b2c93384eb01f2003400d81010dfe07141754101800e00140ff40f980ba499c0ed84eb01f203f6144837481f3001c0ff40f7944601ec0dd40f5800e0db48299013051a3ff2079c5a3242a18ac31c921881d3001c1b68f611e420a3478140e582da4af4ac840dd85f20b5206bc541018b169c12840bf804a052205dd20303ea41b2057d2790c7249da040c4d712a9007e003801f03d6085c0408060810b47c492b863324bd007e00a8007015e007c933808503861514b5f829305fe026a042c003015e499c19a80c5010a0052057c0af018a005400380d70b4e02ec06e82d103ca0a6405f8acc81bb005400380bb1dd2000c06b84e908c21b8c18640bb8006035c05784e908c2031400a80bb134227e437184f50619035e0578003002a001c0e18545057e5d1c37696a104a1031605780330982000c274972d000e00541a781c30b4e3ba40448461002e035c062825109ca026439b86ed055a11f416381ad0042042c16596cd05023522062c007002a070c0178ee9040e139c02986e30e79016602c88871229010e02181df0c6607d48df40bb8006081c05d89a1050a1bb406283eb057a24e2062c00305e6040205dc65506bd02be39d8060813f5d1c93340878c6e18f48f840858612025449989f901b6021c06a40838332196a034c0c500d20dec0ce808280d302bc0d18195013d003e12d82c2800f076c19b86ef027e0db401d8ad31446001c6048c292a562fdc61287430d3e4f5c60d89f1071a11f407b80f505922eac2bc891100d210a41204007866e00ec5118ad301761b941b684f30e6a003c6128007007e5efc1b780e912025d44a084007866e02145118ad302fa309405d82050de61b9437a86ef000e0db45fb837d01ba1a841c6852b08c2306c08a9377087203941ea40eb821202dc9b280fd01a902ee07986f3010a08440ad83370dea1bbc05d80eb0e6a0db4174803b181203e406584bb06fa308c5fb838d04ee1a84bcd852b0536306c3cf834d26e2564460e40f986da0ba401f80cb0f420dba075c3370de61bd4003803b0e8630a401d8c0900761b1c61284bb0d3e03ac3fb884909f221dc38640eb81f20db496093b502ce03aa07cc03b06da207c60440bb866e02ea079c33701761bbc077847d06da03cc075c03b071903a6079836e81bb1bbc23e836e801f0cdc39a800e813f42bc8bc8291231d022e09f8ad32f821ebc0a04083a29a428c148912880bb01740ed400f8e8a1bbc041847d001e1d1437a86ef01065e6c1a18743007e4b94003836d184a05f446488c517ee12ec350852b183610e4aa1807d0716307c60e8d4b296a13e4684856d0cf21fdc3e582570c5618e42db8fc50ea60002041c03b1846032c01d836d06de03cc1be8c6d05922eaa007c0f701ea04fc0078d7680c704a460440578cba240406d403da5a607cc02b958102f1008607b8378800f0cdc010800700c600f415788ff02fe076c39a8255065500f603180070ca2192c0108275007a0cdc2b581db0dea1b9439a8083059a0b3c0bf81af04aa01a404582588107345c5c982750562071c04584f5022a230cac0808303ad022e0de82e918523094604869f09761af4363812905ce20aa034cc2917ae30940998c08800f008419b80070e86014c04f808b055e)))) (q (q (ReplayFast.packedGroup 6 0x571c4088791045a09c200bc003003642448f8802924be08b4000905b011a00b4018802b006632f462d9257004e3f3c4c680171969009e0018027070a49249738293079e4bea019c01b035500ae01680310352000c00d80292566033c848925f00023314200924f089e00ac4b180c88063000c0148001006100b60018029000200b4018ccf7010900b6001819323e2054c000802d18b6495c0d38fcf131a03ac5d6402d800647c4000802b1f9e069c67b92568057000403e804c8053000c0158029230600040678563048e0e8424a96de8057000c0149183041e0272014c00303d6006c06a8029000206dc69040298006495c00191f10036424455d87830ed20894025905b011a029a012c0d50037000c00091f10052034c7e780cf0036009462481e10ef60a9c20a83a10a9e495c91f9183034e0124111817a804b000c01480d31f9e416c01381eb23e2000492f8025010a33dc8c1819b0092089c14e4029800600a400d801f249e47c4000818b0c6a021c92f92570aae3efc0018029249e000400d801f0316021c92b83a301bd00a6001924f004a021c92b91f10c6a497c2ab801b003e00047b587430e8a1c6401480b928ea033a014c38b006e2f3448640258036000400f818a800300ac00080d9000200ac014803104a600b432d400180060094924802b1f9e00cc93092570c9e0e1429491f124be069cae5880d0eae0002012c003005600a40188025007a495c016c003019e37fc06c402580060094229802c807b000c2b58029006200f484882530cb500f601580a501b100ae001803103d600e4670800300520554015803108a601440f585a9043a47c4069909124c2007c01e8cdf00c20adc91f403d800600a40aa802b0062114c02881eb0b520874012803d2492498400f80cf03963044260802112da11fa015c0030056196c68f81ea8057000c01480510062574412380ce8053000c012918300523f3c015924929d600f432d925723e206742a980310c5207ac06782931dba2404848403d800656bc0f5402b8006460c015800324ae00a47e78031004a47c40ce803d2122034c82d80cf0106493c1eb8015195d00f631484748057000c0f58003230600a468f8fce8053000c014819b23e100a60018031004a00a401e837f00564924016d2e703d500ae001862902320e0c92b8033249d00a6001802d005600a4924913721ae152cb5f403d80060124018862900ca1d643db803d24ae0464143924925ea44da01ec00324c2000c325925f01c247c2018c031000900ce001865724c100c600180310006009431481b50352495c8c18119249251a4973403183663f3a012c00303d6000c01d91f1004a000c228924f0c52049c190819300f63f3c0da9257070e00043ab879704e50096569801f0037000c93040138c1e0aa2007c01f0e89002e3188d8d04c232d2003c0dd066100160f580038076002c0028013002a000c018836d09762b4c06f842909f21fdc96093b5071a13040189403000a0054001813f000e0db40ed8c0909d602a4ac282c9012e2fdc170894917ad00369f18bf68017001400a80ca800b2e4c0018031001e001c0ed801b001a00940d28f4901aa037c3ad86eb030a0afc049800b025e34e402a400380260e5c01e8025000a0a945c9809f000500c602e8031000e013c02b8013007225b498092f521020b4c091803308fe02041cc4033806201740038ffd009e004c97a906d12da4204235836d06ba00cc28489990246501423f838c8027003c003801280af003c003805680bb003c003811f009e0b4c02bc01504121d6a027c00f000e06cc009c75b002500c6018800f009e004e0098210809f00c400780070eb500c601c803d072e013c01c81b302de149497a9685007a004c00a8d1f027e001c02b862900620fec4f480af01a60f6c943813121de022c10e80b08063023c0098015000e0174057803101461d743b087bf0e9a0d1c03392870aee061a033c00706da167431c92f3251501760478013000e4854901859d0062028c0ed87610daa167a02bc1b325ea00e401e8013002a347c00380670316114402b83fb0751015e0038d1f007200f400a801303664bd403380d3009e015c93c805d212d019e33083f513d23a0a02ec279043e1e2202bc04f007206cc0b785250a0a4bd401e8013002a001c018805707b627a4069813121de047c0454057811e028c3b0875f0e9a1e5c1378219043657bc0489192809f00e40d9816f0a0a4bd401e8013002a347c007800723ae476c8d4804f239e18e4018805704ce034c84495a52f96458c3af84950f2e08641374057800e003c8d491d70026476c31c80150cc20fd4741404f801e001c01c803d0026476c1e783d907b64744ad791ce807b0afc012403383660e7a012c00f000e009490a81352091003e02e8069007a00cc1028015000e003c066804f1bfe0772027c05d00d200cc0038205001e033400a82cd056e00ec01e80f32c6e091c083400f80ba01a40858033040a001c08f805701e2003c09880f4801f00cc01e805701e62404033810b023a048c02e8015059a00ec03482051a2e0ac415a8f291446003c027807d0306036a02bc067021601740198015059a00ec034803d0026001c03f82b1136a288c03e8597020e03a4326805681d31974069825e80ff042c08e8123023e00ec02e8033040a) (q (ReplayFast.packedGroup 6 0x6c3a082ad03021c6c171404985e6009a023c2f3000900d6149803507d6001201ac293006a00de0638005005e0fa201ac0350526005406b8a22806b00d4149802909b2137426a813d01b500d6071829301e900361c795a2800f005401e8ad314462f8c0038047001a032401b8111032e30841648bf7006a062c39a8c292a56010a01ac4eb0982044401a87f9086e5c040654037802a288c5698047019201ec01e8007001a2f8c26182c917ee01240c5803706fa308400a84eb01961d0c25d86a10d965644a598d4b0fee19cc2b587cb19d202749fe83430b6a095c60f404980f6546a023c01514462b4c01e8be3000e00340238015000e1cd40658c290d3e27c461084eb009224442bc93d70221012600a88c7085a10dc60f8111087201f4ba2864b28060302023c015007a2b4c5118007001a062c01b801503162b4c06587430aea352c0b9803f17ed003600a803d0096003c3a0800d0192011c00a8ad3144601f426180c9019612ec4638be32c7a0be434080ef00925a2c60f93fd0dae1ecc2b58173016a0082024c7f70ff21e6c3f9829f0d6e056c2b580f2808f0054065803d022200d43fc87f317c61a04b84400d802a032c25d8ad3007a011c08880350ff22f8c16487f30d020032023c01515a600f43f382c9183e2fdc216895d17c5010e00a8c08807b00541d44007802a0db400382ed00763022003c015000e00ec0218c29009204440658015006a1fe43f987f5276e10dc026869f27be032403d8047089600f2024c015079e04fc261807d008e114c026842d183e180c21c87e706e2161c109963d075a0384a684043802a021c1b680530086130c03e804701b2114c1c6804d06fa10b408686af27ce307a021c015079e044425c80350ff21fcc021803f128e2fdc33993e30195010e051838c806701f40884007802a001c1b6804b05f204fc01d80331852032c25d868100925a8448b80432d1600d460f8111042a14ec21c4043802a1a043fb93532a263022019c03b05f21b0c01980430222114c02684f7278a032a021c01505f200ec21b8035009a1fd422593b7007b511c60f4033802a017c03e8111086e12e401a804d0fea1fdc3fc844b01a64edc9a987c9183e00f402780330db634ac1159732800f0db402582f9000e010a025c015049d010e00a818b008e00ec03e8c29184e044425c80e4800f00540c58053000e011c03d807100fa0324088843b0aee013402593450b26010a003c015000d01be2188d40804b00540a6860f2dde4b4c9d980cd2a02009435684d3018601bc0e681688197005406541158592032206cc13f01b101de2fc80768223005401d8c1a819300540c340a386fe0f3c1a280c9014504161c280b081af005401480050b4e00bc063813f09aa073c0ea8009004e1b8c3c6874080871c24002402d802a0ea400283cf07b2010cab4802c8177035c05d82fe81af009c01480050dda035a07ec015144502ee00a829705e60b640048105017613a408880fd0e8904460af801681770a5c179810505b200e41e7869509da097410c8111008e06d40d480bb02b207d47e381fb241d044614b82f3020a1a5427680fd8dda03f2082c0eb00161bb41a981052f4d043e00a8ad280870f6c10081f9013d000e001804280b3000c02c410b8006054a017c003005d04260018176820f000ca70409b8006026a081c003115d0406001831681f7000c0ec40f980060b6a00ec003003903de00181fc81eb000c09c40478006011a079c003156903c6001897a81db000c1aa40eb800603b2074c00306450386001860481bb000c10640d980060882067c00326b5033600182028193000c84340c780063ba2061c003292102fe0018f688163000c82c40af80064602053c00320a9028e001924a8143000c8db409f800647aa04ec0030e0d024e001908e8123000c928408f800647ca046c00324b1022e00190da810f000c7b84085800647ba041c00322cd02060018f9280ff000c81c406980063ef2033c0032369019600191b880c3000c8dd405d8006470a02bc003233501460018fb4809f000c830404d80064952025c00324b901260019264807b000c84a4033800647da018c1f503f20002015c003000216fc0158639029500b601680030062030c82b40318402050a016c001240e07d4837401f800604da00ac01f002900ae001905903f207f200ac003005602fc00a402b8006007c00a802b0612160c0048545014100ae001801f01da0052014c0030385009e0018582804b1b444a9401b8206031c3a04017800602fa008c01f0e7d00060019261003e0004133400b8006033a000c0030016460c00081930049002e00081a9000900060018017003642448f8802924be08b4000800b24ae021463d81a3033a069c89b91831f9e125401c85050059002e0018017003642448f8802924be08b400080112306002c7e7802b032a44dc29f8039004e00b60508d8c8057000c012c02503d5002e001801b2122005c8f8802924be08b4000819b24c2007c00583688023000c00b801b212247c4014925f045a00042ae818d104e57bc67b80110a0e3f3c89b809d03a606841b44017800607ac00191f1002e460c012819b033a3f3c68f9256804f000c31a96bd249d009600191f10052497c00080270c6a021492781b52d7a0092013c00323e2006c848802924be) (ReplayFast.packedGroup 6 0x3d401380330052001401781130039003e0448001004600e4015802d00424d2c01e800f12da03e2016c08903960372011d403005a01840138022807b0d5c0458131009d000601d8000806f152c00840258e6a0092006c00d010100d601d8042805b00b4030403381b600da006c00d006d00c60198036805f114401b402d816600da015c06b006d009e0568036804b0024012401d8012031200dc00902590006000805e803300240764017801207a2009c009029900461bf8360801b113c08840018076010c006804b002200ec1b580ff0002043c0658681273e03f4003883f05922bec3f980c92e120442008c00d00760dac1c684b300960ffc021400d805a00ec006801b010d003601b803b000e00ec006801501fe10d42fc8001021e00440258013022207c407381148027043403e84c315f604941b780cb01de3c72008c03b021e0ff40068219002615fc05580110002002436581e9007e1a5c0234013801a005421a803b0bf200b40878013022201bc0f880e7014a4d5406440118076003400a84350bf20ff410c8623002204440038013889e02f40484011801a005401d805307fa086431180b5014610d42fc899d06ce565c03781f11b6a1fd435286a3276e4d742029567077e08a411f86430ae2201440a801300224862009c6d50012171a006c00d0c520072006c02f002e0444acb87f526ba4edc218836707fa17f4bde8405254a132401e800d08a2004a00bc03b021e35540034013845208d411d92092342189c8b54001803200dc0658013002e1a8401d80270002000ca6980532d1e36d406680450221009e00c80148003006400a8001022200c401380030fce03242618219002e05d401d804d29a626dc0158034807301ec01b4001800200bc018c03b0032007407e402f8076014a000c02700760dfc25c80010057001c00dc009063603f2000c071061e1a9c3858219009a006403c80030096599c00380fd08520f04080959f0002006c0cf807b015e05d406440278076021a00cc03b0031007e00484ed03d201fa00cc10f019612ec0038017003210a427c87f90fe603f4227974f0221006600b800701960064b9380fc8003002400040198d4218a4064852b1a1203f40888087003201f422084c306e24b7c1d6853d0f0100661328445089e021c03b81108003006c0004017807601c2004c03b01fa00bc005801f004e012400484f5002e02742a480190512139a00cc13f013204ac185806d00c1005e00486cb00a90026017800b004e04fc024810f007200ac04e82eb0012006404b8377055601f40648017006100ae087854900a200aa01cc34b00920b9404e82d92a7209fa017c027005e015c01c844500761514087805100c2581415f4039805e009c01c803b00ea0afa01cc057005e009c2a2811125ce017402c8655002a53a4087805f00a2098c0008103029e0e1401c405d804e151409f80590caa37b4a7484550b4a02e4039835900c1016615680ea80af0d7c01340398a8a53a46f6824500b100be01780270a8a00e4075810f0dda0d2c02880df0caa0424179809b06dd014603d83588073009c2a2813f0612002400c8365012d00be013813f016e018401c878d00a9009e01780c7000a00a4024830d0dc6009a018c0f70062063c058404989da00b601d80068057034c000401d8026032a00dc2fb0185005e02e8110800700ec0874001806e000c0008067003a006c0888081002e00acb88802d0cae0414053402b8006007400a802b1a6e02ec0238003000216f4025404789da0272015c003000200dc00a85bf0102006c22a80610172033200dc03701be00dc2298015006e1124229801d000600140058001008e03ec0b5821900360e840154047806e1124229801d000600140058001036a06a400d802b0b5a08640e980ab001205c200ec0470007019401480810006581c001811100ca020c02c8049010a0e14028400380ca020401b845300521514227834106fe020c02c8015000601a402b802903520072041c08100ca00a401b8653011a020c28781b514b90236040865300ca3364014408181be00da028c08103be0142042c0a703be0282041c5390ca6113c6f6406580ca018203fc6cb0139006e00d808f0c720232024c06900920212033c06903f20202032c0950611015e042808300ae023c0b1807e80c3035401b405d8af2032a024c385013d006e317862b0109004e00a80490076043c0038045002a00ec00380cf00960174088845100761abc02182f500360184009828905425b9404384312b2e024c05f80910fea100c206406188a209ec0808d3b2e0d006e00d827b0015006e228801b00c206fc579805e80c3028403283830702014403082ab0ca2071a02ed6ef0086017c08082f505de06fc02e4049802a00ec02480cf000d0126025803b097601c400380490ff21fccb94836c8093005408780450222565c043860d2ee6522402f80c102020b7c0218049037e0bc40334015802a062a031c01500c5035e00a81ec81a700540e840cd802a3072061c015184d030600a854c816b005446440a3802a2312043c015183d01c600a8bf680bf00545eb4053802a30a2026c015065d012600a8326806b00543a0401b806a172c00d8765006f00541334035803609f4179802880370bcc00a8047009204fc32385d90b96150c01a8037020e))) (q (ReplayFast.packedGroup 2 0xc2000c009000600040098015019600ec00380ff002e007c00c800b000a03a42a480d101ae01840198039006216647e9857319da03c2009c0130216009200dc02f0035003e001803b001e13041c6400f8076000400380ff071a0224274800f002e008c00280390151003e01d800709d203fc000800f00b6) (q (ReplayFast.packedGroup 1 0x117c01d800700a6005c276803500c600143638009002a002c9ca87f50fd20edc1fc8cfb006d002e018800c8013005c002801b005e152c02080810022) (ReplayFast.packedGroup 0 0x6da003c06584b70002012c1ff803480030004001800f08d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36182 : (runProg 6 (evenMask 217) (s36182,get4 s36182 0) p36182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 29] [40] 0 0 (by decide))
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
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h48 h64 h70 h78 h88 h90 h92 h93 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u15 := (R u48 (R u16 (R u14 Z781 14) 16) 48)
  have u12 := (R u48 (R u16 (R u14 Z790 14) 16) 48)
  have u8 := (R u48 (R u16 (R u14 Z792 14) 16) 48)
  have u32 := (R u48 (R u16 (R u14 Z793 14) 16) 48)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u48 (R u45 (R u14 Z2333 14) 45) 48)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R Z6933 u70 70),(R u1 Z3 1)⟩,⟨Z1115,(R (R (R Z4738 u8 8) u12 12) u90 90),(R Z7669 u88 88),Z1115⟩,⟨Z2006,(R Z5254 u15 15),Z2006,Z2006⟩,⟨Z2815,(R (R Z5651 u90 90) u124 124),Z2815,Z2815⟩⟩,⟨⟨Z187,(R (R Z4054 u12 12) u15 15),(R (R Z7036 u64 64) u70 70),Z187⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z4845 u8 8),(R Z7839 u64 64),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2206,(R Z5340 u90 90),Z2206,Z2206⟩,⟨Z2959,(R Z5762 u32 32),Z2959,Z2959⟩⟩,⟨⟨Z512,Z4300,(R Z7410 u64 64),Z512⟩,⟨(R (R (R Z1568 u78 78) u90 90) u93 93),(R Z4960 u12 12),(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z1568 u78 78) u90 90) u93 93)⟩,⟨(R u49 Z2497 49),(R Z5441 u90 90),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3206,Z6182,Z3206,Z3206⟩⟩,⟨⟨Z969,(R Z4504 u124 124),Z7531,Z969⟩,⟨Z1849,(R Z5035 u12 12),Z1849,Z1849⟩,⟨Z2660,(R Z5540 u93 93),Z2660,Z2660⟩,⟨Z3501,(R Z6700 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R (R Z6959 u70 70) u88 88),(R u65 Z32 65)⟩,⟨Z1152,(R (R (R Z4773 u8 8) u15 15) u93 93),Z7699,Z1152⟩,⟨Z2044,(R (R Z5271 u15 15) u32 32),Z2044,Z2044⟩,⟨Z2836,(R Z5671 u32 32),Z2836,Z2836⟩⟩,⟨⟨(R u14 Z267 14),(R Z4100 u12 12),Z7193,(R u14 Z267 14)⟩,⟨Z1360,(R (R (R Z4865 u8 8) u32 32) u124 124),Z1360,Z1360⟩,⟨(R u107 Z2233 107),(R Z5366 u93 93),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3009 43),Z5789,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u92 Z607 92),Z4356,(R Z7432 u88 88),(R u92 Z607 92)⟩,⟨Z1616,(R (R Z4979 u12 12) u90 90),Z1616,Z1616⟩,⟨(R u113 Z2520 113),(R Z5462 u93 93),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3246,(R Z6346 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z1001,(R Z4548 u93 93),(R Z7572 u88 88),Z1001⟩,⟨Z1877,(R Z5193 u15 15),Z1877,Z1877⟩,⟨(R u113 Z2708 113),Z5575,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3570,Z6788,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R (R Z6977 u70 70) u88 88),(R u65 Z71 65)⟩,⟨Z1173,(R Z4798 u8 8),Z7773,Z1173⟩,⟨Z2076,(R (R Z5295 u15 15) u124 124),Z2076,Z2076⟩,⟨(R Z2864 u64 64),(R Z5705 u124 124),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z343,(R (R Z4210 u15 15) u93 93),(R Z7229 u88 88),Z343⟩,⟨Z1398,(R (R Z4901 u8 8) u124 124),Z1398,Z1398⟩,⟨(R u107 Z2272 107),Z5393,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3105,Z5842,Z3105,Z3105⟩⟩,⟨⟨(R Z772 u80 80),Z4414,Z7464,(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4996 u12 12),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),Z5492,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R (R Z3313 u112 112) u124 124),Z6434,(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨Z1045,(R (R Z4577 u32 32) u124 124),Z7603,Z1045⟩,⟨(R u109 Z1918 109),(R Z5210 u15 15),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2754,(R (R Z5600 u90 90) u93 93),Z2754,Z2754⟩,⟨Z3637,(R Z6824 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z157,(R Z4002 u8 8),(R (R Z7008 u64 64) u70 70),Z157⟩,⟨Z1202,(R (R Z4823 u8 8) u124 124),(R Z7793 u64 64),Z1202⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5317 u32 32),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2892 u88 88),(R (R Z5735 u93 93) u124 124),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),Z4254,Z7270,(R u1 Z414 1)⟩,⟨Z1488,(R (R Z4935 u12 12) u15 15),Z1488,Z1488⟩,⟨(R u109 Z2325 109),Z5419,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3185,Z6012,Z3185,Z3185⟩⟩,⟨⟨Z906,(R (R Z4458 u90 90) u124 124),Z7497,Z906⟩,⟨Z1781,(R (R Z5014 u12 12) u32 32),Z1781,Z1781⟩,⟨(R u113 Z2613 113),(R Z5517 u90 90),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3380,(R Z6530 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z1099,Z4668,(R Z7634 u88 88),Z1099⟩,⟨(R Z1967 u46 46),(R (R (R Z5236 u15 15) u90 90) u93 93),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2778,(R Z5621 u90 90),Z2778,Z2778⟩,⟨Z3710,(R Z6886 u70 70),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R Z6938 u70 70),(R u65 Z20 65)⟩,⟨Z1130,(R (R Z4742 u8 8) u12 12),(R Z7675 u88 88),Z1130⟩,⟨(R Z2020 u47 47),(R (R (R Z5258 u15 15) u32 32) u93 93),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2819,(R Z5657 u93 93),Z2819,Z2819⟩⟩,⟨⟨Z192,(R Z4066 u12 12),(R Z7106 u64 64),Z192⟩,⟨Z1313,(R (R (R Z4849 u8 8) u32 32) u93 93),(R Z7847 u64 64),Z1313⟩,⟨(R u43 Z2216 43),(R Z5346 u90 90),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2965,(R Z5768 u32 32),Z2965,Z2965⟩⟩,⟨⟨(R u107 Z545 107),Z4312,Z7415,(R u107 Z545 107)⟩,⟨Z1583,(R Z4965 u12 12),Z1583,Z1583⟩,⟨(R u113 Z2508 113),Z5448,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3210,Z6296,Z3210,Z3210⟩⟩,⟨⟨Z983,(R (R Z4516 u32 32) u93 93),(R Z7545 u64 64),Z983⟩,⟨Z1858,(R Z5040 u12 12),Z1858,Z1858⟩,⟨Z2667,(R Z5544 u32 32),Z2667,Z2667⟩,⟨Z3519,(R Z6710 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R Z6964 u70 70),(R u1 Z37 1)⟩,⟨Z1156,(R (R (R Z4781 u8 8) u15 15) u124 124),(R Z7704 u64 64),Z1156⟩,⟨Z2049,(R (R Z5276 u15 15) u32 32),Z2049,Z2049⟩,⟨Z2840,Z5681,Z2840,Z2840⟩⟩,⟨⟨(R Z323 u8 8),(R Z4116 u12 12),(R Z7201 u64 64),(R Z323 u8 8)⟩,⟨(R Z1382 u28 28),(R Z4872 u8 8),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2238 107),(R Z5371 u93 93),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3037 107),Z5803,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4364,Z7439,(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1620 u93 93),(R (R Z4983 u12 12) u90 90),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u49 Z2525 49),(R Z5466 u32 32),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3255,Z6384,Z3255,Z3255⟩⟩,⟨⟨(R u92 Z1017 92),(R Z4555 u32 32),(R (R Z7577 u64 64) u88 88),(R u92 Z1017 92)⟩,⟨Z1883,(R (R Z5197 u15 15) u93 93),Z1883,Z1883⟩,⟨(R u113 Z2718 113),(R Z5585 u124 124),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3578,(R Z6794 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R (R (R Z6981 u64 64) u70 70) u88 88),(R u1 Z91 1)⟩,⟨Z1188,(R (R Z4802 u8 8) u93 93),Z7778,Z1188⟩,⟨Z2082,(R Z5301 u15 15),Z2082,Z2082⟩,⟨Z2869,(R (R Z5710 u32 32) u93 93),Z2869,Z2869⟩⟩,⟨⟨Z348,(R (R Z4215 u15 15) u32 32),(R (R Z7237 u64 64) u88 88),Z348⟩,⟨(R u92 Z1447 92),(R (R Z4922 u12 12) u15 15),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 Z2309 45),Z5402,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3125 45),Z5859,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z776,(R Z4422 u90 90),(R Z7478 u64 64),Z776⟩,⟨Z1755,(R Z5001 u12 12),Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R Z5503 u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3322,(R Z6448 u64 64),Z3322,Z3322⟩⟩,⟨⟨Z1067,(R Z4586 u32 32),Z7610,Z1067⟩,⟨(R u109 Z1931 109),(R Z5218 u15 15),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2762,(R (R (R Z5605 u90 90) u93 93) u124 124),Z2762,Z2762⟩,⟨Z3654,Z6830,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z4009 u8 8) u32 32),(R (R Z7015 u64 64) u70 70),(R (R Z167 u8 8) u12 12)⟩,⟨(R (R Z1222 u8 8) u32 32),(R (R (R Z4828 u8 8) u32 32) u90 90),Z7806,(R (R Z1222 u8 8) u32 32)⟩,⟨Z2155,Z5323,Z2155,Z2155⟩,⟨(R u113 Z2924 113),(R Z5742 u93 93),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4262 u90 90),(R Z7286 u64 64),(R u65 Z446 65)⟩,⟨Z1519,(R (R Z4939 u12 12) u90 90),Z1519,Z1519⟩,⟨(R u109 Z2360 109),(R Z5428 u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3191,(R Z6044 u70 70),Z3191,Z3191⟩⟩,⟨⟨(R Z930 u90 90),(R Z4466 u90 90),(R Z7504 u88 88),(R Z930 u90 90)⟩,⟨(R u43 Z1792 43),(R (R Z5019 u12 12) u32 32),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2626,(R Z5521 u93 93),Z2626,Z2626⟩,⟨Z3388,Z6577,Z3388,Z3388⟩⟩,⟨⟨Z1103,Z4688,(R (R Z7642 u64 64) u88 88),Z1103⟩,⟨Z1975,(R (R Z5240 u15 15) u90 90),Z1975,Z1975⟩,⟨Z2782,(R (R Z5629 u90 90) u124 124),Z2782,Z2782⟩,⟨Z3722,(R (R Z6900 u64 64) u70 70),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R Z6944 u70 70),(R u65 Z24 65)⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R Z4747 u8 8) u12 12),(R Z7682 u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2028,(R (R Z5262 u15 15) u93 93),Z2028,Z2028⟩,⟨Z2823,(R Z5662 u93 93),Z2823,Z2823⟩⟩,⟨⟨(R u1 Z206 1),(R Z4076 u12 12),Z7141,(R u1 Z206 1)⟩,⟨Z1317,(R (R (R Z4856 u8 8) u93 93) u124 124),Z1317,Z1317⟩,⟨(R u43 Z2224 43),(R Z5351 u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2993 u124 124),(R Z5775 u32 32),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u107 Z554 107),Z4324,(R Z7422 u64 64),(R u107 Z554 107)⟩,⟨(R (R Z1593 u15 15) u32 32),(R (R Z4969 u12 12) u32 32),(R (R Z1593 u15 15) u32 32),(R (R Z1593 u15 15) u32 32)⟩,⟨(R u113 Z2512 113),Z5453,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6306,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z988,(R Z4528 u93 93),(R Z7560 u64 64),Z988⟩,⟨Z1864,(R Z5045 u12 12),Z1864,Z1864⟩,⟨(R Z2676 u124 124),(R Z5549 u32 32),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3545,(R (R Z6719 u70 70) u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z6968 u70 70),(R u1 Z42 1)⟩,⟨Z1160,(R (R Z4786 u8 8) u90 90),(R Z7711 u64 64),Z1160⟩,⟨(R u48 Z2054 48),(R Z5281 u15 15),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z2846,(R Z5690 u124 124),Z2846,Z2846⟩⟩,⟨⟨Z331,(R Z4194 u15 15),(R Z7214 u64 64),Z331⟩,⟨(R u92 Z1388 92),(R Z4885 u8 8),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2242,(R Z5375 u32 32),Z2242,Z2242⟩,⟨(R u107 Z3045 107),Z5816,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4378 u93 93),Z7454,(R u16 (R u14 Z682 14) 16)⟩,⟨(R Z1624 u93 93),(R (R (R Z4988 u12 12) u90 90) u124 124),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u49 Z2529 49),(R Z5471 u32 32),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3262,(R Z6402 u88 88),Z3262,Z3262⟩⟩,⟨⟨Z1025,(R Z4562 u32 32),Z7586,Z1025⟩,⟨Z1887,(R Z5201 u15 15),Z1887,Z1887⟩,⟨(R u113 Z2726 113),(R Z5591 u90 90),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3595,(R Z6805 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3974 u8 8) u12 12),(R Z6990 u70 70),(R u65 Z117 65)⟩,⟨Z1192,(R Z4809 u8 8),Z7784,Z1192⟩,⟨Z2091,(R Z5309 u15 15),Z2091,Z2091⟩,⟨Z2877,(R (R Z5715 u32 32) u93 93),Z2877,Z2877⟩⟩,⟨⟨Z352,(R Z4228 u15 15),Z7246,Z352⟩,⟨(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R (R Z4926 u12 12) u15 15) u93 93),(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124)⟩,⟨(R u109 Z2314 109),Z5407,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3143 109),(R Z5869 u124 124),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4430 u32 32) u90 90),Z7484,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1771,(R (R Z5005 u12 12) u93 93),Z1771,Z1771⟩,⟨(R u49 Z2576 49),Z5508,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3351,(R Z6464 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z1090 u93 93),Z4616,(R Z7622 u64 64),(R Z1090 u93 93)⟩,⟨Z1946,(R (R Z5222 u15 15) u90 90),Z1946,Z1946⟩,⟨Z2770,(R (R Z5609 u32 32) u90 90),Z2770,Z2770⟩,⟨Z3680,(R Z6855 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z178,(R Z4020 u8 8),(R Z7024 u70 70),Z178⟩,⟨(R (R Z1226 u8 8) u32 32),(R (R Z4832 u8 8) u90 90),(R Z7816 u64 64),(R (R Z1226 u8 8) u32 32)⟩,⟨(R Z2178 u46 46),(R Z5327 u90 90),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z2942,(R (R Z5751 u93 93) u124 124),Z2942,Z2942⟩⟩,⟨⟨(R u14 Z466 14),(R Z4270 u93 93),(R Z7292 u64 64),(R u14 Z466 14)⟩,⟨(R u14 Z1527 14),(R Z4951 u12 12),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5432 u90 90) u93 93),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3198,(R Z6066 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R Z934 u90 90),(R Z4476 u32 32),(R Z7509 u88 88),(R Z934 u90 90)⟩,⟨(R u107 Z1815 107),(R (R Z5026 u12 12) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2640,Z5528,Z2640,Z2640⟩,⟨Z3458,(R Z6598 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z1107,Z4720,(R Z7656 u88 88),Z1107⟩,⟨Z1990,(R (R Z5245 u15 15) u90 90),Z1990,Z1990⟩,⟨Z2786,(R Z5636 u90 90),Z2786,Z2786⟩,⟨Z3741,(R (R Z6905 u70 70) u88 88),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,(R Z6950 u70 70),(R u65 Z28 65)⟩,⟨Z1148,(R (R Z4768 u8 8) u15 15),(R (R Z7686 u64 64) u88 88),Z1148⟩,⟨Z2035,(R (R Z5267 u15 15) u93 93),Z2035,Z2035⟩,⟨Z2832,(R Z5666 u32 32),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z237 65),(R Z4088 u12 12),Z7188,(R u65 Z237 65)⟩,⟨Z1327,(R (R Z4860 u8 8) u32 32),Z1327,Z1327⟩,⟨(R u107 Z2228 107),Z5361,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2997 u90 90),(R (R Z5783 u32 32) u124 124),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z559,(R Z4332 u32 32),(R Z7428 u88 88),Z559⟩,⟨Z1606,(R Z4975 u12 12),Z1606,Z1606⟩,⟨(R u113 Z2516 113),(R Z5457 u93 93),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3239,Z6330,Z3239,Z3239⟩⟩,⟨⟨Z993,(R Z4540 u93 93),(R Z7567 u88 88),Z993⟩,⟨Z1870,(R Z5053 u12 12),Z1870,Z1870⟩,⟨(R Z2680 u124 124),Z5565,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3563,(R (R Z6730 u64 64) u70 70),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R (R Z6973 u70 70) u88 88),(R u65 Z64 65)⟩,⟨Z1164,(R Z4790 u8 8),(R Z7729 u64 64),Z1164⟩,⟨Z2061,(R (R Z5289 u15 15) u124 124),Z2061,Z2061⟩,⟨Z2853,Z5697,Z2853,Z2853⟩⟩,⟨⟨Z335,(R (R Z4203 u15 15) u90 90),Z7219,Z335⟩,⟨(R u92 Z1392 92),(R Z4893 u8 8),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u48 (R u43 Z2247 43) 48),(R Z5381 u32 32),(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨(R (R Z3075 u28 28) u64 64),Z5827,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 Z696 14) u46 46),Z4398,Z7458,(R (R u14 Z696 14) u46 46)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R Z4992 u12 12) u32 32),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z5477,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3299,Z6418,Z3299,Z3299⟩⟩,⟨⟨(R u92 Z1035 92),(R Z4573 u32 32),Z7599,(R u92 Z1035 92)⟩,⟨(R u45 Z1892 45),(R Z5206 u15 15),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2746,(R Z5596 u90 90),Z2746,Z2746⟩,⟨Z3620,Z6814,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3990 u8 8),(R Z7004 u70 70),(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),(R (R Z4813 u8 8) u90 90),Z7788,(R Z1196 u88 88)⟩,⟨(R Z2099 u112 112),Z5313,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R Z2888 u88 88),(R Z5721 u93 93),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4244 u15 15) u124 124),Z7263,(R (R Z402 u70 70) u88 88)⟩,⟨Z1471,(R (R Z4930 u12 12) u15 15),Z1471,Z1471⟩,⟨(R u109 Z2320 109),(R Z5415 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z5976,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4447 u90 90),(R Z7489 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1777,(R (R Z5010 u12 12) u93 93),Z1777,Z1777⟩,⟨(R u113 Z2603 113),(R Z5512 u90 90),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3359,(R (R Z6490 u64 64) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z1095,Z4644,Z7628,Z1095⟩,⟨Z1959,(R Z5229 u15 15),Z1959,Z1959⟩,⟨Z2774,(R (R (R Z5614 u32 32) u90 90) u124 124),Z2774,Z2774⟩,⟨Z3686,(R Z6880 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z183,(R Z4042 u8 8),(R Z7031 u70 70),Z183⟩,⟨Z1260,(R (R Z4837 u8 8) u90 90),(R Z7829 u64 64),Z1260⟩,⟨Z2202,Z5333,Z2202,Z2202⟩,⟨Z2950,(R Z5757 u32 32),Z2950,Z2950⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4280,Z7405,(R (R Z506 u78 78) u90 90)⟩,⟨(R u14 Z1538 14),(R (R Z4955 u12 12) u93 93),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R (R u48 (R (R Z2456 u46 46) u47 47) 48) u64 64),(R Z5436 u90 90),(R (R u48 (R (R Z2456 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2456 u46 46) u47 47) 48) u64 64)⟩,⟨Z3202,(R (R Z6098 u64 64) u70 70),Z3202,Z3202⟩⟩,⟨⟨Z958,Z4492,Z7517,Z958⟩,⟨(R u107 Z1828 107),(R Z5030 u12 12),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2648,(R (R Z5532 u32 32) u93 93),Z2648,Z2648⟩,⟨Z3495,(R Z6628 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z1111,(R (R (R Z4734 u8 8) u12 12) u15 15),(R Z7663 u88 88),Z1111⟩,⟨(R Z1994 u70 70),(R Z5249 u15 15),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2797,(R Z5642 u90 90),Z2797,Z2797⟩,⟨Z3760,(R Z6912 u70 70),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R (R Z6934 u70 70) u88 88),(R u1 Z4 1)⟩,⟨Z1119,(R (R Z4739 u8 8) u12 12),(R (R Z7672 u64 64) u88 88),Z1119⟩,⟨Z2012,(R (R Z5255 u15 15) u124 124),Z2012,Z2012⟩,⟨Z2816,(R Z5652 u90 90),Z2816,Z2816⟩⟩,⟨⟨Z188,(R (R Z4056 u12 12) u15 15),(R Z7041 u88 88),Z188⟩,⟨(R Z1304 u90 90),(R (R Z4846 u8 8) u124 124),(R Z7841 u64 64),(R Z1304 u90 90)⟩,⟨(R u43 Z2210 43),(R (R Z5341 u90 90) u93 93),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2960,(R Z5764 u32 32),Z2960,Z2960⟩⟩,⟨⟨(R u43 Z528 43),(R Z4302 u124 124),(R Z7411 u88 88),(R u43 Z528 43)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z4962 u12 12),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u49 Z2505 49),(R Z5442 u90 90),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3207,(R Z6230 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z971,Z4506,Z7535,Z971⟩,⟨Z1850,(R Z5036 u12 12),Z1850,Z1850⟩,⟨Z2661,(R Z5541 u93 93),Z2661,Z2661⟩,⟨Z3505,(R Z6706 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R Z6960 u70 70),(R u65 Z34 65)⟩,⟨Z1153,(R (R (R Z4774 u8 8) u15 15) u32 32),Z7701,Z1153⟩,⟨Z2046,(R (R Z5273 u15 15) u32 32),Z2046,Z2046⟩,⟨Z2837,Z5674,Z2837,Z2837⟩⟩,⟨⟨(R Z270 u8 8),(R Z4108 u12 12),Z7197,(R Z270 u8 8)⟩,⟨Z1371,(R (R Z4866 u8 8) u32 32),Z1371,Z1371⟩,⟨(R u107 Z2234 107),(R Z5367 u93 93),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3011 43),Z5792,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4358 u124 124),(R (R Z7433 u64 64) u88 88),(R u92 Z611 92)⟩,⟨Z1617,(R (R (R Z4980 u12 12) u90 90) u93 93),Z1617,Z1617⟩,⟨(R u113 Z2521 113),(R Z5463 u93 93),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3248,(R Z6348 u64 64),Z3248,Z3248⟩⟩,⟨⟨Z1002,(R Z4552 u93 93),(R Z7573 u88 88),Z1002⟩,⟨Z1879,(R Z5194 u15 15),Z1879,Z1879⟩,⟨(R u113 Z2712 113),Z5576,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3572,Z6790,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3879,(R (R Z6978 u70 70) u88 88),(R Z87 u70 70)⟩,⟨Z1185,(R Z4799 u8 8),Z7774,Z1185⟩,⟨Z2078,(R Z5296 u15 15),Z2078,Z2078⟩,⟨(R Z2865 u64 64),Z5707,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z344,(R (R Z4212 u15 15) u93 93),(R Z7230 u88 88),Z344⟩,⟨Z1412,(R (R Z4902 u8 8) u124 124),Z1412,Z1412⟩,⟨(R u107 Z2277 107),(R Z5394 u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3108 45),(R Z5850 u124 124),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z773 u80 80),Z4416,Z7465,(R Z773 u80 80)⟩,⟨Z1731,(R Z4998 u12 12),Z1731,Z1731⟩,⟨(R u113 Z2554 113),Z5495,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R (R Z3315 u112 112) u124 124),Z6438,(R (R Z3315 u112 112) u124 124),(R (R Z3315 u112 112) u124 124)⟩⟩,⟨⟨Z1056,(R (R Z4578 u32 32) u124 124),(R Z7604 u64 64),Z1056⟩,⟨(R u109 Z1924 109),(R (R Z5211 u15 15) u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2756,(R (R Z5601 u90 90) u93 93),Z2756,Z2756⟩,⟨Z3639,(R Z6825 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4004 u8 8),(R Z7009 u70 70),(R (R Z162 u8 8) u12 12)⟩,⟨Z1205,(R Z4825 u8 8),(R Z7795 u64 64),Z1205⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5318,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2893,(R Z5739 u93 93),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z434 65),Z4256,(R Z7271 u64 64),(R u65 Z434 65)⟩,⟨Z1489,(R (R Z4936 u12 12) u15 15),Z1489,Z1489⟩,⟨(R u109 Z2326 109),(R Z5420 u93 93),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3186,(R Z6026 u64 64),Z3186,Z3186⟩⟩,⟨⟨Z907,(R (R Z4460 u90 90) u124 124),(R Z7500 u64 64),Z907⟩,⟨Z1782,(R (R Z5015 u12 12) u32 32),Z1782,Z1782⟩,⟨(R u113 Z2614 113),(R (R Z5518 u90 90) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3382,(R Z6532 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z1100,Z4672,(R Z7635 u88 88),Z1100⟩,⟨(R Z1969 u46 46),(R (R (R Z5237 u15 15) u32 32) u90 90),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2779,(R (R Z5622 u90 90) u124 124),Z2779,Z2779⟩,⟨Z3713,(R (R Z6889 u70 70) u88 88),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3795,(R Z6940 u70 70),(R u65 Z21 65)⟩,⟨Z1139,(R (R Z4743 u8 8) u12 12),(R (R Z7677 u64 64) u88 88),Z1139⟩,⟨(R Z2021 u47 47),(R (R Z5259 u15 15) u93 93),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2820,(R Z5659 u93 93),Z2820,Z2820⟩⟩,⟨⟨Z193,(R Z4068 u12 12),(R Z7114 u88 88),Z193⟩,⟨Z1314,(R (R Z4852 u8 8) u93 93),(R Z7848 u64 64),Z1314⟩,⟨(R u43 Z2217 43),(R Z5348 u90 90),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2971,(R Z5770 u32 32),Z2971,Z2971⟩⟩,⟨⟨(R u107 Z547 107),(R Z4318 u90 90),Z7417,(R u107 Z547 107)⟩,⟨Z1585,(R (R Z4966 u12 12) u90 90),Z1585,Z1585⟩,⟨(R u113 Z2509 113),Z5450,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3211,Z6298,Z3211,Z3211⟩⟩,⟨⟨Z984,(R Z4518 u93 93),Z7552,Z984⟩,⟨Z1859,(R Z5041 u12 12),Z1859,Z1859⟩,⟨Z2670,(R Z5545 u32 32),Z2670,Z2670⟩,⟨Z3527,(R Z6712 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R Z6965 u70 70),(R u1 Z38 1)⟩,⟨Z1157,(R (R Z4782 u8 8) u15 15),Z7706,Z1157⟩,⟨Z2050,(R Z5277 u15 15),Z2050,Z2050⟩,⟨Z2841,(R Z5684 u124 124),Z2841,Z2841⟩⟩,⟨⟨Z328,(R Z4118 u12 12),Z7204,Z328⟩,⟨(R Z1383 u28 28),(R (R Z4873 u8 8) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2239 107),(R Z5372 u93 93),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3041 107),(R Z5804 u124 124),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4370 u90 90),Z7440,(R u109 Z657 109)⟩,⟨(R Z1621 u93 93),(R (R Z4984 u12 12) u90 90),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2526 49),(R Z5467 u32 32),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3258,(R Z6397 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z1018,(R Z4556 u32 32),Z7579,Z1018⟩,⟨Z1884,(R (R Z5198 u15 15) u32 32),Z1884,Z1884⟩,⟨(R u113 Z2719 113),Z5586,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3589,Z6798,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3883,(R Z6983 u70 70),(R u1 Z100 1)⟩,⟨Z1189,(R (R Z4803 u8 8) u32 32),(R Z7781 u64 64),Z1189⟩,⟨Z2085,(R Z5302 u15 15),Z2085,Z2085⟩,⟨Z2871,(R (R Z5711 u32 32) u93 93),Z2871,Z2871⟩⟩,⟨⟨Z349,(R (R Z4216 u15 15) u32 32),Z7239,Z349⟩,⟨(R u92 Z1456 92),(R (R Z4923 u12 12) u15 15),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u45 Z2311 45),Z5404,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3134 109),(R Z5860 u124 124),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4424 u90 90),Z7480,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,(R (R (R Z5002 u12 12) u32 32) u93 93),Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z5505,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3325,(R Z6458 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1071,(R Z4588 u32 32),(R Z7611 u64 64),Z1071⟩,⟨(R u109 Z1936 109),(R (R Z5219 u15 15) u124 124),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2763,(R (R Z5606 u90 90) u93 93),Z2763,Z2763⟩,⟨Z3672,(R Z6838 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4010 u8 8) u32 32),(R Z7018 u70 70),Z172⟩,⟨(R Z1223 u32 32),(R (R Z4829 u8 8) u90 90),(R Z7811 u64 64),(R Z1223 u32 32)⟩,⟨Z2175,(R Z5324 u124 124),Z2175,Z2175⟩,⟨(R u113 Z2928 113),(R (R Z5747 u93 93) u124 124),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4264 u90 90),Z7287,(R u65 Z449 65)⟩,⟨Z1524,(R (R Z4941 u12 12) u93 93),Z1524,Z1524⟩,⟨(R u109 Z2361 109),Z5429,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3193,(R Z6050 u70 70),Z3193,Z3193⟩⟩,⟨⟨(R Z931 u90 90),(R Z4470 u93 93),(R Z7506 u88 88),(R Z931 u90 90)⟩,⟨(R u43 Z1793 43),(R (R Z5020 u12 12) u32 32),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2628,(R Z5522 u32 32),Z2628,Z2628⟩,⟨Z3451,Z6586,Z3451,Z3451⟩⟩,⟨⟨Z1104,Z4692,(R Z7653 u88 88),Z1104⟩,⟨Z1981,(R (R Z5241 u15 15) u90 90),Z1981,Z1981⟩,⟨Z2783,(R Z5630 u90 90),Z2783,Z2783⟩,⟨Z3733,(R Z6902 u70 70),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R (R Z6945 u64 64) u70 70),(R u65 Z25 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R (R Z4748 u8 8) u12 12) u124 124),(R Z7683 u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2029,(R (R Z5264 u15 15) u93 93),Z2029,Z2029⟩,⟨Z2827,(R Z5663 u32 32),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4078 u12 12) u93 93),Z7143,(R u65 Z231 65)⟩,⟨Z1324,(R (R Z4857 u8 8) u93 93),Z1324,Z1324⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5352 u93 93),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R (R Z2994 u90 90) u124 124),(R (R Z5776 u32 32) u124 124),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4326 u93 93),(R Z7423 u88 88),(R u107 Z556 107)⟩,⟨Z1603,(R Z4970 u12 12),Z1603,Z1603⟩,⟨(R u113 Z2513 113),(R (R Z5454 u32 32) u93 93),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3236 u47 47) u64 64),Z6314,(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨Z989,(R Z4530 u93 93),(R Z7563 u64 64),Z989⟩,⟨Z1866,(R Z5046 u12 12),Z1866,Z1866⟩,⟨Z2677,(R Z5550 u32 32),Z2677,Z2677⟩,⟨Z3546,(R Z6722 u70 70),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R Z6969 u70 70),(R u1 Z43 1)⟩,⟨Z1161,(R Z4787 u8 8),(R Z7717 u64 64),Z1161⟩,⟨Z2055,(R (R Z5282 u15 15) u124 124),Z2055,Z2055⟩,⟨Z2847,Z5694,Z2847,Z2847⟩⟩,⟨⟨Z332,(R Z4200 u15 15),(R Z7215 u88 88),Z332⟩,⟨(R u92 Z1389 92),(R Z4887 u8 8),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z5376 u32 32),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨(R Z3047 u124 124),Z5819,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R Z4380 u93 93),Z7455,(R u16 (R u14 Z683 14) 16)⟩,⟨(R u92 Z1652 92),(R (R Z4989 u12 12) u90 90),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2530 49),(R Z5472 u32 32),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3263,Z6406,Z3263,Z3263⟩⟩,⟨⟨(R u92 Z1029 92),(R Z4564 u32 32),(R Z7587 u64 64),(R u92 Z1029 92)⟩,⟨Z1888,(R Z5202 u15 15),Z1888,Z1888⟩,⟨Z2731,(R Z5592 u90 90),Z2731,Z2731⟩,⟨Z3596,(R Z6806 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3976 u8 8) u12 12),(R (R Z6991 u64 64) u70 70),(R u65 Z118 65)⟩,⟨Z1193,(R (R Z4810 u8 8) u124 124),Z7785,Z1193⟩,⟨Z2094,(R (R Z5310 u15 15) u124 124),Z2094,Z2094⟩,⟨Z2878,(R (R Z5716 u32 32) u93 93),Z2878,Z2878⟩⟩,⟨⟨Z386,(R Z4232 u15 15),(R Z7247 u64 64),Z386⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R (R Z4927 u12 12) u15 15) u32 32),(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124)⟩,⟨(R u109 Z2315 109),(R Z5412 u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3145 109),(R Z5872 u124 124),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4432 u32 32) u90 90),(R Z7485 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,(R (R Z5006 u12 12) u93 93),Z1772,Z1772⟩,⟨(R u49 Z2579 49),(R Z5509 u90 90),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3352,(R Z6476 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z1091,Z4620,Z7623,Z1091⟩,⟨Z1947,(R Z5223 u15 15),Z1947,Z1947⟩,⟨Z2771,(R (R Z5610 u32 32) u90 90),Z2771,Z2771⟩,⟨Z3682,Z6860,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z179,(R Z4036 u8 8),(R (R Z7026 u64 64) u70 70),Z179⟩,⟨(R (R Z1227 u8 8) u32 32),(R (R Z4834 u8 8) u90 90),(R Z7817 u64 64),(R (R Z1227 u8 8) u32 32)⟩,⟨Z2196,Z5328,Z2196,Z2196⟩,⟨Z2946,(R Z5753 u32 32),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z478 14),(R Z4272 u93 93),(R Z7399 u88 88),(R u14 Z478 14)⟩,⟨Z1528,(R Z4952 u12 12),Z1528,Z1528⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5433 u32 32) u90 90),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3199,(R Z6068 u70 70),Z3199,Z3199⟩⟩,⟨⟨Z936,Z4486,(R (R Z7511 u64 64) u88 88),Z936⟩,⟨(R u107 Z1818 107),(R Z5027 u12 12),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2645,(R Z5529 u124 124),Z2645,Z2645⟩,⟨Z3488,(R Z6600 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z1108,(R Z4724 u124 124),(R Z7657 u88 88),Z1108⟩,⟨(R Z1991 u70 70),(R (R Z5246 u15 15) u90 90),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2787,(R Z5639 u90 90),Z2787,Z2787⟩,⟨Z3756,(R Z6906 u70 70),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3818,(R Z6954 u70 70),(R u65 Z29 65)⟩,⟨Z1149,(R (R Z4770 u8 8) u15 15),(R (R Z7687 u64 64) u88 88),Z1149⟩,⟨Z2038,(R (R Z5268 u15 15) u32 32),Z2038,Z2038⟩,⟨Z2833,(R Z5668 u32 32),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z239 65),(R Z4092 u12 12),Z7189,(R u65 Z239 65)⟩,⟨(R Z1328 u28 28),(R (R Z4861 u8 8) u32 32),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u107 Z2229 107),Z5362,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z5785 u32 32),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R u92 Z594 92),Z4340,(R Z7429 u88 88),(R u92 Z594 92)⟩,⟨Z1607,(R (R Z4976 u12 12) u124 124),Z1607,Z1607⟩,⟨(R u113 Z2517 113),(R Z5458 u93 93),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3241,Z6332,Z3241,Z3241⟩⟩,⟨⟨Z995,(R (R Z4542 u93 93) u124 124),(R Z7569 u88 88),Z995⟩,⟨Z1873,(R (R Z5054 u12 12) u124 124),Z1873,Z1873⟩,⟨(R u49 Z2682 49),(R Z5569 u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3564,Z6779,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R (R Z6974 u70 70) u88 88),(R u65 Z65 65)⟩,⟨Z1165,(R Z4795 u8 8),(R Z7731 u64 64),Z1165⟩,⟨(R u48 Z2063 48),(R Z5290 u15 15),(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨Z2856,(R Z5702 u124 124),Z2856,Z2856⟩⟩,⟨⟨Z336,(R (R Z4204 u15 15) u90 90),Z7223,Z336⟩,⟨(R u92 Z1393 92),(R (R Z4898 u8 8) u124 124),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u48 (R u43 Z2248 43) 48),Z5384,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨(R Z3076 u28 28),Z5839,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z761,Z4408,Z7459,Z761⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4993 u12 12),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),(R Z5478 u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3305,Z6422,Z3305,Z3305⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4574 u32 32),Z7600,(R Z1038 u88 88)⟩,⟨(R u45 Z1898 45),(R Z5207 u15 15),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2748,(R Z5597 u90 90),Z2748,Z2748⟩,⟨Z3632,Z6815,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3996 u8 8),(R Z7005 u70 70),(R u65 Z130 65)⟩,⟨(R Z1197 u88 88),(R Z4814 u8 8),Z7789,(R Z1197 u88 88)⟩,⟨(R Z2100 u112 112),(R Z5314 u90 90),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R Z2889 u88 88),(R Z5726 u93 93),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R Z4246 u15 15),(R Z7264 u64 64),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1477,(R (R Z4931 u12 12) u15 15),Z1477,Z1477⟩,⟨(R u109 Z2322 109),(R Z5416 u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z5978,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z883,(R Z4448 u90 90),Z7490,Z883⟩,⟨Z1778,(R (R Z5011 u12 12) u93 93),Z1778,Z1778⟩,⟨(R u113 Z2604 113),(R Z5513 u90 90),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3373,(R (R Z6492 u64 64) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z1096,Z4648,(R Z7629 u64 64),Z1096⟩,⟨Z1962,(R (R Z5232 u15 15) u124 124),Z1962,Z1962⟩,⟨Z2775,(R (R Z5615 u32 32) u90 90),Z2775,Z2775⟩,⟨Z3690,(R Z6882 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z184,(R Z4044 u8 8),(R Z7032 u70 70),Z184⟩,⟨Z1266,(R (R Z4838 u8 8) u93 93),Z7833,Z1266⟩,⟨Z2203,Z5336,Z2203,Z2203⟩,⟨Z2956,(R (R Z5758 u32 32) u124 124),Z2956,Z2956⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4286,Z7406,(R (R Z508 u78 78) u90 90)⟩,⟨(R u14 Z1539 14),(R (R Z4956 u12 12) u32 32),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u49 Z2490 49),(R Z5437 u90 90),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3203,(R (R Z6100 u64 64) u70 70),Z3203,Z3203⟩⟩,⟨⟨Z959,Z4498,Z7518,Z959⟩,⟨(R u107 Z1830 107),(R Z5032 u12 12),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2649,(R Z5534 u93 93),Z2649,Z2649⟩,⟨Z3496,(R Z6652 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z1112,(R (R Z4735 u8 8) u12 12),(R Z7664 u88 88),Z1112⟩,⟨(R Z1995 u70 70),(R Z5250 u15 15),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2801,(R (R Z5647 u90 90) u124 124),Z2801,Z2801⟩,⟨Z3761,(R Z6913 u70 70),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R Z6935 u70 70),(R u1 Z18 1)⟩,⟨Z1126,(R (R (R Z4740 u8 8) u12 12) u93 93),(R Z7673 u88 88),Z1126⟩,⟨(R Z2017 u47 47),(R Z5256 u15 15),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2817,(R (R Z5653 u32 32) u93 93),Z2817,Z2817⟩⟩,⟨⟨Z190,(R Z4062 u12 12),(R Z7070 u88 88),Z190⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z4847 u8 8),(R Z7842 u64 64),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2212 43),(R (R Z5342 u32 32) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2961,(R (R Z5765 u32 32) u124 124),Z2961,Z2961⟩⟩,⟨⟨(R u43 Z532 43),(R Z4304 u124 124),Z7412,(R u43 Z532 43)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R Z4963 u12 12) u124 124),(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨(R u113 Z2506 113),(R Z5443 u93 93),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3208,(R Z6232 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z979,Z4508,(R Z7538 u64 64),Z979⟩,⟨Z1853,(R Z5038 u12 12),Z1853,Z1853⟩,⟨Z2664,(R Z5542 u32 32),Z2664,Z2664⟩,⟨Z3506,(R Z6708 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z3831,(R Z6962 u70 70),Z35⟩,⟨Z1154,(R (R Z4778 u8 8) u15 15),Z7702,Z1154⟩,⟨Z2047,(R (R (R Z5274 u15 15) u32 32) u124 124),Z2047,Z2047⟩,⟨Z2838,Z5676,Z2838,Z2838⟩⟩,⟨⟨Z300,(R (R Z4112 u12 12) u124 124),Z7199,Z300⟩,⟨Z1372,(R (R Z4867 u8 8) u32 32),Z1372,Z1372⟩,⟨(R u107 Z2235 107),(R Z5369 u93 93),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3016 43),Z5796,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4360 u124 124),Z7435,(R Z613 u80 80)⟩,⟨Z1618,(R (R (R Z4981 u12 12) u32 32) u90 90),Z1618,Z1618⟩,⟨Z2522,(R Z5464 u32 32),Z2522,Z2522⟩,⟨Z3250,Z6350,Z3250,Z3250⟩⟩,⟨⟨Z1005,(R Z4553 u32 32),(R Z7574 u88 88),Z1005⟩,⟨Z1880,(R (R Z5195 u15 15) u90 90),Z1880,Z1880⟩,⟨(R u113 Z2713 113),(R Z5581 u124 124),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3574,(R Z6792 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3880,(R (R Z6979 u70 70) u88 88),Z88⟩,⟨Z1186,(R (R Z4800 u8 8) u90 90),(R Z7775 u64 64),Z1186⟩,⟨Z2079,(R Z5299 u15 15),Z2079,Z2079⟩,⟨Z2867,(R (R Z5708 u32 32) u93 93),Z2867,Z2867⟩⟩,⟨⟨Z346,(R (R Z4213 u15 15) u32 32),(R Z7234 u88 88),Z346⟩,⟨(R u92 Z1444 92),(R Z4903 u8 8),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R (R Z2294 u112 112) u124 124),Z5399,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u45 Z3115 45),(R Z5857 u124 124),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z774 u80 80),Z4418,(R Z7467 u64 64),(R Z774 u80 80)⟩,⟨Z1742,(R (R Z4999 u12 12) u124 124),Z1742,Z1742⟩,⟨(R u113 Z2555 113),(R Z5496 u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R (R Z3316 u112 112) u124 124),Z6442,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨Z1057,(R (R Z4580 u32 32) u124 124),Z7608,Z1057⟩,⟨(R u109 Z1925 109),(R (R Z5212 u15 15) u32 32),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2757,(R (R Z5602 u90 90) u93 93),Z2757,Z2757⟩,⟨Z3641,(R Z6826 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4006 u8 8) u93 93),(R Z7013 u70 70),(R Z164 u8 8)⟩,⟨Z1208,(R (R Z4826 u8 8) u90 90),(R Z7796 u64 64),Z1208⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5320,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),(R (R Z5740 u93 93) u124 124),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4258,Z7272,(R u65 Z437 65)⟩,⟨Z1490,(R Z4937 u12 12),Z1490,Z1490⟩,⟨(R u109 Z2327 109),(R Z5421 u32 32),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3188,(R Z6028 u64 64),Z3188,Z3188⟩⟩,⟨⟨Z908,(R Z4462 u90 90),(R Z7501 u88 88),Z908⟩,⟨Z1784,(R (R Z5017 u12 12) u32 32),Z1784,Z1784⟩,⟨(R u113 Z2616 113),(R Z5519 u90 90),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3385,Z6569,Z3385,Z3385⟩⟩,⟨⟨Z1101,Z4680,(R Z7639 u88 88),Z1101⟩,⟨Z1970,(R (R Z5238 u15 15) u90 90),Z1970,Z1970⟩,⟨Z2780,(R Z5623 u90 90),Z2780,Z2780⟩,⟨Z3715,(R Z6890 u70 70),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R Z6941 u70 70),(R u65 Z22 65)⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z4744 u8 8) u12 12),(R Z7678 u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R Z2022 u47 47),(R (R Z5260 u15 15) u93 93),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2821,(R (R Z5660 u93 93) u124 124),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4070 u12 12) u90 90),Z7119,(R u1 Z195 1)⟩,⟨Z1315,(R (R Z4853 u8 8) u93 93),(R Z7850 u64 64),Z1315⟩,⟨(R u43 Z2222 43),(R (R Z5349 u90 90) u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2978,(R (R Z5771 u32 32) u124 124),Z2978,Z2978⟩⟩,⟨⟨(R u107 Z548 107),(R Z4320 u90 90),Z7419,(R u107 Z548 107)⟩,⟨Z1587,(R Z4967 u12 12),Z1587,Z1587⟩,⟨(R u113 Z2510 113),(R Z5451 u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6302 u88 88),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z985,(R Z4520 u93 93),Z7558,Z985⟩,⟨Z1862,(R Z5043 u12 12),Z1862,Z1862⟩,⟨Z2673,(R Z5547 u32 32),Z2673,Z2673⟩,⟨Z3533,(R Z6717 u70 70),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R Z6966 u70 70),(R u1 Z39 1)⟩,⟨Z1158,(R (R Z4783 u8 8) u15 15),Z7708,Z1158⟩,⟨(R u48 Z2051 48),(R Z5278 u15 15),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2843,Z5687,Z2843,Z2843⟩⟩,⟨⟨Z329,(R Z4120 u12 12),Z7206,Z329⟩,⟨(R Z1385 u28 28),(R Z4876 u8 8),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2240 107),(R Z5373 u32 32),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3042 107),Z5805,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4372 u90 90),Z7442,(R u109 Z659 109)⟩,⟨(R Z1622 u93 93),(R (R Z4985 u12 12) u90 90),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u49 Z2527 49),(R Z5469 u32 32),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3260,(R Z6398 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z1019,(R Z4558 u32 32),Z7580,Z1019⟩,⟨Z1885,(R Z5199 u15 15),Z1885,Z1885⟩,⟨(R u113 Z2720 113),(R (R Z5587 u90 90) u93 93),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3591,Z6801,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R Z6984 u70 70),(R u65 Z115 65)⟩,⟨Z1190,(R Z4804 u8 8),Z7782,Z1190⟩,⟨Z2087,(R (R Z5307 u15 15) u124 124),Z2087,Z2087⟩,⟨Z2872,(R (R Z5713 u32 32) u93 93),Z2872,Z2872⟩⟩,⟨⟨Z350,(R Z4220 u15 15),Z7240,Z350⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R (R Z4924 u12 12) u15 15) u90 90),(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R u92 (R Z1461 u90 90) 92) u124 124)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R Z5405 u124 124),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨(R u109 Z3137 109),(R Z5861 u124 124),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4426 u90 90) u93 93),Z7481,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1768,(R (R Z5003 u12 12) u93 93),Z1768,Z1768⟩,⟨Z2574,(R Z5506 u124 124),Z2574,Z2574⟩,⟨Z3328,(R Z6460 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z1072,Z4608,Z7614,Z1072⟩,⟨Z1939,(R Z5220 u15 15),Z1939,Z1939⟩,⟨Z2768,(R (R Z5607 u90 90) u93 93),Z2768,Z2768⟩,⟨Z3675,Z6851,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4011 u8 8) u32 32),(R (R Z7021 u64 64) u70 70),Z173⟩,⟨(R Z1224 u8 8),(R (R Z4830 u8 8) u90 90),(R Z7814 u64 64),(R Z1224 u8 8)⟩,⟨(R Z2176 u46 46),Z5325,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u113 Z2934 113),(R Z5748 u93 93),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z455,Z4266,Z7288,Z455⟩,⟨(R u14 Z1525 14),(R Z4946 u12 12),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u109 Z2363 109),Z5430,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3195,(R (R Z6054 u70 70) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z932,(R Z4472 u93 93),(R Z7507 u88 88),Z932⟩,⟨(R u43 Z1801 43),(R Z5023 u12 12),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2633,Z5524,Z2633,Z2633⟩,⟨Z3452,Z6588,Z3452,Z3452⟩⟩,⟨⟨Z1105,(R Z4712 u124 124),(R Z7654 u88 88),Z1105⟩,⟨Z1983,(R (R Z5243 u15 15) u90 90),Z1983,Z1983⟩,⟨Z2784,(R Z5632 u90 90),Z2784,Z2784⟩,⟨Z3735,(R Z6903 u70 70),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R Z6946 u70 70),(R u65 Z26 65)⟩,⟨(R Z1146 u70 70),(R (R Z4749 u8 8) u12 12),(R (R Z7684 u64 64) u88 88),(R Z1146 u70 70)⟩,⟨Z2032,(R (R (R Z5265 u15 15) u93 93) u124 124),Z2032,Z2032⟩,⟨Z2828,(R Z5664 u32 32),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4080 u12 12) u93 93),(R Z7144 u64 64),(R u65 Z232 65)⟩,⟨Z1325,(R (R Z4858 u8 8) u93 93),Z1325,Z1325⟩,⟨(R u107 Z2226 107),Z5357,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2995 u90 90) u124 124),(R Z5777 u32 32),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4328 u93 93),(R Z7425 u88 88),(R u107 Z557 107)⟩,⟨Z1604,(R Z4972 u12 12),Z1604,Z1604⟩,⟨(R u113 Z2514 113),(R Z5455 u93 93),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3237 u47 47),Z6316,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z990,(R Z4532 u93 93),(R Z7565 u64 64),Z990⟩,⟨Z1867,(R (R Z5051 u12 12) u124 124),Z1867,Z1867⟩,⟨(R Z2678 u124 124),(R Z5556 u124 124),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3547,(R Z6726 u70 70),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R (R Z6970 u64 64) u70 70),(R u1 Z45 1)⟩,⟨Z1162,(R (R Z4788 u8 8) u93 93),(R Z7722 u64 64),Z1162⟩,⟨(R u48 Z2057 48),(R Z5283 u15 15),(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨Z2850,(R Z5695 u124 124),Z2850,Z2850⟩⟩,⟨⟨Z333,(R (R Z4201 u15 15) u90 90),Z7216,Z333⟩,⟨(R u92 Z1390 92),(R (R Z4891 u8 8) u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2244 43),(R Z5378 u32 32),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3073 u64 64),(R Z5825 u124 124),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z4382 u32 32),Z7456,(R u16 (R u14 Z685 14) 16)⟩,⟨(R u92 Z1658 92),(R (R Z4990 u12 12) u90 90),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u49 Z2531 49),Z5473,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3292,Z6413,Z3292,Z3292⟩⟩,⟨⟨(R u92 Z1030 92),(R Z4566 u32 32),Z7597,(R u92 Z1030 92)⟩,⟨Z1889,(R Z5204 u15 15),Z1889,Z1889⟩,⟨Z2734,(R Z5594 u90 90),Z2734,Z2734⟩,⟨Z3610,Z6809,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3984 u8 8) u15 15),(R Z7002 u70 70),(R u65 Z126 65)⟩,⟨Z1194,(R Z4811 u8 8),(R Z7786 u64 64),Z1194⟩,⟨(R Z2096 u112 112),(R (R Z5311 u15 15) u124 124),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2880,(R Z5718 u93 93),Z2880,Z2880⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R Z4240 u15 15),Z7260,(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1467,(R (R Z4928 u12 12) u15 15),Z1467,Z1467⟩,⟨(R u109 Z2316 109),Z5413,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3158,Z5970,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4444 u90 90),(R Z7487 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1774,(R (R Z5008 u12 12) u93 93),Z1774,Z1774⟩,⟨(R u49 Z2588 49),(R (R Z5510 u90 90) u93 93),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3353,(R Z6478 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z1093 u93 93),Z4636,Z7624,(R Z1093 u93 93)⟩,⟨Z1955,(R (R Z5224 u15 15) u93 93),Z1955,Z1955⟩,⟨Z2772,(R (R Z5611 u32 32) u90 90),Z2772,Z2772⟩,⟨Z3683,(R Z6862 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z180,(R (R Z4038 u8 8) u124 124),(R Z7027 u70 70),Z180⟩,⟨Z1254,(R (R (R Z4835 u8 8) u90 90) u124 124),(R Z7822 u64 64),Z1254⟩,⟨Z2197,(R Z5329 u93 93),Z2197,Z2197⟩,⟨Z2947,(R Z5754 u32 32),Z2947,Z2947⟩⟩,⟨⟨Z489,(R Z4274 u32 32),Z7400,Z489⟩,⟨(R u14 Z1529 14),(R (R Z4953 u12 12) u90 90),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5434 u90 90),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3200,(R Z6086 u70 70),Z3200,Z3200⟩⟩,⟨⟨Z941,Z4488,Z7513,Z941⟩,⟨(R u107 Z1819 107),(R Z5028 u12 12),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2646,Z5530,Z2646,Z2646⟩,⟨Z3489,Z6612,Z3489,Z3489⟩⟩,⟨⟨Z1109,(R Z4728 u124 124),(R Z7658 u88 88),Z1109⟩,⟨(R Z1992 u70 70),(R (R Z5247 u15 15) u93 93),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2795,(R (R Z5640 u90 90) u124 124),Z2795,Z2795⟩,⟨Z3758,(R Z6908 u70 70),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R Z6955 u70 70),(R u65 Z30 65)⟩,⟨Z1150,(R (R (R Z4771 u8 8) u15 15) u90 90),Z7697,Z1150⟩,⟨Z2041,(R (R Z5269 u15 15) u32 32),Z2041,Z2041⟩,⟨Z2834,(R (R Z5669 u32 32) u124 124),Z2834,Z2834⟩⟩,⟨⟨(R Z244 u70 70),(R Z4096 u12 12),(R Z7190 u88 88),(R Z244 u70 70)⟩,⟨(R Z1330 u28 28),(R (R Z4862 u8 8) u32 32),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2230 107),(R Z5364 u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2999,(R (R Z5786 u32 32) u124 124),Z2999,Z2999⟩⟩,⟨⟨(R u92 Z599 92),Z4346,(R Z7430 u88 88),(R u92 Z599 92)⟩,⟨Z1608,(R Z4977 u12 12),Z1608,Z1608⟩,⟨(R u113 Z2518 113),(R Z5460 u93 93),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3242,Z6336,Z3242,Z3242⟩⟩,⟨⟨Z996,(R (R Z4544 u93 93) u124 124),(R Z7570 u88 88),Z996⟩,⟨Z1875,(R (R Z5055 u12 12) u124 124),Z1875,Z1875⟩,⟨(R u49 Z2688 49),Z5573,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3566,(R Z6781 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R (R Z6975 u70 70) u88 88),(R u65 Z69 65)⟩,⟨Z1167,(R (R Z4796 u8 8) u124 124),(R Z7732 u64 64),Z1167⟩,⟨(R u48 Z2066 48),(R Z5291 u15 15),(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨Z2859,Z5703,Z2859,Z2859⟩⟩,⟨⟨Z340,(R Z4206 u15 15),Z7225,Z340⟩,⟨(R u92 Z1394 92),(R Z4899 u8 8),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2250 43),Z5386,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z5840 u124 124),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z762,(R Z4410 u124 124),(R Z7460 u64 64),Z762⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4994 u12 12),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),Z5479,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R (R Z3311 u112 112) u124 124),Z6426,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨Z1042,(R Z4575 u32 32),Z7601,Z1042⟩,⟨(R u45 Z1899 45),(R Z5208 u15 15),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2749,(R (R (R Z5598 u32 32) u90 90) u93 93),Z2749,Z2749⟩,⟨Z3633,(R Z6820 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z139,(R (R Z3998 u8 8) u90 90),(R Z7006 u70 70),Z139⟩,⟨(R Z1198 u88 88),(R (R Z4815 u8 8) u93 93),(R Z7790 u64 64),(R Z1198 u88 88)⟩,⟨(R Z2101 u112 112),Z5315,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R Z2890 u88 88),(R Z5732 u93 93),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4248 u15 15),Z7268,(R (R Z404 u80 80) u88 88)⟩,⟨Z1481,(R (R Z4933 u12 12) u15 15),Z1481,Z1481⟩,⟨(R u109 Z2323 109),Z5417,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3183 u46 46),(R Z5984 u88 88),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z894,(R Z4454 u90 90),Z7493,Z894⟩,⟨Z1779,(R (R Z5012 u12 12) u32 32),Z1779,Z1779⟩,⟨(R u113 Z2605 113),(R Z5514 u90 90),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3375,Z6498,Z3375,Z3375⟩⟩,⟨⟨Z1097,Z4652,Z7630,Z1097⟩,⟨(R Z1964 u46 46),(R Z5233 u15 15),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2776,(R (R Z5616 u32 32) u90 90),Z2776,Z2776⟩,⟨Z3707,(R Z6883 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z185,(R Z4046 u8 8),(R (R Z7033 u64 64) u70 70),Z185⟩,⟨Z1296,(R (R Z4839 u8 8) u32 32),Z7834,Z1296⟩,⟨Z2204,(R Z5337 u124 124),Z2204,Z2204⟩,⟨Z2957,(R Z5760 u32 32),Z2957,Z2957⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4288,Z7408,(R (R Z510 u78 78) u90 90)⟩,⟨Z1560,(R Z4958 u12 12),Z1560,Z1560⟩,⟨(R u49 Z2491 49),(R Z5439 u90 90),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3204,Z6118,Z3204,Z3204⟩⟩,⟨⟨Z962,Z4500,Z7520,Z962⟩,⟨Z1833,(R (R Z5033 u12 12) u124 124),Z1833,Z1833⟩,⟨Z2650,(R Z5536 u93 93),Z2650,Z2650⟩,⟨Z3498,(R Z6672 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z1113,(R (R Z4736 u8 8) u12 12),(R Z7665 u88 88),Z1113⟩,⟨Z1996,(R Z5251 u15 15),Z1996,Z1996⟩,⟨Z2807,(R Z5648 u90 90),Z2807,Z2807⟩,⟨Z3762,(R (R Z6916 u64 64) u70 70),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R Z6937 u70 70),(R u65 Z19 65)⟩,⟨Z1128,(R (R (R Z4741 u8 8) u12 12) u32 32),(R Z7674 u88 88),Z1128⟩,⟨(R Z2018 u47 47),(R Z5257 u15 15),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2818,(R Z5656 u93 93),Z2818,Z2818⟩⟩,⟨⟨Z191,(R Z4064 u12 12),Z7096,Z191⟩,⟨Z1312,(R Z4848 u8 8),(R Z7845 u64 64),Z1312⟩,⟨(R u43 Z2213 43),(R Z5343 u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2962,(R Z5767 u32 32),Z2962,Z2962⟩⟩,⟨⟨(R u107 Z542 107),Z4306,Z7414,(R u107 Z542 107)⟩,⟨Z1572,(R Z4964 u12 12),Z1572,Z1572⟩,⟨(R u113 Z2507 113),(R Z5444 u32 32),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3209,Z6294,Z3209,Z3209⟩⟩,⟨⟨Z980,(R (R Z4514 u32 32) u93 93),Z7541,Z980⟩,⟨Z1856,(R (R Z5039 u12 12) u124 124),Z1856,Z1856⟩,⟨Z2666,(R Z5543 u32 32),Z2666,Z2666⟩,⟨Z3517,(R Z6709 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,(R Z6963 u70 70),(R u1 Z36 1)⟩,⟨Z1155,(R (R Z4780 u8 8) u15 15),Z7703,Z1155⟩,⟨Z2048,(R (R Z5275 u15 15) u32 32),Z2048,Z2048⟩,⟨Z2839,(R Z5677 u124 124),Z2839,Z2839⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z4114 u12 12),Z7200,(R (R Z321 u8 8) u15 15)⟩,⟨(R Z1381 u28 28),(R Z4868 u8 8),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2237 107),(R (R Z5370 u93 93) u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3018 43),Z5798,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z618,Z4362,Z7436,Z618⟩,⟨(R Z1619 u93 93),(R (R Z4982 u12 12) u90 90),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u49 Z2523 49),(R Z5465 u32 32),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3252,(R Z6356 u88 88),Z3252,Z3252⟩⟩,⟨⟨Z1008,(R Z4554 u32 32),(R Z7576 u88 88),Z1008⟩,⟨Z1882,(R Z5196 u15 15),Z1882,Z1882⟩,⟨(R u113 Z2714 113),(R Z5584 u124 124),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3575,Z6793,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R (R Z6980 u70 70) u88 88),(R u1 Z89 1)⟩,⟨Z1187,(R Z4801 u8 8),Z7776,Z1187⟩,⟨Z2081,(R (R Z5300 u15 15) u124 124),Z2081,Z2081⟩,⟨Z2868,(R (R Z5709 u32 32) u93 93),Z2868,Z2868⟩⟩,⟨⟨Z347,(R (R Z4214 u15 15) u32 32),(R Z7236 u88 88),Z347⟩,⟨(R u92 Z1445 92),(R (R Z4921 u12 12) u15 15),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u45 Z2307 45),(R Z5400 u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3121 45),Z5858,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z775 u80 80),Z4420,Z7474,(R Z775 u80 80)⟩,⟨Z1754,(R Z5000 u12 12),Z1754,Z1754⟩,⟨(R u113 Z2556 113),Z5497,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3321,(R Z6446 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z1065,(R Z4584 u32 32),Z7609,Z1065⟩,⟨(R u109 Z1930 109),(R Z5216 u15 15),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2759,(R (R Z5604 u90 90) u93 93),Z2759,Z2759⟩,⟨Z3653,(R (R Z6828 u64 64) u88 88),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z4008 u8 8) u93 93),(R Z7014 u70 70),(R (R Z166 u8 8) u12 12)⟩,⟨Z1214,(R (R (R Z4827 u8 8) u90 90) u93 93),Z7797,Z1214⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5321,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2921 113),(R Z5741 u93 93),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4260,(R Z7277 u64 64),(R u65 Z440 65)⟩,⟨Z1491,(R Z4938 u12 12),Z1491,Z1491⟩,⟨(R u109 Z2328 109),Z5427,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3189,(R Z6042 u70 70),Z3189,Z3189⟩⟩,⟨⟨Z928,(R Z4464 u90 90),(R Z7503 u88 88),Z928⟩,⟨(R u43 Z1789 43),(R (R (R Z5018 u12 12) u32 32) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),(R Z5520 u90 90),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3386,Z6572,Z3386,Z3386⟩⟩,⟨⟨Z1102,(R Z4684 u124 124),(R Z7641 u88 88),Z1102⟩,⟨Z1972,(R (R Z5239 u15 15) u90 90),Z1972,Z1972⟩,⟨Z2781,(R Z5626 u90 90),Z2781,Z2781⟩,⟨Z3716,(R Z6893 u70 70),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R Z6942 u70 70),(R u65 Z23 65)⟩,⟨(R Z1143 u88 88),(R (R Z4745 u8 8) u12 12),(R (R Z7681 u64 64) u88 88),(R Z1143 u88 88)⟩,⟨Z2025,(R (R Z5261 u15 15) u93 93),Z2025,Z2025⟩,⟨Z2822,(R Z5661 u93 93),Z2822,Z2822⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4072 u12 12) u90 90),Z7139,(R u1 Z200 1)⟩,⟨Z1316,(R (R Z4855 u8 8) u93 93),(R Z7851 u64 64),Z1316⟩,⟨(R u43 Z2223 43),(R Z5350 u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2989,(R Z5773 u32 32),Z2989,Z2989⟩⟩,⟨⟨(R u107 Z551 107),Z4322,Z7421,(R u107 Z551 107)⟩,⟨Z1590,(R (R Z4968 u12 12) u93 93),Z1590,Z1590⟩,⟨(R u113 Z2511 113),Z5452,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6304 u88 88),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z986,(R Z4526 u93 93),Z7559,Z986⟩,⟨Z1863,(R (R Z5044 u12 12) u124 124),Z1863,Z1863⟩,⟨(R Z2675 u124 124),(R (R Z5548 u32 32) u124 124),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3540,(R Z6718 u70 70),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z6967 u70 70),(R u1 Z41 1)⟩,⟨Z1159,(R Z4784 u8 8),Z7710,Z1159⟩,⟨Z2052,(R Z5279 u15 15),Z2052,Z2052⟩,⟨Z2844,Z5689,Z2844,Z2844⟩⟩,⟨⟨Z330,(R Z4190 u15 15),Z7210,Z330⟩,⟨(R u92 Z1387 92),(R Z4879 u8 8),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2241 107),(R Z5374 u32 32),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3044 107),(R Z5814 u124 124),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4374,(R Z7443 u64 64),(R (R Z665 u78 78) u93 93)⟩,⟨Z1623,(R (R Z4987 u12 12) u90 90),Z1623,Z1623⟩,⟨(R u49 Z2528 49),(R (R Z5470 u32 32) u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3261,(R Z6400 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u92 Z1024 92),(R Z4560 u32 32),Z7584,(R u92 Z1024 92)⟩,⟨Z1886,(R Z5200 u15 15),Z1886,Z1886⟩,⟨(R u113 Z2725 113),(R (R Z5588 u32 32) u90 90),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3593,Z6803,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R Z6988 u70 70),(R u65 Z116 65)⟩,⟨Z1191,(R Z4807 u8 8),Z7783,Z1191⟩,⟨Z2088,(R Z5308 u15 15),Z2088,Z2088⟩,⟨Z2874,(R (R (R Z5714 u32 32) u93 93) u124 124),Z2874,Z2874⟩⟩,⟨⟨Z351,(R Z4224 u15 15),Z7244,Z351⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R Z4925 u12 12) u15 15),(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R u92 (R Z1462 u90 90) 92) u124 124)⟩,⟨(R u109 Z2313 109),Z5406,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3139 109),Z5862,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4428 u90 90) u93 93),(R Z7482 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,(R (R Z5004 u12 12) u93 93),Z1770,Z1770⟩,⟨Z2575,(R Z5507 u124 124),Z2575,Z2575⟩,⟨Z3337,(R Z6462 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z1089 u93 93),(R Z4612 u124 124),(R Z7617 u64 64),(R Z1089 u93 93)⟩,⟨Z1943,(R Z5221 u15 15),Z1943,Z1943⟩,⟨Z2769,(R (R Z5608 u32 32) u90 90),Z2769,Z2769⟩,⟨Z3677,Z6852,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4012 u8 8) u32 32),(R Z7023 u70 70),Z176⟩,⟨(R (R Z1225 u8 8) u32 32),(R (R Z4831 u8 8) u90 90),Z7815,(R (R Z1225 u8 8) u32 32)⟩,⟨(R Z2177 u46 46),Z5326,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u113 Z2937 113),(R (R Z5750 u93 93) u124 124),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z459,Z4268,(R Z7289 u64 64),Z459⟩,⟨Z1526,(R (R Z4949 u12 12) u124 124),Z1526,Z1526⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z5431 u90 90),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3197,(R (R Z6056 u70 70) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R Z933 u90 90),(R Z4474 u32 32),(R Z7508 u88 88),(R Z933 u90 90)⟩,⟨(R u43 Z1802 43),(R Z5025 u12 12),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2636,Z5526,Z2636,Z2636⟩,⟨Z3455,Z6594,Z3455,Z3455⟩⟩,⟨⟨Z1106,Z4716,(R Z7655 u88 88),Z1106⟩,⟨Z1986,(R (R (R Z5244 u15 15) u90 90) u124 124),Z1986,Z1986⟩,⟨Z2785,(R (R Z5635 u90 90) u124 124),Z2785,Z2785⟩,⟨Z3739,(R Z6904 u70 70),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R (R Z6947 u70 70) u88 88),(R u65 Z27 65)⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R Z4750 u8 8) u12 12),(R Z7685 u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2034,(R (R Z5266 u15 15) u93 93),Z2034,Z2034⟩,⟨Z2831,(R Z5665 u32 32),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4084 u12 12) u32 32),(R Z7157 u64 64),(R u65 Z233 65)⟩,⟨Z1326,(R (R Z4859 u8 8) u32 32),Z1326,Z1326⟩,⟨(R u107 Z2227 107),(R Z5360 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z5778 u32 32),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4330 u32 32),(R Z7426 u88 88),(R u107 Z558 107)⟩,⟨Z1605,(R Z4973 u12 12),Z1605,Z1605⟩,⟨(R u113 Z2515 113),(R Z5456 u93 93),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3238,Z6320,Z3238,Z3238⟩⟩,⟨⟨Z992,(R Z4538 u93 93),(R Z7566 u64 64),Z992⟩,⟨Z1869,(R Z5052 u12 12),Z1869,Z1869⟩,⟨(R Z2679 u124 124),(R Z5563 u124 124),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3550,(R Z6727 u70 70),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R (R Z6971 u70 70) u88 88),(R u65 Z63 65)⟩,⟨Z1163,(R (R Z4789 u8 8) u32 32),(R Z7726 u64 64),Z1163⟩,⟨(R u48 Z2060 48),(R Z5286 u15 15),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2852,Z5696,Z2852,Z2852⟩⟩,⟨⟨Z334,(R (R Z4202 u15 15) u90 90),Z7218,Z334⟩,⟨(R u92 Z1391 92),(R Z4892 u8 8),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2245 43),(R (R Z5379 u32 32) u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3074 u28 28) u64 64),Z5826,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z688 14),(R Z4384 u32 32),Z7457,(R u14 Z688 14)⟩,⟨(R u92 Z1664 92),(R (R Z4991 u12 12) u93 93),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u49 Z2532 49),Z5475,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3294,Z6414,Z3294,Z3294⟩⟩,⟨⟨Z1031,(R Z4568 u32 32),Z7598,Z1031⟩,⟨Z1890,(R (R Z5205 u15 15) u124 124),Z1890,Z1890⟩,⟨Z2737,(R (R Z5595 u90 90) u124 124),Z2737,Z2737⟩,⟨Z3613,Z6810,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3988 u8 8),(R Z7003 u70 70),(R u65 Z127 65)⟩,⟨(R Z1195 u88 88),(R Z4812 u8 8),Z7787,(R Z1195 u88 88)⟩,⟨(R Z2097 u112 112),(R Z5312 u15 15),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2883,(R Z5719 u93 93),Z2883,Z2883⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4242 u15 15) u124 124),Z7261,(R (R Z401 u70 70) u80 80)⟩,⟨Z1468,(R (R Z4929 u12 12) u15 15),Z1468,Z1468⟩,⟨(R u109 Z2317 109),Z5414,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3179 u46 46) u64 64),Z5972,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4445 u90 90),(R Z7488 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1775,(R (R (R Z5009 u12 12) u93 93) u124 124),Z1775,Z1775⟩,⟨(R u113 Z2602 113),(R (R Z5511 u32 32) u90 90),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3357,(R Z6480 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z1094 u93 93),(R Z4640 u124 124),(R Z7626 u64 64),(R Z1094 u93 93)⟩,⟨Z1956,(R (R Z5225 u15 15) u32 32),Z1956,Z1956⟩,⟨Z2773,(R (R Z5613 u32 32) u90 90),Z2773,Z2773⟩,⟨Z3684,Z6875,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4040 u8 8) u124 124),(R (R Z7030 u64 64) u70 70),Z182⟩,⟨Z1255,(R (R Z4836 u8 8) u90 90),(R Z7826 u64 64),Z1255⟩,⟨Z2201,(R Z5330 u32 32),Z2201,Z2201⟩,⟨Z2949,(R Z5755 u32 32),Z2949,Z2949⟩⟩,⟨⟨Z500,(R Z4276 u32 32),Z7403,Z500⟩,⟨(R u14 Z1536 14),(R Z4954 u12 12),(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u48 (R u16 Z2453 16) 48),(R Z5435 u90 90),(R u48 (R u16 Z2453 16) 48),(R u48 (R u16 Z2453 16) 48)⟩,⟨Z3201,(R (R Z6097 u64 64) u70 70),Z3201,Z3201⟩⟩,⟨⟨Z957,Z4490,Z7514,Z957⟩,⟨(R u107 Z1827 107),(R Z5029 u12 12),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2647,Z5531,Z2647,Z2647⟩,⟨Z3491,(R Z6626 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z1110,Z4732,(R (R Z7659 u64 64) u88 88),Z1110⟩,⟨(R Z1993 u70 70),(R (R Z5248 u15 15) u32 32),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2796,(R Z5641 u90 90),Z2796,Z2796⟩,⟨Z3759,(R Z6909 u70 70),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3826,(R (R Z6958 u64 64) u70 70),(R u65 Z31 65)⟩,⟨Z1151,(R (R Z4772 u8 8) u15 15),Z7698,Z1151⟩,⟨Z2043,(R (R Z5270 u15 15) u32 32),Z2043,Z2043⟩,⟨Z2835,(R Z5670 u32 32),Z2835,Z2835⟩⟩,⟨⟨(R u14 Z265 14),(R Z4098 u12 12),Z7191,(R u14 Z265 14)⟩,⟨(R Z1333 u28 28),(R (R Z4864 u8 8) u32 32),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2232 107),(R Z5365 u93 93),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3005 43),(R (R Z5787 u32 32) u124 124),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u92 Z605 92),Z4348,(R Z7431 u88 88),(R u92 Z605 92)⟩,⟨Z1615,(R Z4978 u12 12),Z1615,Z1615⟩,⟨(R u113 Z2519 113),(R (R Z5461 u93 93) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3244,Z6342,Z3244,Z3244⟩⟩,⟨⟨Z999,(R Z4546 u93 93),(R Z7571 u88 88),Z999⟩,⟨Z1876,(R Z5056 u12 12),Z1876,Z1876⟩,⟨(R u49 Z2694 49),(R Z5574 u124 124),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3569,Z6784,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R (R Z6976 u70 70) u88 88),(R u65 Z70 65)⟩,⟨Z1168,(R Z4797 u8 8),Z7772,Z1168⟩,⟨(R Z2072 u8 8),(R Z5292 u15 15),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2861 u64 64),Z5704,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z341,(R Z4208 u15 15),(R Z7227 u88 88),Z341⟩,⟨(R u92 Z1395 92),(R Z4900 u8 8),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2270 107),Z5391,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3078 u28 28) u64 64),Z5841,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z764,(R Z4412 u124 124),Z7462,Z764⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4995 u12 12),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),Z5480,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3312 u124 124),Z6430,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨Z1044,(R Z4576 u32 32),Z7602,Z1044⟩,⟨(R u45 Z1904 45),(R (R Z5209 u15 15) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2750,(R (R Z5599 u90 90) u93 93),Z2750,Z2750⟩,⟨Z3635,(R Z6821 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4000 u8 8) u90 90),(R Z7007 u70 70),Z141⟩,⟨(R Z1199 u88 88),(R (R Z4816 u8 8) u32 32),Z7791,(R Z1199 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5316 u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2891 u88 88),(R Z5734 u93 93),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R Z4252 u15 15),Z7269,(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1487,(R (R (R Z4934 u12 12) u15 15) u124 124),Z1487,Z1487⟩,⟨(R u109 Z2324 109),(R Z5418 u90 90),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6010,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z904,(R Z4456 u90 90),Z7496,Z904⟩,⟨Z1780,(R (R Z5013 u12 12) u32 32),Z1780,Z1780⟩,⟨(R u113 Z2612 113),(R Z5515 u90 90),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3378,(R Z6529 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z1098,(R Z4664 u124 124),(R Z7632 u64 64),Z1098⟩,⟨(R Z1965 u46 46),(R (R Z5235 u15 15) u90 90),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2777,(R Z5619 u90 90),Z2777,Z2777⟩,⟨Z3708,(R Z6884 u70 70),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z186,(R Z4048 u8 8),(R (R Z7035 u64 64) u70 70),Z186⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z4843 u8 8),(R Z7836 u64 64),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2205,Z5339,Z2205,Z2205⟩,⟨Z2958,(R Z5761 u32 32),Z2958,Z2958⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4298,Z7409,(R (R Z511 u78 78) u90 90)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(R Z4959 u12 12),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R u49 Z2495 49),(R (R Z5440 u90 90) u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3205,Z6174,Z3205,Z3205⟩⟩,⟨⟨Z967,(R Z4502 u124 124),(R Z7521 u64 64),Z967⟩,⟨Z1837,(R Z5034 u12 12),Z1837,Z1837⟩,⟨Z2651,(R (R Z5539 u93 93) u124 124),Z2651,Z2651⟩,⟨Z3500,(R Z6688 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z1114,(R (R Z4737 u8 8) u12 12),(R (R Z7666 u64 64) u88 88),Z1114⟩,⟨Z1999,(R Z5252 u15 15),Z1999,Z1999⟩,⟨Z2810,(R (R Z5650 u90 90) u124 124),Z2810,Z2810⟩,⟨Z3763,(R Z6932 u70 70),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36182 ok36182)
