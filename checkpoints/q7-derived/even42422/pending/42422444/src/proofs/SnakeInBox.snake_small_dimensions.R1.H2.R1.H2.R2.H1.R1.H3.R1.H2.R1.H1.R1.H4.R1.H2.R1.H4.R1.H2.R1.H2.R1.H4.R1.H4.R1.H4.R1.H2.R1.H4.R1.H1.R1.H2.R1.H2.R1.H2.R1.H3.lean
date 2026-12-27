import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s24750 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7600842268271616311320) (lf 2113540) (lf 2113540)) (node (lf 8781442908838841073806) (lf 137449960644730) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 185823237144659) (lf 6567788565847425204238) (lf 185823237144659) (lf 185823237144659)) (node (lf 115457138711704186097745982) (lf 8781541989675883348018) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 11745239183) (lf 9297996769550045495326) (lf 11745239183) (lf 11745239183)) (node (lf 8120639529) (lf 137455329091706) (lf 8120639529) (lf 8120639529)) (node (lf 122610245066907) (lf 891806189405683732) (lf 122610245066907) (lf 122610245066907)) (lf 3490077)) (node (node (lf 981886983952629915) (lf 9372026966613175435342) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325103) (lf 9224119709167897591816) (lf 12819325103) (lf 12819325103)) (node (lf 2105561) (lf 9224317875248083648534) (lf 2105561) (lf 2105561)) (lf 3408225)) (node (node (lf 12416524455) (lf 1125988427059118094) (lf 12416524455) (lf 12416524455)) (node (lf 50033081294923) (lf 909817294078165004) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443662515) (lf 909835987386449990) (lf 16443662515) (lf 16443662515)) (lf 7822131135164449013776))) (node (node (node (lf 1630375) (lf 6862900449926877265948) (lf 1630375) (lf 1630375)) (node (lf 16174686381) (lf 891806195512819754) (lf 16174686381) (lf 16174686381)) (node (lf 134705007206611) (lf 8781451897892126474254) (lf 134705007206611) (lf 134705007206611)) (node (lf 2105585) (lf 1098993771087544390) (lf 2105585) (lf 2105585))) (node (node (lf 15944596496389) (lf 9371783753541599313964) (lf 15944596496389) (lf 15944596496389)) (node (lf 32439015923739) (lf 6124958618387998687240) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 945866977925742612) (lf 6241820749) (lf 6241820749)) (lf 3309867)) (node (node (lf 990895282853224588) (lf 801729253485199368) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 96718788214909369626001440) (lf 8781541966586139164680) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2056427) (lf 8781397861293667696666) (lf 2056427) (lf 2056427)) (lf 3252619)) (node (node (lf 102816082665643) (lf 1157516373765963798) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249052440094493458444) (lf 7305712370893166362636) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 17114800371) (lf 7453250308979743342630) (lf 17114800371) (lf 17114800371)) (lf 6862999522521609830416))) (node (node (node (lf 13490266249) (lf 7600842270470639566876) (lf 13490266249) (lf 13490266249)) (node (lf 33538661834773) (lf 1157540564901183538) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430134423) (lf 90170019987476) (lf 14430134423) (lf 14430134423)) (lf 3547567)) (node (node (lf 1252047977422454807) (lf 8855419035764380090414) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 138001260044443) (lf 909801896485748744) (lf 138001260044443) (lf 138001260044443)) (node (lf 6376087631) (lf 891802896239738902) (lf 6376087631) (lf 6376087631)) (lf 3440961)) (node (node (lf 270367) (lf 801729253753634828) (lf 270367) (lf 270367)) (node (lf 630857) (lf 6567680478356856487948) (lf 630857) (lf 630857)) (node (lf 16980517037) (lf 1098987171064889370) (lf 16980517037) (lf 16980517037)) (lf 3473789)) (node (node (lf 103915460059301) (lf 765700457674129434) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300615) (lf 9224317869750525509644) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712114361) (lf 7748542329347709157414) (lf 16712114361) (lf 16712114361)) (lf 9372080975723843518480))) (node (node (node (lf 94568470151309) (lf 8043735265026314502172) (lf 94568470151309) (lf 94568470151309)) (node (lf 12416639155) (lf 1071967772794011722) (lf 12416639155) (lf 12416639155)) (node (lf 1794139) (lf 93469494558740) (lf 1794139) (lf 1794139)) (lf 3178773)) (node (node (lf 972878685320454280) (lf 9371927874227233570870) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107741) (lf 1098962980600758280) (lf 8389107741) (lf 8389107741)) (node (lf 761937) (lf 8781415873493153955862) (lf 761937) (lf 761937)) (lf 3293515)) (node (node (lf 161631296618535) (lf 90170759168014) (lf 161631296618535) (lf 161631296618535)) (node (lf 13893181639) (lf 134149813993484) (lf 13893181639) (lf 13893181639)) (node (lf 140203907735787) (lf 1071947981786038310) (lf 140203907735787) (lf 140203907735787)) (lf 9371630615761105649680)) (node (node (lf 61026049810471) (lf 97867542044722) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448841) (lf 7453160223793056235534) (lf 5436448841) (lf 5436448841)) (node (lf 9372081034555501134042) (lf 7453376411968333201450) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 6420178589958019465240)))) (node (node (node (node (lf 1409392645) (lf 9371765728147973521432) (lf 1409392645) (lf 1409392645)) (node (lf 3288719405) (lf 1157518573862993958) (lf 3288719405) (lf 3288719405)) (node (lf 133605361377491) (lf 8781397854696597929998) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204578824383) (lf 8781560004074392862770) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 113811198828687) (lf 8043699237328807100446) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639129) (lf 5682227753418909384712) (lf 12416639129) (lf 12416639129)) (node (lf 138003407855771) (lf 134151827439636) (lf 138003407855771) (lf 138003407855771)) (lf 3162407)) (node (node (lf 15944730714125) (lf 9372063014101892137072) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 7748398197666958622728) (lf 12819292319) (lf 12819292319)) (node (lf 9445732885817342951584) (lf 747687708432056346) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3514795)) (node (node (lf 101716168319113) (lf 93469293232148) (lf 101716168319113) (lf 101716168319113)) (node (lf 181425459019851) (lf 6272640659568023879692) (lf 181425459019851) (lf 181425459019851)) (node (lf 16846315731) (lf 1126008769500627014) (lf 16846315731) (lf 16846315731)) (lf 9297870661063897497616))) (node (node (node (lf 40133852274697) (lf 7895918118056491204636) (lf 40133852274697) (lf 40133852274697)) (node (lf 1466419) (lf 945849391041364010) (lf 1466419) (lf 1466419)) (node (lf 134155184308437) (lf 1098987170259582990) (lf 134155184308437) (lf 134155184308437)) (node (lf 3227907) (lf 1098993771355979850) (lf 3227907) (lf 3227907))) (node (node (lf 46732801187861) (lf 8855419034664868462636) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665754) (lf 7453124191697502322696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369885) (lf 1071972167417741332) (lf 8389369885) (lf 8389369885)) (lf 3457325)) (node (node (lf 52228882915343) (lf 1071945231127920648) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564833) (lf 1098989368880218120) (lf 1564833) (lf 1564833)) (node (lf 16040943819) (lf 7305676349792728727578) (lf 16040943819) (lf 16040943819)) (lf 3449251)) (node (node (lf 1053944579064430763) (lf 891795194289332246) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 13758980237) (lf 1098976175008923660) (lf 13758980237) (lf 13758980237)) (node (lf 139654621708470) (lf 9224137740059081523238) (lf 139654621708470) (lf 139654621708470)) (lf 8043618164838932889616))) (node (node (node (lf 1155085) (lf 9371765730346996776988) (lf 1155085) (lf 1155085)) (node (lf 103915996995749) (lf 1125997774183022642) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973401685) (lf 909809593067159572) (lf 5973401685) (lf 5973401685)) (lf 3293449)) (node (node (lf 118209782161559) (lf 9372026949020989390894) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227824150619963546) (lf 1125974681820758024) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6375989279) (lf 134151425671190) (lf 6375989279) (lf 6375989279)) (lf 3547567)) (node (node (lf 1319071) (lf 945844441829752844) (lf 1319071) (lf 1319071)) (node (lf 696397) (lf 1098956383799328780) (lf 696397) (lf 696397)) (node (lf 138554573144236) (lf 1098989370088177690) (lf 138554573144236) (lf 138554573144236)) (lf 3408255)) (node (node (lf 11611234445) (lf 945844442769276954) (lf 11611234445) (lf 11611234445)) (node (lf 113813078204559) (lf 90169483100174) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727731871803) (lf 8781596026274342125606) (lf 68727731871803) (lf 68727731871803)) (lf 6420169582758764707864))) (node (node (node (lf 112161730035853) (lf 9371927859933582409756) (lf 112161730035853) (lf 112161730035853)) (node (lf 105015642841255) (lf 1126010968322555978) (lf 105015642841255) (lf 105015642841255)) (node (lf 67626206978075) (lf 115459727441940) (lf 67626206978075) (lf 67626206978075)) (lf 3162391)) (node (node (lf 50031738724379) (lf 8043699252721969889338) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091067) (lf 801730902752641032) (lf 16980091067) (lf 16980091067)) (node (lf 663585) (lf 8781451902290172985366) (lf 663585) (lf 663585)) (lf 3162451)) (node (node (lf 11745435815) (lf 765700456868823054) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 6272568601973985820684) (lf 1646665) (lf 1646665)) (node (lf 1144046262788374702) (lf 891806195714146346) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 6862891436130552741904)) (node (node (lf 97318524510375) (lf 108862658060358) (lf 97318524510375) (lf 97318524510375)) (node (lf 7583965201) (lf 6125012664882062114830) (lf 7583965201) (lf 7583965201)) (node (lf 9372076526007534436538) (lf 9224263843047671382058) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 8043492068447412797464)))) (node (node (node (node (lf 1237129) (lf 7822257240352062128152) (lf 1237129) (lf 1237129)) (node (lf 7583703081) (lf 909818394999078950) (lf 7583703081) (lf 7583703081)) (node (lf 133055538430163) (lf 7305676343195658960910) (lf 133055538430163) (lf 133055538430163)) (node (lf 2105473) (lf 1098993769745367090) (lf 2105473) (lf 2105473))) (node (node (lf 82209907429036952849072140) (lf 9298140884738121613342) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622837) (lf 7305541231908302716936) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 945853783786012692) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309863)) (node (node (lf 85837127663781805736280076) (lf 725156514947497992) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325151) (lf 7305712368694143107080) (lf 17114325151) (lf 17114325151)) (node (lf 16712081577) (lf 909817295017689114) (lf 16712081577) (lf 16712081577)) (lf 3285391)) (node (node (lf 6789194545579406164104) (lf 115459526115348) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119860593524939) (lf 9224119711366920847372) (lf 119860593524939) (lf 119860593524939)) (node (lf 139104933028021) (lf 1126010968523882570) (lf 139104933028021) (lf 139104933028021)) (lf 7379472327789397770256))) (node (node (node (lf 9740205143287027277828) (lf 9297870667660967264284) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 168229171806259) (lf 134151827439649) (lf 168229171806259) (lf 168229171806259)) (node (lf 47834326425623) (lf 1098989369282871310) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293443) (lf 1126034060818202698) (lf 3293443) (lf 3293443))) (node (node (lf 10182981059645284720644) (lf 8855337970971087274030) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103916399583387) (lf 9224011622776840503304) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853149) (lf 1126030756914511892) (lf 14832853149) (lf 14832853149)) (lf 3277107)) (node (node (lf 87421577519247) (lf 725157614727577612) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105533) (lf 9224317867551502254088) (lf 2105533) (lf 2105533)) (node (lf 15772246187) (lf 9224137733462011756570) (lf 15772246187) (lf 15772246187)) (lf 3219847)) (node (node (lf 1417261) (lf 1157555956185153558) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1098987170125365260) (lf 1695823) (lf 1695823)) (node (lf 1693423836756377656) (lf 8781451911086266007590) (lf 1693423836756377656) (lf 1693423836756377656)) (lf 7600959357463881646096))) (node (node (node (lf 42334217805837) (lf 8855274910680699322396) (lf 42334217805837) (lf 42334217805837)) (node (lf 846777897163571364) (lf 945864784204152902) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564384981) (lf 90170288455700) (lf 14564384981) (lf 14564384981)) (lf 3326221)) (node (node (lf 963870386419859607) (lf 7822320306140008218676) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094124077) (lf 7305586267904576503816) (lf 4094124077) (lf 4094124077)) (node (lf 14967070879) (lf 7453232285785140805654) (lf 14967070879) (lf 14967070879)) (lf 3211591)) (node (node (lf 99517413531813) (lf 134151224262668) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463857270788) (lf 90169348882444) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1957999) (lf 1099009161297772570) (lf 1957999) (lf 1957999)) (lf 5829855753602429288464)) (node (node (lf 12684992677) (lf 141303619993626) (lf 12684992677) (lf 12684992677)) (node (lf 8781650092566125297862) (lf 909805195020632078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1702429936633724986) (lf 9224443984833743274022) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 7600761203478323494936))) (node (node (node (lf 43432789811215) (lf 7379481342685233922078) (lf 43432789811215) (lf 43432789811215)) (node (lf 12282388631) (lf 134154512769106) (lf 12282388631) (lf 12282388631)) (node (lf 50033349713947) (lf 765703198936973332) (lf 50033349713947) (lf 50033349713947)) (lf 3490073)) (node (node (lf 1270064576834273307) (lf 9150566947541339553850) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12684992669) (lf 1071946880395362312) (lf 12684992669) (lf 12684992669)) (node (lf 1827025) (lf 1098987170796453910) (lf 1827025) (lf 1827025)) (lf 3293523)) (node (node (lf 26940786663433) (lf 891801246435426318) (lf 26940786663433) (lf 26940786663433)) (node (lf 5973286921) (lf 1098960781845905420) (lf 5973286921) (lf 5973286921)) (node (lf 1974385) (lf 134151828439082) (lf 1974385) (lf 1974385)) (lf 9371648630159615164432)) (node (node (lf 96218744414351) (lf 130852890460193) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948557) (lf 801730903155294222) (lf 16174948557) (lf 16174948557)) (node (lf 1711438235534327868) (lf 9224281857446180896810) (lf 1711438235534327868) (lf 1711438235534327868)) (lf 9371657641756916432920)))) (node (node (node (node (lf 1368207) (lf 8043699234030272217112) (lf 1368207) (lf 1368207)) (node (lf 11879702673) (lf 801734195516096545) (lf 11879702673) (lf 11879702673)) (node (lf 5973385237) (lf 9224137726864941989902) (lf 5973385237) (lf 5973385237)) (node (lf 1056881) (lf 7748542346939895201862) (lf 1056881) (lf 1056881))) (node (node (lf 97316510998665) (lf 7822320299542938452008) (lf 97316510998665) (lf 97316510998665)) (node (lf 67624059232299) (lf 1098955284019249160) (lf 67624059232299) (lf 67624059232299)) (node (lf 6241869909) (lf 909835981346619412) (lf 6241869909) (lf 6241869909)) (lf 3522857)) (node (node (lf 846764701413228684) (lf 90170759118856) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 499745) (lf 1098976174740488200) (lf 499745) (lf 499745)) (node (lf 16107765928) (lf 1125990077131866138) (lf 16107765928) (lf 16107765928)) (lf 3441009)) (node (node (lf 1342104577880981547) (lf 137447141023764) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1679437) (lf 7748398199865981878284) (lf 1679437) (lf 1679437)) (node (lf 1135043461982863540) (lf 134156391841902) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 7527055287578597376016))) (node (node (node (lf 11342585993) (lf 8043555121041219354652) (lf 11342585993) (lf 11342585993)) (node (lf 133053390684339) (lf 1125993376136511530) (lf 133053390684339) (lf 133053390684339)) (node (lf 14564384979) (lf 9224317870850037137422) (lf 14564384979) (lf 14564384979)) (node (lf 3416479) (lf 1126034063234121838) (lf 3416479) (lf 3416479))) (node (node (lf 47830836387863) (lf 9298086850338686091310) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911211163) (lf 747672307484491784) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980353229) (lf 7453178242589612261398) (lf 16980353229) (lf 16980353229)) (lf 3522875)) (node (node (lf 8191210140627843104918) (lf 141298251169804) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1450145) (lf 639588114242846732) (lf 1450145) (lf 1450145)) (node (lf 16980467917) (lf 1098976175948447770) (lf 16980467917) (lf 16980467917)) (lf 3342715)) (node (node (lf 11068316686594672508940) (lf 90170288513050) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 43435743043599) (lf 1098989369148653580) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712114393) (lf 7748524314949199642662) (lf 16712114393) (lf 16712114393)) (lf 8043735258429244735504))) (node (node (node (lf 95118293082253) (lf 7527172387765978988572) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339772796967) (lf 1126008766681628705) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368585) (lf 909811792090447892) (lf 14564368585) (lf 14564368585)) (lf 3293455)) (node (node (lf 84628054252200188107210772) (lf 9371846809433940754486) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074909) (lf 1098960781577469960) (lf 4094074909) (lf 4094074909)) (node (lf 17114587343) (lf 6567806584643981230102) (lf 17114587343) (lf 17114587343)) (lf 3342663)) (node (node (lf 12080971941) (lf 88520215658510) (lf 12080971941) (lf 12080971941)) (node (lf 179225630408775) (lf 891789696731086860) (lf 179225630408775) (lf 179225630408775)) (node (lf 69826438094895) (lf 801732004143317030) (lf 69826438094895) (lf 69826438094895)) (lf 6862873421732043227152)) (node (node (lf 1433647) (lf 141298385584166) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 738672811790483470) (lf 5436465229) (lf 5436465229)) (node (lf 140204578791611) (lf 7748434245155675324458) (lf 140204578791611) (lf 140204578791611)) (lf 9297861658262689251352))) (node (node (node (lf 1216014782356914191) (lf 7527109338470707314718) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 7010591510958326464662) (lf 141303620681838) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 1071947978161569812) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293467)) (node (node (lf 120409073885339) (lf 8855365006862502707272) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309039) (lf 7305658325498614562824) (lf 4228309039) (lf 4228309039)) (node (lf 1810641) (lf 1098989369819742230) (lf 1810641) (lf 1810641)) (lf 3424599)) (node (node (lf 101716168335525) (lf 1071945231530573838) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027399305) (lf 1098962980869193740) (lf 14027399305) (lf 14027399305)) (node (lf 1974449) (lf 945853789289201714) (lf 1974449) (lf 1974449)) (lf 6862900443329807499280)) (node (node (lf 131403384971407) (lf 16375906337) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948497) (lf 1071946880798015502) (lf 16174948497) (lf 16174948497)) (node (lf 16980549821) (lf 1099009162371514410) (lf 16980549821) (lf 16980549821)) (lf 7895981166252251250712))))) (node (node (node (node (node (lf 872488965) (lf 7895990173451506008088) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715651726) (lf 141304022728826) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 185823505580115) (lf 7305658328797149446158) (lf 185823505580115) (lf 185823505580115)) (node (lf 14093889002892771967038) (lf 1098987172675502130) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 13892722831) (lf 9371783745845017919518) (lf 13892722831) (lf 13892722831)) (node (lf 8120639513) (lf 141304023384186) (lf 8120639513) (lf 8120639513)) (node (lf 122610245001371) (lf 909820588183601172) (lf 122610245001371) (lf 122610245001371)) (lf 3359007)) (node (node (lf 119859250954395) (lf 9372026971011221946454) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819325087) (lf 6567806576947399835656) (lf 12819325087) (lf 12819325087)) (node (lf 1777825) (lf 1099009161029337110) (lf 1777825) (lf 1777825)) (lf 3440993)) (node (node (lf 11342766217) (lf 88521021014036) (lf 11342766217) (lf 11342766217)) (node (lf 1486237360290627659) (lf 945846091097194508) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 2056435) (lf 945864784405479494) (lf 2056435) (lf 2056435)) (lf 7895918111459421437968))) (node (node (node (lf 891803995751956616) (lf 7379409283991684235292) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 11879653521) (lf 909820588183601185) (lf 11879653521) (lf 11879653521)) (node (lf 1098999269854716114) (lf 9224173755661961019406) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3162371) (lf 9224317901636362715206) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 7527172396562072010796) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924949035) (lf 6272532570977943535624) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369941) (lf 1071967769371164692) (lf 8389369941) (lf 8389369941)) (lf 3326251)) (node (node (lf 1302559) (lf 891801246032773128) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 1098987169856929800) (lf 1564861) (lf 1564861)) (node (lf 1925323) (lf 1098969578878582810) (lf 1925323) (lf 1925323)) (lf 3375481)) (node (node (lf 129204361732267) (lf 765694402843910166) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082829) (lf 7453286323483111211020) (lf 114912724082829) (lf 114912724082829)) (node (lf 16711868599) (lf 7748398214159633039398) (lf 16711868599) (lf 16711868599)) (lf 8043591143241168617488))) (node (node (node (lf 110511187435657) (lf 8043564128240474112028) (lf 110511187435657) (lf 110511187435657)) (node (lf 1387141674337476628) (lf 1157555958064201778) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 14967038103) (lf 765694402843820052) (lf 14967038103) (lf 14967038103)) (lf 3383707)) (node (node (lf 1252047979033067543) (lf 9298140893534214635566) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 7010609527555859234970) (lf 945830694041583624) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8523604059) (lf 909817294749253654) (lf 8523604059) (lf 8523604059)) (lf 3473729)) (node (node (lf 270365) (lf 891801246301208588) (lf 270365) (lf 270365)) (node (lf 5167980549) (lf 7305550241306580729868) (lf 5167980549) (lf 5167980549)) (node (lf 16174915757) (lf 9224263834251578359834) (lf 16174915757) (lf 16174915757)) (lf 3506557)) (node (node (lf 95119232770189) (lf 801729254693158938) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967751) (lf 1099009160358248460) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056315) (lf 8781559997477323096102) (lf 2056315) (lf 2056315)) (lf 5829873772398985314328))) (node (node (node (lf 112160656195725) (lf 8855419025868775440412) (lf 112160656195725) (lf 112160656195725)) (node (lf 101717107859607) (lf 1157555959674814538) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 97867541135380) (lf 51133398278219) (lf 51133398278219)) (lf 3195157)) (node (node (lf 1269787) (lf 9372026953419035902006) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 9224065665972369047560) (lf 12685107381) (lf 12685107381)) (node (lf 761889) (lf 1098971777633435670) (lf 761889) (lf 761889)) (lf 3342667)) (node (node (lf 161631833489447) (lf 747686058359308302) (lf 161631833489447) (lf 161631833489447)) (node (lf 14430052551) (lf 1125976880844013580) (lf 14430052551) (lf 14430052551)) (node (lf 132507192090831) (lf 134151560003622) (lf 132507192090831) (lf 132507192090831)) (lf 5829873768000938803216)) (node (node (lf 61026049810447) (lf 97867541782578) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965261) (lf 1098960781980123150) (lf 7583965261) (lf 7583965261)) (node (lf 9372081034555501134010) (lf 7748524317148222898218) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 6641539518842936737816)))) (node (node (node (node (lf 106501) (lf 7379535382582227583000) (lf 106501) (lf 106501)) (node (lf 3288703017) (lf 801732003941990438) (lf 3288703017) (lf 3288703017)) (node (lf 1089990970954121427) (lf 1098969578073276430) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 17114718399) (lf 1098989371698790450) (lf 17114718399) (lf 17114718399))) (node (node (lf 927837191354318991) (lf 8043708244528061857822) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622839) (lf 738667313829609480) (lf 16711622839) (lf 16711622839)) (node (lf 138003407790235) (lf 1125993373518610452) (lf 138003407790235) (lf 138003407790235)) (lf 3211559)) (node (node (lf 51129237069845) (lf 9372081028500401651824) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325175) (lf 8781415865796572561416) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 765702106941571098) (lf 1990891) (lf 1990891)) (lf 3539297)) (node (node (lf 12416524453) (lf 97867339808788) (lf 12416524453) (lf 12416524453)) (node (lf 120410416455883) (lf 7305658327697637818380) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315699) (lf 945866983428735050) (lf 16846315699) (lf 16846315699)) (lf 6862945479326081286160))) (node (node (node (lf 40134926016521) (lf 8043492070646436053020) (lf 40134926016521) (lf 40134926016521)) (node (lf 32439284441139) (lf 945849388893880362) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 9224263827654508593166) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 9224317903835385970762) (lf 3252619) (lf 3252619))) (node (node (lf 10182836931263069331460) (lf 9298140892434703007788) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 103916399648939) (lf 7748272096877392019464) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853205) (lf 134154512121876) (lf 14832853205) (lf 14832853205)) (lf 3162419)) (node (node (lf 52231030431771) (lf 134151224229896) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105535) (lf 9224281838754483224584) (lf 2105535) (lf 2105535)) (node (lf 16040943787) (lf 7453250302382673575962) (lf 16040943787) (lf 16040943787)) (lf 3473785)) (node (node (lf 128654538801323) (lf 1157533965952270358) (lf 128654538801323) (lf 128654538801323)) (node (lf 14027432077) (lf 9224173754562449391628) (lf 14027432077) (lf 14027432077)) (node (lf 136355683942582) (lf 7305712385186817523750) (lf 136355683942582) (lf 136355683942582)) (lf 9297996761853464100880))) (node (node (node (lf 24740957921293) (lf 7527109337371195686940) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322573477) (lf 909835981346619425) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401673) (lf 1071939182068416532) (lf 5973401673) (lf 5973401673)) (lf 3326217)) (node (node (lf 12282224791) (lf 9371765743541136310324) (lf 12282224791) (lf 12282224791)) (node (lf 9224218816401005428890) (lf 738672811387830280) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523603999) (lf 1125990076863430678) (lf 8523603999) (lf 8523603999)) (lf 3178821)) (node (node (lf 1319069) (lf 945832896219463692) (lf 1319069) (lf 1319069)) (node (lf 5704884229) (lf 9224011624975863758860) (lf 5704884229) (lf 5704884229)) (node (lf 131957100478636) (lf 9224281848650087874586) (lf 131957100478636) (lf 131957100478636)) (lf 3441023)) (node (node (lf 97318390243469) (lf 1157540563290570778) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532717199) (lf 747675606019375118) (lf 131405532717199) (lf 131405532717199)) (node (lf 69827243499579) (lf 1098993768940060710) (lf 69827243499579) (lf 69827243499579)) (lf 6862891440528599253016))) (node (node (node (lf 918828892453732493) (lf 9372026939125384740892) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015642841239) (lf 1126010966175072330) (lf 105015642841239) (lf 105015642841239)) (node (lf 67626341195851) (lf 130852890460180) (lf 67626341195851) (lf 67626341195851)) (lf 3211543)) (node (node (lf 50031738740763) (lf 9298077849736501100602) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058221) (lf 891802895300214792) (lf 12685058221) (lf 12685058221)) (node (lf 106390194915959185433296928) (lf 1098976175680012310) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195219)) (node (node (lf 12282355879) (lf 1157518572252381198) (lf 12282355879) (lf 12282355879)) (node (lf 4899528713) (lf 7453160222693544607756) (lf 4899528713) (lf 4899528713)) (node (lf 1080995317913600174) (lf 909820594223661098) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 7379400270195359711248)) (node (node (lf 97318524510351) (lf 141300533067846) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448525) (lf 1098962981003411470) (lf 14027448525) (lf 14027448525)) (node (lf 2072701) (lf 7748542331546732412970) (lf 2072701) (lf 2072701)) (lf 8855148807692109463576)))) (node (node (node (node (lf 1368201) (lf 7896044216647034552344) (lf 1368201) (lf 1368201)) (node (lf 7583703057) (lf 1071947981584711718) (lf 7583703057) (lf 7583703057)) (node (lf 133055538446547) (lf 7453250295785603809294) (lf 133055538446547) (lf 133055538446547)) (node (lf 1056895) (lf 9224317890641246437426) (lf 1056895) (lf 1056895))) (node (node (lf 79724190736521) (lf 9371927861033094037534) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622809) (lf 7453115184498247565320) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029609626) (lf 1071954575231434772) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326247)) (node (node (lf 85837127663781805736230924) (lf 725157614459142152) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9371806279240076607646) (lf 7453286321284087955464) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16711753897) (lf 945846092036718618) (lf 16711753897) (lf 16711753897)) (lf 3309935)) (node (node (lf 1400875) (lf 130852689133588) (lf 1400875) (lf 1400875)) (node (lf 128656686547147) (lf 6567806579146423091212) (lf 128656686547147) (lf 128656686547147)) (node (lf 136905641074869) (lf 1071972171041849426) (lf 136905641074869) (lf 136905641074869)) (lf 7600833256674315042832))) (node (node (node (lf 9740205152083120300036) (lf 9371657643955939688476) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 102816619602099) (lf 134151828414506) (lf 102816619602099) (lf 102816619602099)) (node (lf 52232641372183) (lf 9224281842053018107918) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 1099009165055869010) (lf 3318163) (lf 3318163))) (node (node (lf 10182981059645553156100) (lf 9371846805035894243374) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 105015911276715) (lf 675614712372822024) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832804045) (lf 137455329034260) (lf 14832804045) (lf 14832804045)) (lf 3309875)) (node (node (lf 105014032031895) (lf 88520081440780) (lf 105014032031895) (lf 105014032031895)) (node (lf 1515697) (lf 1099009160089813000) (lf 1515697) (lf 1515697)) (node (lf 16980517099) (lf 7305712378589747757082) (lf 16980517099) (lf 16980517099)) (lf 3244411)) (node (node (lf 26941055131661) (lf 134150485188630) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523139655) (lf 9224263826554996965388) (lf 44535523139655) (lf 44535523139655)) (node (lf 1693423836756377656) (lf 1098976176753754150) (lf 1693423836756377656) (lf 1693423836756377656)) (lf 7822320286348798918672))) (node (node (node (lf 9887652997286160605188) (lf 9150422815860589019164) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1098981675520925874) (lf 1071965573770756166) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14564384969) (lf 747682203089190932) (lf 14564384969) (lf 14564384969)) (lf 3211535)) (node (node (lf 1253401) (lf 9371927873127721943092) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 7453160220494521352200) (lf 4094124061) (lf 4094124061)) (node (lf 14967038159) (lf 8781397859094644441110) (lf 14967038159) (lf 14967038159)) (lf 3227975)) (node (node (lf 98967590600869) (lf 141303619878924) (lf 98967590600869) (lf 98967590600869)) (node (lf 1630279) (lf 747674506507747340) (lf 1630279) (lf 1630279)) (node (lf 69826572574799) (lf 9224443978236673507354) (lf 69826572574799) (lf 69826572574799)) (lf 6198790635077291409424)) (node (node (lf 11611185293) (lf 1125988427864424474) (lf 11611185293) (lf 11611185293)) (node (lf 8191291231262545068174) (lf 1071934784021889038) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140204713140411) (lf 1126034058402283558) (lf 140204713140411) (lf 140204713140411)) (lf 7895909108658213191704))) (node (node (node (lf 43433863553039) (lf 7600842271570151194654) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292327) (lf 141303620452434) (lf 12819292327) (lf 12819292327)) (node (lf 67626072694811) (lf 801731996492808212) (lf 67626072694811) (lf 67626072694811)) (lf 3162395)) (node (node (lf 1270064576834289691) (lf 9298140900131284402234) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091037) (lf 134151425556488) (lf 16980091037) (lf 16980091037)) (node (lf 2105567) (lf 9224263832052555104278) (lf 2105567) (lf 2105567)) (lf 3342675)) (node (node (lf 31338833174537) (lf 909815644944941070) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027399367) (lf 9224047653772882788364) (lf 14027399367) (lf 14027399367)) (node (lf 13577380161132323012656) (lf 1125993376337838122) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 6198817656675055681552)) (node (node (lf 131403384971431) (lf 130852890878062) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432081) (lf 891802895702867982) (lf 14027432081) (lf 14027432081)) (node (lf 16980599029) (lf 8781596028473365381162) (lf 16980599029) (lf 16980599029)) (lf 7379472332187444281368)))) (node (node (node (node (lf 1630351) (lf 9371927857734559154200) (lf 1630351) (lf 1630351)) (node (lf 16174686383) (lf 801734202965245994) (lf 16174686383) (lf 16174686383)) (node (lf 6241820693) (lf 7305712371992677990414) (lf 6241820693) (lf 6241820693)) (node (lf 2105599) (lf 8781560015069509140550) (lf 2105599) (lf 2105599))) (node (node (lf 7674638256168252850316) (lf 7527055302971760164908) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624059232283) (lf 9224002615577585745928) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869901) (lf 1071965570347876372) (lf 6241869901) (lf 6241869901)) (lf 3195179)) (node (node (lf 990879889489084556) (lf 747686057956655112) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 466993) (lf 9224173752363426136072) (lf 466993) (lf 466993)) (node (lf 16644636840) (lf 6272640667264605274138) (lf 16644636840) (lf 16644636840)) (lf 3457393)) (node (node (lf 163830319906859) (lf 137449758998548) (lf 163830319906859) (lf 163830319906859)) (node (lf 5436448843) (lf 8781415867995595816972) (lf 5436448843) (lf 5436448843)) (node (lf 1117027414004367540) (lf 1126030759733182574) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 7600842263873569800208))) (node (node (node (lf 13490069641) (lf 9297933718055750565916) (lf 13490069641) (lf 13490069641)) (node (lf 133053390700723) (lf 891810593559330866) (lf 133053390700723) (lf 133053390700723)) (node (lf 14967038163) (lf 1099009160492466190) (lf 14967038163) (lf 14967038163)) (lf 3449251)) (node (node (lf 47832447000599) (lf 9371873826633658515502) (lf 47832447000599) (lf 47832447000599)) (node (lf 102816351084699) (lf 765686706262409224) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 747687708163620886) (lf 14832738461) (lf 14832738461)) (lf 3350935)) (node (node (lf 8191210140627843104910) (lf 747686058225090572) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105521) (lf 738668413609689100) (lf 2105521) (lf 2105521)) (node (lf 16980467885) (lf 9224173762259030786074) (lf 16980467885) (lf 16980467885)) (lf 3391869)) (node (node (lf 1351112876781576204) (lf 90170759266330) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 61028197556239) (lf 9224281840953506480140) (lf 61028197556239) (lf 61028197556239)) (node (lf 16712114361) (lf 8781541983078813581350) (lf 16712114361) (lf 16712114361)) (lf 9298140877041540218896))) (node (node (node (lf 112710479126669) (lf 7822320292945868685340) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307680295) (lf 1126008769299300422) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885013) (lf 134150753566740) (lf 16711885013) (lf 16711885013)) (lf 3326223)) (node (node (lf 972865490711134344) (lf 9371864823832450269238) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107765) (lf 9224047651573859532808) (lf 8389107765) (lf 8389107765)) (node (lf 14966972575) (lf 7305676347593705472022) (lf 14966972575) (lf 14966972575)) (lf 3195211)) (node (node (lf 12081004709) (lf 1157507577135939598) (lf 12081004709) (lf 12081004709)) (node (lf 179226167279687) (lf 909804095509004300) (lf 179226167279687) (lf 179226167279687)) (node (lf 1648386740367253550) (lf 891803996690890790) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 7526956208386795044880)) (node (node (lf 26941189349415) (lf 93469494558753) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465225) (lf 6124994650483552600078) (lf 5436465225) (lf 5436465225)) (node (lf 140204578660539) (lf 8781451913285289263146) (lf 140204578660539) (lf 140204578660539)) (lf 9371648634557661675544))) (node (node (node (lf 1216014783430656015) (lf 8043618172535514284062) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3825655861) (lf 1157562559160598638) (lf 3825655861) (lf 3825655861)) (node (lf 138003542139091) (lf 134151558971412) (lf 138003542139091) (lf 138003542139091)) (lf 3326235)) (node (node (lf 120409073901723) (lf 9371873840927309676616) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228243487) (lf 7453232278088559411208) (lf 4228243487) (lf 4228243487)) (node (lf 2105565) (lf 9224281846451064619030) (lf 2105565) (lf 2105565)) (lf 3391835)) (node (node (lf 92919941079177) (lf 1157555955648282638) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270217) (lf 9224065668171392303116) (lf 14564270217) (lf 14564270217)) (node (lf 2007283) (lf 1071954578855804978) (lf 2007283) (lf 2007283)) (lf 7379409277394614468624)) (node (node (lf 131404458745999) (lf 16375906465) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 134151425605646) (lf 1728595) (lf 1728595)) (node (lf 9445872513900345000124) (lf 1126034058670719018) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 8043555118842196099096))))) (node (node (node (node (node (lf 1409359877) (lf 8043564126041450856472) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959783715618958) (lf 765703198936973345) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 185823505596499) (lf 7453232281387094294542) (lf 185823505596499) (lf 185823505596499)) (node (lf 17114816751) (lf 9224263847445717893170) (lf 17114816751) (lf 17114816751))) (node (node (lf 96217938927759) (lf 7600959365160463040542) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639157) (lf 5239505895649074839560) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855819) (lf 945849385739436052) (lf 138003407855819) (lf 138003407855819)) (lf 3490079)) (node (node (lf 119859250970779) (lf 9298239996915272777818) (lf 119859250970779) (lf 119859250970779)) (node (lf 17114325179) (lf 7305676339897124077576) (lf 17114325179) (lf 17114325179)) (node (lf 2105553) (lf 9224443976037650251798) (lf 2105553) (lf 2105553)) (lf 3473761)) (node (node (lf 97318121808009) (lf 11007172628) (lf 97318121808009) (lf 97318121808009)) (node (lf 181424653697099) (lf 134151425589260) (lf 181424653697099) (lf 181424653697099)) (node (lf 1990867) (lf 1071965573972082758) (lf 1990867) (lf 1990867)) (lf 8043492064049366286352))) (node (node (node (lf 1122313) (lf 7526983236581629083676) (lf 1122313) (lf 1122313)) (node (lf 16174686377) (lf 909820594022334506) (lf 16174686377) (lf 16174686377)) (node (lf 120960776315090) (lf 7453376396575170412558) (lf 120960776315090) (lf 120960776315090)) (node (lf 3195139) (lf 9224444002425929318470) (lf 3195139) (lf 3195139))) (node (node (lf 46731190542357) (lf 7822320301741961707564) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924949019) (lf 6567680476157833232392) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369933) (lf 134153975185428) (lf 8389369933) (lf 8389369933)) (lf 3391789)) (node (node (lf 17044242358287) (lf 909815644542287880) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 9224263824355973709832) (lf 1564857) (lf 1564857)) (node (lf 1925291) (lf 9224119719063502241818) (lf 1925291) (lf 1925291)) (lf 3408249)) (node (node (lf 129205167038635) (lf 765700457405693974) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832738507) (lf 7748434228663000907788) (lf 14832738507) (lf 14832738507)) (node (lf 17114521783) (lf 8781415882289246978086) (lf 17114521783) (lf 17114521783)) (lf 9371765723749927010320))) (node (node (node (lf 110512261243017) (lf 6862999529118679597084) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716973740197) (lf 134152365285426) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430036119) (lf 801723200399654932) (lf 14430036119) (lf 14430036119)) (lf 3178761)) (node (node (lf 1252047979033116695) (lf 9371927869829187059758) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9224227824150620029098) (lf 1071931485487005704) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376087583) (lf 945846091768283158) (lf 6376087583) (lf 6376087583)) (lf 3506497)) (node (node (lf 270361) (lf 909815644810723340) (lf 270361) (lf 270361)) (node (lf 696393) (lf 7453124193896525578252) (lf 696393) (lf 696393)) (node (lf 16980222125) (lf 7748542322750639390746) (lf 16980222125) (lf 16980222125)) (lf 3359103)) (node (node (lf 11611234469) (lf 891801247240732698) (lf 11611234469) (lf 11611234469)) (node (lf 122609439695047) (lf 9224443970540092112908) (lf 122609439695047) (lf 122609439695047)) (node (lf 69827377979483) (lf 1098989370893484070) (lf 69827377979483) (lf 69827377979483)) (lf 6198808653873847435288))) (node (node (node (lf 112161729937549) (lf 9150566931048665137180) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416639143) (lf 134153975185441) (lf 12416639143) (lf 12416639143)) (node (lf 67626206978131) (lf 108862657576980) (lf 67626206978131) (lf 67626206978131)) (lf 3277077)) (node (node (lf 32437673631771) (lf 9372062982216054931510) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 747687707224096776) (lf 12685107373) (lf 12685107373)) (node (lf 729169) (lf 9224137731262988501014) (lf 729169) (lf 729169)) (lf 3391821)) (node (node (lf 161631833538599) (lf 1157516373229092878) (lf 161631833538599) (lf 161631833538599)) (node (lf 14430101703) (lf 738672811656265740) (lf 14430101703) (lf 14430101703)) (node (lf 140203907735727) (lf 1125991177314582566) (lf 140203907735727) (lf 140203907735727)) (lf 6198808649475800924176)) (node (node (lf 34637770711055) (lf 108862657576993) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448785) (lf 9224047654872394416142) (lf 5436448785) (lf 5436448785)) (node (lf 9372081034554964132026) (lf 8781541985277836836906) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 6862900447727854010392)))) (node (node (node (node (lf 172037) (lf 7527109335172172431384) (lf 172037) (lf 172037)) (node (lf 3288702993) (lf 891803990382395425) (lf 3288702993) (lf 3288702993)) (node (lf 119861130461395) (lf 9224119712466432475150) (lf 119861130461395) (lf 119861130461395)) (node (lf 17114587327) (lf 9224281861844227407922) (lf 17114587327) (lf 17114587327))) (node (node (lf 1187857) (lf 8855419026968287068190) (lf 1187857) (lf 1187857)) (node (lf 12416622761) (lf 6272523563778688778248) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675210) (lf 891810587452260372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227943)) (node (node (lf 51129237069837) (lf 88520216551438) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819226783) (lf 1098971776693911560) (lf 12819226783) (lf 12819226783)) (node (lf 1982698) (lf 801730903960600602) (lf 1982698) (lf 1982698)) (lf 3211631)) (node (node (lf 11342749833) (lf 108862456250388) (lf 11342749833) (lf 11342749833)) (node (lf 129207314784459) (lf 7453232280287582666764) (lf 129207314784459) (lf 129207314784459)) (node (lf 16309182643) (lf 1071967772995338314) (lf 16309182643) (lf 16309182643)) (lf 8043537100045640073232))) (node (node (node (lf 40134926082057) (lf 8855148809891132719132) (lf 40134926082057) (lf 40134926082057)) (node (lf 168228903354419) (lf 1071950180607967274) (lf 168228903354419) (lf 168228903354419)) (node (lf 48934106587207) (lf 7748542316153569624078) (lf 48934106587207) (lf 48934106587207)) (node (lf 3260675) (lf 1099009164518998090) (lf 3260675) (lf 3260675))) (node (node (lf 10182981046451145187332) (lf 9371927868729675431980) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 103916399648923) (lf 8781289765007005958152) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853197) (lf 1126015363751493652) (lf 14832853197) (lf 14832853197)) (lf 3195187)) (node (node (lf 86441664369572614550798358) (lf 141303619846152) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548465) (lf 8781596009781667708936) (lf 1548465) (lf 1548465)) (node (lf 16846250187) (lf 7748398207562563272730) (lf 16846250187) (lf 16846250187)) (lf 3506553)) (node (node (lf 128655344107691) (lf 909815645481811990) (lf 128655344107691) (lf 128655344107691)) (node (lf 14832738445) (lf 7453376395475658784780) (lf 14832738445) (lf 14832738445)) (node (lf 139654621479094) (lf 7453286337776762372134) (lf 139654621479094) (lf 139654621479094)) (lf 9371783738148436525072))) (node (node (node (lf 42333143965709) (lf 7822257242551085383708) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025317) (lf 909835987185123398) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901717) (lf 134150485098516) (lf 8120901717) (lf 8120901717)) (lf 3178765)) (node (node (lf 118209782210711) (lf 7822257255745224917044) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227823600260169882) (lf 6124994647185017716744) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967070927) (lf 6272640665065582018582) (lf 14967070927) (lf 14967070927)) (lf 3293509)) (node (node (lf 1319065) (lf 1157540562351046668) (lf 1319065) (lf 1319065)) (node (lf 630789) (lf 675616911396077580) (lf 630789) (lf 630789)) (node (lf 138554170245292) (lf 1098993768134754330) (lf 138554170245292) (lf 138554170245292)) (lf 3539327)) (node (node (lf 11879686309) (lf 1071945232335880218) (lf 11879686309) (lf 11879686309)) (node (lf 131406606491847) (lf 801718802353127438) (lf 131406606491847) (lf 131406606491847)) (node (lf 1702429936701104186) (lf 9224317884044176670758) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 7379400274593406222360))) (node (node (node (lf 1171471) (lf 6862963501421172195358) (lf 1171471) (lf 1171471)) (node (lf 12819292339) (lf 1157555960211685458) (lf 12819292339) (lf 12819292339)) (node (lf 67626341195803) (lf 16375906324) (lf 67626341195803) (lf 67626341195803)) (lf 3277079)) (node (node (lf 1270046982769180699) (lf 8043735281518988918842) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685058205) (lf 909817293809729544) (lf 12685058205) (lf 12685058205)) (node (lf 1827037) (lf 7453376400973216923670) (lf 1827037) (lf 1827037)) (lf 3227987)) (node (node (lf 100067236446375) (lf 801729253887852558) (lf 100067236446375) (lf 100067236446375)) (node (lf 44535120453641) (lf 7748308127873434304524) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144046262788145326) (lf 945849391242690602) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 7600761199080276983824)) (node (node (lf 131403519221931) (lf 111061681578058) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027448465) (lf 747687707626749966) (lf 14027448465) (lf 14027448465)) (node (lf 1711438235534573660) (lf 8781559999676346351658) (lf 1711438235534573660) (lf 1711438235534573660)) (lf 9150296712871999160344)))) (node (node (node (node (lf 1630345) (lf 8043618169236979400728) (lf 1630345) (lf 1630345)) (node (lf 11879702701) (lf 1157555957258895398) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 7748398200965493506062) (lf 1744981) (lf 1744981)) (node (lf 1056893) (lf 1099009162908385330) (lf 1056893) (lf 1056893))) (node (node (lf 97316511015053) (lf 9372026940224896368670) (lf 97316511015053) (lf 97316511015053)) (node (lf 9150418326558640242840) (lf 7748263089678137262088) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9224362949183415074970) (lf 134152364376084) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3424553)) (node (node (lf 103914386186381) (lf 1157503178686709768) (lf 103914386186381) (lf 103914386186381)) (node (lf 516129) (lf 7748434226463977652232) (lf 516129) (lf 516129)) (node (lf 16644964552) (lf 1071946881603321882) (lf 16644964552) (lf 16644964552)) (lf 3342703)) (node (node (lf 32438747504683) (lf 16375881748) (lf 32438747504683) (lf 32438747504683)) (node (lf 128657491853515) (lf 7305676342096147333132) (lf 128657491853515) (lf 128657491853515)) (node (lf 139104664330421) (lf 134154512793682) (lf 139104664330421) (lf 139104664330421)) (lf 9371720687753653223440))) (node (node (node (lf 9740205152083657170948) (lf 6862963500321660567580) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 102266796671155) (lf 141303620124714) (lf 102266796671155) (lf 102266796671155)) (node (lf 12617996333166656897046) (lf 8781596013080202592270) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3326211) (lf 9224444009022999085138) (lf 3326211) (lf 3326211))) (node (node (lf 1237015) (lf 7822347324439237607470) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 693629111150739464) (lf 105015911276699) (lf 105015911276699)) (node (lf 16980353237) (lf 738675011350642710) (lf 16980353237) (lf 16980353237)) (lf 3326259)) (node (node (lf 105014032031887) (lf 725164211797442572) (lf 105014032031887) (lf 105014032031887)) (node (lf 1515681) (lf 9224443968341068857352) (lf 1515681) (lf 1515681)) (node (lf 16175161549) (lf 7453286331179692605466) (lf 16175161549) (lf 16175161549)) (lf 3277179)) (node (node (lf 33538124898317) (lf 134151224344598) (lf 33538124898317) (lf 33538124898317)) (node (lf 52232104534087) (lf 7748542315054057996300) (lf 52232104534087) (lf 52232104534087)) (node (lf 1693423836756377656) (lf 9224173768856100552742) (lf 1693423836756377656) (lf 1693423836756377656)) (lf 7600977371862391160848))) (node (node (node (lf 9887797112474236461060) (lf 9297996768450533867548) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1098981675520925860) (lf 1157555959406379078) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711885015) (lf 765696601867108372) (lf 16711885015) (lf 16711885015)) (lf 3244303)) (node (node (lf 13745439023113) (lf 9372026952319524274228) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107771) (lf 7748308125674411048968) (lf 8389107771) (lf 8389107771)) (node (lf 17114587351) (lf 1098969578610147350) (lf 17114587351) (lf 17114587351)) (lf 3260743)) (node (node (lf 98967590600869) (lf 1125988426924900364) (lf 98967590600869) (lf 98967590600869)) (node (lf 47834058006599) (lf 765688905285664780) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826572574767) (lf 1126034057596977178) (lf 69826572574767) (lf 69826572574767)) (lf 6346364587667236257808)) (node (node (lf 12684992653) (lf 91270471270433) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092566125297806) (lf 134149948211214) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139105067032763) (lf 7305712387385840779306) (lf 139105067032763) (lf 139105067032763)) (lf 8043483061248158040088))) (node (node (node (lf 43433863667727) (lf 8043564129339985739806) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292311) (lf 1126015363751493665) (lf 12819292311) (lf 12819292311)) (node (lf 67626072629275) (lf 891803990382395412) (lf 67626072629275) (lf 67626072629275)) (lf 3244315)) (node (node (lf 102815008792731) (lf 9371927876426256826426) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 1125990075923906568) (lf 4228341791) (lf 4228341791)) (node (lf 1826977) (lf 7748542320551616135190) (lf 1826977) (lf 1826977)) (lf 3424597)) (node (node (lf 10920724719606218145800) (lf 1157536164438687758) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14564270279) (lf 6272586616372495335436) (lf 14564270279) (lf 14564270279)) (node (lf 1657395039200477232) (lf 891810593760657458) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 6346391609265000529936)) (node (node (lf 105015105904783) (lf 130852890615918) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948553) (lf 909817294212382734) (lf 16174948553) (lf 16174948553)) (node (lf 139105067245757) (lf 1098993769208496170) (lf 139105067245757) (lf 139105067245757)) (lf 7527046284777389129752)))) (node (node (node (node (lf 1368215) (lf 9372026936926361485336) (lf 1368215) (lf 1368215)) (node (lf 11879686313) (lf 801734200817762346) (lf 11879686313) (lf 11879686313)) (node (lf 12544200349672429731860) (lf 7453286324582622838798) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2105597) (lf 1098989373040967750) (lf 2105597) (lf 2105597))) (node (node (lf 7674638256168252850312) (lf 9371765739143089799212) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 34638576115755) (lf 639585915219591176) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369947) (lf 134153706717204) (lf 8389369947) (lf 8389369947)) (lf 3244331)) (node (node (lf 990895282853224602) (lf 765686706262515720) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 466977) (lf 7453376393276635529224) (lf 466977) (lf 466977)) (node (lf 136355549610152) (lf 7305658335394219212826) (lf 136355549610152) (lf 136355549610152)) (lf 3482023)) (node (node (lf 163831125213227) (lf 137447611514900) (lf 163831125213227) (lf 163831125213227)) (node (lf 5167996941) (lf 1098971776962347020) (lf 5167996941) (lf 5167996941)) (node (lf 1135041812513849524) (lf 137455329378426) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 8043564121643404345360))) (node (node (node (lf 11342651529) (lf 9371720694350722990108) (lf 11342651529) (lf 11342651529)) (node (lf 1482805) (lf 909824992068845618) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 9224443971639603740686) (lf 122609976631447) (lf 122609976631447)) (lf 3482023)) (node (node (lf 47832447049751) (lf 8855392014166615818286) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001260109995) (lf 801715503818244104) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353181) (lf 765702106673135638) (lf 16980353181) (lf 16980353181)) (lf 3375425)) (node (node (lf 8191210140627843072142) (lf 765688905285771276) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105505) (lf 6124958620587021942796) (lf 2105505) (lf 2105505)) (node (lf 15772262573) (lf 7453376403172240179226) (lf 15772262573) (lf 15772262573)) (lf 3416479)) (node (node (lf 97318390292645) (lf 747686059164614682) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028197523471) (lf 8781596011980690964492) (lf 61028197523471) (lf 61028197523471)) (node (lf 2040025) (lf 1098987171870195750) (lf 2040025) (lf 2040025)) (lf 9371927853336512643088))) (node (node (node (lf 112711552868493) (lf 7600977378459460927516) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239992635415) (lf 1126008767151816774) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368537) (lf 1125984577425457172) (lf 14564368537) (lf 14564368537)) (lf 3375377)) (node (node (lf 972878685320454294) (lf 9371873831031705026614) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094009373) (lf 738675010411118600) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 7453250300183650320406) (lf 17114587295) (lf 17114587295)) (lf 3244363)) (node (node (lf 1368103) (lf 725164211931660302) (lf 1368103) (lf 1368103)) (node (lf 179226167328839) (lf 945832893064839180) (lf 179226167328839) (lf 179226167328839)) (node (lf 1648379043718479918) (lf 909818395200405542) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 7600743184681767469072)) (node (node (lf 34637770743847) (lf 93469495533610) (lf 34637770743847) (lf 34637770743847)) (node (lf 7583965263) (lf 6272568603073497448462) (lf 7583965263) (lf 7583965263)) (node (lf 138005018534075) (lf 1098976177022189610) (lf 138005018534075) (lf 138005018534075)) (lf 6198817661073102192664))) (node (node (node (lf 1216014783430770703) (lf 8855274911780210950174) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825639465) (lf 137455329034273) (lf 3825639465) (lf 3825639465)) (node (lf 121510733439131) (lf 1125991174495322132) (lf 121510733439131) (lf 121510733439131)) (lf 3375389)) (node (node (lf 102265185861787) (lf 9372026963314640552008) (lf 102265185861787) (lf 102265185861787)) (node (lf 8523341855) (lf 8781397851398063046664) (lf 8523341855) (lf 8523341855)) (node (lf 1810593) (lf 8781596017478249103382) (lf 1810593) (lf 1810593)) (lf 3318163)) (node (node (lf 11342766245) (lf 134151224279054) (lf 11342766245) (lf 11342766245)) (node (lf 972891882211819656) (lf 765702106002046988) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846332147) (lf 134152365310002) (lf 16846332147) (lf 16846332147)) (lf 7526983229984559317008)) (node (node (lf 7010555477762724118670) (lf 16375906433) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 50033618231379) (lf 1125990076326559758) (lf 50033618231379) (lf 50033618231379)) (node (lf 2089087) (lf 7453376416366379712562) (lf 2089087) (lf 2089087)) (lf 7379481339386699038744))))) (node (node (node (node (node (lf 73733) (lf 9371729699350954491928) (lf 73733) (lf 73733)) (node (lf 8781505959233624260750) (lf 765703206922960934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953392339) (lf 7748380186566983991310) (lf 120410953392339) (lf 120410953392339)) (node (lf 17114816703) (lf 7748542335944778924082) (lf 17114816703) (lf 17114816703))) (node (node (lf 13892837519) (lf 7600977379558972555294) (lf 13892837519) (lf 13892837519)) (node (lf 12416639145) (lf 630578715964833800) (lf 12416639145) (lf 12416639145)) (node (lf 120410684874907) (lf 1071950177184858132) (lf 120410684874907) (lf 120410684874907)) (lf 3522847)) (node (node (lf 1286173) (lf 9372081016405773746266) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 7453250292487068925960) (lf 12819292335) (lf 12819292335)) (node (lf 1712289) (lf 1126034057328541718) (lf 1712289) (lf 1712289)) (lf 3490145)) (node (node (lf 11879653541) (lf 93461307203604) (lf 11879653541) (lf 11879653541)) (node (lf 181425459003467) (lf 1125990076192342028) (lf 181425459003467) (lf 181425459003467)) (node (lf 1990835) (lf 134153707487302) (lf 1990835) (lf 1990835)) (lf 9150296708473952649232))) (node (node (node (lf 22541666230281) (lf 7600770212876601507868) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686353) (lf 945849385739436065) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269854716114) (lf 8781541969884674048014) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3219847) (lf 1126034060549767238) (lf 3219847) (lf 3219847))) (node (node (lf 46732801155093) (lf 7600977387255553949740) (lf 46732801155093) (lf 46732801155093)) (node (lf 67623924883483) (lf 7305550239107557474312) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241755165) (lf 1126010965704917012) (lf 6241755165) (lf 6241755165)) (lf 3440941)) (node (node (lf 52228882915351) (lf 945844441561317384) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564849) (lf 7748542312855034740744) (lf 1564849) (lf 1564849)) (node (lf 16846282987) (lf 6567806586843004485658) (lf 16846282987) (lf 16846282987)) (lf 3424633)) (node (node (lf 102266259734699) (lf 1157518572789252118) (lf 102266259734699) (lf 102266259734699)) (node (lf 121509793849485) (lf 8781451896792614846476) (lf 121509793849485) (lf 121509793849485)) (node (lf 139654621708502) (lf 1098971778707177510) (lf 139654621708502) (lf 139654621708502)) (lf 7822257235954015617040))) (node (node (node (lf 900812294652559497) (lf 8043591149838238384156) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134702591025331) (lf 141303620190258) (lf 134702591025331) (lf 134702591025331)) (node (lf 8191327264458147414166) (lf 891795194289242132) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211529)) (node (node (lf 100615985504407) (lf 9298239972726016966702) (lf 100615985504407) (lf 100615985504407)) (node (lf 9224227824150620029082) (lf 134149545558024) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376054863) (lf 1071946881334886422) (lf 6376054863) (lf 6376054863)) (lf 3522881)) (node (node (lf 270353) (lf 945832893064945676) (lf 270353) (lf 270353)) (node (lf 598021) (lf 8781289767206029213708) (lf 598021) (lf 598021)) (node (lf 138554573144268) (lf 8781559990880253329434) (lf 138554573144268) (lf 138554573144268)) (lf 3383707)) (node (node (lf 12684992683) (lf 909815645750247450) (lf 12684992683) (lf 12684992683)) (node (lf 131405532717255) (lf 1126034056657453068) (lf 131405532717255) (lf 131405532717255)) (node (lf 69827377979451) (lf 9224281855247157641254) (lf 69827377979451) (lf 69827377979451)) (lf 6346382606463792283672))) (node (node (node (lf 918828892453732493) (lf 9298140883638609985564) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639127) (lf 134153975898186) (lf 12416639127) (lf 12416639127)) (node (lf 67626206978123) (lf 111061680865300) (lf 67626206978123) (lf 67626206978123)) (lf 3293461)) (node (node (lf 50029859676187) (lf 9372080996614564446262) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107357) (lf 765702105733611528) (lf 12685107357) (lf 12685107357)) (node (lf 729121) (lf 7453286328980669349910) (lf 729121) (lf 729121)) (lf 3457359)) (node (node (lf 100617059377319) (lf 765690004797399054) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661570236615) (lf 6124994649384040972300) (lf 117661570236615) (lf 117661570236615)) (node (lf 1144046262788374734) (lf 801734203166572586) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 6420169578360718196752)) (node (node (lf 61026049777679) (lf 108862658322502) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965257) (lf 738675010813771790) (lf 7583965257) (lf 7583965257)) (node (lf 9298289549712696230074) (lf 1098987172138631210) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 7379409281792660979736)))) (node (node (node (node (lf 1171593) (lf 7600896311467144855576) (lf 1171593) (lf 1171593)) (node (lf 7583703085) (lf 891803996489564198) (lf 7583703085) (lf 7583703085)) (node (lf 133055269994707) (lf 6567806580245934718990) (lf 133055269994707) (lf 133055269994707)) (node (lf 9445881521099197104318) (lf 8781596032871411892274) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 9346855575561) (lf 9150566932148176764958) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622745) (lf 6567671468958578475016) (lf 12416622745) (lf 12416622745)) (node (lf 8191345281055680184474) (lf 909824986230177812) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3260711)) (node (node (lf 85837127663781805736280084) (lf 88521021857818) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325167) (lf 9224137723566407106568) (lf 17114325167) (lf 17114325167)) (node (lf 16712081609) (lf 891802896508174362) (lf 16712081609) (lf 16712081609)) (lf 3244399)) (node (node (lf 12416524425) (lf 111061479538708) (lf 12416524425) (lf 12416524425)) (node (lf 129207314800843) (lf 1098969577939058700) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104664576181) (lf 134153975922762) (lf 139104664576181) (lf 139104664576181)) (lf 6420241635954756255760))) (node (node (node (lf 9740061028098951421956) (lf 9150296715071022415900) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 168229171789875) (lf 1157555957527330858) (lf 168229171789875) (lf 168229171789875)) (node (lf 52232641470535) (lf 8781559984283183562766) (lf 52232641470535) (lf 52232641470535)) (node (lf 3285391) (lf 9224444004624952574026) (lf 3285391) (lf 3285391))) (node (node (lf 10182981059645553180693) (lf 7600959373956556062766) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 138001394393267) (lf 1098956383530893320) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353243) (lf 134156391399444) (lf 16980353243) (lf 16980353243)) (lf 3227955)) (node (node (lf 86441664369572614550798350) (lf 1125988426656464904) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548449) (lf 1098993766926794760) (lf 1548449) (lf 1548449)) (node (lf 16846250155) (lf 1098971777901871130) (lf 16846250155) (lf 16846250155)) (lf 3187075)) (node (node (lf 128655344124075) (lf 1157536164975558678) (lf 128655344124075) (lf 128655344124075)) (node (lf 990906280989769868) (lf 8781541968785162420236) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139654218825910) (lf 7748434242956652068902) (lf 139654218825910) (lf 139654218825910)) (lf 7527172381168909221904))) (node (node (node (lf 42334217707533) (lf 8043618171436002656284) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702859460773) (lf 1157536168196784198) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901657) (lf 1125982378402168852) (lf 8120901657) (lf 8120901657)) (lf 3244301)) (node (node (lf 14429905047) (lf 8043618184630142189620) (lf 14429905047) (lf 14429905047)) (node (lf 4094124085) (lf 6272568599774962565128) (lf 4094124085) (lf 4094124085)) (node (lf 17114587355) (lf 7305658333195195957270) (lf 17114587355) (lf 17114587355)) (lf 3342661)) (node (node (lf 1319057) (lf 1071945231396356108) (lf 1319057) (lf 1319057)) (node (lf 696325) (lf 693631310173995020) (lf 696325) (lf 696325)) (node (lf 138554572898476) (lf 9224317877447106904090) (lf 138554572898476) (lf 138554572898476)) (lf 5756068777307456864272)) (node (node (lf 103915460010125) (lf 134151224377370) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532684431) (lf 891790796242714638) (lf 131405532684431) (lf 131405532684431)) (node (lf 1702428837122097210) (lf 1099009162103078950) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 7526974227183351070744))) (node (node (node (lf 25840603766799) (lf 8043555122140730982430) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282388647) (lf 134154512121889) (lf 12282388647) (lf 12282388647)) (node (lf 67626072694859) (lf 137449960325140) (lf 67626072694859) (lf 67626072694859)) (lf 3326231)) (node (node (lf 1270064574955225115) (lf 8855419042361449857082) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16980091061) (lf 945846090828759048) (lf 16980091061) (lf 16980091061)) (node (lf 1827033) (lf 8781541974282720559126) (lf 1827033) (lf 1827033)) (lf 3277139)) (node (node (lf 1384489) (lf 891790796242821134) (lf 1384489) (lf 1384489)) (node (lf 5436416009) (lf 8781325796003048243212) (lf 5436416009) (lf 5436416009)) (node (lf 1144045712696787118) (lf 1071950180809293866) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 8043483056850111528976)) (node (node (lf 131403519221903) (lf 115459728089170) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432137) (lf 765702106136264718) (lf 14027432137) (lf 14027432137)) (node (lf 1711438235534573628) (lf 1098989371161919530) (lf 1711438235534573628) (lf 1711438235534573628)) (lf 9297870665461944008728)))) (node (node (node (node (lf 1237135) (lf 7822320290746845429784) (lf 1237135) (lf 1237135)) (node (lf 11879702697) (lf 134151559979046) (lf 11879702697) (lf 11879702697)) (node (lf 5704933397) (lf 1098971777096564750) (lf 5704933397) (lf 5704933397)) (node (lf 1056889) (lf 9224443991430813040690) (lf 1056889) (lf 1056889))) (node (node (lf 114908697059465) (lf 9371765736944066543656) (lf 114908697059465) (lf 114908697059465)) (node (lf 1531963) (lf 8781280757807751200776) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 1125997771565187092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457321)) (node (node (lf 121506572230797) (lf 725164211529007112) (lf 121506572230797) (lf 121506572230797)) (node (lf 499761) (lf 8781451894593591590920) (lf 499761) (lf 499761)) (node (lf 16644964520) (lf 134151425703962) (lf 16644964520) (lf 16644964520)) (lf 3408241)) (node (node (lf 1342104577880981547) (lf 17248976916) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 128657491869899) (lf 7453250294686092181516) (lf 128657491869899) (lf 128657491869899)) (node (lf 1135043461982863572) (lf 1126015366570393682) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 7379481334988652527632))) (node (node (node (lf 10268844169) (lf 7379472334386467536924) (lf 10268844169) (lf 10268844169)) (node (lf 133053122248883) (lf 1125993373518610465) (lf 133053122248883) (lf 133053122248883)) (node (lf 12617996333166656798742) (lf 1098993767329447950) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3350935) (lf 1126034061355073618) (lf 3350935) (lf 3350935))) (node (node (lf 30238650343447) (lf 8043708253324154880046) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001528610995) (lf 90169080446984) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832803997) (lf 7305604289999667413014) (lf 14832803997) (lf 14832803997)) (lf 3391797)) (node (node (lf 7010483411371519295630) (lf 90170759151628) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105529) (lf 1126034056389017608) (lf 2105529) (lf 2105529)) (node (lf 16175161517) (lf 7748434236359582302234) (lf 16175161517) (lf 16175161517)) (lf 3309947)) (node (node (lf 1351112876781576234) (lf 134150485975062) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 61028197556295) (lf 8781559983183671934988) (lf 61028197556295) (lf 61028197556295)) (node (lf 2040053) (lf 7453376409769309945894) (lf 2040053) (lf 2040053)) (lf 8043708236831480463376))) (node (node (node (lf 9887797121270329483268) (lf 9371783744745506291740) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1499191) (lf 134153707462726) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 801725399422943252) (lf 14564384921) (lf 14564384921)) (lf 3260687)) (node (node (lf 31337759301653) (lf 9371783759039157452854) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074925) (lf 8781325793804024987656) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 9224119716864478986262) (lf 14967038111) (lf 14967038111)) (lf 3293511)) (node (node (lf 11544101029) (lf 1125976881314611212) (lf 11544101029) (lf 11544101029)) (node (lf 1468220762757857351) (lf 801717702841499660) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 62129856700463) (lf 765703207124287526) (lf 62129856700463) (lf 62129856700463)) (lf 6420151563962208682000)) (node (node (lf 6936768500368374268044) (lf 91270472278054) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125265038) (lf 1125977980355641358) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140204578791643) (lf 7453286339975785627690) (lf 140204578791643) (lf 140204578791643)) (lf 8855139800492854706200))) (node (node (node (lf 1215997190170869775) (lf 9371729702649489375262) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12282290327) (lf 1126015364221583442) (lf 12282290327) (lf 12282290327)) (node (lf 104576584825608357357961242) (lf 909818389160312852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3277083)) (node (node (lf 120407194837147) (lf 9372026955618059157562) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341883) (lf 6272640657369000624136) (lf 8523341883) (lf 8523341883)) (node (lf 1810649) (lf 8781559988681230073878) (lf 1810649) (lf 1810649)) (lf 3359063)) (node (node (lf 1333096279248805896) (lf 945844441963970574) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 13490512009) (lf 6567734521552385032204) (lf 13490512009) (lf 13490512009)) (node (lf 1974511) (lf 909824992270172210) (lf 1974511) (lf 1974511)) (lf 6420178585559972954128)) (node (node (lf 131404458746027) (lf 141303217422446) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027399313) (lf 945846091231412238) (lf 14027399313) (lf 14027399313)) (node (lf 16980598973) (lf 9224317886243199926314) (lf 16980598973) (lf 16980598973)) (lf 7600833261072361553944)))) (node (node (node (node (lf 1630359) (lf 6346391615862070296604) (lf 1630359) (lf 1630359)) (node (lf 11879686289) (lf 891806189405683745) (lf 11879686289) (lf 11879686289)) (node (lf 134704738771155) (lf 7748434229762512535566) (lf 134704738771155) (lf 134704738771155)) (node (lf 2105593) (lf 9224281872839343685702) (lf 2105593) (lf 2105593))) (node (node (lf 7674638256168252833928) (lf 8043618180232095678508) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 67624193450027) (lf 738668413341253640) (lf 67624193450027) (lf 67624193450027)) (node (lf 6241869853) (lf 1126008766681628692) (lf 6241869853) (lf 6241869853)) (lf 3260715)) (node (node (lf 8117414157133615939724) (lf 765700456466169864) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 401441) (lf 7748524298456525225992) (lf 401441) (lf 401441)) (node (lf 1958123) (lf 7453232287984164061210) (lf 1958123) (lf 1958123)) (lf 3539313)) (node (node (lf 163831125229611) (lf 90170759233558) (lf 163831125229611) (lf 163831125229611)) (node (lf 5436448781) (lf 9224137725765430362124) (lf 5436448781) (lf 5436448781)) (node (lf 1135043461982617780) (lf 7305676356389798494246) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 9371729694952907980816))) (node (node (node (lf 13490135177) (lf 7527055294175667142684) (lf 13490135177) (lf 13490135177)) (node (lf 31339638579221) (lf 945853789087875122) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134471) (lf 1126034056791670798) (lf 14430134471) (lf 14430134471)) (lf 3514795)) (node (node (lf 1252030385236410391) (lf 9371900848231422787630) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 138001260109979) (lf 891787497707831304) (lf 138001260109979) (lf 138001260109979)) (node (lf 6376087639) (lf 801730903692165142) (lf 6376087639) (lf 6376087639)) (lf 3408193)) (node (node (lf 1318945) (lf 765700456734605324) (lf 1318945) (lf 1318945)) (node (lf 9445588753034933305504) (lf 6272532573176966791180) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980517069) (lf 8781541976481743814682) (lf 16980517069) (lf 16980517069)) (lf 3441021)) (node (node (lf 11879686315) (lf 765696601867165722) (lf 11879686315) (lf 11879686315)) (node (lf 100949364644900102929465358) (lf 1098993767195230220) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2039993) (lf 9224263840848648126502) (lf 2039993) (lf 2039993)) (lf 9372026932528314974224))) (node (node (node (lf 112711552966797) (lf 8043699236229295472668) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957927) (lf 945866983227408458) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711884953) (lf 91270471270420) (lf 16711884953) (lf 16711884953)) (lf 3490065)) (node (node (lf 7969822190145161576584) (lf 9371900852629469298742) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107757) (lf 7453178234893030866952) (lf 8389107757) (lf 8389107757)) (node (lf 778273) (lf 7748398205363540017174) (lf 778273) (lf 778273)) (lf 3260747)) (node (node (lf 30239724216359) (lf 90169483206670) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393167559) (lf 1071933684510261260) (lf 118211393167559) (lf 118211393167559)) (node (lf 1648386740299874350) (lf 945847192219435046) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 8043465042451602014224)) (node (node (lf 25841409253391) (lf 97867541135393) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465169) (lf 7305586271203111387150) (lf 5436465169) (lf 5436465169)) (node (lf 138004481663163) (lf 9224173771055123808298) (lf 138004481663163) (lf 138004481663163)) (lf 6346391613663047041048))) (node (node (node (lf 10671497359) (lf 9150422816960100646942) (lf 10671497359) (lf 10671497359)) (node (lf 3825639449) (lf 137455329353850) (lf 3825639449) (lf 3825639449)) (node (lf 121510733373595) (lf 801734195516096532) (lf 121510733373595) (lf 121510733373595)) (lf 3391773)) (node (node (lf 119857371906203) (lf 9371927886321861476428) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819325111) (lf 1098969577670623240) (lf 12819325111) (lf 12819325111)) (node (lf 1777873) (lf 1098993767866318870) (lf 1777873) (lf 1777873)) (lf 3375457)) (node (node (lf 11879653543) (lf 141303619895310) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 891802895568650252) (lf 1663051) (lf 1663051)) (node (lf 16443662547) (lf 1125997774384349234) (lf 16443662547) (lf 16443662547)) (lf 7600770206279531741200)) (node (node (lf 8781505959783715651750) (lf 17248977060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1522266157846528083) (lf 6272640660667535507470) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 14093889002893577273406) (lf 7748524321546269409330) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 7527055291976643887128))))))
set_option maxRecDepth 524288 in
private def p24750 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x187c0c1851689cb3aec35244e18c42187c0be8516889b18f438d431b8c3e186c2d442df8b0e16a204fc6410d31011630d861f11ca140427d809f008a113421288de85b7084c1f4857485030b6c2f840458c42187416f85470a92186c27d833d06620114424805f0241011630d861f11ca1884471861d11ce1844280833d066e12a417085f107c61cec18d8281050618e444b88090e2e03842ba804507ce23621f1c2e1095216d42f8872504231cf439d409f8c36188447183e3112e084430f88e505021844280833d066e027c2da84e5089e15d4404871901c218ec012869502ed027e30d862111c6084430f88e50502187416f85470a921844282833d06761c9c395863b0c7a1c6434b857502ee0fa401287a500ba027a251c6fd0d990f8e72882df0c360cc4195835f0a1a16342c483e31196235a1f1c2df0c4218742a4833b066e39fc0e48953008224b400c819086bf15fc28642df87c60cc416f83370c3e142c30e85250a4227fc2cc82510b2e188428084fb0a2e1454212804906620cac11d82c90082038c30d861f11ca187447386110a0a140419e833701c20df440481450506113c2da87250e4e18e431d867f0e761c641af80f9109212a4170811086bf186c31088e30c3a239c30888e1082612741af85f111ba0c5c1ee857487c7149434e82df87c6186c31088e30c3a239c308804903a6227410782df03761a9435486390c7a1c5c3a085f109c215d21f1c4a30a46142c30d861f0c42238c30e88e70c22141427d833d0662048442484a905c217c439d86390e2e18ac2cb8ef50a9e236c0a883e3112e274610885748947142c30f861d0b32128c31548d7858a235a465ca83146a0a8c52344a38092186c31088e30c3a239c308850109f627fc0e9889d041e0b7c0dd86a9085218f446f8741094617c234ec61d0c42141427d833b0662075c2a4854f0a460eba315c9970c360cc427d833d024221244e889ff12a628d400485050a020cec19b897f1012028c05288cb11be000412984270c521634315823b0d3a0a5c0ce81b10096055c3d28039013d274630d833109f60cf4090884912a6265c08489d10a020cdc4bf88090146029446588df04a6109c15d8f0b8b1a08ea4bfc501067a0cdc06e801101c124b64bf861b0a0a0cf419d892d013a023c3d24f098b160afc11d4f07854639e2731ce630c42187428f85469e0b1014377c0010dde1c443164e99857e03f2397c001006a1914311468980661a24322c72f0c891a4e3498e9906b53bfe12e868a9cc73bfc310861d145e153c0d8819b0d3a18ac3578e629e0711bc2014e638c4218742a3852114f6142c53c89f70c3e18742cc823d1cc6290c780c2a3045d3bfe310861d0a4a151a41dceff05aa0b4441d4eff906a0b7c42a4ee982960472360c3211dd21b0277ec14b05ce0bfc19f4efb8afa143277cc6d106b5393e0ef8e4e9def13cc27a833e9deb12cc1d746bf8d7e0c82351c6a31d320d62442c40d081e16242494871910a01cc0388870910b221403788ae9de715ec2d44ef18b0e08e2777c5830b4d3bb615182309dd719043854ee98b663b9e31d87268e0f1cf4352463f8c7e1c1c2754ee589de0f4a771c36100451d163a387448cd71cc43354ee19b2e11c46c846b78e7a1ada76fc24306421adc39e86be9dbb100c0798edb8dda19d63908674927314842a64937927224dc19f4ed9843a0bac0a881d694072804501833e9daf160c2864ed58a5e143209bc149026d281e5038a09067d1a7e388869e9da70e641c24e5f870a397c0ce4ed18a4e3a1a06fc14d01bd3b3e0a48303026d194e32987310db53b3636e86ec9d973b143694e8b88623a2c1ad4ec98a621432763c52b0a191a3603e868d1d8b1c8432a4ec38a620e5a313c3590da2189c36d83849d83149c2864ebf8c0a16ba301c6130c053af6190871b0e3a1b0a75dc73d0e2d1cce376868f8e421cca336c1c300c118be336862f0d1e058a75cc5870a191bde3a386f69d6f161c11d4eb59cbe0e1a727ce4f1d553ace19086bf0c721a940dd4eb18d1e3abe388866c92d707840f3896a9d5b3a4c1ac46d78dfa1b5a755c1df033d3aa60048ea79d0a0004752ce650ce918de31b86a28c671a84318c0010c6618c2751c3891d43397c0cf4e9f9cb20d6274ec6370d253a6e349835d1d3318dc36c4e978e62194a345c68b02c93a56310861f0a2a145c1b4816f06b20584749c6d70dfa1a42748ce8906b93a3e310861b0acd3a361ae8e8b880a3a2636887310dd51b7639086dc9d0f162c2864e7f8c42187473f46618e5e1982742c10901e13a0e1178e7708051bc637e86f09d031c443774e7f838a152273ec5831cf714842864e79880a08c473bc6f10dfa1aca73ac1e702c939ce2908e718b121432345c68b0c4e1ab41184e6f845a1ab4313868b02c539b611e822e8c9b1cbc3264e6b8e221ac2734c3871ccf000436e8e658e4218a2731c61f0c3a092c2cc4e618dc20e2272fc6a10dc31bf43704e5d8712396e1ae8e599c9a1b6a365c72f0d95395e30f861b087e169a72ac2a10461394e0b781609ca3188430f85149c9f1a6c313868b02c12316310861b118223142a983889c9b1cc43684e4b8e421a72724c5a704e2111a723c1e11c7a39160b28e438d363906398868a9c7f0edc1ae49a7936207844d34e3d83c2067a71dc1e102c9) (q (ReplayFast.packedGroup 6 0x8b2752c3891cff3b342014e7781fe052c08b85088d9311c43644e658cb21a8272dc6ef0801395e31b819a9ca3078c0cd4207840e0e1a342c6850641392623088aa9c8b077c0b247019c8a066a373c6e70e011c5e10887169c870a5c12b823a949f077c0cd4a4782de055a51ac17b02a528261dc8e5b070927461ad89b19d1210024d7c0d5000a030c757862c935718c4359822c934f18d44d0c6e3070918260028634855f0abc11c45f58afa149c2f485e70c1217d419f4909849a05e40ac4897845a029c200474787e6027239ec30902791cc600286308e53001c56546c987123b34364472183b2066a02bc08f000618a432780568e3b0a844bf471185421c2e117819d0e1308f40d8815a8e0b149c77d47038b160afc11c46fd912e1892364c47108091aee1dc835c8123050c048469782861a5a1f1c61507c518662a88908821f050c08742818c2e0a02088c143022117fe30985fe8c03184c30045b18c2e16c22f7c6150bdd15d630c857481b3051406c45f18c2a17c22f6c6150bd91ae636486b88d0b1c2434246358d7618d235ac6bb0d6919ee35d867a8cdf1aec33746518d761942325c6bb0c9519e637e86788ccf1bf433346498dfa1922373c71d0dcd1aa638e86a88df31ca437c46f58e521bd237dc73d0df51b9639e86e48cef1c4433b46658e221992327c7210c9d191e398864689d71c2c27547018e0a13aa37fc70309d51b1638084ea8d871bfc27543218d8a0c82311c6c30641000631180008c6b18d400046258c4a0002096c141025904be0a0812e87cf0f9c3a3481d8c3a2072341c14f0d050fde0a783f68e47051c39142db8c320b6a04ec14f0139026e0a7809a8237052c08d41198296046208fc14b023d04f60a4813c8273052409c40e1829a038206dc14d01b503760a680dc8277052409d460f8c36183a2fdc61d0bf50c5e0a783168193053406446958e521a524bfc2310d3e0672363c32109d63bac3634975822e040a35ec6bd06411ac6118819f0d3f1a7c358495b812601924a9c389040f3b34202420184020c9c10348f98a4a23e4496c5850a1924062978ed691f3060c47c89010c3e188428a85050a0200441be471b87d213ac382871d0e360b6a0c1c6210c3e1414280851503060df2485c525039206b2484c8e7076e25d2316c62d0001240e047807a9203187c30d850109e60cdc1958279088e16b247ec12300f923ee23984028cb71aec32d468d8d1a059232cc6fd0cb123e630f861b0a0213cc2c38e490b5123de23984048c5318a400048eb890e0e5a39ac7110e69239e47588e714a91a9635281df03ce28ba352c6a5141123ae1dd83bd149d239e1dc8a629093188430d884891cb3ab40b248db91b61b4a387c7210e1d238e23788e19cce0e2246fc4750711237650a8a4304ba26c246dc7210e1e157a46cc16511af18c434848d583b21a2a465c001033e392c31448c988622272457c6d706b922ae0988104913b0d74368c0010da21cc431248978e623be2386c7310e19225674d81649127095c0b248838b8a172c4754875913e171c45545579d6a0672020c5590aae0102435c7990f6a01d43be479d90d61e1403a879c90d701c40398874909322bc47d855511f11ec643887b0907b049432ac07d0002399432a47478c322742090c50309ee0bb40904683843e026a33ec55d070a1b84389465d9c86066218bc3f9044e0272048c12f0d061d1c32e867d01220c5c088483387de12b428445738c3215ca1fbc3f7013520762ca84b50bf520260a581208f2b161c20940c981920a243ca44a78a3e15ba089c147009a129c08947bf82860b7402581128f4b000475280ec8f2b115c06e47718d26058a0f8c1f1035d1cee2c28e568cbf1c2432f472384260fa404846cd83221b3234ec5310d0d0d861b085148d2f12a434e86970be1043e25482e10be2043c34bc7430d031c2434046878af6143233fc5810a191846308886910ae03ac41946118c22220c07388f48c83190434346438c42187429285488c733af42ba461181d2039444945b3854e067219ec33d0ee201443ca433d809a013c41e40418c42186c27d833d066201042d9812110d5179629085e48b6b148c28645b38c42186c2d986390e76187448582e1095218442f845b38c36188430f89090c221c944bf881d089e0a0c2da42df8c3e186c13782de86cb1c7434b411d8c3e186c77940818a4a39fa03fc3cf00bb147c2b340458a3e15a2020c61b0c4201041b2801b002e00640408083119224042b68045135626844d889a7076e26bc29881ab00ba0e4a022c61b0c4201044bf881d06ca01fc44a80831202132404088c905f6006400b806d0c3e2424141844f028a012430e890b0c2213ec19e833706620cac05b80450b6609e439187250c8618e4341867f025e038c08e886b0952039434e88f7014608cc46a43658c3e1884282833d0676027401d80390a390106310861f0d9a0d94020851486cb394430d862112fe20743df83650e4f1404282837c86cb188430d861f09e60cf4195801f003604f444a83650a2a240c1b080b9120201c44ad46cd8c42187c28b43658c42186c282833d06760d9400a83631202027447e87bf005201c448a46a583c62852338c7090ce11a7617081128d331d1c341463d82f6056231dc4011cee08b2315c4eb0b6a3b9c38141838c42) (ReplayFast.packedGroup 6 0x74411d8ecf060604ec21e81ce83a3163418480cd0276073e2688412839b07440e682cc8397072c0e782cc9e4717cc2f14f078a520f2c1c94efd88621002779c3ed099a0f5a752c3a903a601920bdc1c302f53a560c68e8f838a055a0bdc1ab035a22e40bd4e578a620c1c17f81ae82f7070c0bd8a6d1cae056a731c46f1d4929ce0d681ab02ae056c53982e31cc5395e1718e569cef14ac0d54e658a6227ac0d58e638602395e10b82cc950712ec4044a7b8732015253cc4b7101129ce0ad828d02ad06260c4815894db070c0bd828d02b519ee33d86e294c7055c175815894ab05f40ab4a4388de1012520c0d50069254e2378952945f12147794a15835e0b940d5456f8a5615ba4ffc3bb0711019e0e4890b00ce27de17380f91dd10876143821c819b0c2406684d70279194e1c4865300f927ae29881ac843b087417282cc93b305f428d49978292052c15d80fc92f710c4746496b858a03f24b2c58d081d0bbe2a4854b05de12e625c85fa8cdf19bc36c491589a60cfa47cc6050b4d239e2ed823a918f097439348c5843206aa41bc4410b0a103a3c8c0c701b9083e10785728ed71dac02680510f211dae41b804f0ed5230622f80dc917f14dc28648bd890a0e5245dc1f301bd22e60d58301035922d62bb85150b221522448c57710ee0c3c2b348778aee15aa437c4ad09661042424c5770a9501060208f268beb01042fa4833808239da403c041106514260208efc867f010428442cd80820cfa165c2cb06460b320dfc1bf03551e7e23083b1072d1cee378840289d713ac44846cd81ce21520cccf2b03311a967898230871b0e3428646439d6a3abc05f45898b123b52310c85f11120394474461f891203fa30ec81f10de03a4436461980e201bc1b045058a5e0b040d64501854e067a27dc36906b1108e297842289d723cc072886689c311c4201433b9cca01f2195c3b90c4d060e215835a82f7070c0ab411d8c8213aa03fcea1070901160bd81568083011402081d90c42187c282850106760cac28b851500fe060c1be81ff031a18641d889d91d2a27aa03fc04500fe138430f86210a2e01040b3811d13fd011629280450c42187428284fb0c86151c30dc1c9075d1866310861b00b916b6160890a89e705bc79143638a3e14321b0ce57070901fe02086210c360cec19581ff00fe07f219bc12500f90116040804106760cac19b8f43078e0f2402243378a46010474783371e8501160228202866f0cec195801b00420812040c57b0b69011604089fe80830104291804485bf079c0b0404186c20104103c5250a19037e29281c9035501161b0850c8083010430c83610a1a148430f861d0a0213ec54185970e761092020c0450b86037c5318619040e13ec2798337008a28bc16f8040840f037c02282070d4a25ec00d8618840f037c0228361040e1862198c6e1070d081e531861f0c361cec2d38a6d085611bc10383991cc5037e2e18619008a188430e850509f613cc06f801b00420f5419883630b86187427d84f311721cec2e2848d116d0d8e2a988c70b8a230419bc73b0919037e19583610c32011430f861b0a0a1404279833b066e006c00f801500420f5409e80df013a0cc42d388bb10ee201c3cf836300e22124014891486370844362404186c2186418d861b0c3e169c21582570e760114310861d0b5a29b452082a30d6225fc118804103621acc2a786e11da516b62378f071486101437686dd071201044624423858206ba1b0c6190e7618640108015003615ec2d686210c3a142c2a4861f0a0213ec21188bd0d9a0d8445a46cd86760cdc19881c50d9922f62bd8a73082e265a45ac6210c3622fc45e855311690cc619d833706620cac4b58965140d237615d81ae8b5b188430e850b0a9206c402285ad11ba290c4fb8a7901023bec5178f4114f5237602288dc8b5b011430c80210b5a23762c08a788b5b095c30f861b11ba11142d6472791ae058a30cc619008a3d0c52a8183142a239c4bd861f0c421454007872691cf23e44738f469e9b0edc3134f4b9c9a0d627a4c0030c693d1e3528e9492cb078c0f089648c33187c31085170a2a3d0c47c8727031a003c7a3896b0c3227aa7a3c6210c3e145428b81830e4e06344ec464b8c961b6230cc61f0c42145c19d833702ba3a540c8800f0c313d1600186309167148477d48b18a460ea41c948498c42186c42480411162154c4594f438a4623e4310861f0c3a1414280833b066214542a485470a2e0df41d4818d03ad3d06151897e808b188430d80449e7f148c1c94f3d8956124a79dc45908a20d9a79cc58909121042368c6d106b114661b485189e6f0edc1c24f119e221b4a79ac15702b206c411e8f0e8ca319443714ead84ae3ab2799c63303393cc620a840e9e5f10ac796c4891de53cae0d88a469e5318b433b80ee9e4f0bac10a833e929b25344a4833e9397272c4e4833e9e4b18cc0cd42af8b160924157469f82b2055c11e81b1045a1a7c0cd4f23847a0562773cee70b613c860d881569e3f092c11b4f1d831609340ac4f1b8d421acc3884e579cae1b8a78cc00715c93c5e12b82369e2b001c3144f139cd618b255bc007001a2ada788ce4b03393c3e0ce8f0d8d3e08ba77cc00d18c53bd6230842b1de716242094eeb812a018275ec0d51d77189432380309d6b00143164ead847a))) (q (ReplayFast.packedGroup 6 0x1c943958211089a127c418853f05b620b21d0c4270122053c0a58f8710a6113c14183a10ed211a4236884b0b621c943958211089a0b6c428853f0d9a127e24e85ec88db05240a58821098a053c3b48f870506113c30b813f07ca126c31544698292052c1d08821098a053c3b480911f0e109c4298283089e185c09f846908da212c1f2862a88db0244234814902960e8441084c5029e1da47c3842710a6113c30b813f08da1c9439682110c7e0fa4428853f0a861b3441d85f088db02447c3842710a60a0c22785b0874302447c3842710a60a0c2278617029e052409f80e7093e1de42aa86cd0ae611d423683a110f214fc38d887c87430f9402686c50dca0e822b9c149029e1de405285e70122052c2d8872b089a0b6c43e853f0a8201ac43c861d009e25522aac0911f0e109c4298283089e0f8a29cc1490296218c072888c8a6b13d419484eb824e183a213c5b701490406048810111e1044e0488149029613aa052ce7d14fe0cbc27e85fb012213d40a7814902960ca405285230a4a147c5338a330c1e11d41538611109e1ea447982e1095217c43a0844d05b623bc29b853510ea01ac0258950814b39f453f832f09fa17ec0488eb9148a0a9405285510aee044c239892d14e1044e0a7814b109e1ea447988ef05c212a42f8821307d21c5c2b940a594fe024475c8a45054a0cbc27e85fb09ea053c0a4814b0652053430786111102213c40a87a911e6143417084a90be216143a08743089a1a0416d88ef014a1efc089889f0a861882052c503066a0cbc27e80a50146094c21388cc8a6711c478241a9838a06a219ec661000104060a4814b10c902460a4814b020202442f389ce812305240a58101012227042928687139d042e0a7814911161edc03788b68123042c04881278a3e1a1a088c51f0aee15a2048c4f50652183c048410f8b0a10fc209410d8b0e0d8a048c091021705240a58101139d02462bd8091021605240a58101021a186428685350a6e049c44f410d8122042c0a4814b0202274c1b18193053205240a581010546270c08785c706720ca44e6810d0b6e16a413789bd03fe078446185330a19043e0a4814b0202243c1978339029a206c434850d067a241c254810f0be2028c3a188d30d02092c08880490096075c456433d8292052c080814f0a7214ec47f806b067a24d2086c1490296040430c82a31386171c2868149029604044e6810d0f4206542aa88a90a762412086c1490296040429189c7029e0e1c1c483990aa62414431853b009a04323d0c19306720ca4371863703361e840ff87a384de08ea3d0c1b10292052c080814f1186210c29c804b021918660a4814b020223d4477850d0a46147c4e389cd0aaa154c75140918292052c0808091138615ec11c824b137502460a4814b0202274c08582a30f4202440ce8e4b130600243144091854605240a58101126a02440e989ba87bf148c1d48394812324d40a781490296228441a886d00d6132c17e849f07320ea44e38e5f0c320f7c04847a18292052c08089d30546042c0d887a10f5a24d23d0c14902960404093857b0096215c2e288550a721432093c1b1029e052c0358935009e012c425410b8292052c08089d3029e0cbc27e87a30f5617ec093858f0b02042c4e141278292052c08089d3024e042c11c89c28217053c0a4814b0202053415187590ed2042c3d04127865e05240a5810113a6053c3d187ab029a20743dc89c305461d643b481270f4d1ee61978149029604044e9814f0f461eac19a833906521f044e5846f0b6a271a3d1c149029604044e9814f065e05343b7875f0f521ef42e387bb0f46207409387b88f4705340a7875f02961dbc0a4810102161e8a3e0c239103a10423d6c14b029e01823d5c7ab0b9217143d647ab8f56172c3e04723831a055a338c5b70a29197e2db8516864326c41ae412b83be0d82094c3bb03c60d82093c0a51305043603589348217028c4c140d9824e0fa410986c70642042c086865f0ce21c8c09280d8824f084c0958129024e0c8432f8671111d1be62c3823b0b4a1e5221ac6ff0df210d2429c149029621fc07388528d9b05240a586cc9f0f05240a5814d0f96039c3f2488f8e46042406c486590ca039444747e98292052c0a687e901ca1f52441c1490296172c2e384ea910305240a585c50d9b1b3444046218292052c44186209f0b161c73d4f83882e31b2411c2ad04710a3e15582388087050c0a381410ec6010c41140e1851e11740704f8183c615727bfc0f70962047a7bec53107253dee02f8a829ef314ac0fc81ae8ca70eec0f3865286770cec0cf4f77872a0fac1cb45e78a4215f42f985e69eeb17ec174824904713dce1dd88e09ee30aec4f54f6f91d6121c28584129edb07d40f582cc9ed708e4142823a94e71494539421d85fe056c10e81589ed3105c2014f678a520e5a7b2c2b704da08ea7b1c46f0e67100c39985ce9ec3053c0a580629ebf18142b34f5d829e052419c8329011600640ff4e798862097473c4f5b86d205bc28d4f59938a0dac48b4f57829e3a944ee4f558b6e16627a9ca2106d6247a7a8c14f09fa0ea40334f4f8b6e146a7a3c06f12c13d0e0a7814d02de009c02389109e83191c3124f2783a6056a767c1311156137607e84b1101112861dc889c887b0f9425086fe83a3137409e41cf8b1a) (q (ReplayFast.packedGroup 6 0x236612e81e111b13c9600386309e2b04940794e7f88e239fc30c43a5872a02441d2833e8d4b09743524edd854a11cc434cf150c5a3c1433a8e6b10d13b560f1819e9d7f097437b4e9188563c1272fc2a30d49214e2ac85d08def0a8c42944378dee10da72ec4170a89391e23888e09c7b0a8c4414b8188de2d463778f6894e7078415188ca8aab0ca427e832f058e1552527c46f1ee526f626a860e936316dc2cd8599096a10924adc25701a1245623982a510cf0494433862c921f37142948dce920f002c318488b88c2222a482c1e3119523fe0e5815a91f315ec2cd46418c821d3246ac1e10c621a4435088d491eb14b476b459b8b6e166a479c23111e3076414b82f691df23ec388c6ed0e221bca476c16309e608b2474c1e111ab066c795816091a7070c0ad48cf8b6e169a466c2a71119230e23a8386918314b474348bd8b163b5245dc2930a3522de1518d24916b14ac0bd48ad82f6070c3d647119c961ad4388459d8bd61672454c52d1ce1167611e859c9143392c78a489f85420974723489184ba2362447c3bb10f922363198e3c91170e6418d48838c663aaa440c25d1355218e06f8863121521fe0058b8286770494150833a875b0eac1d6487d83c620f243dc48b07bd1c860d8872090f3041c059487589160e523f4c6310fd121b60f18f2490d303cc05e823090cf19dc07948658356218e14b88d490c30a8471e4743872e1d0c1ca485f860e07f242bc1251db921561528de890a70784345485187723972427c39912b5212e151819e908f050c0a280aa8deb07e406f441d8dea1072421c6e31e6d20ee0058b80906b002c41a48398c0a17a23e0c7c10b5d20d60068b5090631da47448efc8d57198435548158c620a8440a482f82320b9c17881ac905b002c0068b629057105c644471f882e2d8204fc09f0e3d208674b8078903b003462f481b89160e5a40ac6a103391fa63508a4e8f8317f42af47bf812601823dec2a1033917b636c86f30bd91eee1b583588f731ad439c479187321e423d5c4310df91ea623884c48f4f10c41ae47a183c23c923c8c1b1011a01923b7c4311d223bf23b4c43106b51d1e22884248783018403284bb1dd10eb61d6833e87470e8c19f83c107251d0e1e283a28e8301843a3806887db0ea41f688b08e5b0b8c78546c185da0bac360832d05da0bac04e80608e4b1144214471b830205b238bc26f02d90fb626688bb07da13e41eb46e584e23c22366c30f0b511b0603483f300c10e9e17f82cc87470e8c1d346a986d60d6a29cc539186d1a5e1738ee88d030e5c7bb89148c7f13b427784288c7313e427f84288c570a2406e4621881e104c255842887db133445d806707da0f5a30ec47105423a0a30cc471070d185e13782368c230a9c71e45fb852e0b722fac1e1182917be25584b3072917b61ae879f0809176e0ec81608ba711c473445c78bfa17422b9c29703b206ba2b7c2310ba2095c2fe85ae874f0e9c19f4555892202422a2c2a508e63a0a29fc3b1116114e620b8bd48a6b10c472d44eb9ea20f7a262c6ef0805130e28f88b4895316347ba44a5812217d2170c2e10d2d127e2938ed6835314940d444978a4e3d7a24ac1c514e511b62c28f6488d3147c43b444f85121e4221ec51f1121109e29688bc87d3160c75f43e58b0623e21f1c1f30add0e8615d8104863714c41ca40e9860a03a217ec2f11ef5074618881d085270a4c46042f78a6206ba16ec58d04710b6e230842b08250b662bb851685ab0b8c12a42d3877a079c44a429b864e0ccc13c428385563db213fc49709da1252109c58704e208da106c4af0bf506e610a81fc8227051413f86be8203074c0ab40eb842e0c1c0b381fc81d3176c06cc4cf0c1d02962e9832f09fa14d42fd4091814a03a407581b901220b7416c82e1113e233c47985950a8a23b41a488e8812303a40a481b910f6052c04880a50bce14d430882fd084e04040a688150506113c0a787a90c2e04fc06c889f041a1b0206cc0e9037204fc048814910f6053c3d480eb029a205421381010c2e0a0c0a580a50bce14d430882fd089e036447784cb0a82150c08988e9095217c41f2831a837303ac21380e9020202443f4844f050606e41f1811283730244074813f084e040407582d30fd20a0c0a7814901ca1e140a580a50bce14d430882f7042614e430b853f0a82222430e806b009a08344aa8623054e1aa40dc42138c2e084c1f4863881d7109c07481010c2e02942f38091029e052409f814b029a213c3b787d51056113c14185350c22132c07582d105aa0b3c41c8867108e15142ca885f10c23b9c21e40eb853605240a580e91056024405285e70a6a1844265884f05ea109c080814d0faa0a0c227814f0ede185c09f82db041a084c07588390a72044c2a185ef10be08441f284a50d890b6e30b813f0d810a6e0a4814b012202942f380e90a6a1844427882b05ea109c080814d0faa0a0c2278617027e0a6c44186c101d7052c0a7876f109e024410682131072150429c40e9814a179c04884f50292052c19483a101d2172c275861081d302441d080e9029205340a580eb0f86109c4178283089e185c0a78763014a179c27a813f065211a441283e5093616c4395872d089a18fc16d84c3105a18442bb860e88d305240a6814b0f8620bc141844f0b62052c0a781490ec6) (ReplayFast.packedGroup 6 0x3c16988fd169e3afc0f08fc917661a2c43a848b10360a5c1f5810509b60f5a47ecbaf168e10c42f68e9d1c890b4e5ca8b9b167e10c4169465980361ee4478825d16be2d3c00a8a8d150a3afc0f08e4515361a2c348848b10360a5c32c8105076223f2520c47f1f9211fc4f4c00d18ca23ce00a8ab6810f021c082447f88fe21de46384f311010b8612e81c505c1219634886b311e6059223fc15d14ae11fa42bc0051481185e2c2861688ff3a4423f88650a52006c42b48658036215c1e3889103b221da42bc8d91122077c5fc447f9d2211fc296852910c911fe4f289e91d22064c23f8b7d11021a944638857059e0a7420b8ede9d230dfc7d88fcf02f63efc1e383970726118438e8d0b13ba3a427dfc01b0e3a2fbc3a18d6e9dbf05cc0b88ede9f77041418682048e87079c44843a38746120c3a14fb186fe3f347dc4f9987963bfe0fc84689dbb0da41b3447f88fe356c00a8ae488ff05ec38e847f002a2b7457386a511b20a8c5788af5078e206a23fcaeb1ad2003c23f8bf29d23120c4038e9106cd201e1ba88069d5b01f42308e6f852e048c0824b7d97e635a423fc1df11210e8e3a1847f074524560f08c3a90cb362475f8d8490af18d437984031ab6118446c8fd9072d125e1d884968f7309740e285e182b639bc0ab45d383be3bfa2cec68711e22ec20f6c1ed059914ce2f985e085c314c443289ea82f7295c0bd82e10016001c1a7834d1cfe166c73e85328b372ee46c78101031a2ca2299c59d1fe10b86170802110ae22cc42b859d02f61ee470f43778f520d242e942e190ae0b84459859d0b6e15ec0bd88690b3614cc48a8377161e3e445804377831a0ddc28d49159aca3e446b948698af6081a170c85702f602d417088691ffe3efc6db4869816a3ffc6c042e19fee3ec41708e1e90af215c010817b1c3a39f43dc485790ae39f40bd88691b1e371471888f1054a3fb45dc485782f638747fe8ffa82f7295c0bd454582fa04020bdc54511ea05ec48a8007069e00640408aaf10ae2cda48ac08102f6151447a80211c4e3b74591454594ae05ec2a2800b000e020454c8aff15e623c612e8f988a8b02042a2817b016a3eec47a8fef122a006c7f4454582f614c448086870a8a23c40058007115a2a62478cff5003623c438ec8d70e3923c66e9891518151c7612e86a511e205922a2caf31b0e3674003801b122a2fea0bdc01302f50f266b88fcf0d0d05ee0bd8ead069e0f240c6815911ea055c11e81b10a8a02046e98dfb04ba1c721e4c17b1d5a0d3c005802516fa0f242018461002a0f7c5bf43c98dda1bcc72586b5079200546b48d5b17e60a8475543c980da3f4c1e4825d1ca92df67fc8d8687932df46b483c917dd3ab60128081016a3ab47dd4fd386fe3f4c343417b8a622404343817b0026401a0bdc00b002a05ea803c0151fe940162398f0488a70fd4229837ca0070764800c3b108d13fe600a8af29d5b3ab47c88ff89d5b0054586459b9b8e3e446f845338b6e3c9429987a90d6610ac20a85ab1d5a166a7ffc5b70b0608a429987a90856105477785ab0b36181c14282789ffb02d44808fba90d31ea44348417196521a623882a50d4a21a47fcc01515fd1ee67fe84711ff21ea420a84170f72327a7fec4711ff600347fe82e1193d3ff6003800b1b0e2ec47d98b229ff73fdc7fa4ff99c4e0a94434801316453fde2bd84710f5210542cd823d110236fc3dcc2a50f713fd67138f931b793fce0c681589f7f09747f982a11f22001c7df8b1c9fe724046f043e58b6e0f927f8c00d194d3fbe6e98b371bf6001c7c84fed80161a9242bc2a508e6215a7f5c21b0cbd1ee62bd859b0b2e08f42f5822f0f72173a7f4c2a508e621a4557455d8aba146249cc5f312713f9e3798fdc9fcb15dc28a4fe38a5e22b27f0c1c51fbf17cc2a44fdd88c23da27edc24d03113f661e58d849f6f034c0684e899d120d6a28cce4d1c820d6428c816090eb14b443a481b8a5a206a52bcfc908623edc72d417b9b0e295c0bd8bb09faf07840cc46af83b61b1a32ec143028a02b20ccc65d047a08bc35686af1c82392c0cc81608cbb05640ad816f036219740b04fd588a216aa7e9c5231ab93f462928da09f9f14942918d6a9f9b35a42988d808c2b05040a280be8c27184c30a85cc9f9711bc1db897a9f930d3c1a388309f8f14a4343459d88e60b867e08473054a15ec1708403082a0d3c2ce862c8e67105c2a287331f8b08f47e1c5eb1eab15ec7aa42e1854a1bb437986750d1e3e3c2e7861505c203c27e0c00d16a13efe4bf8f21831a3c827dec4150b39165e2bd85b70b2d3eee6f38cf11f2236f22cece6b0e6a08bc2ce85ce87db0fb41ef4fb98d0e361a7dbc3450f552df64588b7c9f6b161c7644fb3831a04027d8c47308e2387a7d7c5f30a8d3eb620b87a89f5714940e382b103593ea60b78f4e9f4f16041b14fa58496056a04ec22301393e8e30486f29f4311bc7b44f9f84963c9a7cec1b11e6514660b785189f37077c61a4f999e4e0404737c23d02de39ba7cbc6ef11f53e5620b800d0f513e4e15286a49f230a84352473b86921cea7c7c00b0c693e3647d8f890de515762b8855c9f17235c73a4edb9db63a127c4c00d0c693e1e0ec84689ef703540614f7587020d427b6c4610bcd3d962478090936315ec4d84f5f8a6e197a7a8c6ab0459)))) (q (q (ReplayFast.packedGroup 6 0x1d643b087570b9615640ca86010eaa1d2402f86fb0eb60e0423c403d802a051402c805b0076054c1c88093007a1ffc4008803100a00fc3fe4093828a1fec3fb87f90fea1fcc01fc38106aa292a01ec145032a202c4098281101d00de0428193028a04fc0a38141006e00f43a8803f022a016404980990fbe004c42f87e1032a1f941d3803902a604ea01fc1470282051401e8751007200fc01d87e6807f05040a287dd028e1d44012803f0fd6003c113403f863e0c741f3809f02ed00f6008803f007a22ea01bc00f015e00dc06e80af051202140c9814702821dd407580c90232046c3c18323065a0b9c17984b709621de43c4878106ca1e140ca83fd0b921ddc53a8a6f094a080a075c147028203ac3be84bb01ba1dd4042819307821a5c191832d0ef206543bb811f802607f2075c0dd0732019206ec0af05120bc406e8ee8815f05140a381410ea203ac1788059015e13e408f40eb828e05040a28751010a064c274831f063a0c5426f813f004a1f7c0db87e5032a1f8407583070432080c0fe87dd0aa205740e382cd05da05d434a8a3513721d2c38c82a70c02083c3f885650fd5071e042825f008a26e415089de836f05040a281470ea202140c982ff05ce0b0c11981190132004c01c81fd02a61f8409dc95f03be2752057c0590d05025e276811a8113098c2ff4085843e0c240578097027e149409d890b035e06b410a81c7059a0a2c1428287036e0214008808884c71ae43a640899efe05140a3875f05fa20243ad831b09da12dc25e813d0b3e02243ae838114c90216042868309f220220dbc215028a050c0a3874f010a0fdc131413b812e149410f80af028a050c0a3813b0392117c0db874e88bf03d4417428186aa27920dbc21f0612025c09d81c9036d098e113851c836f003c008868309e204f209dc0970a4a087c18480af063e0c7418c8145028604fc01281ab02760a0404282630f8e117c7d582cd050e06dc3e2445f8612004409b4263810a0c2407a8509026e0a2c143826305b20812140c0af063e0c7418c81450286051c012874f0eaa142414381b70ea504ee0a28143028e08640f5874f01ea04ec2768696843f02bc04b8145028e05043a8845f0a4a087c0a280af028605043e182e7027e14241d3828b050e1f742d887df028a05043f687e309ce138c18e8281028a050427484e7063e0c742a087eb0aea3b9c38c45b1863e0c7418c8025036f06dc353869502ed117e0a380af028205143a8813f012e050c3e185b10a4a242c0d6845f05160a140a081450fc61fb40a187c309ce138c18e865105031fbc1408ee70e7d194617884bd1011062614281888b630c1c17f8ede815f02bc04b421f843e231222fc1af035a086417882cc815f0a2409f80c9015e0c2422780c709de117c09e81390b62006413c82bb11ba3bc402081ac8b63142c297852b0c1e169a113c3f9044d0d96064811b0962103206ec4f700220372149c1c3034d06160c28156815f139c18f831d028e05040128011007a00dc14987730f0e16c4395836502ed025e04b8a27015e105c4c34615867a1972057c6151346095c138827704ce09d450c8a05130e05140a1813f13b6194432e80af001208f447f893c8ca3198c3338e410d6623b230ac097144e095c4c386150cd21984006863d882e1972317c3870ca2015204bc257012e00444d189db0c7a0564502816f0c5e185204bc0971432095c11e8987028a050c7a8800d015503b61768808812f261c12b8097047a03b4331866b028a050400880bf134503e61768a7881db003442340978286050416e8297012e26fc07686730cc203e434b84b10fb103e604b80f9001e073a07cc9870b1a05140a181410f8603242078415001a197204bc2dd028a050c0a381410e0628dc07c809701f61f0c2e2c0370ec5025e0a28143027e051c0a087950d02169406484510e9e1f0c2e280cd09ae12d404b833e81f30b742c68823028a051c0a080f901ea1e5434080c9096e1d4440480590072054c4ed47d9896e1a023eac42102d517160a281430faa1f642e287da9e1b002431243a7850a0e9a3dec2a11e1a1ef22f3c1e102c1178e2f985210bce178c26784ab091d3fa62c082389fb316344d78eb504ae199411b823d169d07de25584cf067d07b60fb81ec9dc33b8468c8d1308de3442770cee108ea11cc6c547258e4a1a027e9cdd11a4211d46e146818b1a10422f7c5ef0d013f3629881aa9f7f09141308f12895b092c0aa40e1906e1104138821300220384068427f895a09fa7ddc58704de16ba7d8cc7b082e372a256c491095a3df2167c1c10492056a13ec2cf04f93c4e2c682369dbf14940d7427d84fa1af2748c5871d8d089e113809a9b9316041258237043a08e20b5c57f082105a62db857b003205ac0b485a90cbe1594187821b04052df60be853702a92d3e06a800501612a1608380fc8d0311443404a41873a0e1a481c30305891666142828b0b3123f6789822e8f73077c0f18dc88cb310ac2d7459d842a3eea23fc1df03ce376a1f5cec512050b4e2918a4105a611fc7e4800b0b390b861518e8285a7290447882d314820b8423f801b078e001c005825d02f600545468a851512077c40d868b05462a6a169ca4111e211fc0058007148205ec006865905a63f2454842d3948205ec23f800b001a001c32c87b904ba) (q (ReplayFast.packedGroup 6 0x47e2938e7081d702840a4814b065e0ca404880ff05863b4407a40c7829205347268e4106ba0594215895a815f05240a5884100de209a050c0eb027206c427a8335029e052c197850706720ca41e881ff1eba074c0508a25145a281c4b4893f0256079c420879b009a031a050c13903a613d428380eb07a23d7419c832903fe06c40a7814b014202bc08f8a53142625e44a783b903be054a08fc0af06720ca40ff814f029604ac08f8963126207840a9c841009a1e6a08fc339065207fc0a7814b029a054c0cd884110021e6c34d804d1c9a390449d894302c213ec7a140a189ea141c1e880a114c102be05789710252294a063c339065207fc27a850707a20cd40a7832f029a28945168a07144225a409580c703ce0cac00888010f3600a448f40a1829605345268a1112e60ef40f387e910822004050898e81d703ac07a81971ce6047a0cbc0eb1f0a03d627a832f09fa0ca407a40eb81d606840dc810d032d06e60d080eb0372043450941b9834203ac0d8810d145a264c00687e8836f147c49641a1832a03b20cbc01b12f1047e27a832f09fa0ca408f40ed89ea05240a584fd01fe12340768e7a832b05240a5832f0652187c4b541899ce6123a07ac2c909260242075c1b101d6005400d891312d2258c4ac80050f4103ae0bc85871cf605e42c384f50a0e154403683d5027205240a584fd0652183c075843f06ce16bc2d38795092603f4119851302b103ae19484f50aa2141c03683d502a60ce40ff81b109fa1234048810b01d60a5c07a8197144a28a42378a3881eb1a8407a863082f339f40bbc4f50292052c19784fd06520b1404880fd092505d623089fe82a70cd419783390652078c0f38a068217053c0a4879d021504e619c832f03ae04de0648f6082570edc1dd8970824313d40a4814b09fa03fc07e82c10919047e1618f648237214451d40c9823604ac29881c50292052c064811f01223b0c07f84f50a0e003c00a83d7024227ea08fc11b038a047c4eb812b0716032409b8335065e0ce41948011133e04e41d4893702a6002c38e89e0827314c4475899713de0b4c4f0413782363b24095411f8026032608d812b038a06c41cc811f0716032409c813682a713d445e858d04fd04de09b80e309ea278445e827f02771634103413992320e640038335029e05241978339065224dc02b89610032005c04589d7133e0764448413783620cd40a7814902960cbc19c8329123224dc4dd80fd0342022c02b89608257046c28384fd0c35048619783290e0a19fc163411f823602440d280910292052c07f832f065239f475c82c6819b053c0a480cc8237032429e84fd0a0e0ebc28685870b0a160c28184f50292052c197850709fa0ca416283a5023303f424840f5801a002c49940c983a60322075c0910a0613d40a4832f0a0e0ca407540cd90e203343cb80750ef503360a781490f61032606483a913d903260d8839909ea141c27e837f075e074c0e4853d0a86033401089dd13ce0064064896107a60ee41b081d90ad503b627a8149029613f4247848d0bba03f2075c8330591033627e850706fe0ebc2a1853d0392074c0d883990652033407581b90ad60ec44eb89dd02562582075c4fd0a0e0dfc1d781c903a606c40a7814901d6003c04581d913ba2464450819a81d70e6428384fd06fe0ebc0e981c9019a0f3c1d88399001e24644f3836b0c4d03361bf84f5029e05242838339065207fc066808b01bb006c1e840cd836203264ee89f302522582063c0c714a625c40948a20818f0cd40a4832f06720ca40a680af145a281c4b489a50776079c5048801017221ca057c0af12f2258c05fc1e1076e0d82057c3b902520d840ef8a12813f161c11b409b860a0b2204bc5811e3d024e0bc824502b10216337835a80bf09bc396861680b7115c22e840e80b3301460483b71805010e15382a31a1900fe22884b5067d00f61838301064a0c8c12a82510b0208ea01dc38109361b1437d8478806f003c01d803d006e0c2406384db027900de0a18037028200ec0a385c4807b00fc0a18141006e00ec01e80c9105100fe00a803b006e050c0a0803f0086209c1aa896f010a051c0a0805904ae01dc32b8eaf002205140a080bf135101660ef8013141900fe01d803d8612031c01f813c8077051401b814302821f0c00783090022021406687d303a204f427884db007a051c3a780990fa2064c01d811f0f9100ee0a28143028e1d3c009801500761f341aa896f03be283201ec143028a1f443ed81470e9e089c04d86830fae088c10c85530ada055c4f8403780b600dc01e83090022003c02c405b8126017c01e8037061202140c98145028e004c008800f027a04dc27880f500b60ccc42f809b0eae1d540ca8758812700f401b8309010a064c178809300260044007805b01ea04da049c3330312075a02fc03d006e0c2414480c700be03d4049801300b5024e090844e81130fc41d7405f806e00f418480c7012e04e202dcef104f1016609e84ed01d900fe06384ef0c5500f601b830906320c5426f8145028e004c008800f027a074409b84ef09a2038c07a862b007a026414d875f0eb21d8411485cb01120aa201ec03700220c240078137027a13bc315811501ea038c26d84d1019a074400980850326138c18a84df028a051c42f8ef7050a0a1c01e875f0eba) (ReplayFast.packedGroup 6 0x2841978329058a3e944cf40e7804e21a44da40e58afe081a067c1490296088c07f40c78292052c06340cd88561282063c48701fd01be2c185aa80530af478540278052009c063899709ea052427e814d04e203842c3801f01a2004411d8927002e248c2158917057a244c248892f08e63a341d881d707723d9c4924029803a054401480cf003e0dac5074029805200940678027018e265c00f8f588057161c1034029803e033c0638027132e13d40a78149029613f40a68029005600b43a7875101ce03943af806f0eb100a6067836b019a0ce400e8335004a00a40c880c7029e052c3368943011e005c4b840cd83060ce4013801d066a00940148191018e265c27a84fd04a20cd4012801d067200a40c880cd004e163406381fd0c62076434880ed041d033601380c701220af40a7814b0672007419a8025032219b44cb8017019e13d4283826307a605e406683550c6a1bcc47b8981077229a2131c0271f6a031a128c251117a1242128c8d7004e1634063899709ea13f4076816302c2095c0ec8f0b057a06ac29884928053031c013899709ea053c0a4814b09fa00a43b2877301ca039c3c5878d00df0af407084908053033c063814f0292052c0a680290f8a1f74128866d03fa005c037893102122562128c1fd002e3d1a0bcc4f509fa25dc2478a5f12920ee404780cc82373d0401940cf803e046c06781790307031c0138997138a05240a6827101c2161c068823b14a210ac15e900514b5046e08d80c682f3250c004898c82a3031c0018005029e052c499866d1309042e20a8964819f009c063899702920534138858701a2004411d842b057a033c36a8e810216245c0bc88f7125d042e0a4802701c2031c06786d9066a053c0a5832f06720ca408586350006253433689ee82170524013814d04e2034421580c70b0e08ec15e80cf0daa3a0472686d9021618940638027132e053c0a58003126a19b44dd410b829e052c47b8635000625543368a00819f009c0a48271029a060c06840a38a623b5a013c50309fa009c21480c70d3a042a013c027019e007c51d801112420dac4c580050dfa10ac522857f081d009e00f85070022140c1be80cf147624841b5898b018e0cd40a7814b065e13f40a68a3f084a105c42d87b3102e028c01388d1113209440a8866d114a012c4a042338d2605920fec8d702c1046e0e487ac8217033c063814f0296042c4a0866d13c1042e0678233021611840678a3d09ea053c0a48507029a01b400f8a3b07a60ee408d838901a21b6c12b801d002239347208a0b1242058c047828b06b1042e0678227138628f427a8507003e28ec00b896d07a60ee4066808f00222482066c14f0292052c3b6877f01ce1eda063c01d019a098c050827f01220a5c00f80170f5a24c44a1893b128a031c49f40cd802e012406682630a0e13f419c8329075e00740fe801112c227b41ce814f13ae24644ee81df011e1e62066c01d0022098c050827f0122140c27a814902960cbc28384fd06720ca407f82c301ea042c1a9837d002e1eb40fe83d3075e033409c8ed100e20bca066c1d1019a24c2085c10b04c602840ad410b865e09fc04883290586098c07a858b0a0613d428384fd0672092c00f8429002e0f4c5268971138a10440fe810b08e2294217ec98d0212250a179c96312d2244c4ac8979000a2352063c3b903be3aac063869a84c709fc048814902960cbc194826301fe230416442a98c66140213fc263055209fa178c5291d710aa62c382a9071e1432154c38d1e7d01c60a78149029601c443582a91136012c41f42a980de01cc443427f84c613d427e827f091e1b94246428b805a1d72144c25705030a5c785427f84c605240704223890e122c0d0411b8856033c00f811a82ef13f42838137075e02840a4814b01fa05dc2ea82230a99098e09b80cf143605240a689410016007c51d801112420dac48386910dfa10ac068801704ae00744b68e45141508ce00b896c826f04dc3d641d1829e052c3b588590f5e012c45140cf84c608cc0e88149029a033c068840904521434291820702ed033e13181d1003e141c281801106fa13d419480cf0b0a188434385b70ce2169c2b0860e84c739cc0e8425f814201aa119c1d104520cbc194809104660b0c16284411e5908ce0488229065e074419482270b120b1a113c149029603fa111c32f0652177c162421f9cb20e0a107c5250355074610781d114e1083e0a4814b041e08a473e80ff08c2068409081d1003a285c0a680111256087c432825701a210ac4ca80051e09087e31880051329083e114819511ea07444e78a671f2a26520e8c1d10292052c07e80ff041e177c343420f8292052c0e880ff045213d427e81a10d3a12320ebc913077a24a20e8c229038f39f40ca41b988c23c120d0c195032f05240a5832f065225aa0cac4f50aa905e6220892682a7158428a40af9312002431a4071829e0524057807102a601443ba80750f1d054e0a7814902961d9c03a876280e305240a5804f00e2013440f40af82a601340574153829e052c3c980510ed904e6488836b12850286050849f021a05da050c0a102720ce41948153040605f438b817882a70064050412b82fa05b2076c16f02a23c5c0b140eb801a18c2050c0a101d6147c28680ed0b1a0652075c0eb014213d427e80f5091e))) (q (q (ReplayFast.packedGroup 6 0x1a04538406b829e052c03a80b7014201c40358945029e052c03580e3009a140c19784fd065203b449880d708c211c4048894905861a0449c842881db038c0738503065e13f4194888f10ce253c23084710a4e02444a482c30d023bec21440b79202013203ac2970122013427a84fd01c60622026c14f0296068403a804d01da02dc038820f01ce053c0a48955128a11d40798867126218d437188df0762022c0fc801b129e0edc4a140f3801a24ca05bc0b700ea01347da80f481db013403a80b701da03cc4cb80f59eae24fa079c0ed00ea02dc08c813b138103b60268075016e053c0a58071132e083c49a4071829e052c12f893e809b03b403880f5001602dc02689c713a60e74734846f02762722026c0ed00e203d405b81a109ea13f4249804d01e6002c19a832f06720ca47348475140629fc0e28fa481e702dc0d080ed00e203d427a84fd092601340058a6901e604ec52f40f381ce05240a684731e0a222405c8818809b039c005814f029a0e7453486290cea04ec52f84731e0a03c4079804d01721d7a06ec46f1cd102be23a886680e303b403a80b709ea141c19c8329132e028405780dd12d2080c1ea807081bb265c27a850701ba3d72057c0b700ea01240768223132e289451c8a2908de02ba076c075016e03b44cb8081146503b60768f070271046627a832f09fa0ca408c8491030504e60768075027e03b40e883b1027107467be8f5c8273002c31486751f1e1b6407680b70272012403a81a103a104e618d813883a3003c00d846101e20bf41ac8fb51ea504fe00589c11efa0ec400d89c5001e3d6436840ed80ea02dc27a84fd027e270418d853101da124209fc00b00ea0684073832f065204fc164896901221184433413f81ce002c0d0831b08c2219c15e40ed8b1a143206bc14f029218d446586e303b20e241d8808a80eb064c0d0807504fe028413180d712e6140c283801b001e29341be81d11249035e0c980f50142002c1ce8f3301ae03b417940d7873a038c005814f02920ec406b8227011611840ec8ea11481035e465890d01ce053c0a4813f029a06cc0da895905f6012c3ad80d70ef90bee0738149027e052c0a688250f9e035e17d84c9025e035c34242f3829e052c3da88a700962172131c27f0326028403a800b034213d4283806d04c607640ef807107620f4c179839d134d0bce0108a1084ff068403a826304fe3cfa15ecea712b109fe05b82f104fd07461b581d084ff09fc27a850707ae0af40f181e10042258a15ec97903be0084509427f80ea002c0d08503029e0524283801b04c6076404583b107960064007837d04fe07844948a5305170dac368427f941e246c1b581d106b206c478842638016232a09cc32f0652024411382c880eb0684031807504c624c409c88cb029e05240ec808b079600644a781e1127504e600d89430326053c0a480f5128a089c23088cb03b2022c1d8800f071204e474f426380c6053c0a5827e80c7053c0a5800d00c624ca03ac635034202dc0a7814b00ea098c13fcf9d00d5098e2c386310d42067c0f1894f04a314a428640758dc6064c0d080b7029e052c050806b12aa251407389330c621a840cf8eab03c624ec4a780131222035403a838908de2524111c58d06c501d60a78149029a01d40398750815f24fc512839d070e02bc37141a189ea13f414b80910292052c05b811901fa124c0a8c58d0b6904860928f288233024427a8149029613f408c40b7816e05440d08121018e21a45334121816e05441138461044604842988fc10d0e2652111c0b702a204840ebc5310d0e29c20d0c1a1016e053c0a581d7041f072403541d790d225420d0c15100160e7473481490296118407f4197876223820cac3eb0c510546194832f058e02dc27a84fd0122124c17b81d91efa0ec4073814f029a05444e18195001620f44b680190036282c51d86d103fa0da41b5816f008e24820cac14f0296018c4a0415186520cbc16380b709ea13f40488493032a0544194832f058e02dc27a84fd0122124c7be819709d625420cbc0e706520cbc16384f509fa024424982f703b20ec400589cf14fe20f4152897d0d4a006450b40b78a060cd419784fd06520b1405b81a104a610a40cb820f1466052c0a681d7139e2654084884d0f96029c422420f816e3d844a841a1948a02de0d0832f06520b140a4814b01fa0cbc19482c5029e052c1078223016e018c49f40b783ae02dc09b8934816f053c0a580b700c6255205bc09108c2053c0a580b7036201ac12886b30e6e08bc7e285ce84a3118407386791e4a3c54488800f126102de073809108c205342d9897f0d4219e407980b7017a18c440688130696101c4084223826e2502107c32f06520b140488461041e292450d89c300160a9c753898a841f024423080e7066a0cbc19c8329041e28e44e0800b054a219c35289690032281a107c0f5012211840eb820f13a6002c11185eb0b9e18c439b422380163e74291854c841f03d402480910a46088c0d8820f0b66241c350422383ae0244230854d0bd6088c024820e8447173c4838736841f075c230882d13a63a9c4cd41d785420a8c4e9418386360b22073c02701ce26b429180270d0e26d20bcc1f31ced05462bf8ec881cf009c4da88b301cd03b61d889a681cf039c1bf80f50292052c07e8027136a) (ReplayFast.packedGroup 6 0x50c1d886251d2e01e4140c00f12cd050e19e8a27028605047b78a2f137e28dc1d38a1905021e921c6c38f028a051c1b58eba81df03bc49e8011123a0dac29f838c81df002c0a1814702820e8c21583a5137e18b4000889d0cee19341d880ef00aa11841cc839d0722288a1d2c3a5082a0efa1d2c33d144e0f040b58a3087470cf451383bf082a0e8c4df83c108190e8e1d18a190016050c0a383ad144600041ce83a4877f002c1df43c180160cf45138143028e11841e043a380160cf451383a312c90f062438a23073a18ba1dfc615130d0eb619e8a270286051c1d38001146e193453d8426874f050c0a082a50f490e9632680548747261c20a8614841f0f34107433d871e261c19e863c8183189433580c0871f00344c3438d828a051c00380310717192c3dd42e188de0b821c1c34d069e39fa1abc2a31e1d031655b80c50a8a0d2a192c3f30a950abe28f82ae83333efc07640c5833203140068007159200340038ab7064a2aec0cc8ab906962b1c7cf857f157a0d8c1518fd715890666003800d03322aec192c34b156e0c5e29288ac855f22c41d481d31d4a0f2c18b854a83330cfc006800715720abc55e832515820b4c5598017153a077c1a58ab7000e00340cc82a305422b2443d8ab4864b0d2c55b8007001a0abc55e88f115660c9400f8abe864b001c00682af157a2adc1a588f11566005c54e82b787720c92157cab7000e00340138ac6818b001c006834b156e2ae41ab80c5157a0abc7898f0b048a0adc1b2c0bd01da0d760c38156818b0d2c0068007156e3f8c55d811f158a07841ae8ab51e5a12242158441156609740628e6f0d610d760f08ab7054206621abc007001a2ae412b834b156e3f8c55d811f158a07840b286910dc222a456087010362056c0ab818702720d341c38f6d158d0d2e006800b000e2a1a19fc00d000e2b0a19cc4ff1dc90cd604788210c490cce2c2843f0c4106fe29281be82730b8c09c432f88b63f52194c22d0d562d3a192c34d068e189a18cc239063208ea173c10501fe0b9c541431f9ca20ef4351431d87760e741c24319850a0bdc4f58e57008104f607f813d02050c567978d90835706b40d582b9056207a405e4309800618b2181c795027e1a020e7c0fb039e038217ec2391ed60102165c4cd07a90b1e16382cb060206aa0ebcb7503ae2dea17dc00b098904be17a812e827b0c0c09e42f3893a17c2166cc070f72368a161c2e3060202f202ec57700b90af61db81e11d450a76003800b15150a0e1968323035a069c295820484ff17440cf85fd03b2129a131c46f0546398c20186ed1c961a3c429819e84bf0a7426582a1054604b432085fe844f0a9447e421d86e6031a107c3c3018d080e7c18d9483ef0f641c083be83db075c5d582a116f5075e15382a316ed074625f83fd0892107437f403b89820f6401d41cd865a0ccc12940fb81c2110405c80fb0f29072e26884d70f2903160b28eb10189071e297852b0c1d06e615d823a83431ab437588968313160c29388388307353c1518d3682ef0dac418414f8772254a0a6c4610819052e74d8160804f009c6e44149804e07b201fc027007d04fe01385ee8277009c0fb4139804e0e9a09bc027100d048601383a28233009c1d640f5804e22d2079c027050503b601381ca81cf009c0e640d7804e1252067c027043903260138e648083009c02040c7804e0cfa05ec027059902e61388eb6816f0ee436840a58c6a1b641ab409187720e1203ac3b711bd018e2378386809b1b8479b4027804e013475c4027804e0136291804c804f009c0268063018e033c0eb80e70292052c03180ff08c23f0452b898c804f01340318027019205240a580ff01fa033c1c581ab0036009c06483390652008410285770a9202942b3406b81aa3ad433280aa80c70134291850d1d7216140e3404d804e13f42838137075d012e291892c804f009c0058062804f0134073832f065201ac43a80d7016e009c025807501720b0c048846102420424073898b02f6264205cc06b1182013203ac8a90099012e05b804d00d621d44e0804b090a024414b887500e9012e05b804d00d621d44e0802701ae14b402540759f3a03b2025c0e70c4a3a5c194832f066a0ce44e58393072a0ec42308075086227141e389cd03c621b403d807d0362013c05c804a80eb18d43798329065e0cd419c89cb07fe105c4c14027809a01ac43a80e7066a0cbc19c8329004e257400d8f0703a2109c4e283b11192272a013c04d00d614b421383930762009c4bb801b14a218d436c835906d601d2013c06b009a14b4073817b004e006c743896c80e322340f08625052e3904449823a804f01ac073817b009a14b41ca842701ae02dc013850309ea111c0798431144225c451d8f0714a6189472080f5141e1e840f08071017a059207ac5831f7609bc47340f380d6013429681b90729035e026806b026e0cd41978339065218d437980d708c212144a68f691265035e2968394814308f44d5406b80d6013448080a101ae03b649c89ce81af24040a4814b1d3205dc07f4075801e249a025c14b029a1f3c0a7814d0fea012c3ad406b809a24040354071829e05240a58071104a012c3be4071829e05240a58051009e1d8a035c04d014224e4035850309fa10a45338f8f0dc6038c19783291482118423880910586)) (q (ReplayFast.packedGroup 6 0x69604981a4884308f41e18efc881706c42524407886209743b8437b8862097431d43798b6e0dea110c041035d03ce07982b306f1052e1de81e70295072e0e58d1118b2352400a8d3d0346105c2bd81a30e463fcc0c685b71e3a0bac32f851b04420da405e883113a232e421582750b550dee2df825483973524688837b15be347c2bd81a30b6e0bfc0e58d3d06d605dc4e88cb908560fde20e85ab0616099e13383e9880e113c05e85790cbd072e2db857b0396095c12e85ab088a32e217fc2ff03450f0e20a88f886f7352469a80271a210bfe20b8c5883970d8c45982071a8e352c37b8d2a834b039c25641a39a22072c6a28585034a08a40d18013002235242db85070839072e6a281a30396344428a817d0925072e56f8c591a3e072c65c81a5034614546a285090a25072e6a28585034620dc1d38d490a1a056620e84bd0bae3cf2050c0a102b106966888d451a6a069401381a312ca1e54255818d0c7e18e4214845506f6146a0d2cd351a8a068c68889650f2a12ac2c685150a1a069431f86391e7a11542eb8eee834b03a4136844f081503a63ca89651e160f0c26780e90c0a3cf2070c79512ca0f2c13880e107d2072a0d1c2ff1a6a35140d285851a220fdc28a80130a1a068c2d18420834705f40958a5503b2068c34f8d2a85ff069413782fe884305f428b845313b10fde688825705fe06941fb8d4502fa056453185850a1a060412943f79a2206946a283d58afe05f452a88bf0cbd0bfe0d28d451e263c2c6888093059304ac1ea8a54834b347c0d28d48838f3934720835b1eb6058a0d2c42b1a22069469a8d45088232e412e85b7087610e428a81c7031a0b2428d842107ed0b2668885150856351421c81a51a6a110465c825d038e1c8c2bf850d0a76165a0e3cd3d15be0fd41b5816f0ee106966a2857f0a1a145469e824b012e3fcc16e825715be0bfc1b5877102de12b40d282e51ce60b2204dc4c91e1616a418285d9038e026a266c4cd0d2114566a285151a6a34442c6850d087e043c2078027097a12ac31c84551e7a175c2d3451d8c7e3cf228acd451a9239cc1af851f0a4a352c6a38d2b003e32e475f80211a3d144e12e802502c605bc249cd49081715fc343841d07ea13dc27784930815142639886908a0f16ac1858f1d04f1033e78980cf05b9140e71f83b711b51406216803a88f711ec3ea44fd88b23f9226ec4dd020913ee2de851489eb2f7466d83b919b904fe2c28411027e0e9a275c3b90149036e7668f0280b7016c06d41cb83963cf2274c5850b4e111c1d344e7865a081221ac3050c1d0f861f0843489c70a9411742cd8aa20b340f385f48927175c249445b90f2040a22ac0c708aa116c44244db89b6375442a8d2889b7138c26d82a71c09138e69982a31a85137e209840d0afe18fa194c25d0651136e15282a11bd1135e67c8b2901aa329226ac57f06c5134674e86370969133632488568997002c0068b5c899308ec171823689830a8c2e94137885604dc1b343c7800e2bba1aec35d01790d5e1e3805d06ae14a47b3839306c604dc2d08fe486af0f1c2678f66855716fc0c7c18f05b107d615980bc83d7055c0ac81b1047a0d5a020c1eb03ea010416181ac83d307a415580bc86f30aac0dfc1bf017904ee2c2840f08261a1c20e80d90b6e107c2b0813b06f2145225ec4cf083a18fa25dc58b047616942f244b59d56390c72240f98d020b7407c8102850f0a1c1468f12830306042df85170a1622fc52a44a788d212941d88ed2894b147c424449d87523c1a24dc1df03f912661dd81e31d4512561b483b106cd12461de86d08817107c21c840a8343148c75c40c38342030a247c48f1c2611d4703448f88e211cc706433b83c60cea23cc0090c59117e1508f1488bb095c3e044579d6a19945a74451882a0f4c0a140d98b6e10742d5830b01b1113e20384498316061c05e444788b204ea0ebc1ed03ae2e4c1528b9e87eb16dc32f851b07ea0df221bc5e307a50cd60018334884f14847f0441d8af6233a19ec33d144d00de01b8a1e82d305a40b644098b5613542d44407849e17e47aa440388b2161421f8373119e04ec20943ff83d206fa1fec00d1d79086634481608403080410c88b904090fe615088ca864b0fe419241f7898207da1fbc379018d0fce1de83b717e90fc620b817687b7131c1ed41f783ee126c37343eb882a0f4a13ec69904f90f9e20b8c8087b7112c1aa83db086e1b0a1eec3dd0ae90f56180804083a312640e843af89ee13fc1d743d38be6165a1e6c43f06cd0f2e13880b9088203a41e1c58d0b5d0bf615d88dd05fa06b21e0c4711ee50efe139826501790eb62448f390e060afc2ca86f90bc90e9e2c28412874b11cc76d88fa8073040401c8ea4874711847b9438f86d60edc3684235800e002c566823516cd0e362bb828182de197a11acfb3197507fe15d823482cf085c183816703fd01ae002806a844b02f4110865e8323148c5d141478b96157a0a2cc4d082e33fa0a1c82b1be905062db86710a3608940c840ef8afa148429940c1877a1dba03cc5ab0b520c144de4037871e00dc5118147028203bc060814312ce01e474b86db06820e120a1c38d001e2472077c6251c9a0d64060c38d123a00dc51183b9050100de1c780ef134600dc21581450282030201bc38d123a00dc1c781470282) (ReplayFast.packedGroup 6 0x1e5428e896488a700346294449801a31e2223c00715e10026223800500122a3a223cabd00062d5a1d1c00d18d50cee1dd833a815f005406280ae86e70034630429b800e2ba2103ca9f000a2f22087c00d18dd02be14d837f02a639f400f8207021e02bc0ae837317c5081e103829b06fe054a103c10f074606dc6108585015e0a6c10388d5181d100e34886a111d1043e739829b06fe054c08743cd8a4a0bf2087c0af02ba0dcc1e6801f19d60f342c2801f0806081c6838ce30546043c230849888070f3400f81b71a050f361d181b7015e05741b986310e26161421f820708fe38541dd845d1f150e8e057887705350b2e3f48f2b09350a6e739829b021e10fc4b2858d06fe0e8c1b182ca874712ac21f80d90806107c2f44373803e083c28a429b8536145426a829b9afa06dc057851717f6007c664889103ce077c6b7420f8b0a143421f8015021e103c255829b1dc6083c2b184fa8537043c2c2843f081e3b1c1e68373088e13a42d7850f0536217c2b643758d4a15cc448419788ea237c15286df1cd61cd42b7414d882a0532057c021015e065c1bf858502a630041b18db10746043a199c41508563f620a9c5850a1a10fc0138333059616f41ba81530b4d02be0108e73089202bc2c2801f0a1a335c5ed851f0546241466944498c5a39ac31a86e3015e065c2248453062e117c59e8c0d081a2fa222fc6350dc6081c0e2857f1a46374c46f88c307760e6400f84a519a511262248453803e3332224c525038a3eac0d68297057208bc11e844902a9031e28588ac815f065c0578631018e16141b184531e362fa2229c62d0cee18d4371837f08a63f4c44788b71209114e22f89ff1a4102be06385171b522ffc0578d1a881b0e7446140c7816a031a1a7c0d5015b041c05641979ce6065a0fbc3d903ed0c0e1a2834e8443161c299403f89da00fa07dc5250441038607d80e0855f14c418140cb80720aba043c08701950e3e25889f686cf15ec705421d800e0e3a0cbc40d043a00842c28ec71aad031e21f83a708c2120406381970799031e1b98375018d02be15280ae85fb06e417e830711b90876229802106fe007c5f68d65197618ec0bf821d076210fc31f8794843b10fc4b2879506ce1164240847d043900fe257803f0d01114e31e802117da35941518635119618c448286e303b21a846b08453033910361bf8638818f1034063463f88c22382206c47d081a12dc09e463d8042356213fc3b104fd18ee15380ae8c7310fc2c2810f01b20b2a08bc4ed022e11f409e40c38daa393475780c28c5f251c4a586be85670ec415945fb8bf6383a315c16f07e9188677580bc8c3f0edc0f088948c370a5c7244425896610922c9c59305b118562348e0e8c030b6c1c445ff86c62c2a2f5c3b70bd6179a2fdc417192507be0f780bc8bf30ec41cc85f788d21c8425245f586d23ea22cec49f155912ee1b48f4e875b148449c8fdf073215c433e4385877215dc0ef85190d361b6c0cd840b07090afe16084230b3a1412142c5711f0109567968489075a1c0c78482bf09760a1412a45938b260f4a2f8c42b0d9117be1dd83848ab30edc2ac45eb9d261eea2f4c20f079913fe37089fe85bf049c64e414b85be052c348842b0dc205d420942cb887e043c199840f09fe0b2c79d45e586c6376a19bc3371d961e9a2f1ce610b1109562fb825487cb10ac1f245df877a079c28344378afa10da2eec417194917660068c648baf24146c245d5877a22722e9c2d31979122e0ef88cb1cde1722043c48b10360afc04345cf877a22bc2c444d984ba10c444a40cb8916206c29680cb0b160afc2e784d90bd1173e78482bf0e7a04122e4c1df0ca9032e2458f09057e032c08245c7998e004457845c580162cea2d9c357003e331a2d8cbf306ae2fe22d2cd6906ae35ba2d1c00300e1167e0068bc88b2f1a1c6be45958c62162634886a1096915e609180d080a71a1c5d4404781a6014c04680468ad70d8c58b456783f239da14ac261050e091c2dd8294844303cc11082dc8abb0d0429e42ff873a14f2159c3990c4d07a62bb8548829f10c40a7417f83d205fc1fd82ff03460acc770801917ce0ee42b088e0856722cc68b41e985fe0084687417f8aba344a02fc26f00be3a447858513056616fc05e81e902fe1c5a2b2c42b08c20e9a2aec2ff0042068c2c28d0f0aba158600980c48abb004c1b18add071e34522acc89d1dea23822aac3b71c7e3bd41c445538732129228ac5850a290bfe17f8d088a970a5c2e3453f88521aea289c58700f208ea17fc51305fe14fa2a1c6ef1e0514fe1fd8ee10a7d0d3e1a780b68a7f3f04628453d8c6a210a29dc36b10ad144e28985171a2514ce05c827100f1145e2c282068a270bfc2894515887e036408745139a26342c0d185851a320d8c68a81e10a26343c1db85070d361b6c425819f1e6e343414b83411e16095c47245139a2a161468c801f087e32d475f8d0d0f2a036468b42ff85fe144c0068c508a273e1468683fb0b0618c43598d170be610dc7aa82971cd9038622080e08a13095c0e345078e1a1572267c8d70bcd12f61e78efe89270e74048445583b2114e0d884a6885311842144445847a17ea205c399081510a6215879485ff39cc68941cb847a3c020d1c4291a7a072c0098adf06d6068c17f801d106232e2214c0210395))))) (q (q (q (ReplayFast.packedGroup 6 0xa742848ef903c60edc08782a3069a01fa1d3c04306f3158414e43158086021c1db82bd08c20e2436d8e4d06b20d1c14e40e18086021c00b800f156e038400c858d043a01c457240e186fe006407085590e520a6c78c825d113e187c797817e81c3087431e4043810e010c0708cc308be0de45fa83151aee16341d3848515d90c561de887d06290de6739863b1aee16341bc848580e212121bcc63b1aee0d4c576836b003235740f0863f08560de231fc1411b1d18ee6c88ebf00323572284cbd917fa2fc475f8bec87230e641d8839081c3012c04340438086004455b4043810e010c28480e11aed1426021801717ea078c1de808707f20c5618a817e890b004c6ae4043810e005c1e580870a120074242863f008611f431d4485890a0af231fcd7f1a3213b45fe4509890e0af2021cd7f1ab2010c44643378afe16d2043c0871b260cdc52b8cc68793148c3438d98810f021c19b83c90a1235b223bc6fb08ed14263258d8b034233146bc80130c7e357a283c5090a250f2619b8507197a10c432483c88a0f0cdc320864d076e098452b823503c2141c1a686db1e6d193652b8cc90102330a325c3b718d2003413043838706391a324c3b706423a346b8841508de0f4c6b946418026021a31cc0811ae117c621589d089df0d1c7a543378022021a110c5230b2d021e0438d93088e2bc41b58221066e1eac663433795e20dac36883b9066d08860438d930442331c5788177082e31aa110c0871b1a2bc41b5844706a6088437e801d085639f40a08d988443021c2238d931af613bc68a8d6f0c6a36642bd86f30c5a0a8473e8d9b08e60882277c08715e2111c27783b1051513be04384471af600746b7881b1b36358471e8337802e2fe2043c08715ce08741e48087810e2adc14ec3b704c31b44103c341134d021e04385f1040e362c14e8aec840f081c57783c71a260dac2488bf70032357c73e88cd1b2d081e13084ef000e1ca4103833715b913be31c84ef0f560cdc1b58a9e8c732b743208cb484c3098400c8639000e0dac3d586111975098600c860f04c22ba40bd8aca84c3001c130460f996a34341698d088be3021c2f88aed000e0dac248801717e917c600b860f0c922a7c00e85f115c919261b58007003a1b441de8bed0c23161c038460f8c1e2ba454f8add05420ef42768ed5068e1a8a307c007003a09863148e4b04c234346ac8e7d0c2235fa130c6291c9613c473e81e110c2098468c44f18102358a043c0871b162bb4003836b09222fd400b829d998605dc20b8c66810f021c14e84f115de2fdc1e383a689e3031427884ef8e5213ba278c64105aa2a7a277cacb074e2f620a0c5870b6e08dc20e851302820c2c30784f109de0df21bcc5870466095c04f851309920de2320c36b0f550a760d08019053a35e46af8cc50c7f39f475f8d96853b39f414e463d95d22bd45728ebf15950a7631e829d0c720dac31f87ab197d18fe3d58cbb14e6332a31ec8b107be0ec4230897b0102332231cca57159517c655b85a68bd3001c14540878bd2021c05c45e9802e00742f485f110f62adc1d886388be322c42f4ce7d053a17c42f4836b092218ee5f68a7317f918e614585f195ea2a7c23e8ae88bd32ba45f883a786d6124215ec441074d0a261db83890db6390415e82891c75176e72586dd0a650cde1de81e3066d16fe765807a8b4f177c3124573800a01c22b7c8e10aca227218ac47d062a22720cac0030329158e57a800518dd0b561de88c884c3010c46540c384ba1da421880c284433ef447d42138b6e01e205cc221042602e42df85b705a906fe0a481be846f098411b43cb8b1a11041e5841286ef0ddc2b1456d8d0e36522b1c0af002a00846af8d6d078e18d431486e31c9636544598d97054629cc425819d08aa364a299c9ff0776078c7568ed48a3b21a46c7451588de29021bbc0af06ed143e77d8bfa8a1718d41ce83b1134113ce1dd8e6289cf1c9c27989aa874b105c15283a4895f17bc370840286ef21a46ca41a9852e39042ed81a886030e0c1bb41978be2065a057c01b015d0b1e084806a848f15c42ad4237848e08da107ca4102a73e3c37140af809602ba074c5311f9a27ac18084e7058d02be057815301d1016e2c6805a815f12bc057850b015e12bc00f8be1183a304c7398c330042083c6028ebf185d142e0728c30895f12bc11184af003e083e010820e895f145c25744fb8a4a0dd2257c0af1ce612bc00f851519f112be0748153015e005473984af09f6142c003850f0a2a382a287c4c111b238ba285cb2b09822c4a27dcded160e375c0038742895f03a40a980af004212bc6e28fd106bd12be01080af1ce6371c6d6801515f6001c23e81b71b8510fe006800b16b503a6257815101d109560058b8681d312bc2c68363095e02bc07482550a2a363a074c4af015e36345fa80211aba10fc074801504ae2bb40038f8a89d3077c15444af815e12bc1ab8d77095e0d5c0578bf5095e0d5c05784e9095e0d5c057811f1b2213ec0108d5d098235ac29584c106ea35aa27dc007002a2bb2257c04b095d13b61508904895f008405784af107636346bb8bf51aba079c44884e8895f008473980af1aee2fd46ae8d91095e13a600f8cc2895f097426088631ad512ae6bb8bf51ad6364423ec2a31209117e0068c66824b049423a865288bb) (q (ReplayFast.packedGroup 6 0xa5c7b18151045d019e55b80df053e147411080df004214c400d807f024213dc033407f8042006c00f807f17ee357c3a18cc480ff037c010801b003e01fc09b83c5027a118434e8203098904f618d8a83027904de06f8f7d1d86118424181371e090afe7b48e8108f10a7e06f80b902e705cc6c0428987da2dfa0b9c5311f710506215841c81bf02e40b98141156e037a0a0c01518ca35d46c48d831ad2105c13140df82e6050414f82d506ee0a2423780df057d0b566bc8d7f149e2fc215fcf7317dd0a7e00d81408533105c62f40df88de0a8c131849901bd0a266b98bfd0c6218d431286a10dc63a5c2994233896212320a0c173017235d46c48d69028202e46c18d89054611bc24c820780322fca0b9c0b913d205ca0d5cc65000a2baa0b9c0b9035612ac1038211002a081c1198d671af2278c4ef8c631afe2ba46ac8bf103c218d424d86f30e2a24140b881731ed20a6414f862308c2172c226848b07ba156a119c0b9040e08441448d6d1aae0b4c11942898172081c108828908fa02045fd42899b2e35941698255803e332a119c01f197908466ba8d891ad2356c71e8bf2840f02e40108d751b1235a40e3c47d17e506ae0d581c71ad635dc6c88d5d1d7e005c66141c78036065a0d5c1ab017200846c041ab8042065e05c85231f71054611e8fc31b0d05066ba8d6914e6356a09fc86708c204fa09dc3411e6d03a60e480e880f314c403c40878a62021a060c4a105b6238205cc0730a2e010a052cd6504ba332a043c487027d01e624388eb1eee0f5c26984de80eb0ee4103407380e63664052868680e701cc043804300f2362c1db88bd1b2e05b40bf8ee100ea238427786da814707245c1408780e6010c45e808700f201cc0cb817f1dc2028c4bd83831985028e1db83f31986363c00c84311aba10142db85070dd5021e0398043117a02e203cc21100e7010c039807917ee071c6c5821d15de021c0098d5e810f177c36d8625069a17ba03cc073008601e40518087027610c40608fc909420c3a09dc3f3010e010c09d883508be0e0c2d6817e82770fcc0708303003a330a070c55d016d021e1f980870ede037e20b8bc8810f160c5fa83f300862f6416a838302fe108c28282bf042a021a03cc07300f22fc46bf82211aee0544237813b13fe05046ac407980e608cc1f9807908623f243b7841701be128463340df97ea3f2c5fe407987e6095406f81ab01c2010c1a3834d065601e2070c043068e0d3419580e0835706ac021820700f3363c6ae857b0b6e218c485825700f106ae021820701c3330c6c782770af616dc03c890a81bf010c5fa8bd917fa2fec29281c91216037c45c80e1040a085c7f540e18af609dc070807902fe16ec0d5425587e60a2441d825504f61712144c3f305120bcc181c303040f081c05b43038b4e3572179cbf511c62ff2144c2d5003a330c665828916c90b565fa821d00262a7a144c46f06060bea13dc3031cc508ce039823300863f24298868705aa2fea119c04300e608cc13d40678a62019a13dc531051214c413d800700221a1c579427b8a621a1c5fd85a709e108ce021853104030074144406787be07241d480df0402019a039c0731af2010c11985250032357c12e886310fe0dd2119c07303e3005c66241c78a6215b2039c04304f6071c6bb83b703e214bc00b8cbf08621e9c03986d31afa05fc387857d0582108c0ec855f0bfa3c8a0f8c151002e32fa0e3c27b00860bcc218817b02fe071c29782c1084607c40ec8233076e140c4bd84d90bfa11840778d628467108c0ec852f058207c46ae825d04660dac0078aec838f09ec17981c7076e3f2c3b7841718dd071e2188d8f0b6e00646ae825d038e1ab4375842104590c3e20a83d31b1d0be62f885aa85e7010c00b8869199109ee02185310b2e0bcc021853105a6006413d42f3808614c416bc01705131a1c664427b8d0e358a108cfb50085065e021816d8b0e0f320a8cd7f1f9635da0a0c5df0db504ee00e8cbe821f1a1c6c740e1876e065a052c5250085021e1028461061e09d432c8e8c80ff14c4191832d040a2852039c3b70d91010e0218e73010d010e0218d6f010e01cc2c680a517f201fc0a88d8d0772004c6b084d10bc61b6429f40cd87720a2a05dc6d90f750296007807f810e01cc021844715e20dac2c686fd08561e5406c8d9880e7010c6cd8d6f1af601fc5fc8073004a171c26080131ac101ce2238af106d60a8c71e86310c4a232c6b086b30c8e0764776801d04ae331c0b6816f0e5e00cc05d8073014901fe0218d6f1b3635ec1e48d8d001e27c44fa844715e20a8c72f86350c62232c17c86d90e721a8435987bb033a08bc1da820904f60b5c35e86bf0e8a084430185d105e61732021c087008601fc4548d6b06e6156203fc04300fe021c06680e117de35c42db851304ae09bc6ab83731f150386007804300fe021c06680191ae216dc28982571aae021c1a98ae702820dac21584390c561dc2066c0e117de18e46b5821d1ae22b9c09d8373019903866b38cbd0032355c31c8d6b076e003c12e835315ce1eec36a86d91ae239ac74e822d02c608f40b788f9083e0fd203fc043010e161422082bd01b235c2021c0871ce60384021808700fe0de40878289103a0a72144c58d051210a42e7410f8b1a2fb42cf807080ff038418a8043074e) (ReplayFast.packedGroup 6 0xee44708ee107fe07ca087c055017214ac1008e7d003a004c0a7836b042a10c4275810e842b330c10a8cca8403015405c85290ada02e42948a5704010a7e24f80b8829f2bd4576814f15950a6e2c28250852b13545fd42899d8a176a142c5710ce109562db82d884431a1c64441f38a3e3eac0f981af05720efc38d80bc81830ee406042158772238a106c2a3178d0756252854703aa08320e3c3bd0f7505e63128e970c6a1c541de81e3120a23242af825f00f904fe1b58b2a826f049c6594055802600840d580211aea39f46c480551ad22fcc23e8087838e019e28f8fb880ab008402a80671b0501560108e7d17e601546c08d89035611bc52788e10c6208540e34055804201546c18087004201546c1853117e639f46c48d751a1e00746608137054a04fa02ac0211cfa007466083fb15d62fcc02a8c6502f206c4144808f00ae0d041fe42158e6e0ec429581f307c6152c0d7421188720fd2105c46108b5081e47c8bc6825314841dd81e3075a06c472881290d360e6438682851f5d07fe0158d9883cf00ac57841cf836e02e20e3c0b91b0904c609880fc832f322c2718c5482f700ac6b74175805636320b6c02b1b0905460158d92827b00ac6cd412586d6046a090c0f11af103ee0398d8280ab01cc02a40d581aa190a074c1271c2103960938e3681bf38d459883b70f7502960408de6810b0204701405b810237d202ac0e91b0900f60428f7a805700f4739802a807b154405c802b015e01546c4805b17e6029406f8d5b007a343c07d8125039e330201ec02b015e154405c805b17e6037c6ad81e7014a01542c6803d0372360412b83bb1cea1a3434881230dc205d41d040df814a00ac05785510172016c5f98d8900aa037c68781211b0211d400980e482431634057813706320abc14b801d08c2219c66040df814a00ac2a880550b1a09bc0dc40a5805602bc2a880b900aa16346b480a502da356a052c013005602bc2a880b900b635a46c48c6500aa06ac06f80a51ab5037e057855101722fcc5758d6903c6037c6c0813d0552343a06fc58d015e154405c80df08c2048209ec0af15d6121c090c01d0f2a1a041998cc080b7003c02d40fb8aa202e409e405b824200ac0578551017201541e5805b1b0e0a5407d413d815e3ed46c04121805602bc2a880b91ad200646ad800f014b154402a802b0b1a02bc05c813c8057154402a80a5117a154401540a58aa201547c280a4805702940158054807b0aec7b8803d05ed02960528d6d18d2048402a817b1abe1844002801515dd02960cb817b038e02946b98bef08de0eec1b988e0814b015409081ff014a31bc5e4846f02a10296052846f02a211bc7b482058de6182400a8a9e814b07845fe83bb001a269c465863109361fa41cd839d05a21c4c10580a483ff359414c84f317d9071e02a81c700aa05ec0ff812111e6184402a41ff9aba16d42c08d62838f35c42c08fcf0a19065e00d812082f70084090416d8bb201c209ec1ab00e104de00981aa824339f405c8d831b1203a409b81211a1e31942ec8fac8243015405c8c651ab604840b68d68824311bc0f0812115d604f45f981518776161c2f1413d9ed21bb472586dd033629041c381b1109e2dfa090c1210ae500f610a82051cae00f40ff413780aa02e40d08d8081d302e46c18d8918ca105c0748d8108de3c0c37686dd13fe081a074c0b918ca360c20b85d91b1200640748f8d1a1d03a605c805501d214c417e81218b02361a074c01301722fcc6b48c65082e2bac48286350c5a0a5c37986651ed2118400e8103069e3302072c1ab1ee5037e24c82970f4502a6290850e814b0eec7c081bb09ca15d202ace7d00a901fe1f58d8680f311d4052406781ca361a02ac0670172015403c8517015e1764009821080f3015403380b9015e36246ba80790a2e35a203cc0af0026356c75f80171981019e05c8055015e36246ba81ab00ce356c054807f00f2343c7c98cc10b0a110415e80d91b0d01e605780b917e6079c03c8d811ee6224423082bd198101fe05c8055015e35d40d580671ab602a405780b90356005c03f40a9815e356c6c48d7514e635a2033c0b900aa02bc03385251f7101e60578078814b290433d8e8480cf02e402a80af1aea36240d58d690032071a02ac0a5002a019c02a8d7918c635fc14d8d0d08e62d4202ac0df014a019c02a817f01e203a455b80a9156e2fd47d68bc881530f040548c6681d3158c5fe83c11b21015606f80a500ce04846348d9715de2fdc6898005054a13b431686291ada19dc3278055170600840744055800a04240478e8511160152090c0a500ce048409b8ab7015205ec00f8c4081530a9423986350c6218b437986b30cee02a447d413780ce0294010801f0c1d048668c817b04a903c61bb8d8a815302a407840df80360292054c0a909c5029605c8d7518ca36246c180671a1e361c23982a50e65019e033801500ce02e46c480b91b0631940cb8d8108de3da437686dd13fe003c5f9407f89f63302033cab700fe019c052801b05a9029603f806701be0ddc0908021014a11bc7b9813710d22fea09bc01b00fd02966b28863003e0292090c37700420484237801b1ee62cec15f8bc88243006c00f8d65014a3e2c5fe407f80ce037c05c8c651aea36246c1846f082e3da437686f30dba1ad45208b7f1216))) (q (q (ReplayFast.packedGroup 6 0x8f47c7862d0de619947b480b308c2041c09e8102825b00bc07f80c5157a2d5c1b587ab188a04b4141c017179904b60ef812d077a324c7e38c9483cb020464a40ff847a031416981e5082e08b414180ff052e0a8c5b98ecf049e2f1a07fc23d045e3a0c35984610cce02cc083810301fe0b8c09a82c485070a0c5a58179178e3f1c5e242839c7a02045a4422d882e3e3c31688fd0de6199414b820b1ed1079606281e4844f02045b041e591fa0a8c0cbc0811965050659c8e3d16c500be11e80c5005e089c0a086350c621bcc35981e5032e31fa0f2c4171ed207940d1846f1a61089e6fb8dd9044e34b20a0c14118fe377c5818b931a4e105c47d8e81061105060408d2f1bf62e741d28c88823b34bc7cb8dfa805f00bc0a0823d002e0474062822d1102337a116c283045a09746218ce516d23374168c417056311bc17d42838d5a1acc726828306f60d143b44283959e3d145b44141828202046ee4141810200bc11e81431bea0dec00b8ce2823b31fc6ec8b0307e23362017c0e3067a08f4062802f0536093c12680e7028231fc6ec8a1d1bbe2c0c5c98c0f1bae105c0bb811c82830d4c0628881016a2b3c27a85e8816b04cc47e829709b900be1a980c502ba008c05a852301022c346fa8ddd173a00bc0a04233815e06dc7124217815e06dc67741a98c4a06a447e41a7837a055c10b81a683830704158828281fb0c4c08280fd0c1a08ca15fc62d0c520a8c7358e4b0e1500be6718017182e18d415f802f0bd90afe671801f1bcd067623782a3033a155c39d86a0857311bc151822f1d061acc370834900c5088e1118f1b08e20d2419842a583a60a9479342af888604642a642a58a3e15dc177429b9bf637d46f78b9d052b0e74237800b1cd1032e24f8e328107032c45880831d490136026840284f7077c48a425f88061b5c3708554846f002c5ca40cb819622c47528ef307bd088e38884e0843f001c46a413b876e100c36b86e102760d62102c00b11a9080e0f08f9a81cf039c1ae41ff876e087c1ac41e589c223ec6f841d599da37f470f8ebf1c3505b61d8843c8283000c273413d81fe0b8c4814121803e339206cc57b01b103c605780f081df14847d740a98af608da01fc4f9007d026e6af8055803200a2019c409013500c6018803317ee02bc0e78bf2806739f4018803317e602e45fe80a90b3e2f2420b854300a902a60188bfa80ab3f1c5fa4033806202a41a9803117fa00ac5e485b1082e2fd41028f028063015401980311b0605441ab8295024100ce01480330056358407787051ac503be01480330062356c0158d6106ae357462f8d6508de20745a8405d98ca17645c040339cfa00cc434805c81d711bc31486350dba1bcc1c380a386923c0a02ec0a3006600c407580ef0056363402e8d7a81df16040158d6f07461652075c0a301d600ac1d140eb8c6a1bcc015813d1f4231aa051c127006501d61dd81df120a236431885c90e26097c2af403383fe127c0188d870066367402a82031e061bcc4798634806700cc6c7405d8b4a017416985b280bb36241698e3d1982001c0088aea806700c46c3835703fd00c602a8029006200cc6af80b900ba362c1c28d6d00ea028c1954075817215dc1b48670806700c40198075017218141dc83d3082a05041904033806600a46b28075077211bc1c486df1d023da462f4075805200cc01880b91f8e3572019c03300ea02e4018860501d6118407740eb8c0a0504428407580ee31bc006807480ef0ee413d40339cfa00c405c857b006601dc7e38d771ad616240758c6680ef02e402e8d911ad60a8c1c68e4e80bb3f1c05c4033806202e4295868680630a7c0148d63006200a40ea80b90a520d8c0b68b8500160172018c0b903ca00a46b180b906c620d402e402f8856095c00086450c523b14047802f06aa00cc018815f01a615e403b402f84ae000c0008645011e065419a815f02463edc01741e58a5615dc48581c9094a152417484b881470e641ce80a309490176318869103ca0ec402e84690b42076472982d883cb18942bb86d106d214647f281d90b420442048c3b9016e128431a88e1097e112c371846707c202420eacd63017235c41c28d8e825b1eec04785be823b0ee44708195066a02dc250846708d60794096844b06da04720b6c577075207541ef407386c602e202ac1b7017202bc0b6402980e600a45fb8055015e2fcc100c2230171017e66280af198100a6100805504de01cc14d8151015e004c06282a51ad200a402f42a580aa09bc039820102a23c2c14b80af0bad0a6e08680548403015405c8e9100e608041118d6c84030154039820104de161c009823b018a0a5c157420181720bc405c82011b1501ce02a810d07f601cc010816c852b3e9c6ca4215817205b20f9c7250f29053e3608822821f06c44364055821e053c6bb8bf100aa3be403a414f821e015405c85290b2d043e087814f00aa0a5405c414f821e01545fb801d14ae2f62087c5611cfa053c0f9810f00aa004c10a829b05460a94157c0b90c6a3ccc46582a98dc61152152c20101710a6e6b580cd15cd08566c880cd15e9080626a8d8e83e7015405c829b021d053e02a80b90a5624b4087c5611cfa0154100810f0172053c6cb8d8b1ada0ee44d382a308163cca0a7ca57003a0852087c0550172080473e810f1b16) (ReplayFast.packedGroup 6 0x3da201ec03d00b60b4c0408ce2807b007c052402f807a39cc017403d805e0314027803d00a62a345478a9b14e606dc54b405380a602ec589839d163215fc2b581e1076e3d3433e8369050902ee0628f8f0dc602ec130829d14820ec423080e3166e135459a40e38c621a84151884b0d4a076423482bd15ad02ee59582a31c7a1a940da4053818a2c1c1ce853d161a15fc2ff403d809e00bc01e805301c62eac5d18ba90afe0d8c5d381e1076e1eec05d86d30c6e1b74387819f028e0e22071c36b018a18d431885e90dfa1b8c35083b10856038c14e80eb0afe104c2308387073217dc089c42b01bd03ae5e38bc31f0e212a071cbbb17720a8c2bf836301bb232c0f08bb680a700f4027802f172e2e742bf8363043a2e6a01ec03d009e00bc029836b018a3e3c37e86e30d9e10ac07180dd1c15014e062836b1f1e1bf437186cf0856038c02980351c6203762bf836301bd014e0298ca6807b0dac027802f007a375c1ce8ddd1e9a15fc2f2403d86d6031406e86350dfa1b8c367842b01c637bc2bf83630079038e1ce8a41029a0d4201ec0df0856110466e825d0079037e2bf80d9082503766418c89043a15fc1b18c86809f012c017ce7d005d00ee641839d08a218d43678350805f031401d802f174a2c541b58e11058a381c1ce8f4d0c4e383c1d8857708d2076414081fc805f00ec06e802f018a038c02780df16622c9c1518a7304c2232c8018b2c81bf037c5e08bb5054629cc13088cb20062ef206fc36b1e1a3e3c2f486fd1c9a1b8c36783b1098e00d453a8a771c560e7406f83b3070e0d4423484190836076436283f908ed00d6151803511f9013e062804f16620a8c71e8aab0d4a005c56a404f809e2f045df82a31f8e15ec5de81e10d16029e12b88f9065e26c2027c36b1f1e04f436780ff006b18c43598f0d0c8e0a8c77688cb1e66057c01a811b014e013c1a840e3818a2d745618cad00a70dac7c78739022500ee01d802f018a038c20b8053041a3e3c37980eb1ed22c6c2378b1281d7105c1b581771f1e17a437986cf1ed20d441c083671c16339c2db88f913620cbc22c851b04ea113a029c0c500a6020458c405386fe060c02940e3818a2d5c55e836b0f5631140f28c8f073a0cac141403b80760374062812d01c6105c120823f01d618d431686f30cca3da432e819103a2150c47d81a283a32b8c1808b2a8323396c217842d0c621a8431a87390d9e0dac2f4835107020f640d182d5054222345358eab03ed03ae0718417018a03ac0c88a9b11de2a220c8c191074a020459b419181022b82075c41706d62744216818303ae03ac1fc8635111a18b42f486cf0de6077c33283511ed223ec32e895703ed03ae0408b7881c703140c880eb01c5064606282d303de06440a08017169906461b58f8f0e72044c0cb403b81ba00bc0c880c50076038c20b81d11526150c54d41d1882e3e3c29a8e5b0d9e0744595839d04c2081e1aa835083a338f42a181b59552005c56940e395822b2414a8a86807703141b580eb082e030c01d80e317762f1c10e82070b6e26c427e8bc481c7031471e8543168a005c5b5403b86d6105c4e8842f085a038c7c7822d0c5a17a437986cf0e72090411f86651ed20d4432e839d073e0b54535803a81d706d45ad80eb16c506d61b58f8f0bd21bf437186cf0e72044c653899d13320e741d9838703a20d42089c6250c8e18c435982a31dda184c47e88cb1e66096c12c81db02be06d412180350d6e044a113ccb30a2a32920c8c0dd0322089c0408a98844f031429181ef05a63e3c3798f6908c20e5c1ca83b105ce048c2e48081044d0b5631886b305463bb423288cb0c26096c357422795b2005c55741ef81022b1a0c8c2d3018a06440c18081178e2dc471e80171691060e20b8f8f1fce060a0c8c227018a148c1b582d31f1e17a436783b107260e641a88081018a051465980171c7a14e206ec02f01ba06420f6c6871be90646584836b173203146fa805b1bd60e7431a86cf07860d4206ec0dd082e0644546836b02ee27445b48b9d085607b20c8c0dd082e064414d81ef04432c3c1588b0683df03141b5817713a210ac31a86cf06a20e7466e81ed8af616dc1fb419181ba031420b84791d023da4230818301022c320c1c6350d9e0dac2f4839106a103765aa8c8b018a02d4641839d01b902d62918220805f08f401780b5025b0314096819111fa0a840c14191818a384c58a8d37054e17a446583b103b2078430a412d818a04b431a86f3032207b47b4848f1a7611bc0d141ed98ae0c046474191818a18d436788fd05420a8c0f681a315c631741ce836b082e0d42096c0c5025a18d431686f30cca079420b80b30322042447d8baa8323020469c412d818a23f415082a30102355205ac02f016a06440968ba51c0e2c541ce836b06563d343138e11183e383c1d8824f049a10f40f78468825b08f4062888111fa0a8c71b812d1a0106460c882c5810238420c8c23d018a04f647e82a301ff020471b40b5805e031407f80b50322105c09e820d9746150c5d54191818a2af45ab8c8f06d60e743d5832b0506311205ac23d018a064420b837b045a23f410682a3049e093405a8b72841b083447e4191847a031447e8881054632cc627812d849e093405ac0b507d103fe01780c506fe03fc096813d00a70644029413d882e)) (q (ReplayFast.packedGroup 6 0xee01d802d002202947f98081047a2204671403b8076029401680e100b62e72070c02d014a016c6f38def027a0e7429e8df880b706343918f5f125900ee052802d00762e545cb800f01d62cfc0708b9a80770294016814700763fcc11e88810022338a01dc18d1fe608f4440815f0c6a18b447e86f30dc6199414b816302ca016c25d803a82cb3da420b820a82c737ac2498c1482bf004466d4147801e00b2052c02d002a029209bc2a111f902960af8147026e00b40b28163014a00345af88a902762d6a052c2cb10ee18c420180a482c7058c00684cb1f9200445a641638e4606c47f9823d031a298c16587bd10ee18c47878403052e058c5a38ecf16dd05960a0802c82bf04dc005862d1cd600b47f9823d045e0a8414b8723036218a47258f8f0de60814165819b1ce600b47f9823d001621dc0a0816302be30d413d8bd31eda3da20b1cd51010210da0afc00b002e33f41168c4a828f051c0168b59001a0b2c0078b42828f051c09b414d806a24e20a3c02d1fe608f40c68a63001621dc10288fd052e0a840a08d3f19de3b3c1658c2682833fcc0c68593027904de0a081371f1e1b8c016800b057e081443b814701d624b42918e2e828f00b4520846101d60af46824137826e05060168141005a0afc318840301d62f1209bc02d026e0506416818d03d503ae075813c826f081409b8141005a04f415f8e38828300b40a087231fe606c411e8147057e02047174147844606746a9822d1961038e07188fc828303ac0164137805a04dc719813d831a3fcc531825305220b6209bc0eb1c6a04b615180a682373c8479940eb831a0952074c2cb1841037631886a10c6a1ce4151846f04fe238a06dc3bb0329029e2bd86310d6623f4118823d014d00be46588fd1e66076c0ee823f04823aca016ce7d005a00bc06d8b031622031400d82cb1549036e016802f01b602bc06e8b0915762a3420b822105a6007c56740dd805e00b406d80e901ba0b4c06280eb003e2b6a075ce3d0102006c55740e9805e00b406d80af01d22a545438a9b1526105c0ce807504c606c41cc84a5152d03a606e80c501d22b2415186a5003e2aca074c0c501d22ca41688b3681d315ec00f80e505461a941688ad281cb2b6c1b188d91669037605780c516620a8c352801f15a9036e0628abf160a2a4406d8b1d01022c8a06dcb2505461a94568839d164601d458f857f010b0d8c0284075882e00f606d8062805b39f40164035875e1092016c02f018a00f401680351742006c1658b40806b031401a8075015e02145e082d3003e2dca042c357010a0b4c71e82a311960784052cb47002e2dba042c357015e2ef475f801f16d901d606280750036050203ac0c5014a02145e28bbb00ea23645a5801716e5021605782a3010a0372052c0a50a3e1a1c5e340a5815e02140938bb8810b0a8c72f88fd1e66232c12d8259048208240dd8707170218ba01ac0c517660a8c01a8fd7175d00d601a8bad1f8e2ec201ac2a314e63ccc465863505522eba016c03d005e0314042802d006a02bc31a86e3014a324464b8515191d0296052813d015e039420b8543043e3822072c6350dc618c438986911c22381c7078a4103c2179c465816f0b96091c32f40a58c6a1b3c05284171cb610ac072839d134e12541a840e5824e382a052c0af01d100d60628dfd1c0a00d470140518882037a01ac39d0c6218d434886e30d9e290403184611bfe15fc0b58363082a38041a885f50bcd00b606280a5005a18d437186310d4200d40758cb1194e078446c886100ea29044658c4f18ba186c5eb4035826e18d437182a31c7a3ccc46581b103b2006c2538bd0805b000433086350d9e18c43508691015e00d40968051082e00b40f081df003630f2028c21f1c6900d600086610c6a1b3c31886a10d2200d407284170036046c016c8cb02c205940cd822b016202cc016805106a1046e0ec81df1866142c23440e5815e039201ac6350dc602bc1518e3d006a3ccc46581b103b2006c2538c2c814b031431a86e30d9e029408d80bb14ba296470f8e270a3e0e744d38a4106be0ec47118469082e396c23181d906a222441ed411b8176087c71240bb818a0afa042c0bb0236021209ec21f1c2d046e1ab821f01ff020470a40bb818a02ec08d8357015e04b407f82d3003e0204683412d815e0a8c01a86a51196078400f8cfc82370d5c0cb80eb85461a9446581e1003e312a05dc0c5057e02ea071c7091e6502ee0408e26806b18d43798f69082e100425f80010cc2197436786310e6e1acc1518eed006a11941178f330c26096c12c836f06e209040d986c6814b327c15188cb05be078464d403d805e00f45ca8b9f17262d540578b99082e02945cb8fa31e0502960578b9905a6007c5b4403d805e031401e80a51bbe31fc6eb8dd5015e2e046ec40a5807a00bc06280a5015e32046f086350dc6379c520857f08c20d8c6f28413063a10ac608801701c6336a052c03d005e031431a86f300a60a6c05d8c85003e029466f842b01c709744d740bb8c6a1b8c379805b082e100421580a58af618c4348815d003e16dc20e85ab04ae0c2c4d5816304f208f40b785990cbe15040aa405b9916145464140539bc632046f48fa11bc100f6017803d009f02bc052403d807a376463f8dd506ae148c00d8c0f08f211fc74081950f3e) (ReplayFast.packedGroup 6 0x3c9c08081d3013a23c4146825305da0b8c034818d0d8101a603483991bea338c07081311a5d01860268c8900c202bc0268c171bce0034056c3b9094215944704061811601340118f270202074c0b7828d04a60bb43df8061018a02340578de7024a2c3204ec04d012b008c6ee404d8116008c0268f270202074c0e6828d04a60bb404a818d0e810256793802302020a3412982e305da08f40e987bf018a02544788137034604c467c40958046382a026c09501160274080818d1e4e008c080828d04a61b04793802302020a34129804d05c623c417680ad0262006c6a082231c4102b600d8cf0809b008c7938101051a094c17182ed02de08f40e980690732013405680c50c6a07f437181d9070e129c23081031aa102b678d81370dc2186419f40ab8b3a2ac204ec08b020206340628f2700460404146825305da05bc0e980690732008c3128631134e390420183b102c207642348e14812b02547d9808a812b39cc057808b020205bc1528095013a32bc06284ce813b027400282bf043e38e204ecb3302762c8a04ac023018a0404152816f099e3852045c02300e200ec6ee4071804600ec07f88d5004600ec016813d1c2900fe01180ea807304ec5d340338072022a011cf850046092c2c08071007e0714256828f1fd2062c0fa402380e2071429280231f9a27ac167803302aa062c0644033848a00cc177402380e23a540e28525012a0c5c01180c5013a02ac05685dd0c5a3a0447d8e30815b031423886290f521b74520871e815703140d18c5b082e18b47408f031aa902766a68cab1c523e243718bbf081a38da04cc18b02a9025615d81ac8117020c752810103a6148c00d8325013901c60d0802700e237bc01380711912025404580710046050c6fd8fb31e061bcc3048b0c812b008c038808b028637ec2378f030dda1b745208b9c811701c40118df480e3009c03880950116177400d8ca51c6230c400681df0c6a232c7cb862d0de60a5c0d186651ed2007c23080150206135c056408b81160254038801b013232cc5ea846f03be04040b78161054a1a4427f8cae8133006c20b800d0a860b2c61f408b81162ee404a80151652161c08685a31c59022e04a80710132022c5e380ab002a2cda055c39d001a105c7a489a71cb61b3c1d8842b1dba0d4204ac071012a02ac6528071012a02ac70e800d00e2025405585dd00920b2c2cd8c3102ee005c67c40ab8156327409d82a5195d02ae00684170a8618c420182a51c7102560388095194a01c404a843f1c3a2ee4786863114ae3904350858719f212d400b8c30812b025404ccb6102a6089a04ac417001a022c7138bc714fa2a047c7839d05f61b3c1a8846304c2396c52b83da811700345c040798732018a038c023195601c4011800d11aa01e2038c0230996161c08680711c6501e61528e32808f147c2bb860b03f615a2011c0230b1a011c7df816301cd011e1248822807f06f40c384ac8047145c011403384360b0a011c027008e34bc0238027015e379c011804700f200cc0138c89007e2e72023c033004e008c02380b50b1a003c2ca8bea808f00cc01380230b1a02bc02380a5011639ec713408b854e003c4418c28808f00cc0138095011602640238ca48133009c768825f195d022e0118027016a1634038803f011502560118027016a0254659800f09d22f5204ac023004e025401fcff3031a1c8c11e803e812b2f1c153811a808f1634296850c807f06c40848479007e18a433283690c9e011c055403f88f21bf4332842b007d022e7688bc2807f04244b28795082a118405984451d5100ce01180af004e033c11e80331bce34bc1a58b0d19122e741b5847902121bf4332842b021602ca019c033004e008c1a5858d0c6201c42c4858d06c6005c61d4033804e008c067823d006632246978ce3161a0b1c5ce4033819e08f4013802306961634038803f00660d8c6a8403f86c6340a019c03306c632ba019c36316660b1c5e140238b1a00cc01182bb059e29b40dc8293034e0c1c05e402380660264019858d02ba008c00b814f02ca0462011c03302ba02bc0118f270492040414381d3015e020c0b1810d01ee060c08a80bd0902059c1d580951dd60f44045403381da009c2c6850d019e092408c846d04da117401f803281db02bc0414099804e0044007811703e63efc0b180ed01320b74124816a81330ab41c780bd013201820b1c58d04da058a08cc0cf048a0d9201fc5bd087604040e981190a22153c01f84a8822b01a40328115012a02f20c1c58d047613241c7862081ef009c2c6868103e621bc25b819900d1022e07b808a82cb02bc15a8165004505ae05e80ed030905961358f0a82c70ad411d415f805a00ec0af80eb007600b431a86310d9e100c0b181411c1217ec1ce8261040e396a0b1c1411c1d057e165811d801e306a075c03b01d603fe005800d16ad03ae08e802d0c62100c01d80eb01fd047601d802d0c62100c08e80eb028f17ec70b85431c1104760758e0e816b002c0068b60814b002c0068b58807700b400a80a5007601e6005800d16a900ee03c803b014a012c73e8523016a07b420b8081023901e60168877014a01e40a38cdd16d20e7429e80eb19c1051e008802c80f300ec0528c81172a3784694807919020e740708e731bc501e669484db00f237a2070c4171cfd)))) (q (q (ReplayFast.packedGroup 6 0xf4c49c84b300a500fe0288069005e00b40e98723020205bc793823d062e011c03880c5007e01dc062813b190a2aec237854306d60d240ff404783a61c8c026808b1e4e130c252843d07de0df4023833880a339cc017804d0afe0d8c034802d03a61c8c080816f062e01c447880c500a201de15f8c8080a301340288c430276312a038cc9f191632c42f58ac880d300bc01681d30e460134045810102de0c5c0118c8d18fe2af42f5836b19261294159843c807f321c15c8ca8805b01344348077016a01c4017802316ae323401681c5073a00fc313836b0e462af201fc3b9076e2f342b38c92805b00bc0118c8d16ae013463f802d0e4606c41ce80bf1926147c0a0835f007d00be05a8089010a01a4017809d11e2007c66e409d81120214080816f005e005403480c5093623c400f801b17c10226042810102de008c017801500d203146eb801b09363072034c0b5010a3c9c11e802f009a22cc00a8069011223c400684170122131423781208123006c16582b9003e2f92044c10102de074c0ae804d015e0cfc00d86250c52390436e8161059a0224343851f1be502260ec84a7040501a60268085011600bc4598023002a03140348417003602242a18dde8113008c1658543184501a60578353004601a46ec82cb043e307c70783cf08790216017807780460054016403981ea234c7f180c701160c9c2db8077010a0a4a017c04d004600e401783171e4e04040e9823d011237f46f0800d0116063458e857b0b6e02140488e19082e04dc0d1832919da09d4099809d0b521024303843501f902460268023036e39cc02881d48113029401c802f02020634062804d011602440448f27047a074c18b857b0b6e09d4042809d0b5210243038435062202ac0d181371be239746f540ab84ea03f2052c0390202063402680910112074c017857b0b6e23c42f08cf515a6095c20b836b05f102762bd851f0c1616a42d785b90b220aba048c04d0afe0d8c7398051011200e418b802f012223c466e4091809a15fc1b1803902020634044816f005e024415188f11fae33da048c13f165638bc67d84cd0bcd022601c8023005e040402683670112381c20b808b0b6e0634589836b02ee339c13a82f88113008c0178039001a0c5c6eb81b711aa3822042c3070d9901de2bd8139042500be0268039011600bc29085f307a6074c2a684b31ce6014e3a38607083900de29385f303a607a2017c039062e00e47d98037005e00e4080816f00a637a4062849b1855014e0448039006e3c9c11e804d00ee03143168881135615ec2db8e8119b6095c2d5844100a500be01c831700723ecc01b8089007201240428f27047a024452e8a591bd2388c0628417026e220401784c51a86186c67940918072013478e8089006e0214793824f01ce08f401180771bc60314237841700a63a0c374829709b6198409a8a850165021600b808500ee23c466d40859bd208cc06288d919e501de151800d01c500de01c831700723ecc0448039010a01dc002809d014a00dc04880cd183102460028b811456305443b8090814b001415f82cb0c1230e437986cf06d602942f4409d807202240428077000a02741b580ab082e030c2a1801719c902ae478801719bd0276002804d057e182431886f30d9e100c1b585e907620274052c4171eea3da204ece35087a022e227810080ef022c04e8b0f154601dc584409d801a0afc1658ab08117022c4788017159d022e00682bf10ee038c31a8b3115b60a5c37981d11fba22aa042c089007201342bf800d013a022c042800d06d602dc026857f043a029415f80aa814b0d8c61e408b809a15fc04580c115450276026857f001a005c04e80a50157087443b836319c1029600b800d009a15fc10f82bf10ee0d8c682409d813a23c4567409d857e0392045c29d057e0b2c055408981123ecc01c4089811200e418b802316220014702808b170237fa045c023162201342bf80231baa0014318840306c63802044c039062e00e47d98023007202240458ddf1606376420b807702ee303c00b8cd88117003401186350c621b8c201810103a605bc0fe81d9094e051c707408980720134011857f0112022c66c8017181e04041b1816f0296376a045c02316060dac026857f02020d8c0b78ddb10ae0edc1c54089807201342bf800d004618c42018089002e0d8c0744089801a0004322804d0c62100c2bf802302020d8c2b5816f0a7633a2030c3b90db21b8c30086ba80730134434803900c2008c0454061809a008c0648061013a032401c80a5009a008c5d0808902be3752064c039009a008c04e80c910d201c2064cba11c0a0b446ff409d813a145c038409d807201342bf836300462e84700839d0a2e008c6ea802d095e0472030c089007500e601c843f013a008c030803a813b02d404e4099849a026205ac5250d0e013204ec023007202747048ba3040a375a01cc023007200ec00680608073035c04e802301fe00e41ce80b502be14f46ed40b5804600b402d804c8073008c01c8b92811307141e9814d038a109c23d808912710276093804c812b10541a8408b807637f2038c0230075013606b804c80c30714030823d02b501a66ff8015162901860e28a47035101360268061004600cc01d4061812a01340198070809b01346f7804d1912022c02680610046) (q (ReplayFast.packedGroup 6 0x3c9c11e8457002e333a053cb8b001a0fec0078af9002e333c107846100d6029a068c05d1b5502c66cf8af7199a05dc6d1406f80de025e040803a80df016c107803b08de22cc6d4406b852e040c0828107024601ac11580d4807702c401d8dbd002a2bfc00380ea807702c406d8dcb00de373c04b8da701a200ec068806f1b9e15dc0768d6302822bfc1b584970da103b607780b11ac601bc6e780f3073a03b2079c0ef1ba6036c6e580b100ea31ea077c58b00de3b046e740b18162374c037849f1b9d02c6037890f01623ae46d940b1812e369c15180db00de373c02d83571b7a02c457f800706d618d479986cf03623ec42a983508163358c04b80b11b4d03b61528b8e81d702bc6e5806f1b9e025c6d38e7d007700ec6e940db80de06dc6e7406f9ac639f4037409983c6036a037c0991b9601bc025805a80df02646e5806f019e02bc6de821d001e2bfa04cc06f019e03ac66a801b001e36f404c8afe81d701bc069c017019d02661fd8fb102ed01be04b8da703c6374c04c8dcb01a6016c03780d1119501be04b8da7052e0a8c1538db31a46121c0f9897500dd034e0578dbd053a03460068c7a8133374c1fd809900b60eec7d88e628133374c04c8aff012e369c0198b8f0016043c3914099812e369c003847d034236ca04bc0d71ac501be14b82a301f236ca02dcd5d007300e45c6805b1b8900e66e2806f1b823ecc6e280271b5a2bec04b80071b6e006c01c809880df02bc6db806f0e4603aa037c06f01a2009c6d68dc7015e36dc0e18da1054602c4075406f80de034602d8b8c80df02bc6db8fb300dd016e024800b10d2368402d8dc101a200543918ff3004e36dc0d882eb047a36b478787bd052e0a8c52b81a31b8e33440a08ecf1b8605e406740d19b42025c6db8c7701a60342074c00f019d016e0578db701d2016c6e240eb81d2025c6e040e995f60dac00380e91b8a18d40db86d902260d6a04bcafb1aba31dc20b817719a237140758271012d03ae6d680e91b8a2bec6e383fb000e21a40968da081d335746e2806f80de3e2463b406f8db22bec0748dc10b6e15f41b5876906b6334421580e704ce01ba074c6d90afa2bec1b5835b08563cb4207841302b224b2069cdc5004e3572068c0af1b8200340c98dad002a2bec6e2801b013102c60c68f348133033c6d08c770c6a1bcc7b4846101323ccc43682970546370c0c48dc6813318d43798d5d082e100421581b1013218b433286311e36056c0ab81a3047a093c0c38b4f135602c405e8cd104ae034c09980d081cf16dc2d5830b083903960728db7077636ea072c3bd0772370a06fc09702fa09a40d240c9819200a4484809f90d205f41f4827302d1024e049826f0b0e027c164823a819f032406788b31819033e0678c0500620194603846f01be2cf452086df1d023da45e540df8192009c6008bcb00ca301c2378f690de61ad418b8f2703962ffa067c5230d0e0322066c1b114a9031e06380288193033c0648021185103260648c37019a302c00e8a5717c5033e60580cd80462fea064cbfb0046302c0098aaf018a0dac3688585036e16d461d83b7186101de0be8e8e80cb2f2c60580c9154202bc601836b00ee301400280cd17b6161473980010c8a215c128806480ef032455080af1806087403b40cd9ce60af4220858506c6036460540c9806224b4391818d0a6e197c60540c7812609bc30b82c91e15030e2bb80ee817f052405981ae816b002c5c840b382220c1415581be808303cc0d78041047100ae0158d60815701546ab407f804602e403f81b71ad901fe011807f1ae611bc05c80311ae215dc33883691d16005c65e40a59d12290a03fc07f0123008c14f407f80460244029807f04290276029809d00ff014c011803106fe159c0fc81c908462dfc0bf839d023e360c03f8e7e813b008c10a4091804605ec01187051ae102360118030811708a402e4089804635a2042c00b001a2d4a03cccbb00f2035c6664079997608d466a82bf1166335a03bcc09024e302a039ce670bdd01c62c2841080d336f41e98dbe80bb00b4029c023007f006c018402f86ae02bc0a8402d804600fc6ba802f1b06014c6c385810059014e0118d811b0e014c10a85d918ca105c1f28e5a80a7008c02e8d88805f008c01f802f1ae900fe034803f00463be40294069804600fc6be406582de013610880de807f013401f4053808e02e2026c581004601ca023c6350db215dc338865f06d205bc1ac900303f900fe01f80230062365452b8017199100fe01182008077238c31a863107621b8c35080790bed00be2c6802306c60852016c02304a20852011c02301020132011c02f005a00fc00a8023062e040464180c502de126c00d8bd0804700b40178023191e0134434803a807f008c017802d191e326405a8c83007604040b7818d018a2b041b5803f1942101c24d8c49002e2f4201fc02f005a32640118c8f016a00ec080818d15820dac062816f03a6320c026857f06c6328c0f085e704321a4404686d709460194354839908563cc41a8402d809a00b4793803f002a00bc0238317047a22cc06288f100a6007c6214053815e0afc0488cac80a30d8c28f858f03d1011e01f804d116600b40458023002a02bc18b802f18fe2af40628c91192e11bc10f88e102da324a01fc04d005a074c0458051007e) (ReplayFast.packedGroup 6 0x1dc0118b7f052a05ca012c525017e17040c7400d80aa05f432f81690d0e09941398b7d049e089452a400981260152000c001018600040458009001a049c015400d8002009c004c0010116030c01d400580660092000c0050012003401180d1000239cc15e8441036e038a006c009000a03440008e73057a11040db80d9015e361a002c009015e001400e80011ae900160578009000a0f54701400980120014006402980460212006c009039e008c01d812700510026004800d036e3852006c009001a0f5402a400d815e00b405e8db0801302bc0168009007602bc0168c73001a0a7404140098096145c2a880431ce602bc004801302fa013470540098026011400483b70add011628b85510a8a010a014c045000a145c0148da50a2e013c57b800706d6016424880ce809f00440004029800200a400880c480530004002804f0052019406985d508fa10ac030406580222bf2014c00500b602bc02c80cf00ca00a41a080b680cb00140678517008600340628c790e4606c40534059802e0002027c001000a02bc003836b0da2013c00b805880c328bc00f404f800a01fa014c05b00b2269a002c01d0003001402a8545000215840024001800a00a402a804b00c2004c0be8e73009e06dc28b80af00ca18a436e80010d96145c1ce820f1e6e1184585807106d60252032c04d1bdd0186027800500aa0184009817d0b0a0d8c28b80af009a2e72030c04f000a00a428b8013023e22a45468b9b043a2e5a027c6310d42001402a817d0072095c00280a100a900e6095872114a900a60028013015e00e428b8061172a00a402788a901762eca030c0290066013a02bc05f176500a60148517015e001402780390a8a2e52014c04f007202bc0148065018a0afc73e8bb280530194002801900c200a4062806700ae0324002405780d6001402780af018a189474b80571a7e033440a406b800a006405780c50c4a3a5c036806b1936015c5e7406d9642015c553406b800a013c00c802900d60334799406b815e0a8c03584610912238471283bb1855019e0578e1b184a2c7448284ed08fa068c70f848900d63262030c06100cb004c0024061824e145c0578de7018a1544027811f057e08ca027c0af0093019c10a40399ce6145c0578039009e01846088049015e145c6f08237073a01cc6f281271bcd018600c8004809f145c0278039800a00e402f8054807300140578d89015e24b40c0809f1c4d0096018849d008500160258039000a02bc0128d5b00c202bc15f8e7d1b7d018600280af0072003463a4039804600140578031001e06ac00280250052035401180af010d00960028517015e367c05785170111001601280390a2e001457b800f00c2003c06782b700b5018602d80ad019d00e6012851700d100960128023039d009601d805b000a00a42bf8127004a027406080e915f900962bf805b08920edc062800f00ca018419d81e30cb618dc229884b033e01f400f8297024612240824005800a049c003851700860094057836b0dfa10ac05a8e7d089e0132002c029000a008c01d40058076145c034809913fa27e4636825d000a26ac0638078805300a403680e50072330a072c02900da145c66e805500be39cc67d406d866e22a4036805501ca017c68340e58a2e338a036c3370076008c6644045804602e2014c51700520114670812719c50116014806d008a0afc0728e731a090396093811f1a0d00a6036829d005101b62b08045004608d4014803b024e0a74669405f82fa07aa022c0290a2e010c0938cc880530fec02f80af005200645ef4029842e02bc28b8cdb07f6078c01481b103361a8402f80af00262b443188005188d00a6057851719b60fec02f81e300da00a402280c507f218a41448cb681c7036401d40d1815e0342070c6f50429036e03b802301af00c400d8214806f00dc0708d1c813b0edc47082db113901de04e807700a90276434803a80b3039402c40918122027206ac8d900b9031e7c8805c8187006406340b58af6039a01cc023007102660368030811f0dac04783fc803f00ec00f80838102016a00fcd65003e2c047d98b91016a00546df80c305fe374200fc0c31ba200ec6b2809700b608746df808317223e7c00f4083812e016c0618dd1043a36fc04180d50132033a06ac09700b6030c6e8821d003636fa061c127007502f628f835f0075029e0f183b7063e0d841a1886c803f006c00a8b011b6a02bc6e6800718fa105c01880830c6213142308f1b01c6349400f806b19ad020e6d4801b01ae00c203fc08101b501ee6c180231b7101e6002825d135e035435288c7086604bc17a817104f901a6011807f1ad5017e03c802300bd015e0f183bb10da01cc3c8807a806b36f402b8dab1ab6020c18b8f2700b6367c63a823d082e187468e803505c236fa02bcf9f1ab500f67d980c4806b356c7398db9007a2e2c01981d300b636f463a8939073200d201ece730b86015c01e805a80af36e401b8c74807b36fc2968efb1b7900de1ce80359b7a105c01e80eb1b56029c0678d5b1b7e00d40e08fe30a0a108c16084dd171606c40de830d00ae02f47ed8af8806b36fc0758dab014e033c6ad83fb1b3e00dc6df837f1e4e04a40348035018636ea01bcd9f025214842f98dbb03d200dc76c859281d7009c6ad40a7882e029c0078af91ab6))) (q (q (ReplayFast.packedGroup 5 0x4601e8028801f00d4002c001000e001402a801100b639f46b280150136317c14c80751cc6003c2fc401580aa00aa008c00500aa025a007c6a10dc21bc40518062800b0044000805d000a03c40018031001e0f1c07d80471b290016005802f00060014000800700ba39f46cb82a3006221fc35281f080230044291805d05a60b5c0184011802205d400881271b1d00460188011001e2ada008c00701ae01740188e7d01ba014c0018a57002e332a005c193000f001c0058011002a00cc03b401580ee008c018807700462bcc292858101520102008c0070016004403b80230172000c00a800700ee008c00581e70023004403b802300623e6400e801b15d900760008077004600c42b38f7905ca07e400e80b315dd007603b8023012200c47bc8297097a000c00d8af508de39e400b8aca803701dc01180311ef2159c17281f90165004603b802300622ba42b38f7905ca00946be400b800e01dc0058003004600c425e80da801701dc0118031017207e401180b9200217a2003c011004600746388001005a004400d801d000e000c005802315ee0dac20b80b11e3a15ec2db83e904ea02042d485ab00b6181c21580a5003d0076006801b80360044011800b000e000c0168b0d00760dac00e87ab19c5006e00580c48023004401880ab000e000c0168d6700d2005c2e94011811602aa005c00b0046001c001802d00260044666818d007631c420b84bb1061002e0078030800f008401f8023007600fc011800b1712005457b8007005a006c067803700b6074c793805111663694527801e806f00fc01ac023012d002e01f8023001500b60008df5000235b4011800d1b45002e000807700de368a001c049006a000c0058ba100462e2c0228e7d00ad002e01a8023000600245c5400380020114001800b006e00b46ff817d007209a40d28e20805b00dc021802d01be3272021c02d00063232016c003005a0e7403a80431cfa3812021c009006d00b601680378002010c011805b1b720e7401b8c74805b000c02180091bf9000e01180031cfa007c01180030086016c01682d118e9000e1148013000500b60008e210016000402288b3057e388a001ce7d009a012c0018045005a0afc713402d805a0032026c001008637fc6fe8e7d1c0a0b44646404b962201140058b23057e22cc59240358002008c2a280351b7101160168de7000200b46f183e7000200b46f180231b3e010c6f0817d116604046f482b11729010e04080430342380c0168de71cfa017c7134043804636f201cc633007100ce007808c805b00b403b802301c200c2016c00100ee057403d8077004600b473e8d88805b) (ReplayFast.packedGroup 2 0x31431a86d90c621acc7088b2f195633fc77681c702fa040404780cb178d0066010800e802f001400780070026031401c40158032003a008ce55000d003e002800f0022008c01d8015002e39f4011801f057e001a00bc023004e31ca00ac02300b639f40008023003e2e0400a80271b5d005600380010259)) (q (ReplayFast.packedGroup 1 0x32000c0c904ae09dc00080070026031431886350d661bcc367801b14ae2b640a289b3136e33ac1b5828b080213141a882bf0022140200dc0070002) (ReplayFast.packedGroup 0 0xa003c00a80170032000c00480010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24750 : (runProg 6 (evenMask 217) (s24750,get4 s24750 0) p24750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 60] [63] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h74 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s24750 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4971,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1197,(R Z6398 u18 18),Z1197,Z1197⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7096,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3235,Z7701,Z3235,Z3235⟩⟩,⟨⟨(R u67 Z332 67),Z5266,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u32 Z1431 32),(R Z6707 u58 58),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2334,(R Z7229 u74 74),Z2334,Z2334⟩,Z3456⟩,⟨⟨(R Z668 u69 69),Z5834,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1600 96),Z6817,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2482 112),Z7382,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3759⟩,⟨⟨(R u116 Z1024 116),Z6166,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1873,(R Z6951 u18 18),Z1873,Z1873⟩,⟨(R u113 Z2928 113),(R Z7531 u18 18),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4777⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z5062,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u96 Z1242 96),Z6458,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2168,Z7124,Z2168,Z2168⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7779 u58 58),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z470,Z5463,Z470,Z470⟩,⟨Z1483,Z6735,Z1483,Z1483⟩,⟨(R u48 Z2359 48),(R Z7265 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3524⟩,⟨⟨(R Z723 u74 74),Z5986,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1642 32),Z6852,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7419,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3854⟩,⟨⟨Z1070,Z6244,Z1070,Z1070⟩,⟨(R Z1948 u54 54),Z6983,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u123 Z3026 123),Z7570,(R u123 Z3026 123),(R u123 Z3026 123)⟩,Z4827⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5107,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1313,Z6508,Z1313,Z1313⟩,⟨(R u123 Z2231 123),(R (R Z7174 u18 18) u74 74),(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3339⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5577,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1512,(R Z6756 u74 74),Z1512,Z1512⟩,⟨(R u48 Z2403 48),(R Z7311 u18 18),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3616⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6058,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u50 (R u34 Z1724 34) 50),Z6890,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u118 Z2775 118),(R Z7458 u58 58),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3877⟩,⟨⟨Z1126,Z6302,Z1126,Z1126⟩,⟨Z2004,Z7021,Z2004,Z2004⟩,⟨(R u116 Z3093 116),Z7605,(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4903⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5173,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u123 Z1390 123),Z6614,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨Z2295,(R (R Z7203 u18 18) u74 74),Z2295,Z2295⟩,Z3412⟩,⟨⟨(R Z617 u74 74),Z5701,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1535 32),(R Z6790 u58 58),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2462 48),Z7339,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3668⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6114 u18 18),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u67 Z1798 67),(R (R Z6914 u58 58) u74 74),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨Z2815,(R Z7497 u18 18),Z2815,Z2815⟩,Z4750⟩,⟨⟨Z1161,(R Z6358 u18 18),Z1161,Z1161⟩,⟨(R u48 Z2041 48),Z7060,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3152,Z7652,Z3152,Z3152⟩,Z4923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5001,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1203 32),Z6404,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2121,Z7103,Z2121,Z2121⟩,⟨Z3252,Z7708,Z3252,Z3252⟩⟩,⟨⟨Z346,Z5280,Z346,Z346⟩,⟨(R u96 Z1445 96),Z6716,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2340,(R (R Z7235 u58 58) u74 74),Z2340,Z2340⟩,Z3498⟩,⟨⟨Z676,Z5870,Z676,Z676⟩,⟨(R u96 Z1604 96),Z6822,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2487 112),(R Z7398 u18 18),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3763⟩,⟨⟨Z1029,(R Z6186 u74 74),Z1029,Z1029⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6959,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2936 113),(R Z7538 u18 18),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4782⟩⟩,⟨⟨⟨Z159,Z5067,Z159,Z159⟩,⟨Z1254,Z6466,Z1254,Z1254⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z7142 u58 58),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3321,(R Z7800 u58 58),Z3321,Z3321⟩⟩,⟨⟨Z478,Z5499,Z478,Z478⟩,⟨Z1489,Z6740,Z1489,Z1489⟩,⟨(R u48 Z2364 48),(R Z7274 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3531⟩,⟨⟨Z739,Z6014,Z739,Z739⟩,⟨(R u96 Z1646 96),(R Z6860 u58 58),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2719 113),Z7425,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3861⟩,⟨⟨(R Z1090 u81 81),Z6257,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u118 Z1960 118),(R Z6989 u58 58),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u123 (R Z3047 u115 115) 123),Z7577,(R u123 (R Z3047 u115 115) 123),(R u123 (R Z3047 u115 115) 123)⟩,Z4854⟩⟩,⟨⟨⟨Z247,Z5137,Z247,Z247⟩,⟨Z1338,Z6530,Z1338,Z1338⟩,⟨(R u48 Z2243 48),(R Z7180 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3357⟩,⟨⟨Z548,Z5583,Z548,Z548⟩,⟨Z1516,(R Z6763 u74 74),Z1516,Z1516⟩,⟨(R u48 Z2410 48),(R (R Z7317 u18 18) u58 58),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3620⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6074,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u50 (R u34 Z1729 34) 50),(R Z6898 u58 58),(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z7465 u58 58),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z3882⟩,⟨⟨(R u118 Z1131 118),Z6322,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2016,(R (R Z7039 u18 18) u74 74),Z2016,Z2016⟩,⟨Z3115,Z7614,Z3115,Z3115⟩,Z4907⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5186,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1397,Z6626,Z1397,Z1397⟩,⟨Z2305,(R (R Z7208 u18 18) u74 74),Z2305,Z2305⟩,Z3422⟩,⟨⟨Z628,Z5720,Z628,Z628⟩,⟨(R u96 Z1549 96),(R Z6795 u18 18),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2469 48),Z7349,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3697⟩,⟨⟨(R u67 Z968 67),Z6122,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1818,Z6920,Z1818,Z1818⟩,⟨(R Z2835 u115 115),(R Z7503 u18 18),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z4757⟩,⟨⟨Z1175,(R Z6367 u18 18),Z1175,Z1175⟩,⟨(R u48 Z2050 48),Z7069,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3157,Z7659,Z3157,Z3157⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z5005,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u32 Z1219 32),Z6418,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2134 u73 73) u97 97),Z7109,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3264,(R Z7715 u58 58),Z3264,Z3264⟩⟩,⟨⟨Z377,Z5305,Z377,Z377⟩,⟨(R u96 Z1452 96),Z6722,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2344,(R Z7241 u74 74),Z2344,Z2344⟩,Z3505⟩,⟨⟨Z695,Z5954,Z695,Z695⟩,⟨(R u96 Z1608 96),Z6830,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u116 Z2672 116),(R Z7403 u18 18),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3823⟩,⟨⟨Z1036,(R Z6206 u74 74),Z1036,Z1036⟩,⟨(R (R Z1919 u69 69) u97 97),Z6970,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2985,(R Z7545 u18 18),Z2985,Z2985⟩,Z4803⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5071,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6481 u58 58),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2204,(R Z7149 u58 58),Z2204,Z2204⟩,⟨Z3325,(R Z7816 u58 58),Z3325,Z3325⟩⟩,⟨⟨(R Z483 u9 9),Z5547,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1500,Z6747,Z1500,Z1500⟩,⟨(R u112 Z2378 112),(R Z7289 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3559⟩,⟨⟨Z761,Z6030,Z761,Z761⟩,⟨(R u96 Z1651 96),Z6868,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2726 113),Z7433,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3868⟩,⟨⟨Z1095,Z6280,Z1095,Z1095⟩,⟨Z1977,(R Z7006 u58 58),Z1977,Z1977⟩,⟨(R (R Z3075 u58 58) u59 59),Z7584,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩,Z4860⟩⟩,⟨⟨⟨Z267,Z5144,Z267,Z267⟩,⟨(R Z1354 u74 74),Z6574,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u112 Z2269 112),(R (R Z7188 u18 18) u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3380⟩,⟨⟨(R Z561 u73 73),Z5610,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1521 32),Z6770,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2431 112),Z7324,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3644⟩,⟨⟨Z920,(R Z6090 u58 58),Z920,Z920⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z6903 u18 18) u74 74),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨Z2787,(R Z7483 u58 58),Z2787,Z2787⟩,Z4734⟩,⟨⟨(R u118 Z1139 118),(R Z6340 u58 58),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2024,(R Z7045 u74 74),Z2024,Z2024⟩,⟨(R (R Z3131 u53 53) u57 57),Z7629,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4913⟩⟩,⟨⟨⟨Z309,Z5225,Z309,Z309⟩,⟨(R u123 Z1402 123),(R Z6642 u58 58),(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2313,(R Z7215 u74 74),Z2313,Z2313⟩,Z3437⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5744,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),(R Z6802 u18 18),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2474 112),(R Z7367 u58 58),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3704⟩,⟨⟨Z995,Z6134,Z995,Z995⟩,⟨(R u34 Z1833 34),(R Z6929 u58 58),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2840,(R (R Z7509 u18 18) u58 58),Z2840,Z2840⟩,Z4767⟩,⟨⟨Z1186,(R Z6385 u18 18),Z1186,Z1186⟩,⟨(R u112 Z2070 112),(R Z7084 u18 18),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3184 u54 54) u58 58),Z7666,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩,Z4936⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5024,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u96 Z1235 96),Z6449,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u34 Z2151 34),Z7117,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7769,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z391,Z5375,Z391,Z391⟩,⟨Z1475,(R Z6728 u58 58),Z1475,Z1475⟩,⟨(R u48 Z2349 48),(R Z7257 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3515⟩,⟨⟨(R Z718 u74 74),(R Z5974 u18 18),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1634 32),(R Z6836 u58 58),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7410 u18 18),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3828⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z6229 u74 74),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1924,Z6975,Z1924,Z1924⟩,⟨(R Z2994 u114 114),(R (R Z7561 u18 18) u58 58),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4817⟩⟩,⟨⟨⟨(R u67 Z173 67),Z5097,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R (R Z1305 u73 73) u81 81),Z6490,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u123 Z2218 123),Z7157,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z3331,(R Z7850 u58 58),Z3331,Z3331⟩⟩,⟨⟨Z519,Z5564,Z519,Z519⟩,⟨Z1506,(R Z6751 u74 74),Z1506,Z1506⟩,⟨(R u112 Z2388 112),Z7299,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3596⟩,⟨⟨Z773,(R Z6048 u18 18),Z773,Z773⟩,⟨(R u96 Z1655 96),(R Z6884 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u118 Z2768 118),(R Z7441 u58 58),(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3872⟩,⟨⟨(R Z1119 u54 54),(R Z6293 u18 18),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1990,(R Z7013 u58 58),Z1990,Z1990⟩,⟨(R u123 Z3081 123),Z7598,(R u123 Z3081 123),(R u123 Z3081 123)⟩,Z4884⟩⟩,⟨⟨⟨Z287,Z5148,Z287,Z287⟩,⟨Z1362,Z6597,Z1362,Z1362⟩,⟨(R u112 Z2279 112),(R Z7194 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3388⟩,⟨⟨Z588,Z5671,Z588,Z588⟩,⟨(R u32 Z1531 32),(R Z6776 u58 58),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2435 112),Z7332,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3651⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6102 u74 74),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6908 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2807,(R Z7490 u18 18),Z2807,Z2807⟩,Z4740⟩,⟨⟨Z1148,(R Z6352 u18 18),Z1148,Z1148⟩,⟨(R u48 Z2032 48),(R Z7054 u18 18),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3146,Z7636,Z3146,Z3146⟩,Z4919⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5259,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1407,(R Z6692 u58 58),Z1407,Z1407⟩,⟨Z2319,(R Z7223 u74 74),Z2319,Z2319⟩,Z3447⟩,⟨⟨Z654,Z5764,Z654,Z654⟩,⟨(R u32 Z1577 32),Z6809,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2478 112),(R Z7374 u58 58),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3719⟩,⟨⟨Z1017,Z6154,Z1017,Z1017⟩,⟨(R u116 Z1863 116),(R Z6943 u58 58),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u118 (R u116 Z2879 116) 118),(R Z7515 u18 18),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩,Z4773⟩,⟨⟨Z1190,(R (R Z6389 u18 18) u58 58),Z1190,Z1190⟩,⟨(R u112 Z2076 112),(R Z7091 u18 18),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u118 Z3202 118),(R Z7682 u58 58),(R u118 Z3202 118),(R u118 Z3202 118)⟩,Z4960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4973,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1198,(R Z6400 u18 18),Z1198,Z1198⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7098,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3236 u59 59),(R Z7702 u58 58),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R u67 Z333 67),Z5267,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u32 Z1432 32),(R Z6708 u58 58),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2336,(R Z7230 u74 74),Z2336,Z2336⟩,Z3460⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5859,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1601 96),Z6818,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2483 112),(R Z7392 u58 58),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3760⟩,⟨⟨(R u116 Z1025 116),(R Z6174 u74 74),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6952 u18 18),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u123 (R u113 Z2930 113) 123),(R Z7532 u18 18),(R u123 (R u113 Z2930 113) 123),(R u123 (R u113 Z2930 113) 123)⟩,Z4778⟩⟩,⟨⟨⟨(R u67 Z139 67),Z5063,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R u96 Z1244 96),Z6461,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2183 u98 98),Z7127,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3317,Z7781,Z3317,Z3317⟩⟩,⟨⟨Z471,Z5464,Z471,Z471⟩,⟨Z1484,Z6736,Z1484,Z1484⟩,⟨(R u48 Z2360 48),(R Z7268 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3525⟩,⟨⟨Z724,Z5994,Z724,Z724⟩,⟨(R u96 Z1643 96),(R Z6853 u58 58),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7420 u58 58),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3858⟩,⟨⟨Z1072,Z6245,Z1072,Z1072⟩,⟨Z1954,Z6984,Z1954,Z1954⟩,⟨(R u123 Z3035 123),Z7571,(R u123 Z3035 123),(R u123 Z3035 123)⟩,Z4833⟩⟩,⟨⟨⟨Z185,Z5110,Z185,Z185⟩,⟨(R (R Z1333 u18 18) u58 58),Z6520,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R u123 Z2234 123),(R Z7176 u74 74),(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3341⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5579,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1513,(R Z6757 u74 74),Z1513,Z1513⟩,⟨(R u48 Z2404 48),(R Z7312 u18 18),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3617⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6066,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u34 Z1725 34),Z6892,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u118 Z2776 118),Z7460,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3878⟩,⟨⟨Z1127,Z6306,Z1127,Z1127⟩,⟨Z2009,(R Z7031 u58 58),Z2009,Z2009⟩,⟨Z3105,Z7608,Z3105,Z3105⟩,Z4904⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5183,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1394,Z6616,Z1394,Z1394⟩,⟨Z2300,(R (R Z7204 u18 18) u74 74),Z2300,Z2300⟩,Z3413⟩,⟨⟨Z618,Z5704,Z618,Z618⟩,⟨(R u96 Z1546 96),Z6792,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2464 48),(R Z7340 u58 58),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3670⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6118,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u67 Z1800 67),(R Z6916 u74 74),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨Z2816,(R (R Z7498 u18 18) u58 58),Z2816,Z2816⟩,Z4751⟩,⟨⟨Z1164,(R Z6359 u18 18),Z1164,Z1164⟩,⟨(R u48 Z2044 48),(R Z7065 u58 58),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3153,Z7653,Z3153,Z3153⟩,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z5002,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u32 Z1212 32),Z6406,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2130 u97 97),(R Z7104 u58 58),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u123 Z3255 123),(R Z7709 u58 58),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨(R Z350 u69 69),Z5287,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1446 96),(R Z6717 u18 18),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2341,(R Z7237 u74 74),Z2341,Z2341⟩,Z3500⟩,⟨⟨Z678,Z5871,Z678,Z678⟩,⟨(R u96 Z1605 96),Z6825,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2515 113),(R Z7399 u18 18),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3764⟩,⟨⟨(R u116 Z1030 116),(R Z6190 u74 74),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1899,Z6962,Z1899,Z1899⟩,⟨(R u113 Z2937 113),(R Z7539 u18 18),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4788⟩⟩,⟨⟨⟨Z160,Z5068,Z160,Z160⟩,⟨Z1255,Z6467,Z1255,Z1255⟩,⟨Z2189,Z7144,Z2189,Z2189⟩,⟨Z3322,Z7802,Z3322,Z3322⟩⟩,⟨⟨(R Z480 u9 9),Z5501,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1497,Z6741,Z1497,Z1497⟩,⟨(R u112 Z2375 112),(R (R Z7275 u58 58) u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3553⟩,⟨⟨Z740,(R Z6018 u58 58),Z740,Z740⟩,⟨(R u96 Z1647 96),Z6862,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2720 113),Z7426,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3862⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z6260,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u118 Z1966 118),Z6991,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u123 (R Z3049 u115 115) 123),Z7579,(R u123 (R Z3049 u115 115) 123),(R u123 (R Z3049 u115 115) 123)⟩,Z4857⟩⟩,⟨⟨⟨Z261,Z5139,Z261,Z261⟩,⟨Z1342,Z6569,Z1342,Z1342⟩,⟨(R u48 Z2247 48),(R Z7184 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3359⟩,⟨⟨(R u67 Z555 67),Z5597,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1517,(R Z6765 u18 18),Z1517,Z1517⟩,⟨(R u48 Z2411 48),(R Z7319 u18 18),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3632⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6075,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u34 Z1730 34),Z6900,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7467,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z3883⟩,⟨⟨Z1133,Z6324,Z1133,Z1133⟩,⟨Z2019,(R Z7040 u74 74),Z2019,Z2019⟩,⟨Z3121,(R Z7615 u58 58),Z3121,Z3121⟩,Z4910⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5189,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1398,Z6627,Z1398,Z1398⟩,⟨Z2309,(R (R Z7211 u18 18) u74 74),Z2309,Z2309⟩,Z3424⟩,⟨⟨Z634,Z5723,Z634,Z634⟩,⟨(R u96 Z1556 96),(R Z6797 u18 18),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2471 48),(R Z7350 u58 58),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3699⟩,⟨⟨(R u67 Z979 67),Z6124,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u34 Z1822 34),Z6924,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R Z2836 u115 115),(R Z7504 u18 18),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z4758⟩,⟨⟨Z1177,(R Z6368 u18 18),Z1177,Z1177⟩,⟨(R u112 Z2058 112),(R Z7079 u58 58),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3158,Z7660,Z3158,Z3158⟩,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z5006,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u32 Z1221 32),Z6434,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2135 u73 73) u97 97),Z7110,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7717,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z380,Z5306,Z380,Z380⟩,⟨(R u96 Z1458 96),Z6723,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2345,(R Z7244 u74 74),Z2345,Z2345⟩,Z3506⟩,⟨⟨Z697,Z5958,Z697,Z697⟩,⟨Z1624,Z6831,Z1624,Z1624⟩,⟨(R u116 Z2674 116),(R Z7404 u18 18),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3824⟩,⟨⟨Z1042,(R Z6218 u74 74),Z1042,Z1042⟩,⟨(R (R Z1920 u69 69) u97 97),Z6971,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2988,(R Z7548 u18 18),Z2988,Z2988⟩,Z4805⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5072,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1281,(R Z6482 u58 58),Z1281,Z1281⟩,⟨Z2207,Z7151,Z2207,Z2207⟩,⟨Z3326,(R Z7827 u58 58),Z3326,Z3326⟩⟩,⟨⟨(R Z484 u9 9),Z5550,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1503,(R Z6748 u74 74),Z1503,Z1503⟩,⟨(R u112 Z2385 112),(R (R Z7291 u58 58) u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3560⟩,⟨⟨Z762,(R Z6034 u74 74),Z762,Z762⟩,⟨(R u96 Z1652 96),(R Z6878 u58 58),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u118 Z2762 118),Z7435,(R u118 Z2762 118),(R u118 Z2762 118)⟩,Z3869⟩,⟨⟨Z1098,(R Z6281 u58 58),Z1098,Z1098⟩,⟨Z1978,Z7008,Z1978,Z1978⟩,⟨(R (R Z3077 u52 52) u59 59),(R Z7585 u58 58),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩,Z4861⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5145,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1356 u74 74),Z6586,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u112 Z2273 112),(R Z7189 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3384⟩,⟨⟨Z565,Z5646,Z565,Z565⟩,⟨(R u32 Z1522 32),Z6771,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2432 112),Z7328,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3645⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z6092 u58 58),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1765,(R Z6904 u74 74),Z1765,Z1765⟩,⟨Z2795,Z7485,Z2795,Z2795⟩,Z4735⟩,⟨⟨(R u118 Z1140 118),Z6346,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2025,(R Z7049 u74 74),Z2025,Z2025⟩,⟨Z3135,(R Z7631 u58 58),Z3135,Z3135⟩,Z4915⟩⟩,⟨⟨⟨Z310,Z5227,Z310,Z310⟩,⟨(R u123 Z1404 123),(R Z6644 u58 58),(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2314,(R Z7216 u74 74),Z2314,Z2314⟩,Z3441⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5745,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),(R (R Z6803 u18 18) u58 58),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2475 112),Z7369,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3706⟩,⟨⟨Z997,Z6138,Z997,Z997⟩,⟨(R u116 Z1850 116),Z6931,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2865 u52 52),(R Z7511 u18 18),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4768⟩,⟨⟨Z1187,(R Z6386 u18 18),Z1187,Z1187⟩,⟨(R u112 Z2071 112),(R Z7086 u18 18),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u118 Z3189 118),Z7669,(R u118 Z3189 118),(R u118 Z3189 118)⟩,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z5050,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u96 Z1236 96),Z6450,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u34 Z2154 34),Z7119,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7772,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z403,Z5422,Z403,Z403⟩,⟨Z1476,Z6730,Z1476,Z1476⟩,⟨(R u48 Z2350 48),(R Z7261 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3519⟩,⟨⟨(R Z719 u74 74),Z5978,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1636 32),Z6838,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7411,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3829⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z6230 u74 74),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u34 Z1925 34),Z6978,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R Z2996 u114 114),(R Z7563 u18 18),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4818⟩⟩,⟨⟨⟨(R u67 Z174 67),Z5100,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R (R Z1306 u73 73) u81 81),Z6498,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u123 Z2227 123),(R Z7167 u58 58),(R u123 Z2227 123),(R u123 Z2227 123)⟩,Z3333⟩,⟨⟨Z522,Z5565,Z522,Z522⟩,⟨Z1509,(R Z6752 u74 74),Z1509,Z1509⟩,⟨(R u112 Z2389 112),(R Z7307 u18 18),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3613⟩,⟨⟨Z774,Z6050,Z774,Z774⟩,⟨(R u96 Z1656 96),(R Z6887 u18 18),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u118 Z2769 118),Z7443,(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3874⟩,⟨⟨(R (R Z1121 u18 18) u54 54),(R Z6294 u18 18),(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1993,Z7015,Z1993,Z1993⟩,⟨(R u123 Z3082 123),Z7601,(R u123 Z3082 123),(R u123 Z3082 123)⟩,Z4896⟩⟩,⟨⟨⟨Z288,Z5150,Z288,Z288⟩,⟨Z1371,Z6598,Z1371,Z1371⟩,⟨(R u112 Z2280 112),(R (R Z7199 u58 58) u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3390⟩,⟨⟨(R Z613 u74 74),Z5679,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1532 32),Z6778,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2436 112),Z7334,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3663⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6108,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6909 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7492 u18 18),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z4742⟩,⟨⟨Z1149,(R Z6353 u18 18),Z1149,Z1149⟩,⟨(R u48 Z2035 48),Z7055,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3147,Z7639,Z3147,Z3147⟩,Z4920⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5263,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1414 32),Z6700,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2327,(R (R Z7224 u58 58) u74 74),Z2327,Z2327⟩,Z3449⟩,⟨⟨Z660,Z5767,Z660,Z660⟩,⟨(R u32 Z1580 32),Z6810,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2479 112),Z7376,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3735⟩,⟨⟨Z1018,Z6156,Z1018,Z1018⟩,⟨(R u116 Z1864 116),Z6945,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u123 (R u113 Z2921 113) 123),(R Z7518 u18 18),(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩,Z4774⟩,⟨⟨Z1194,(R (R Z6390 u18 18) u58 58),Z1194,Z1194⟩,⟨Z2083,(R (R Z7092 u18 18) u58 58),Z2083,Z2083⟩,⟨Z3207,(R Z7686 u58 58),Z3207,Z3207⟩,Z4961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4974,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1199,Z6401,Z1199,Z1199⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7099,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u123 Z3248 123),Z7704,(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩,⟨⟨Z334,Z5269,Z334,Z334⟩,⟨(R u96 Z1440 96),Z6713,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2338,(R Z7231 u74 74),Z2338,Z2338⟩,Z3465⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5864,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1602 96),Z6820,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2484 112),Z7394,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3761⟩,⟨⟨Z1027,(R (R Z6178 u18 18) u74 74),Z1027,Z1027⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6956 u18 18) u58 58),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u123 (R u113 Z2933 113) 123),(R Z7535 u18 18),(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩,Z4779⟩⟩,⟨⟨⟨Z141,Z5064,Z141,Z141⟩,⟨(R u96 Z1245 96),Z6462,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2184 u74 74) u98 98),Z7137,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3319,Z7793,Z3319,Z3319⟩⟩,⟨⟨Z472,Z5466,Z472,Z472⟩,⟨Z1485,Z6737,Z1485,Z1485⟩,⟨(R u48 Z2362 48),(R (R Z7269 u58 58) u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3528⟩,⟨⟨Z735,Z5998,Z735,Z735⟩,⟨(R u96 Z1644 96),Z6855,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7422,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z3859⟩,⟨⟨Z1077,Z6246,Z1077,Z1077⟩,⟨(R u118 Z1958 118),Z6985,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u123 Z3044 123),Z7574,(R u123 Z3044 123),(R u123 Z3044 123)⟩,Z4848⟩⟩,⟨⟨⟨Z187,Z5116,Z187,Z187⟩,⟨Z1335,(R Z6522 u58 58),Z1335,Z1335⟩,⟨(R u123 Z2235 123),(R Z7177 u74 74),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3351⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5580,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1514,(R Z6760 u74 74),Z1514,Z1514⟩,⟨(R u48 Z2405 48),(R Z7313 u18 18),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3618⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6070,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u50 (R u34 Z1726 34) 50),Z6893,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u118 Z2780 118),Z7461,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3880⟩,⟨⟨(R u118 Z1128 118),Z6314,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2014,Z7033,Z2014,Z2014⟩,⟨Z3108,(R Z7609 u58 58),Z3108,Z3108⟩,Z4905⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5184,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u123 Z1395 123),(R Z6617 u58 58),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2301,(R (R Z7206 u18 18) u74 74),Z2301,Z2301⟩,Z3417⟩,⟨⟨Z621,Z5706,Z621,Z621⟩,⟨(R u96 Z1547 96),(R Z6793 u18 18),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2465 48),Z7342,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3672⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6120,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u67 Z1809 67),(R Z6918 u18 18),(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨Z2822,(R Z7500 u18 18),Z2822,Z2822⟩,Z4752⟩,⟨⟨Z1165,(R Z6365 u18 18),Z1165,Z1165⟩,⟨(R u48 Z2045 48),Z7067,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3155,Z7656,Z3155,Z3155⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z5003,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u32 Z1215 32),Z6413,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7106,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u123 Z3256 123),Z7711,(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨Z353,Z5303,Z353,Z353⟩,⟨(R u96 Z1450 96),Z6719,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2342,(R Z7239 u74 74),Z2342,Z2342⟩,Z3501⟩,⟨⟨Z680,Z5883,Z680,Z680⟩,⟨(R u96 Z1606 96),(R Z6826 u58 58),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R Z7400 u18 18),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3820⟩,⟨⟨(R u116 Z1031 116),(R Z6198 u74 74),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1905,Z6963,Z1905,Z1905⟩,⟨(R u113 Z2939 113),(R Z7542 u18 18),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4794⟩⟩,⟨⟨⟨Z161,Z5069,Z161,Z161⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6478,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2191,Z7145,Z2191,Z2191⟩,⟨Z3323,(R Z7812 u58 58),Z3323,Z3323⟩⟩,⟨⟨(R Z481 u9 9),Z5502,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1498,Z6744,Z1498,Z1498⟩,⟨(R u112 Z2376 112),(R Z7277 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3555⟩,⟨⟨Z747,(R Z6020 u58 58),Z747,Z747⟩,⟨(R u96 Z1649 96),Z6865,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2724 113),Z7427,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3863⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z6262,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u118 Z1970 118),Z7001,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u123 (R Z3050 u115 115) 123),Z7580,(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩,Z4858⟩⟩,⟨⟨⟨Z262,Z5141,Z262,Z262⟩,⟨Z1348,Z6570,Z1348,Z1348⟩,⟨(R u48 Z2254 48),(R (R Z7185 u58 58) u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3372⟩,⟨⟨Z557,Z5601,Z557,Z557⟩,⟨Z1518,Z6766,Z1518,Z1518⟩,⟨(R u112 Z2429 112),Z7320,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3639⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6076,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u50 (R u34 Z1731 34) 50),(R Z6901 u74 74),(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z7471 u58 58),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z3886⟩,⟨⟨(R u118 Z1134 118),Z6334,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2020,(R Z7042 u74 74),Z2020,Z2020⟩,⟨(R (R Z3127 u53 53) u57 57),Z7617,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z4911⟩⟩,⟨⟨⟨Z300,Z5211,Z300,Z300⟩,⟨(R u123 Z1399 123),Z6640,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨Z2311,(R (R (R Z7212 u18 18) u58 58) u74 74),Z2311,Z2311⟩,Z3427⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5733,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),(R Z6798 u18 18),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2472 112),Z7362,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3701⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6126,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1825,Z6925,Z1825,Z1825⟩,⟨(R Z2838 u115 115),(R Z7505 u18 18),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4760⟩,⟨⟨Z1178,(R Z6370 u18 18),Z1178,Z1178⟩,⟨(R u112 Z2065 112),(R Z7082 u18 18),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3179 u54 54) u58 58),Z7663,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩,Z4934⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z5007,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u96 Z1229 96),Z6436,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,Z7111,Z2136,Z2136⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7727 u58 58),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z382,Z5309,Z382,Z382⟩,⟨Z1463,Z6724,Z1463,Z1463⟩,⟨Z2346,(R (R Z7245 u58 58) u74 74),Z2346,Z2346⟩,Z3510⟩,⟨⟨Z705,Z5960,Z705,Z705⟩,⟨(R u32 Z1630 32),Z6832,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7407 u18 18),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3825⟩,⟨⟨Z1044,(R (R Z6222 u58 58) u74 74),Z1044,Z1044⟩,⟨(R (R Z1922 u69 69) u97 97),Z6973,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2991,(R (R Z7549 u18 18) u58 58),Z2991,Z2991⟩,Z4812⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5091,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R (R Z1301 u73 73) u81 81),(R Z6484 u58 58),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z2212 u59 59),Z7154,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3327,Z7829,Z3327,Z3327⟩⟩,⟨⟨Z512,Z5559,Z512,Z512⟩,⟨Z1504,(R Z6749 u74 74),Z1504,Z1504⟩,⟨(R u112 Z2386 112),(R Z7293 u18 18),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3561⟩,⟨⟨Z764,Z6042,Z764,Z764⟩,⟨(R u96 Z1653 96),Z6880,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u118 Z2763 118),Z7436,(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3870⟩,⟨⟨Z1103,(R Z6282 u58 58),Z1103,Z1103⟩,⟨Z1988,Z7009,Z1988,Z1988⟩,⟨(R (R Z3078 u52 52) u58 58),Z7587,(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩,Z4868⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5146,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1359 u74 74),Z6588,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2274 112),(R Z7190 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3385⟩,⟨⟨Z567,Z5649,Z567,Z567⟩,⟨(R u32 Z1523 32),Z6772,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2433 112),(R Z7329 u58 58),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3647⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6098,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1770,(R Z6905 u74 74),Z1770,Z1770⟩,⟨Z2796,(R Z7487 u58 58),Z2796,Z2796⟩,Z4736⟩,⟨⟨(R u118 Z1141 118),(R Z6349 u18 18),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2027,(R (R Z7050 u58 58) u74 74),Z2027,Z2027⟩,⟨Z3141,Z7634,Z3141,Z3141⟩,Z4916⟩⟩,⟨⟨⟨Z320,Z5230,Z320,Z320⟩,⟨(R u123 Z1405 123),Z6649,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2315,(R Z7218 u74 74),Z2315,Z2315⟩,Z3445⟩,⟨⟨Z647,Z5746,Z647,Z647⟩,⟨(R u32 Z1575 32),(R Z6805 u18 18),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2476 112),Z7370,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3710⟩,⟨⟨(R Z1010 u18 18),Z6140,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u116 Z1852 116),Z6934,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z7513 u18 18),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z4769⟩,⟨⟨Z1188,(R Z6387 u18 18),Z1188,Z1188⟩,⟨(R u112 Z2073 112),(R Z7087 u18 18),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3191,(R Z7670 u58 58),Z3191,Z3191⟩,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5053,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u96 Z1238 96),Z6451,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2159 u58 58),Z7120,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7773 u58 58),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z404,Z5453,Z404,Z404⟩,⟨Z1477,(R Z6731 u74 74),Z1477,Z1477⟩,⟨(R u48 Z2351 48),(R (R Z7262 u58 58) u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3521⟩,⟨⟨(R Z720 u74 74),Z5981,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1637 32),Z6848,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7414,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3830⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6231 u74 74),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u34 Z1931 34),(R Z6979 u58 58),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R Z2997 u114 114),(R (R Z7565 u18 18) u58 58),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4821⟩⟩,⟨⟨⟨(R u67 Z175 67),Z5101,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1307,Z6502,Z1307,Z1307⟩,⟨Z2228,Z7169,Z2228,Z2228⟩,Z3335⟩,⟨⟨Z531,Z5568,Z531,Z531⟩,⟨Z1510,(R Z6753 u74 74),Z1510,Z1510⟩,⟨(R u112 Z2390 112),(R Z7308 u18 18),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3614⟩,⟨⟨Z775,Z6053,Z775,Z775⟩,⟨(R u96 Z1657 96),Z6888,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u118 Z2770 118),Z7453,(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3875⟩,⟨⟨Z1122,Z6298,Z1122,Z1122⟩,⟨Z1996,Z7018,Z1996,Z1996⟩,⟨(R u123 (R u116 Z3086 116) 123),(R Z7602 u58 58),(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩,Z4897⟩⟩,⟨⟨⟨Z289,Z5157,Z289,Z289⟩,⟨Z1374,Z6599,Z1374,Z1374⟩,⟨(R u112 Z2281 112),(R Z7201 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3392⟩,⟨⟨(R Z614 u74 74),Z5686,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1533 32),(R Z6779 u18 18),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2437 112),Z7335,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3665⟩,⟨⟨Z936,Z6110,Z936,Z936⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6910 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7493 u18 18),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4743⟩,⟨⟨Z1159,(R Z6354 u18 18),Z1159,Z1159⟩,⟨(R u48 Z2038 48),Z7056,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3150,(R Z7640 u58 58),Z3150,Z3150⟩,Z4921⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5264,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1424 32),(R Z6705 u58 58),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2328,(R Z7226 u74 74),Z2328,Z2328⟩,Z3451⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5785,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1582 32),Z6814,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2480 112),Z7379,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3756⟩,⟨⟨(R u116 Z1019 116),(R Z6158 u58 58),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1866 u98 98),(R Z6947 u18 18),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2924 113),(R (R Z7519 u18 18) u58 58),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4775⟩,⟨⟨Z1195,(R (R Z6391 u18 18) u58 58),Z1195,Z1195⟩,⟨Z2084,(R Z7094 u18 18),Z2084,Z2084⟩,⟨Z3211,Z7697,Z3211,Z3211⟩,Z4969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4978,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1200,Z6402,Z1200,Z1200⟩,⟨Z2110,Z7100,Z2110,Z2110⟩,⟨(R u123 Z3250 123),Z7705,(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩,⟨⟨(R u67 Z344 67),Z5277,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u96 Z1444 96),(R Z6714 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2339,(R Z7234 u74 74),Z2339,Z2339⟩,Z3467⟩,⟨⟨Z671,Z5868,Z671,Z671⟩,⟨(R u96 Z1603 96),Z6821,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2485 112),(R Z7396 u58 58),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3762⟩,⟨⟨(R u116 Z1028 116),(R Z6185 u74 74),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6958 u18 18),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u123 (R u113 Z2934 113) 123),(R (R Z7536 u18 18) u58 58),(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩,Z4781⟩⟩,⟨⟨⟨Z158,Z5065,Z158,Z158⟩,⟨(R u96 Z1247 96),Z6465,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2185 u74 74),Z7141,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3320,(R Z7795 u58 58),Z3320,Z3320⟩⟩,⟨⟨Z475,Z5473,Z475,Z475⟩,⟨Z1486,Z6739,Z1486,Z1486⟩,⟨(R u48 Z2363 48),(R Z7271 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3530⟩,⟨⟨Z737,Z6002,Z737,Z737⟩,⟨(R u96 Z1645 96),Z6856,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2718 113),Z7423,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3860⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6248,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1959,Z6988,Z1959,Z1959⟩,⟨(R u123 (R Z3046 u115 115) 123),(R Z7575 u58 58),(R u123 (R Z3046 u115 115) 123),(R u123 (R Z3046 u115 115) 123)⟩,Z4852⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5122,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1337,(R Z6524 u58 58),Z1337,Z1337⟩,⟨Z2237,(R Z7179 u74 74),Z2237,Z2237⟩,Z3352⟩,⟨⟨Z544,Z5582,Z544,Z544⟩,⟨Z1515,(R (R Z6761 u58 58) u74 74),Z1515,Z1515⟩,⟨(R u48 Z2406 48),(R Z7316 u18 18),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3619⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6073,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u50 (R u34 Z1728 34) 50),Z6897,(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7464,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z3881⟩,⟨⟨(R u118 Z1130 118),Z6318,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2015,(R Z7035 u58 58),Z2015,Z2015⟩,⟨Z3109,Z7611,Z3109,Z3109⟩,Z4906⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5185,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u123 Z1396 123),(R Z6618 u58 58),(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2303,(R (R Z7207 u18 18) u74 74),Z2303,Z2303⟩,Z3418⟩,⟨⟨Z622,Z5707,Z622,Z622⟩,⟨(R u96 Z1548 96),(R Z6794 u18 18),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2467 48),Z7345,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3684⟩,⟨⟨Z967,Z6121,Z967,Z967⟩,⟨(R (R Z1812 u97 97) u115 115),Z6919,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R Z2834 u115 115),(R Z7501 u18 18),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z4754⟩,⟨⟨Z1167,(R Z6366 u18 18),Z1167,Z1167⟩,⟨(R u48 Z2047 48),(R Z7068 u18 18),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3156,(R Z7657 u58 58),Z3156,Z3156⟩,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z5004,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u32 Z1216 32),Z6414,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2133 u73 73) u97 97),Z7107,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3261,Z7714,Z3261,Z3261⟩⟩,⟨⟨Z354,Z5304,Z354,Z354⟩,⟨(R u96 Z1451 96),Z6720,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2343,(R Z7240 u74 74),Z2343,Z2343⟩,Z3503⟩,⟨⟨Z694,Z5895,Z694,Z694⟩,⟨(R u96 Z1607 96),Z6828,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u116 Z2671 116),(R Z7402 u18 18),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3821⟩,⟨⟨(R u116 Z1035 116),(R Z6202 u74 74),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1911,(R Z6968 u58 58),Z1911,Z1911⟩,⟨Z2979,(R (R Z7543 u18 18) u58 58),Z2979,Z2979⟩,Z4799⟩⟩,⟨⟨⟨(R Z162 u3 3),Z5070,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6480,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2200,Z7148,Z2200,Z2200⟩,⟨Z3324,Z7814,Z3324,Z3324⟩⟩,⟨⟨(R Z482 u9 9),Z5543,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1499,(R Z6745 u58 58),Z1499,Z1499⟩,⟨(R u112 Z2377 112),(R (R Z7287 u58 58) u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3557⟩,⟨⟨Z748,Z6026,Z748,Z748⟩,⟨(R u96 Z1650 96),(R Z6866 u58 58),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2725 113),(R Z7431 u58 58),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3866⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z6264,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R Z1972 u98 98),Z7005,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u123 (R Z3051 u115 115) 123),Z7581,(R u123 (R Z3051 u115 115) 123),(R u123 (R Z3051 u115 115) 123)⟩,Z4859⟩⟩,⟨⟨⟨Z263,Z5143,Z263,Z263⟩,⟨Z1351,Z6572,Z1351,Z1351⟩,⟨(R u48 Z2261 48),(R Z7187 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3375⟩,⟨⟨(R u67 Z558 67),Z5603,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1520 32),Z6767,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2430 112),Z7323,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3641⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6086,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u50 (R u34 Z1732 34) 50),(R Z6902 u74 74),(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7473,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z4733⟩,⟨⟨Z1138,(R Z6338 u58 58),Z1138,Z1138⟩,⟨Z2022,(R Z7044 u74 74),Z2022,Z2022⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7627 u58 58),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4912⟩⟩,⟨⟨⟨Z308,Z5217,Z308,Z308⟩,⟨(R u123 Z1401 123),(R Z6641 u58 58),(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨Z2312,(R (R Z7214 u18 18) u74 74),Z2312,Z2312⟩,Z3430⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5743,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),(R Z6799 u18 18),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2473 112),Z7366,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3703⟩,⟨⟨Z989,Z6133,Z989,Z989⟩,⟨(R u34 Z1831 34),Z6928,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R Z2839 u115 115),(R Z7508 u18 18),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z4763⟩,⟨⟨Z1184,(R Z6374 u18 18),Z1184,Z1184⟩,⟨(R u112 Z2067 112),(R Z7083 u18 18),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3180 u54 54) u58 58),(R Z7664 u58 58),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5014,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u96 Z1232 96),(R Z6438 u58 58),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u34 Z2145 34),(R Z7115 u58 58),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7729,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z386,Z5362,Z386,Z386⟩,⟨Z1466,Z6727,Z1466,Z1466⟩,⟨Z2347,(R Z7247 u74 74),Z2347,Z2347⟩,Z3512⟩,⟨⟨Z706,Z5970,Z706,Z706⟩,⟨(R u32 Z1633 32),Z6835,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7408 u18 18) u58 58),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3827⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R (R Z6224 u58 58) u74 74),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6974,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R Z2993 u114 114),(R Z7551 u18 18),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4816⟩⟩,⟨⟨⟨(R u67 Z172 67),Z5092,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R (R Z1304 u73 73) u81 81),Z6489,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R Z2214 u59 59),(R Z7155 u58 58),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3328,(R Z7831 u58 58),Z3328,Z3328⟩⟩,⟨⟨Z518,Z5561,Z518,Z518⟩,⟨Z1505,(R (R Z6750 u18 18) u74 74),Z1505,Z1505⟩,⟨(R u112 Z2387 112),Z7298,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3564⟩,⟨⟨Z771,(R Z6046 u18 18),Z771,Z771⟩,⟨(R u96 Z1654 96),(R Z6882 u58 58),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u118 Z2764 118),Z7437,(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3871⟩,⟨⟨(R (R Z1117 u18 18) u54 54),(R Z6283 u58 58),(R (R Z1117 u18 18) u54 54),(R (R Z1117 u18 18) u54 54)⟩,⟨Z1989,Z7012,Z1989,Z1989⟩,⟨(R u123 (R u116 Z3080 116) 123),Z7597,(R u123 (R u116 Z3080 116) 123),(R u123 (R u116 Z3080 116) 123)⟩,Z4878⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5147,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1360,(R Z6590 u58 58),Z1360,Z1360⟩,⟨(R u112 Z2275 112),(R Z7191 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3386⟩,⟨⟨Z568,Z5662,Z568,Z568⟩,⟨(R u32 Z1530 32),Z6775,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2434 112),Z7331,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3649⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6099,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6906 u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2797,(R Z7489 u18 18),Z2797,Z2797⟩,Z4737⟩,⟨⟨Z1142,(R Z6350 u18 18),Z1142,Z1142⟩,⟨Z2028,(R Z7052 u74 74),Z2028,Z2028⟩,⟨Z3145,Z7635,Z3145,Z3145⟩,Z4917⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5234,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u123 Z1406 123),Z6651,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2318,(R Z7219 u74 74),Z2318,Z2318⟩,Z3446⟩,⟨⟨Z648,Z5749,Z648,Z648⟩,⟨(R u32 Z1576 32),Z6806,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2477 112),Z7373,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3716⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z6142,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u116 Z1854 116),Z6935,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u118 (R u116 Z2867 116) 118),(R Z7514 u18 18),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,Z4770⟩,⟨⟨Z1189,(R Z6388 u18 18),Z1189,Z1189⟩,⟨(R u112 Z2074 112),(R Z7088 u18 18),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u118 Z3193 118),Z7672,(R u118 Z3193 118),(R u118 Z3193 118)⟩,Z4958⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z5058,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u96 Z1241 96),Z6457,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2165,Z7121,Z2165,Z2165⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7775,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z405,Z5459,Z405,Z405⟩,⟨Z1481,(R Z6734 u18 18),Z1481,Z1481⟩,⟨(R u48 Z2352 48),(R Z7264 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3522⟩,⟨⟨Z721,Z5982,Z721,Z721⟩,⟨(R u32 Z1639 32),Z6849,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7415,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3832⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6238 u18 18),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u34 Z1937 34),Z6981,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R Z2998 u114 114),Z7569,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4825⟩⟩,⟨⟨⟨(R u67 Z176 67),Z5106,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1310,Z6506,Z1310,Z1310⟩,⟨(R u123 Z2229 123),(R Z7171 u58 58),(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3337⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5571,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1511,(R Z6755 u74 74),Z1511,Z1511⟩,⟨(R u48 Z2402 48),(R Z7309 u18 18),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3615⟩,⟨⟨Z777,Z6054,Z777,Z777⟩,⟨(R u96 Z1658 96),Z6889,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 Z2774 118),Z7457,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3876⟩,⟨⟨(R u118 Z1125 118),Z6301,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2001,(R Z7019 u58 58),Z2001,Z2001⟩,⟨(R u123 (R u116 Z3087 116) 123),Z7604,(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩,Z4900⟩⟩,⟨⟨⟨Z293,Z5160,Z293,Z293⟩,⟨Z1388,Z6602,Z1388,Z1388⟩,⟨(R u112 Z2287 112),(R (R Z7202 u18 18) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3397⟩,⟨⟨Z616,Z5692,Z616,Z616⟩,⟨(R u32 Z1534 32),Z6785,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2460 48),Z7336,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3666⟩,⟨⟨Z941,(R Z6113 u18 18),Z941,Z941⟩,⟨Z1796,(R Z6913 u74 74),Z1796,Z1796⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7494 u18 18),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4746⟩,⟨⟨Z1160,(R Z6357 u18 18),Z1160,Z1160⟩,⟨(R u48 Z2039 48),Z7059,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3151,Z7642,Z3151,Z3151⟩,Z4922⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5265,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u32 Z1425 32),(R Z6706 u58 58),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2330,(R Z7227 u74 74),Z2330,Z2330⟩,Z3452⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5810,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1599 96),(R Z6815 u58 58),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2481 112),(R Z7380 u58 58),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3758⟩,⟨⟨(R u116 Z1022 116),(R Z6160 u58 58),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1871,(R Z6950 u18 18),Z1871,Z1871⟩,⟨(R u113 Z2927 113),(R Z7521 u18 18),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4776⟩,⟨⟨Z1196,(R (R Z6392 u18 18) u58 58),Z1196,Z1196⟩,⟨(R (R Z2105 u9 9) u33 33),Z7095,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3234 u59 59),Z7698,(R Z3234 u59 59),(R Z3234 u59 59)⟩,Z4970⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24750 ok24750)
