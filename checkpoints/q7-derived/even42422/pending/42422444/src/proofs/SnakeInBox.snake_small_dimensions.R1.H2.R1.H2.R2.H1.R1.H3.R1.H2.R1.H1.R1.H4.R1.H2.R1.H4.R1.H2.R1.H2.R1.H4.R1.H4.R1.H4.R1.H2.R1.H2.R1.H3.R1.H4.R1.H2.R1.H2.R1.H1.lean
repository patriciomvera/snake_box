import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s33467 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3522845) (lf 1106053) (lf 1106053)) (node (lf 1026919682362613892) (lf 8043600158137004769310) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119310502125765) (lf 10805788698) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810641) (lf 9224480007033692536858) (lf 1810641) (lf 1810641))) (node (node (lf 909811796654784651) (lf 3359063) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 855780697969049742) (lf 7600878309163263246382) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302214671) (lf 909835987185123398) (lf 5302214671) (lf 5302214671)) (node (lf 1925323) (lf 111063962566726) (lf 1925323) (lf 1925323))) (node (node (lf 82209907429036952849072136) (lf 981891933230809140) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 8855364999165921312826) (lf 8120639513) (lf 8120639513)) (node (lf 14295916741) (lf 115457848393736) (lf 14295916741) (lf 14295916741)) (lf 69826975031351)) (node (node (lf 3959676955) (lf 8043492068447412797464) (lf 3959676955) (lf 3959676955)) (node (lf 1564849) (lf 141302814277665) (lf 1564849) (lf 1564849)) (node (lf 122610245066907) (lf 8560172033800502018062) (lf 122610245066907) (lf 122610245066907)) (lf 16980599005))) (node (node (node (lf 13221798021) (lf 3457321) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652230) (lf 9298140884738121613342) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7969930299079227113608) (lf 909817295487451172) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925315) (lf 8560181053094384680996) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743109) (lf 3178857) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686289) (lf 7896134300734210031662) (lf 11879686289) (lf 11879686289)) (node (lf 999912930287337614) (lf 1157560358258262098) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8523751531) (lf 135255500439656) (lf 8523751531) (lf 8523751531))) (node (node (lf 10537345157) (lf 5829873768000938803216) (lf 10537345157) (lf 10537345157)) (node (lf 12819325083) (lf 8855392028460266979400) (lf 12819325083) (lf 12819325083)) (node (lf 122609976631495) (lf 7231871351402665394188) (lf 122609976631495) (lf 122609976631495)) (lf 1144050110474928310)) (node (node (lf 981871590655615114) (lf 9372062965723380514840) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1728707) (lf 1157532865501102088) (lf 1728707) (lf 1728707)) (node (lf 6241869853) (lf 9224480000436622770190) (lf 6241869853) (lf 6241869853)) (lf 1056889))) (node (node (node (lf 1188972293469110281) (lf 3547567) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 128104447402121) (lf 7896107275837910876200) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410282221707) (lf 13154656324) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577781927) (lf 115459861659686) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863553039) (lf 3277173) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622757) (lf 9298239972726016966702) (lf 12416622757) (lf 12416622757)) (node (lf 14027432081) (lf 78074452492296) (lf 14027432081) (lf 14027432081)) (node (lf 16174948529) (lf 9003056054142271029322) (lf 16174948529) (lf 16174948529))) (node (node (lf 12282224793) (lf 6420241635954756255760) (lf 12282224793) (lf 12282224793)) (node (lf 12685058205) (lf 9150548944137946316878) (lf 12685058205) (lf 12685058205)) (node (lf 5973286937) (lf 9076680866765797359628) (lf 5973286937) (lf 5973286937)) (lf 9445854497302812229816)) (node (node (lf 1302559) (lf 7600842270470639566876) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 9395511308) (lf 1630279) (lf 1630279)) (node (lf 16980353181) (lf 8560036932408750424090) (lf 16980353181) (lf 16980353181)) (lf 3547567))) (node (node (node (lf 92919001391241) (lf 3195211) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686309) (lf 9150566937645734903848) (lf 11879686309) (lf 11879686309)) (node (lf 13758980293) (lf 17248977012) (lf 13758980293) (lf 13758980293)) (node (lf 128108474212521) (lf 7748542329347709157414) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113810124955783) (lf 3277179) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416639143) (lf 9150485880549023481910) (lf 12416639143) (lf 12416639143)) (node (lf 981902380739748034) (lf 9224065665972369047560) (lf 981902380739748034) (lf 981902380739748034)) (lf 139104933028053)) (node (node (lf 1261056277933719577) (lf 7896125277042280857616) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 17114325179) (lf 9372081013107238862932) (lf 17114325179) (lf 17114325179)) (node (lf 52232909905947) (lf 9002749776382260445198) (lf 52232909905947) (lf 52232909905947)) (lf 139105067163835)) (node (node (lf 1319069) (lf 9371927859933582409756) (lf 1319069) (lf 1319069)) (node (lf 8486466154191170060422) (lf 10805690382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14966972575) (lf 9224254827052323602458) (lf 14966972575) (lf 14966972575)) (lf 3408145)))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1597575) (lf 1597575)) (node (lf 161631296618535) (lf 7600959365160463040542) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912455614601) (lf 1157533966220705818) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105561) (lf 107763145932836) (lf 2105561) (lf 2105561))) (node (node (lf 42334217707533) (lf 3408225) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719377) (lf 7600896323561772761134) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 1157552660871446598) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517069) (lf 135253218738246) (lf 16980517069) (lf 16980517069))) (node (node (lf 97316511015049) (lf 1144046259834699888) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622839) (lf 9150566947541339553850) (lf 16711622839) (lf 16711622839)) (node (lf 14832804037) (lf 137448081276936) (lf 14832804037) (lf 14832804037)) (lf 13798732086116386258998)) (node (node (lf 10404369013426501156891) (lf 7600842268271616311320) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548449) (lf 639585916092006408) (lf 1548449) (lf 1548449)) (node (lf 120410684874907) (lf 7453376396575170412558) (lf 120410684874907) (lf 120410684874907)) (lf 9445872513900345000124))) (node (node (node (lf 13355786375) (lf 3391797) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 9372080983420424912926) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 1157562554194542628) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241477) (lf 7748542328248197529636) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552868493) (lf 3342697) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686353) (lf 9298086850338686091310) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 1157562558757945448) (lf 5436465169) (lf 5436465169)) (node (lf 8523751471) (lf 137455463252086) (lf 8523751471) (lf 8523751471))) (node (node (lf 14295441541) (lf 7895909104260166680592) (lf 14295441541) (lf 14295441541)) (node (lf 4094124061) (lf 9372026963314640552008) (lf 4094124061) (lf 4094124061)) (node (lf 16577650899) (lf 9002758782482003574796) (lf 16577650899) (lf 16577650899)) (lf 66528440393785)) (node (node (lf 1286173) (lf 6641539521041959993372) (lf 1286173) (lf 1286173)) (node (lf 178125984563269) (lf 1157536164036034568) (lf 178125984563269) (lf 178125984563269)) (node (lf 8389369933) (lf 7305649328194964455450) (lf 8389369933) (lf 8389369933)) (lf 2105593))) (node (node (node (lf 9740205152083657228297) (lf 3260741) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 128104984289417) (lf 9298059825442386935848) (lf 128104984289417) (lf 128104984289417)) (node (lf 8634004080183119200394) (lf 17248600134) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642313) (lf 137450094542886) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1216014783430656015) (lf 3277175) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16443220149) (lf 9372080992216517935150) (lf 16443220149) (lf 16443220149)) (node (lf 8855378520966094717072) (lf 8559928836122088685576) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7852679251) (lf 9224480037820018114642) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429905049) (lf 7379481334988652527632) (lf 14429905049) (lf 14429905049)) (node (lf 16980091037) (lf 9298140911126400680014) (lf 16980091037) (lf 16980091037)) (node (lf 16711885015) (lf 9076743917160580661260) (lf 16711885015) (lf 16711885015)) (lf 69827377979507)) (node (node (lf 10551960982613844549646) (lf 9371765730346996776988) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 179226167279687) (lf 1157533965281181708) (lf 179226167279687) (lf 179226167279687)) (node (lf 6376054863) (lf 107762474844186) (lf 6376054863) (lf 6376054863)) (lf 3227913))) (node (node (node (lf 6198790635083801870468) (lf 3342667) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11611185293) (lf 9372062974519473537064) (lf 11611185293) (lf 11611185293)) (node (lf 14027432133) (lf 16778215457) (lf 14027432133) (lf 14027432133)) (node (lf 136904835670185) (lf 9224281855247157641254) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7600842271574581174410) (lf 3441021) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1499303) (lf 9371873831031705026614) (lf 1499303) (lf 1499303)) (node (lf 1744981) (lf 7453223270889304653832) (lf 1744981) (lf 1744981)) (lf 139104664330421)) (node (node (lf 1515673) (lf 9371900831738748370960) (lf 1515673) (lf 1515673)) (node (lf 12819226783) (lf 9372081014206750490710) (lf 12819226783) (lf 12819226783)) (node (lf 50033349713947) (lf 7231871352502177021966) (lf 50033349713947) (lf 50033349713947)) (lf 1144052860663447770)) (node (node (lf 29140078370853) (lf 7379454321087469649950) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 891801246435426318) (lf 48933166964805) (lf 48933166964805)) (node (lf 778321) (lf 9076689881661633511450) (lf 778321) (lf 778321)) (lf 3375385)))) (node (node (node (node (lf 1122437) (lf 3326245) (lf 1122437) (lf 1122437)) (node (lf 96218610196615) (lf 8043699237328807100446) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107132035269) (lf 1107970178647597082) (lf 128107132035269) (lf 128107132035269)) (node (lf 9445732885817342951584) (lf 127554355527716) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1207006484530167821) (lf 3514795) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3288670225) (lf 9371783754641110941742) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 1157540566511796298) (lf 113813078204559) (lf 113813078204559)) (node (lf 15369609389) (lf 134153975529546) (lf 15369609389) (lf 15369609389))) (node (node (lf 114910844559501) (lf 5829855753602429288464) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416524441) (lf 9372026955618059157562) (lf 12416524441) (lf 12416524441)) (node (lf 52232641470535) (lf 6051225687487578062860) (lf 52232641470535) (lf 52232641470535)) (lf 140204310323415)) (node (node (lf 102814874558603) (lf 9371846792941266337816) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105529) (lf 1157509775756574728) (lf 2105529) (lf 2105529)) (node (lf 8191345281055680184474) (lf 9224263827654508593166) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 115457138711704186634616894))) (node (node (node (lf 1368199) (lf 3506487) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678565896) (lf 8855220874082240544808) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 58829979623499) (lf 1157532867514368038) (lf 58829979623499) (lf 58829979623499)) (node (lf 1876133) (lf 9224317882944665042980) (lf 1876133) (lf 1876133))) (node (node (lf 7526974222789667537028) (lf 3309935) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1491124) (lf 9371900848231422787630) (lf 1491124) (lf 1491124)) (node (lf 5436416017) (lf 1157562559697469558) (lf 5436416017) (lf 5436416017)) (node (lf 1648386740367212622) (lf 9224480030123436720196) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 14295670941) (lf 7526983229984559317008) (lf 14295670941) (lf 14295670941)) (node (lf 4094009373) (lf 8855365009061525962828) (lf 4094009373) (lf 4094009373)) (node (lf 5973401685) (lf 111060070252556) (lf 5973401685) (lf 5973401685)) (lf 66528306077753)) (node (node (lf 85837127663781805736280076) (lf 9150296715071022415900) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112713432342661) (lf 1157559253780561928) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853197) (lf 9002749782979330211866) (lf 14832853197) (lf 14832853197)) (lf 3252619))) (node (node (node (lf 92919001325703) (lf 3211591) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118005452542083208) (lf 8855364989270316662824) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 51132458688581) (lf 17248632906) (lf 51132458688581) (lf 51132458688581)) (node (lf 1621361844068098120) (lf 8560172046994641551398) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 87420906365063) (lf 3424633) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416622757) (lf 9371873829932193398836) (lf 12416622757) (lf 12416622757)) (node (lf 5839167571) (lf 6125012661583527231496) (lf 5839167571) (lf 5839167571)) (lf 2007157)) (node (node (lf 14429905031) (lf 9371729694952907980816) (lf 14429905031) (lf 14429905031)) (node (lf 4228341791) (lf 9372026966613175435342) (lf 4228341791) (lf 4228341791)) (node (lf 14564368537) (lf 84671925010446) (lf 14564368537) (lf 14564368537)) (lf 68727731871803)) (node (node (lf 14966579343) (lf 8043699236229295472668) (lf 14966579343) (lf 14966579343)) (node (lf 113812943986823) (lf 1157559254048997388) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967070935) (lf 127553684439066) (lf 14967070935) (lf 14967070935)) (lf 3244301))) (node (node (node (lf 7379454317793767399558) (lf 3195219) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288719399) (lf 9371765739143089799212) (lf 3288719399) (lf 3288719399)) (node (lf 14832738445) (lf 1157533969039278148) (lf 14832738445) (lf 14832738445)) (node (lf 9150634525732254580904) (lf 9224480013630762303526) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9346855575561) (lf 3359103) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577388711) (lf 9371927874227233570870) (lf 16577388711) (lf 16577388711)) (node (lf 12544308438262711230532) (lf 7231871349203642138632) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1117027413064843444)) (node (node (lf 12416393353) (lf 5829873772398985314328) (lf 12416393353) (lf 12416393353)) (node (lf 516145) (lf 9372081016405773746266) (lf 516145) (lf 516145)) (node (lf 121510733439179) (lf 108861181181966) (lf 121510733439179) (lf 121510733439179)) (lf 1135045110511911098)) (node (node (lf 160532187676709) (lf 6715398556030482104350) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729259986953) (lf 945844441963970574) (lf 57729259986953) (lf 57729259986953)) (node (lf 663585) (lf 8560235090792355086362) (lf 663585) (lf 663585)) (lf 3490073)))) (node (node (node (node (lf 11074117765) (lf 3260711) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 9371900839435329765406) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595131529) (lf 1157516374705487908) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925349) (lf 7305793448880598712356) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049483) (lf 3228003) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879702697) (lf 9371846805035894243374) (lf 11879702697) (lf 11879702697)) (node (lf 8191291231262545068174) (lf 1157560357721391178) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080992568731861164) (lf 134154512400466) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 7674638256168252850316) (lf 7600743184681767469072) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1531963) (lf 8855365006862502707272) (lf 1531963) (lf 1531963)) (node (lf 135804250415315) (lf 9224065668171392303116) (lf 135804250415315) (lf 135804250415315)) (lf 1144050661371723990)) (node (node (lf 120407194820747) (lf 9371900836136794882072) (lf 120407194820747) (lf 120407194820747)) (node (lf 9445588753034933305504) (lf 9127075848) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9224371956382669815962) (lf 9224281842053018107918) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1153061708849987774))) (node (node (node (lf 22541666230281) (lf 3440961) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402149) (lf 8855256902879259574312) (lf 128104447402149) (lf 128104447402149)) (node (lf 1486246157188972619) (lf 1157559255793827878) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16577798375) (lf 9224471005331995918372) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046286980976582788) (lf 3457393) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64325255864357) (lf 8855419035764380090414) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948559) (lf 7748263089678137262088) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 9224480031222948347974) (lf 1974385) (lf 1974385))) (node (node (lf 116560313417880) (lf 6420223621556246741008) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685107373) (lf 9372026965513663807564) (lf 12685107373) (lf 12685107373)) (node (lf 5973385289) (lf 135249326424076) (lf 5973385289) (lf 5973385289)) (lf 113643749955257345633878072)) (node (node (lf 14832345243) (lf 7379454319987958022172) (lf 14832345243) (lf 14832345243)) (node (lf 7822338331541218279556) (lf 1157503178955145228) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980353237) (lf 7231871359099246788634) (lf 16980353237) (lf 16980353237)) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 3342663) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538124849165) (lf 8043744278822639026216) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249052440094493409292) (lf 15570108449) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132506789404873) (lf 7748524314949199642662) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113811198713999) (lf 3187075) (lf 113811198713999) (lf 113811198713999)) (node (lf 1396180759832100919) (lf 9372026952319524274228) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 7718232147) (lf 7748326140072920563720) (lf 7718232147) (lf 7718232147)) (lf 68727329169461)) (node (node (lf 117659959230598) (lf 7600959357463881646096) (lf 117659959230598) (lf 117659959230598)) (node (lf 4228243487) (lf 9371909876321398472788) (lf 4228243487) (lf 4228243487)) (node (lf 9150562459341049888920) (lf 90169483231246) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 114248139091603013227069498)) (node (node (lf 270365) (lf 9371909845535072895004) (lf 270365) (lf 270365)) (node (lf 127007486173319) (lf 738678859104550926) (lf 127007486173319) (lf 127007486173319)) (node (lf 14967038159) (lf 7305793443383040573466) (lf 14967038159) (lf 14967038159)) (lf 3211535))) (node (node (node (lf 13624254603) (lf 3391829) (lf 13624254603) (lf 13624254603)) (node (lf 855780697969049742) (lf 9372080991117006307372) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 52232104534087) (lf 1157552660737228868) (lf 52232104534087) (lf 52232104534087)) (node (lf 1007723) (lf 127556503011396) (lf 1007723) (lf 1007723))) (node (node (lf 44531361898505) (lf 981891931754414110) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825639449) (lf 9372080996614564446262) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 9076545756577952743432) (lf 121510330785989) (lf 121510330785989)) (lf 69827109511255)) (node (node (lf 32437673631771) (lf 6420178589958019465240) (lf 32437673631771) (lf 32437673631771)) (node (lf 401441) (lf 88520082333708) (lf 401441) (lf 401441)) (node (lf 121510733373595) (lf 134149948997646) (lf 121510733373595) (lf 121510733373595)) (lf 114852675792889672658288700)) (node (node (lf 99517413499013) (lf 8855220868584682405918) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 1157559254183215118) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827025) (lf 9076843004048964386842) (lf 1827025) (lf 1827025)) (lf 3391773))))) (node (node (node (node (node (lf 1138821) (lf 3359007) (lf 1138821) (lf 1138821)) (node (lf 1026919682631049348) (lf 9371765731446508404766) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128106595147973) (lf 17248239642) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105565) (lf 91270471270436) (lf 2105565) (lf 2105565))) (node (node (lf 1155085) (lf 3539291) (lf 1155085) (lf 1155085)) (node (lf 104465350049934) (lf 7896026214343152943150) (lf 104465350049934) (lf 104465350049934)) (node (lf 6375989319) (lf 1157536168196784198) (lf 6375989319) (lf 6375989319)) (node (lf 16846250187) (lf 115462009143366) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849055752) (lf 1144021519950659638) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 9298086856935755857978) (lf 12416639157) (lf 12416639157)) (node (lf 16443416787) (lf 127552476479496) (lf 16443416787) (lf 16443416787)) (lf 13798732086666477846614)) (node (node (lf 6107160603) (lf 9150296712871999160344) (lf 6107160603) (lf 6107160603)) (node (lf 1564833) (lf 141303619682337) (lf 1564833) (lf 1564833)) (node (lf 138003676356811) (lf 9002893891570336563214) (lf 138003676356811) (lf 138003676356811)) (lf 16980598973))) (node (node (node (lf 9597689991) (lf 3391789) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 9371927861033094037534) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 945846092506480676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128658297356482) (lf 9002902910864219226148) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 112709673787525) (lf 3211625) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686381) (lf 8043708253324154880046) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 1157562557281550418) (lf 1712209) (lf 1712209)) (node (lf 7584178255) (lf 137454523727976) (lf 7584178255) (lf 7584178255))) (node (node (lf 12147990681) (lf 6198808649475800924176) (lf 12147990681) (lf 12147990681)) (node (lf 16845889723) (lf 9371900862525073948744) (lf 16845889723) (lf 16845889723)) (node (lf 14967038163) (lf 7305658327697637818380) (lf 14967038163) (lf 14967038163)) (lf 2039929)) (node (node (lf 981886983952629915) (lf 9372080980121890029592) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1613893) (lf 891801246032773128) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 6125057707475405668378) (lf 6241820749) (lf 6241820749)) (lf 1056881))) (node (node (node (lf 1188989885655154697) (lf 3178821) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 97318121808009) (lf 8043681228427855724584) (lf 97318121808009) (lf 97318121808009)) (node (lf 129207314800843) (lf 17248583748) (lf 129207314800843) (lf 129207314800843)) (node (lf 15503777959) (lf 127554489745446) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863667727) (lf 3309941) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515701) (lf 9372026949020989390894) (lf 1515701) (lf 1515701)) (node (lf 16174948553) (lf 7231763262812585050120) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011328954544) (lf 9076843030437243453514) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14429708441) (lf 7600833256674315042832) (lf 14429708441) (lf 14429708441)) (node (lf 16980091061) (lf 9371909873022863589454) (lf 16980091061) (lf 16980091061)) (node (lf 8120901657) (lf 9002902897670079692812) (lf 8120901657) (lf 8120901657)) (lf 9445854497302006923448)) (node (node (lf 34636696870927) (lf 7895990175650529263644) (lf 34636696870927) (lf 34636696870927)) (node (lf 47834058006599) (lf 10805673996) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087639) (lf 9002758790178584969242) (lf 6376087639) (lf 6376087639)) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 3244363) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686285) (lf 9150666016837537234984) (lf 11879686285) (lf 11879686285)) (node (lf 112713566560397) (lf 16509747233) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803273) (lf 8560199068592405823526) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 6420178585566483398790) (lf 3375485) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819292327) (lf 9371846809433940754486) (lf 12819292327) (lf 12819292327)) (node (lf 117661972979906) (lf 90169080578056) (lf 117661972979906) (lf 117661972979906)) (lf 139104933028021)) (node (node (lf 10330573028833030774792) (lf 9371864802941729341456) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819292335) (lf 9150666042126304673878) (lf 12819292335) (lf 12819292335)) (node (lf 52232909840411) (lf 9076536752677232869390) (lf 52232909840411) (lf 52232909840411)) (lf 139105067032763)) (node (node (lf 1319065) (lf 9372026939125384740892) (lf 1319065) (lf 1319065)) (node (lf 8486466157489704943750) (lf 17248141326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17114587295) (lf 7748524308352129875994) (lf 17114587295) (lf 17114587295)) (lf 3440913)))) (node (node (node (node (lf 1597579) (lf 3195173) (lf 1597579) (lf 1597579)) (node (lf 161631833489447) (lf 8043681222930297585694) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107668906183) (lf 1157536165243994138) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777825) (lf 108862657576996) (lf 1777825) (lf 1777825))) (node (node (lf 42334217805837) (lf 3440993) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703087) (lf 8043618181331607306286) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 1157559257941311558) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517037) (lf 137452242026566) (lf 16980517037) (lf 16980517037))) (node (node (lf 114910844559503) (lf 1144050657881211000) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416622761) (lf 9298140900131284402234) (lf 12416622761) (lf 12416622761)) (node (lf 16443416773) (lf 7748542312855034740744) (lf 16443416773) (lf 16443416773)) (lf 140204444672215)) (node (node (lf 87421711769739) (lf 9371729699350954491928) (lf 87421711769739) (lf 87421711769739)) (node (lf 2105533) (lf 725157614459142152) (lf 2105533) (lf 2105533)) (node (lf 138003407855771) (lf 8560181040999756775438) (lf 138003407855771) (lf 138003407855771)) (lf 2089087))) (node (node (node (lf 1171591) (lf 3424565) (lf 1171591) (lf 1171591)) (node (lf 57727112241189) (lf 7379481348182792060968) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 11140382753) (lf 1663051) (lf 1663051)) (node (lf 15638241445) (lf 8560199067492894195748) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835717) (lf 3211631) (lf 112711552835717) (lf 112711552835717)) (node (lf 8855234388183685070992) (lf 9371873826633658515502) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965261) (lf 1157560360539963508) (lf 7583965261) (lf 7583965261)) (node (lf 7583948847) (lf 8560199085085080240196) (lf 7583948847) (lf 7583948847))) (node (node (lf 14295670937) (lf 6198817656675055681552) (lf 14295670937) (lf 14295670937)) (node (lf 8389107771) (lf 9298276015816687157320) (lf 8389107771) (lf 8389107771)) (node (lf 14967038151) (lf 9076545758776975998988) (lf 14967038151) (lf 14967038151)) (lf 66528440295513)) (node (node (lf 51129237069837) (lf 6862900449926877265948) (lf 51129237069837) (lf 51129237069837)) (node (lf 178126521434181) (lf 1157540562082611208) (lf 178126521434181) (lf 178126521434181)) (node (lf 6241755165) (lf 7453223280784909303834) (lf 6241755165) (lf 6241755165)) (lf 2105585))) (node (node (node (lf 84122371432583) (lf 3293509) (lf 84122371432583) (lf 84122371432583)) (node (lf 6789194545579406164104) (lf 9371846801737359360040) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8634058123378647646346) (lf 13556596769) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528037642281) (lf 7305793449980110340134) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1216014783430770703) (lf 3309943) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1482917) (lf 9371765743541136310324) (lf 1482917) (lf 1482917)) (node (lf 1728595) (lf 9002650693891923230728) (lf 1728595) (lf 1728595)) (node (lf 8255365235) (lf 9224480056511715786868) (lf 8255365235) (lf 8255365235))) (node (node (lf 12282224775) (lf 7527055287578597376016) (lf 12282224775) (lf 12282224775)) (node (lf 1564735) (lf 9371927887421373104206) (lf 1564735) (lf 1564735)) (node (lf 14564384921) (lf 9076897039547911536652) (lf 14564384921) (lf 14564384921)) (lf 69827377979499)) (node (node (lf 10671579279) (lf 8043618171436002656284) (lf 10671579279) (lf 10671579279)) (node (lf 179226167328839) (lf 945844441829752844) (lf 179226167328839) (lf 179226167328839)) (node (lf 8523604055) (lf 108861986488346) (lf 8523604055) (lf 8523604055)) (lf 3293449))) (node (node (node (lf 7379382255801213173892) (lf 3391821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12684992653) (lf 9372080988917983051816) (lf 12684992653) (lf 12684992653)) (node (lf 14027432077) (lf 16778535034) (lf 14027432077) (lf 14027432077)) (node (lf 9150666052579048063176) (lf 9224317884044176670758) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7600842271574581174406) (lf 3473789) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16577388711) (lf 9371900852629469298742) (lf 16577388711) (lf 16577388711)) (node (lf 64327135158341) (lf 9076536749378697986056) (lf 64327135158341) (lf 64327135158341)) (lf 1135043461982748884)) (node (node (lf 1777817) (lf 9372026932528314974224) (lf 1777817) (lf 1777817)) (node (lf 17114325151) (lf 9298239996915272777818) (lf 17114325151) (lf 17114325151)) (node (lf 67626072694811) (lf 7453232281387094294542) (lf 67626072694811) (lf 67626072694811)) (lf 1144052860663447738)) (node (node (lf 1315079681447624741) (lf 8043537107742221467678) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259987013) (lf 1157533965415399438) (lf 57729259987013) (lf 57729259987013)) (node (lf 761945) (lf 9224263834251578359834) (lf 761945) (lf 761945)) (lf 3408153)))) (node (node (node (node (lf 11074084997) (lf 3162407) (lf 11074084997) (lf 11074084997)) (node (lf 127005338443943) (lf 9371864810638310735902) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912455598217) (lf 1107974029354909722) (lf 114912455598217) (lf 114912455598217)) (node (lf 942187) (lf 134151425392676) (lf 942187) (lf 942187))) (node (node (lf 86321394720907) (lf 3539297) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583703081) (lf 7600959373956556062766) (lf 7583703081) (lf 7583703081)) (node (lf 122609439694991) (lf 1044946175029739594) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980222125) (lf 135253487173706) (lf 16980222125) (lf 16980222125))) (node (node (lf 114910844559497) (lf 6420151563962208682000) (lf 114910844559497) (lf 114910844559497)) (node (lf 16711622825) (lf 9372062984415078187066) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003847) (lf 6125012663782550487052) (lf 65426781003847) (lf 65426781003847)) (lf 140204310323383)) (node (node (lf 120407060603019) (lf 9371864807339775852568) (lf 120407060603019) (lf 120407060603019)) (node (lf 1450145) (lf 1157515273314795528) (lf 1450145) (lf 1450145)) (node (lf 9224371956933029675162) (lf 8560199055398266290190) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153061709118619870))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 9150368779262130241576) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486237360290627659) (lf 891803996489564198) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16443547845) (lf 9076843009546522525732) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046280383705464964) (lf 3375473) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1523892) (lf 8855401021365870575662) (lf 1523892) (lf 1523892)) (node (lf 7583965201) (lf 6124949611188743929864) (lf 7583965201) (lf 7583965201)) (node (lf 1648386740367212590) (lf 8560199086184591867974) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 14295670917) (lf 7895918111459421437968) (lf 14295670917) (lf 14295670917)) (node (lf 8389107757) (lf 9371873843126332932172) (lf 8389107757) (lf 8389107757)) (node (lf 5973401673) (lf 115458116829196) (lf 5973401673) (lf 5973401673)) (lf 66528305946681)) (node (node (lf 10478164998020239958028) (lf 9297870667660967264284) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 117111478853765) (lf 1107974028146950152) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353243) (lf 9076536759274302636058) (lf 16980353243) (lf 16980353243)) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 3227975) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118009301034123400) (lf 9150512894450206359592) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 42336231399437) (lf 14093533217) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621361844068098088) (lf 9076680881059448520742) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 96216999387271) (lf 3449251) (lf 96216999387271) (lf 96216999387271)) (node (lf 16443154597) (lf 9371900851529957670964) (lf 16443154597) (lf 16443154597)) (node (lf 6107603027) (lf 84671522357256) (lf 6107603027) (lf 6107603027)) (lf 68727597867093)) (node (node (lf 100066162573446) (lf 9371756716550672252944) (lf 100066162573446) (lf 100066162573446)) (node (lf 8523341883) (lf 9298276019115222040654) (lf 8523341883) (lf 8523341883)) (node (lf 16711885001) (lf 7231817309306648477710) (lf 16711885001) (lf 16711885001)) (lf 69827243696219)) (node (node (lf 8191210140627843104910) (lf 9371864809538799108124) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127008023060679) (lf 1157560353560641548) (lf 127008023060679) (lf 127008023060679)) (node (lf 14967070927) (lf 134150754304026) (lf 14967070927) (lf 14967070927)) (lf 3293453))) (node (node (node (lf 7379454317793767399556) (lf 3277139) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637770711055) (lf 9371846803936382615596) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 1157536168062566468) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052579047833768) (lf 108864805060676) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 26939175854093) (lf 3383707) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655861) (lf 9150666024534118629430) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 7305658325498614562824) (lf 119311307530437) (lf 119311307530437)) (lf 1135041811574325428)) (node (node (lf 14563877001) (lf 7895909108658213191704) (lf 14563877001) (lf 14563877001)) (node (lf 499769) (lf 9372063014101892137072) (lf 499769) (lf 499769)) (node (lf 138003542139091) (lf 111060204470286) (lf 138003542139091) (lf 138003542139091)) (lf 1144052309766652090)) (node (node (lf 99517413531813) (lf 7379481342685233922078) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874309) (lf 1157540562485264398) (lf 57729796874309) (lf 57729796874309)) (node (lf 106390194915959185433296928) (lf 9002956948562189631514) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195163)))) (node (node (node (node (lf 13221601413) (lf 3309863) (lf 13221601413) (lf 13221601413)) (node (lf 819750800968704134) (lf 8043744273325080887326) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128107132035209) (lf 11006148641) (lf 128107132035209) (lf 128107132035209)) (node (lf 1876163) (lf 7453367401470543560740) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093899) (lf 3260771) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702673) (lf 7600977388355065577518) (lf 11879702673) (lf 11879702673)) (node (lf 936862535504150670) (lf 1157562556744679498) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1135039063197843628) (lf 135254024044626) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 7674638256168252850312) (lf 7822104113566684741648) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67624193450011) (lf 9150512912042392404040) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384979) (lf 90169349013516) (lf 14564384979) (lf 14564384979)) (lf 1144050661371723958)) (node (node (lf 120409073901723) (lf 9150548914451132366872) (lf 120409073901723) (lf 120409073901723)) (node (lf 1614019) (lf 10805641224) (lf 1614019) (lf 1614019)) (node (lf 1810525) (lf 8560235084195285319694) (lf 1810525) (lf 1810525)) (lf 2105473))) (node (node (node (lf 40133852274697) (lf 3473729) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121824393) (lf 9150404808059149271080) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410416455883) (lf 1157560355305472038) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257863) (lf 107763280150566) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 64325524299813) (lf 9298140893534214635566) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448465) (lf 9002641686692668473352) (lf 14027448465) (lf 14027448465)) (node (lf 13577380161131920359472) (lf 8560235117180634153034) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 116560313385092) (lf 7379454313390888255504) (lf 116560313385092) (lf 116560313385092)) (node (lf 12685107357) (lf 9372062994310682837068) (lf 12685107357) (lf 12685107357)) (node (lf 8120901717) (lf 137448349712396) (lf 8120901717) (lf 8120901717)) (lf 136905775554793)) (node (node (lf 121506572230797) (lf 8043537106642709839900) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412634141899923931268) (lf 725164211797442572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832803997) (lf 7305658335394219212826) (lf 14832803997) (lf 14832803997)) (lf 3449251))) (node (node (node (lf 110510650499205) (lf 3424585) (lf 110510650499205) (lf 110510650499205)) (node (lf 1351112876781576204) (lf 8855401018067335692328) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 114912724082885) (lf 15570575464) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404841) (lf 8560181054193896308774) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 96217938911371) (lf 3195259) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639143) (lf 9372062981116543303732) (lf 12416639143) (lf 12416639143)) (node (lf 7718264915) (lf 8559982879317617229832) (lf 7718264915) (lf 7718264915)) (lf 13724936103172250681396)) (node (node (lf 117659959279750) (lf 8043681215233716191248) (lf 117659959279750) (lf 117659959279750)) (node (lf 12819325111) (lf 9371927890719907987540) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 7231862345302922264590) (lf 1794139) (lf 1794139)) (lf 114248065300118170422165562)) (node (node (lf 270361) (lf 8855419025868775440412) (lf 270361) (lf 270361)) (node (lf 8486466157489772093634) (lf 1157515273717448718) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 17114587351) (lf 7748515301152875118618) (lf 17114587351) (lf 17114587351)) (lf 3244303))) (node (node (node (lf 10403045515) (lf 3424597) (lf 10403045515) (lf 10403045515)) (node (lf 104465417232550) (lf 7600869301964008489006) (lf 104465417232550) (lf 104465417232550)) (node (lf 5302214727) (lf 1157559257807093828) (lf 5302214727) (lf 5302214727)) (node (lf 876619) (lf 134153572876356) (lf 876619) (lf 876619))) (node (node (lf 44533509398537) (lf 981891932425502760) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639541) (lf 8043699252721969889338) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206611) (lf 107761266884616) (lf 134705007206611) (lf 134705007206611)) (lf 69827109511223)) (node (node (lf 50029859676187) (lf 6641539518842936737816) (lf 50029859676187) (lf 50029859676187)) (node (lf 96718788214909369626001440) (lf 141296773898254) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139035) (lf 135249460641806) (lf 138003542139035) (lf 138003542139035)) (lf 14020102025499227422780)) (node (node (lf 125906229502117) (lf 9371729702649489375262) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877828) (lf 1157560353694859278) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2105567) (lf 9224416956638909235226) (lf 2105567) (lf 2105567)) (lf 3440925))))) (node (node (node (node (node (lf 1597573) (lf 3408159) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 8043618172535514284062) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1157532866709061658) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810593) (lf 7453232293481722200100) (lf 1810593) (lf 1810593))) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (node (lf 1450033) (lf 9150404811357684154414) (lf 1450033) (lf 1450033)) (node (lf 5302181903) (lf 1157540566243360838) (lf 5302181903) (lf 5302181903)) (node (lf 16175161517) (lf 127556637229126) (lf 16175161517) (lf 16175161517))) (node (node (lf 79724190736521) (lf 1144024269602144328) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 9371873833230728282170) (lf 12416639145) (lf 12416639145)) (node (lf 14564368581) (lf 134149546344456) (lf 14564368581) (lf 14564368581)) (lf 13798732086666477846582)) (node (node (lf 50031738740763) (lf 9297870665461944008728) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105535) (lf 630578723279699976) (lf 2105535) (lf 2105535)) (node (lf 138003676356763) (lf 9076680867865308987406) (lf 138003676356763) (lf 138003676356763)) (lf 16980549853))) (node (node (node (lf 1122439) (lf 3457325) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 9372026940224896368670) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 1157552658589745188) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908965) (lf 9076689887159191650340) (lf 1908965) (lf 1908965))) (node (node (lf 95118293082253) (lf 3260777) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879653521) (lf 8855364992568851546158) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 1157559260223012968) (lf 5436465229) (lf 5436465229)) (node (lf 7584178223) (lf 135256305746036) (lf 7584178223) (lf 7584178223))) (node (node (lf 14295474329) (lf 6420169578360718196752) (lf 14295474329) (lf 14295474329)) (node (lf 16845856923) (lf 8855401035659521736776) (lf 16845856923) (lf 16845856923)) (node (lf 135804116164807) (lf 7748380185467472363532) (lf 135804116164807) (lf 135804116164807)) (lf 66528440393833)) (node (node (lf 981886983818403978) (lf 6198817663272125448220) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 46734412161093) (lf 1157533965012746248) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369941) (lf 90170288537626) (lf 8389369941) (lf 8389369941)) (lf 2105599))) (node (node (node (lf 1188989886728896521) (lf 3195205) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 101716168319113) (lf 8855337967672552390696) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410416439435) (lf 13288128545) (lf 120410416439435) (lf 120410416439435)) (node (lf 1108013067185733798) (lf 134151559610406) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1215997190170869775) (lf 3211639) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16443187381) (lf 9298276001523035996206) (lf 16443187381) (lf 16443187381)) (node (lf 14027399313) (lf 7305550239107557474312) (lf 14027399313) (lf 14027399313)) (node (lf 7986913395) (lf 9076897078030818508882) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282175623) (lf 7895981161854204739600) (lf 12282175623) (lf 12282175623)) (node (lf 12684992669) (lf 8855419053356566134862) (lf 12684992669) (lf 12684992669)) (node (lf 14564384981) (lf 9076689873965052117004) (lf 14564384981) (lf 14564384981)) (lf 9445854496202495295672)) (node (node (lf 10551960982613844549658) (lf 9371729701549977747484) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1468220762757857351) (lf 17248124940) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376087631) (lf 9076545766473557393434) (lf 6376087631) (lf 6376087631)) (lf 3178761))) (node (node (node (lf 110512261177481) (lf 3260747) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915460010125) (lf 9372026945722454507560) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832738507) (lf 16510099574) (lf 14832738507) (lf 14832738507)) (node (lf 136905372803241) (lf 9002920926362240368678) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7600770206283894702214) (lf 3391869) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1564855) (lf 9371864823832450269238) (lf 1564855) (lf 1564855)) (node (lf 119860996235458) (lf 7231862342004387381256) (lf 119860996235458) (lf 119860996235458)) (lf 136905641205941)) (node (node (lf 10330573028833030774792) (lf 7896134284241535614992) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819292319) (lf 9372026971011221946454) (lf 12819292319) (lf 12819292319)) (node (lf 67626341195803) (lf 9224110705267177717774) (lf 67626341195803) (lf 67626341195803)) (lf 140204578791611)) (node (node (lf 1319057) (lf 9372062967922403770396) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 882794047180668942) (lf 1646665) (lf 1646665)) (node (lf 778333) (lf 8560181047596826542106) (lf 778333) (lf 778333)) (lf 3457297)))) (node (node (node (node (lf 106661890015364) (lf 3227941) (lf 106661890015364) (lf 106661890015364)) (node (lf 161631833538599) (lf 9371846796239801221150) (lf 161631833538599) (lf 161631833538599)) (node (lf 119310502125705) (lf 1157552657918656538) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105553) (lf 111061680865316) (lf 2105553) (lf 2105553))) (node (node (lf 1206988891270283277) (lf 3473761) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3288702993) (lf 8855274920576303972398) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 1157560357452955718) (lf 114912858267791) (lf 114912858267791)) (node (lf 16174915757) (lf 115462277578826) (lf 16174915757) (lf 16174915757))) (node (node (lf 97316510998665) (lf 1144052856904466556) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622745) (lf 9371927876426256826426) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 8560199052099731406856) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204444672183)) (node (node (lf 102815008792731) (lf 7822230218754297856024) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515697) (lf 639585922534457352) (lf 1515697) (lf 1515697)) (node (lf 138003407790235) (lf 9002902898769591320590) (lf 138003407790235) (lf 138003407790235)) (lf 8523833463))) (node (node (node (lf 11208351879) (lf 3506485) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 7600842277067709333544) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 11141390374) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007269) (lf 9076707901557701165092) (lf 2007269) (lf 2007269))) (node (node (lf 112711552966797) (lf 3244399) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550856885) (lf 8855392014166615818286) (lf 12550856885) (lf 12550856885)) (node (lf 5436448785) (lf 1157562559563251828) (lf 5436448785) (lf 5436448785)) (node (lf 8523702319) (lf 9076707919149887209540) (lf 8523702319) (lf 8523702319))) (node (node (lf 12147990661) (lf 6346391609265000529936) (lf 12147990661) (lf 12147990661)) (node (lf 4094074925) (lf 9372062992111659581512) (lf 4094074925) (lf 4094074925)) (node (lf 16577650887) (lf 107761535320076) (lf 16577650887) (lf 16577650887)) (lf 66528440295481)) (node (node (lf 10478020867438799962124) (lf 7600770212876601507868) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 178126521466949) (lf 1044923633363648520) (lf 178126521466949) (lf 178126521466949)) (node (lf 8389369885) (lf 7748371185964799000602) (lf 8389369885) (lf 8389369885)) (lf 3187075))) (node (node (node (lf 92918464454791) (lf 3342661) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560118009301034123428) (lf 9150503887250951602216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634058124478159274122) (lf 13557309514) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129453998121) (lf 7453367402570055188518) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 87420906365067) (lf 3342711) (lf 87420906365067) (lf 87420906365067)) (node (lf 16443154597) (lf 9371846808334429126708) (lf 16443154597) (lf 16443154597)) (node (lf 50033618231379) (lf 9076437670186895654920) (lf 50033618231379) (lf 50033618231379)) (lf 7986896979)) (node (node (lf 14429708423) (lf 7895990169053459496976) (lf 14429708423) (lf 14429708423)) (node (lf 4228341815) (lf 9150666037728258162766) (lf 4228341815) (lf 4228341815)) (node (lf 14564368585) (lf 6051225688587089690638) (lf 14564368585) (lf 14564368585)) (lf 69827377979483)) (node (node (lf 14966579355) (lf 9371783744745506291740) (lf 14966579355) (lf 14966579355)) (node (lf 118211393167559) (lf 1157552656979132428) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376054815) (lf 111061009776666) (lf 6376054815) (lf 6376054815)) (lf 3326217))) (node (node (node (lf 7379454313395251101828) (lf 3457357) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 846773498580074636) (lf 7527055302971760164908) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832738501) (lf 17249026170) (lf 14832738501) (lf 14832738501)) (node (lf 9150666052579048063144) (lf 9076897053841562697766) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7600842271574514024582) (lf 3506557) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 2023607) (lf 8855401025763917086774) (lf 2023607) (lf 2023607)) (node (lf 12544200349672429731908) (lf 9224110701968642834440) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1135043461982748852)) (node (node (lf 12416393353) (lf 9372062961325334003728) (lf 12416393353) (lf 12416393353)) (node (lf 516157) (lf 9372026973210245202010) (lf 516157) (lf 516157)) (node (lf 67626072629275) (lf 9224119712466432475150) (lf 67626072629275) (lf 67626072629275)) (lf 1144052860663316666)) (node (node (lf 160531650773029) (lf 6862963501421172195358) (lf 160531650773029) (lf 160531650773029)) (node (lf 40136939708425) (lf 909815644944941070) (lf 40136939708425) (lf 40136939708425)) (node (lf 761937) (lf 9002920919765170602010) (lf 761937) (lf 761937)) (lf 3424537)))) (node (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (node (lf 127005875314855) (lf 8043708244528061857822) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668906181) (lf 1107970179386490906) (lf 128107668906181) (lf 128107668906181)) (node (lf 23757471850) (lf 135250937036836) (lf 23757471850) (lf 23757471850))) (node (node (lf 95117487743115) (lf 3162467) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703057) (lf 8855337970971087274030) (lf 7583703057) (lf 7583703057)) (node (lf 122609439662223) (lf 1157552661139882058) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135039063198040268) (lf 137452510462026) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 6493974569610265067656) (lf 6641512492847125954576) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16711622809) (lf 9372080998813587701818) (lf 16711622809) (lf 16711622809)) (node (lf 12617996333166656897094) (lf 84671790792716) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 140204310192311)) (node (node (lf 120409073885339) (lf 9371873814539030609944) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105521) (lf 747686057956655112) (lf 2105521) (lf 2105521)) (node (lf 9224371956933029609626) (lf 9002920913168100835342) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445881521099733975230))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335525) (lf 9371729708147047514152) (lf 101716168335525) (lf 101716168335525)) (node (lf 1486246156383649867) (lf 909818394999078950) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16443547813) (lf 9224416962136467374116) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980976582794) (lf 3408241) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1523894) (lf 9150548926545760272430) (lf 1523894) (lf 1523894)) (node (lf 14027448525) (lf 76974940848136) (lf 14027448525) (lf 14027448525)) (node (lf 1648379043382935598) (lf 9224317901636362715206) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 98966516727940) (lf 8043492064049366286352) (lf 98966516727940) (lf 98966516727940)) (node (lf 8389107741) (lf 9371900864724097204300) (lf 8389107741) (lf 8389107741)) (node (lf 8120901719) (lf 127552744914956) (lf 8120901719) (lf 8120901719)) (lf 113643749955258445950812216)) (node (node (lf 10537361549) (lf 9371657643955939688476) (lf 10537361549) (lf 10537361549)) (node (lf 125908377247941) (lf 1157560353292206088) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832853149) (lf 9224110711864247484442) (lf 14832853149) (lf 14832853149)) (lf 3318163))) (node (node (node (lf 110512261111943) (lf 3260743) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118009301034107016) (lf 9371873823335123632168) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12249052440094493458500) (lf 14094180434) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1621357445551554600) (lf 9224254833649393369126) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113809185431687) (lf 3473785) (lf 113809185431687) (lf 113809185431687)) (node (lf 1499191) (lf 9371909858729212428340) (lf 1499191) (lf 1499191)) (node (lf 7718215763) (lf 7231817306008113594376) (lf 7718215763) (lf 7718215763)) (lf 68727597867061)) (node (node (lf 117658348617862) (lf 7379517363785671557136) (lf 117658348617862) (lf 117658348617862)) (node (lf 4228309039) (lf 9372062995410194464846) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 9076491716680959082510) (lf 14564270233) (lf 14564270233)) (lf 69827243499579)) (node (node (lf 1318945) (lf 9371900838335818137628) (lf 1318945) (lf 1318945)) (node (lf 127007083520135) (lf 725164211931660302) (lf 127007083520135) (lf 127007083520135)) (node (lf 17114587355) (lf 135250265948186) (lf 17114587355) (lf 17114587355)) (lf 3326221))) (node (node (node (lf 9597722763) (lf 3293523) (lf 9597722763) (lf 9597722763)) (node (lf 3154436111) (lf 9372026947921477763116) (lf 3154436111) (lf 3154436111)) (node (lf 1695823) (lf 1157540566109143108) (lf 1695823) (lf 1695823)) (node (lf 9150666052578913616040) (lf 111063828348996) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 44531361898509) (lf 3539327) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825655833) (lf 9372026953419035902006) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771155) (lf 7453232278088559411208) (lf 134704738771155) (lf 134704738771155)) (lf 2023543)) (node (node (lf 1269787) (lf 8043483061248158040088) (lf 1269787) (lf 1269787)) (node (lf 499745) (lf 9372081028500401651824) (lf 499745) (lf 499745)) (node (lf 121510733439131) (lf 115458251046926) (lf 121510733439131) (lf 121510733439131)) (lf 2072701)) (node (node (lf 95119098552453) (lf 7600842271570151194654) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745221) (lf 1044923633766301710) (lf 57730333745221) (lf 57730333745221)) (node (lf 1827037) (lf 9076743924857162055706) (lf 1827037) (lf 1827037)) (lf 3293467)))) (node (node (node (node (lf 1351813) (lf 3326247) (lf 1351813) (lf 1351813)) (node (lf 1035923583082487942) (lf 8855419026968287068190) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128107668906121) (lf 11007172644) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925351) (lf 7453376408669798318116) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835723) (lf 3309923) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686383) (lf 9371864819434403758126) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378728590) (lf 1157552661676752978) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1135035764260307116) (lf 137453047332946) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 7674638256168252833928) (lf 7895891089861657165840) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107355) (lf 9371873840927309676616) (lf 12685107355) (lf 12685107355)) (node (lf 135804250415303) (lf 9002749775282748817420) (lf 135804250415303) (lf 135804250415303)) (lf 1144050661371592886)) (node (node (lf 120409073868939) (lf 9150566928849641881624) (lf 120409073868939) (lf 120409073868939)) (node (lf 1630403) (lf 17248092168) (lf 1630403) (lf 1630403)) (node (lf 6241869909) (lf 9076897040647423164430) (lf 6241869909) (lf 6241869909)) (lf 1056895))) (node (node (node (lf 40134926016521) (lf 3506497) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104984289447) (lf 9371765736944066543656) (lf 128104984289447) (lf 128104984289447)) (node (lf 113813212455051) (lf 1157562554328760358) (lf 113813212455051) (lf 113813212455051)) (node (lf 15638257831) (lf 108862791794726) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 3506545) (lf 25840603766799) (lf 25840603766799)) (node (lf 1387172460931514421) (lf 9371927869829187059758) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14027432137) (lf 9076428662987640897544) (lf 14027432137) (lf 14027432137)) (node (lf 16175145169) (lf 9076743951245441122378) (lf 16175145169) (lf 16175145169))) (node (node (lf 116560313417860) (lf 7527028265980833103888) (lf 116560313417860) (lf 116560313417860)) (node (lf 16980091067) (lf 9372081008709192351820) (lf 16980091067) (lf 16980091067)) (node (lf 5973385241) (lf 7748515293456293724172) (lf 5973385241) (lf 5973385241)) (lf 9445854497302812360920)) (node (node (lf 12684861581) (lf 9150341751067296202780) (lf 12684861581) (lf 12684861581)) (node (lf 8412670170696942895236) (lf 738678858970333196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980353229) (lf 7453232287984164061210) (lf 16980353229) (lf 16980353229)) (lf 3482023))) (node (node (node (lf 110511187370117) (lf 3457353) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068316686594672459788) (lf 9150548923247225389096) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027432139) (lf 17248878696) (lf 14027432139) (lf 14027432139)) (node (lf 128108608430249) (lf 9076689888258703278118) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124955787) (lf 3219847) (lf 113810124955787) (lf 113810124955787)) (node (lf 1515703) (lf 9372080995515052818484) (lf 1515703) (lf 1515703)) (node (lf 12470512453668972429395) (lf 9002704737087451774984) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 13724918087124272185396)) (node (node (lf 1253401) (lf 9371846788543219826704) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 9372026969911710318676) (lf 12819325103) (lf 12819325103)) (node (lf 52232909905995) (lf 7453223274187839537166) (lf 52232909905995) (lf 52232909905995)) (lf 114248139087094465260372026)) (node (node (lf 270353) (lf 9150566931048665137180) (lf 270353) (lf 270353)) (node (lf 7896134315035445444742) (lf 747686058359308302) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 14967038111) (lf 8560172040397571784730) (lf 14967038111) (lf 14967038111)) (lf 3293455))) (node (node (node (lf 13624270987) (lf 3473749) (lf 13624270987) (lf 13624270987)) (node (lf 96768768655502) (lf 9371756733043346669614) (lf 96768768655502) (lf 96768768655502)) (node (lf 43435743043599) (lf 1157560357318737988) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255266891) (lf 135253084520516) (lf 8255266891) (lf 8255266891))) (node (node (lf 82208726765350394861289480) (lf 981891932693938220) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825541145) (lf 9371864826031473524794) (lf 3825541145) (lf 3825541145)) (node (lf 14832804051) (lf 108860778528776) (lf 14832804051) (lf 14832804051)) (lf 66528440148023)) (node (node (lf 6107144219) (lf 7600770210677578252312) (lf 6107144219) (lf 6107144219)) (node (lf 1564861) (lf 141300532297761) (lf 1564861) (lf 1564861)) (node (lf 122610245066955) (lf 137448483930126) (lf 122610245066955) (lf 122610245066955)) (lf 14020102025498824769596)) (node (node (lf 810742502202318980) (lf 8043591150937750011934) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99135754527527676485877768) (lf 738678859909857306) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1826977) (lf 9076897047244492931098) (lf 1826977) (lf 1826977)) (lf 3473693))))) (node (node (node (node (node (lf 1138823) (lf 3490079) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 9371783745845017919518) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035271) (lf 891801247240732698) (lf 128107132035271) (lf 128107132035271)) (node (lf 1777873) (lf 9002758795676143108132) (lf 1777873) (lf 1777873))) (node (node (lf 42333143965709) (lf 3375457) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719405) (lf 9371765740242601426990) (lf 3288719405) (lf 3288719405)) (node (lf 6375989263) (lf 1044943976006484038) (lf 6375989263) (lf 6375989263)) (node (lf 15772262573) (lf 134153707094086) (lf 15772262573) (lf 15772262573))) (node (node (lf 97316511015053) (lf 1144026468625399884) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639129) (lf 8855419042361449857082) (lf 12416639129) (lf 12416639129)) (node (lf 16443449557) (lf 135249057988616) (lf 16443449557) (lf 16443449557)) (lf 13798705064518622036022)) (node (node (lf 6107389979) (lf 7379454317788934766616) (lf 6107389979) (lf 6107389979)) (node (lf 1548465) (lf 1157502079175065608) (lf 1548465) (lf 1548465)) (node (lf 138003407855819) (lf 9224254820455253835790) (lf 138003407855819) (lf 138003407855819)) (lf 16980549821))) (node (node (node (lf 11208302727) (lf 3506477) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174565) (lf 9372062969021915398174) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 1157559255659610148) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443580645) (lf 9224263839749136498724) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479126669) (lf 3309929) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686377) (lf 9150512897748741242926) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 1157560359734657128) (lf 7583965263) (lf 7583965263)) (node (lf 8523751503) (lf 137455329034356) (lf 8523751503) (lf 8523751503))) (node (node (lf 12147957893) (lf 7600761199080276983824) (lf 12147957893) (lf 12147957893)) (node (lf 1126004373065261210) (lf 9150548940839411433544) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14430134471) (lf 8560036924712169029644) (lf 14430134471) (lf 14430134471)) (lf 66528440393817)) (node (node (lf 981886983952621706) (lf 6346391615862070296604) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1459212463857270853) (lf 909815644542287880) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241820701) (lf 7231862351899992031258) (lf 6241820701) (lf 6241820701)) (lf 2105597))) (node (node (node (lf 1188989886728962057) (lf 3227973) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 128104447385737) (lf 9150485872852442087464) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634058124478226456770) (lf 13288874054) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1908841) (lf 135251071254566) (lf 1908841) (lf 1908841))) (node (node (lf 1216014782356914191) (lf 3252619) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1548469) (lf 9372062977818008420398) (lf 1548469) (lf 1548469)) (node (lf 16174948497) (lf 7453124191697502322696) (lf 16174948497) (lf 16174948497)) (node (lf 8255348851) (lf 9224471030620763357266) (lf 8255348851) (lf 8255348851))) (node (node (lf 14429659271) (lf 6715398548333900709904) (lf 14429659271) (lf 14429659271)) (node (lf 16980091053) (lf 9150566958536455831630) (lf 16980091053) (lf 16980091053)) (node (lf 14564384969) (lf 9002956940865608237068) (lf 14564384969) (lf 14564384969)) (lf 2056315)) (node (node (lf 86441664369572614550798350) (lf 8043600157037493141532) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 179225630408775) (lf 1157532865769537548) (lf 179225630408775) (lf 179225630408775)) (node (lf 6376087583) (lf 9224119719063502241818) (lf 6376087583) (lf 6376087583)) (lf 3211529))) (node (node (node (lf 110512261243017) (lf 3293515) (lf 110512261243017) (lf 110512261243017)) (node (lf 12684992677) (lf 9298275998224501112872) (lf 12684992677) (lf 12684992677)) (node (lf 13758980237) (lf 17248993398) (lf 13758980237) (lf 13758980237)) (node (lf 132506789159081) (lf 9076707902657212792870) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16577454263) (lf 7896134305132256542774) (lf 16577454263) (lf 16577454263)) (node (lf 119861130453186) (lf 7305649318299359805448) (lf 119861130453186) (lf 119861130453186)) (lf 136905641074869)) (node (node (lf 1253513) (lf 9371873810140984098832) (lf 1253513) (lf 1253513)) (node (lf 17114325175) (lf 9372062999808240975958) (lf 17114325175) (lf 17114325175)) (node (lf 67626072694859) (lf 91268994875406) (lf 67626072694859) (lf 67626072694859)) (lf 140204578660539)) (node (node (lf 1351717) (lf 9372080982320913285148) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 1157532865903755278) (lf 44535120453701) (lf 44535120453701)) (node (lf 778329) (lf 9002902905366661087258) (lf 778329) (lf 778329)) (lf 3490065)))) (node (node (node (node (lf 9463472261) (lf 3309861) (lf 9463472261) (lf 9463472261)) (node (lf 100617059377319) (lf 7600977379558972555294) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147913) (lf 1157559254988521498) (lf 128106595147913) (lf 128106595147913)) (node (lf 1712289) (lf 115459727441956) (lf 1712289) (lf 1712289))) (node (node (lf 1207006483456327693) (lf 3490145) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 7583703085) (lf 9297996778346138517550) (lf 7583703085) (lf 7583703085)) (node (lf 122609439695047) (lf 1157562556476244038) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980418765) (lf 127556905664586) (lf 16980418765) (lf 16980418765))) (node (node (lf 114908697043081) (lf 5756068777307456864272) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622837) (lf 9298239979323086733370) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 78074720927756) (lf 1761367) (lf 1761367)) (lf 136905775308983)) (node (node (lf 120407194837147) (lf 9371765728147973521432) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515681) (lf 1157503178686709768) (lf 1515681) (lf 1515681)) (node (lf 9224371956933029675210) (lf 9076689875064563744782) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8523800671))) (node (node (node (lf 13355835527) (lf 3359031) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 7895990182247599030312) (lf 57727112224777) (lf 57727112224777)) (node (lf 58829174317131) (lf 17248337958) (lf 58829174317131) (lf 58829174317131)) (node (lf 1876165) (lf 9224281854147646013476) (lf 1876165) (lf 1876165))) (node (node (lf 6346382602072256233604) (lf 3285391) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12483739828) (lf 9150539919346505515054) (lf 12483739828) (lf 12483739828)) (node (lf 7583965257) (lf 1126035157578367094) (lf 7583965257) (lf 7583965257)) (node (lf 8523472943) (lf 9224281871739832057924) (lf 8523472943) (lf 8523472943))) (node (node (lf 14295474309) (lf 7379409277394614468624) (lf 14295474309) (lf 14295474309)) (node (lf 8389107765) (lf 9372081006510169096264) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061571270) (lf 108861046964236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 66528306077785)) (node (node (lf 10478164998020239958042) (lf 8043492070646436053020) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 117111747322053) (lf 1157552656710696968) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853205) (lf 8560027925209495666714) (lf 14832853205) (lf 14832853205)) (lf 3219847))) (node (node (node (lf 110510650499207) (lf 3162439) (lf 110510650499207) (lf 110510650499207)) (node (lf 8560081976655523119240) (lf 9371864816135868874792) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679437) (lf 13557047370) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 7748515307749944885286) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113809185431691) (lf 3408249) (lf 113809185431691) (lf 113809185431691)) (node (lf 2007221) (lf 9371864822732938641460) (lf 2007221) (lf 2007221)) (node (lf 63227757764691) (lf 6051225685288554807304) (lf 63227757764691) (lf 63227757764691)) (lf 8255332435)) (node (node (lf 14429905055) (lf 8855220860888101011472) (lf 14429905055) (lf 14429905055)) (node (lf 4228341807) (lf 9298239990318203011150) (lf 4228341807) (lf 4228341807)) (node (lf 16711885013) (lf 6125012664882062114830) (lf 16711885013) (lf 16711885013)) (lf 69827377979451)) (node (node (lf 12819095695) (lf 9371846795140289593372) (lf 12819095695) (lf 12819095695)) (node (lf 127007486189767) (lf 1098955282677243916) (lf 127007486189767) (lf 127007486189767)) (node (lf 6375989279) (lf 115459056353306) (lf 6375989279) (lf 6375989279)) (lf 3178765))) (node (node (node (lf 7379454317793297612932) (lf 3490125) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433647) (lf 7895990184446622285868) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 891820489163980868) (lf 13758931085) (lf 13758931085)) (node (lf 8855486620552901755048) (lf 9224471006431507546150) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1187857) (lf 3539325) (lf 1187857) (lf 1187857)) (node (lf 12819292327) (lf 9371909859828724056118) (lf 12819292327) (lf 12819292327)) (node (lf 12544308438262711230546) (lf 91268592222216) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1135043461982617780)) (node (node (lf 14563877001) (lf 9372080975723843518480) (lf 14563877001) (lf 14563877001)) (node (lf 516153) (lf 9372063002007264231514) (lf 516153) (lf 516153)) (node (lf 104575551798932480008470554) (lf 107761669537806) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 9372081034554964132026)) (node (node (lf 160532187643941) (lf 8043555122140730982430) (lf 160532187643941) (lf 160532187643941)) (node (lf 48933166964745) (lf 1157536164438687758) (lf 48933166964745) (lf 48933166964745)) (node (lf 729169) (lf 9224281848650087874586) (lf 729169) (lf 729169)) (lf 3473689)))) (node (node (node (node (lf 1155205) (lf 3227943) (lf 1155205) (lf 1155205)) (node (lf 127004935774343) (lf 8043735266125826129950) (lf 127004935774343) (lf 127004935774343)) (node (lf 119310502109321) (lf 1157562553523453978) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892581) (lf 137449960325156) (lf 1892581) (lf 1892581))) (node (node (lf 112709673787531) (lf 3195235) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702701) (lf 9150485876150976970798) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378728646) (lf 1157559258209747018) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1135039063198040236) (lf 127557442535506) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 7674566190327676371080) (lf 7526956208386795044880) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9150418326558640242840) (lf 9371864833728054919240) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 119311441748167) (lf 9002704739286475030540) (lf 119311441748167) (lf 119311441748167)) (lf 135805189939383)) (node (node (lf 102815008776331) (lf 7896161310237346398232) (lf 102815008776331) (lf 102815008776331)) (node (lf 2105505) (lf 1157516372826439688) (lf 2105505) (lf 2105505)) (node (lf 9224362949183415074970) (lf 9076707889463073259534) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1153061709118423230))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 7379517376979811090472) (lf 92919941079177) (lf 92919941079177)) (node (lf 1486246157188956235) (lf 1157552658723962918) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 15369543845) (lf 9076897052742051069988) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980775231620) (lf 3441009) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482805) (lf 9371909855430677545006) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 7231754255613330292744) (lf 14027448521) (lf 14027448521)) (node (lf 1648386739964330030) (lf 9076897071433748742214) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 116558702772356) (lf 6346436645261274316816) (lf 116558702772356) (lf 116558702772356)) (node (lf 12685107381) (lf 9371927886321861476428) (lf 12685107381) (lf 12685107381)) (node (lf 5973401625) (lf 134149814779916) (lf 5973401625) (lf 5973401625)) (lf 113643749955258445145505848)) (node (node (lf 12684861595) (lf 6420223628153316507676) (lf 12684861595) (lf 12684861595)) (node (lf 8412670172896167502018) (lf 1125988426656464904) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832804045) (lf 91269800181786) (lf 14832804045) (lf 14832804045)) (lf 3350935))) (node (node (node (lf 84122371432581) (lf 3293511) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417261) (lf 9150539916047970631720) (lf 1417261) (lf 1417261)) (node (lf 12249052440094493458444) (lf 17248698450) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1621361843598065704) (lf 7453376409769309945894) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 96217938927759) (lf 3506553) (lf 96217938927759) (lf 96217938927759)) (node (lf 1396149973103861798) (lf 9371927873127721943092) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 6107619411) (lf 7305604282303086018568) (lf 6107619411) (lf 6107619411)) (lf 66528305913909)) (node (node (lf 117659959279768) (lf 9371765723749927010320) (lf 117659959279768) (lf 117659959279768)) (node (lf 4228309023) (lf 9372081009808703979598) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 9224065669270903930894) (lf 16711884953) (lf 16711884953)) (lf 114248139091603013227069530)) (node (node (lf 270367) (lf 8043744272225569259548) (lf 270367) (lf 270367)) (node (lf 127008023109831) (lf 1157509776159227918) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967070879) (lf 137449289236506) (lf 14967070879) (lf 14967070879)) (lf 3162383))) (node (node (node (lf 10403029131) (lf 3342675) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 9372062976718496792620) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523139655) (lf 1044942876494856260) (lf 44535523139655) (lf 44535523139655)) (node (lf 1925227) (lf 115461874925636) (lf 1925227) (lf 1925227))) (node (node (lf 26939175854089) (lf 878288798956634136) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639543) (lf 9372062982216054931510) (lf 8120639543) (lf 8120639543)) (node (lf 14564368595) (lf 7748380183268449107976) (lf 14564368595) (lf 14564368595)) (lf 66528440377431)) (node (node (lf 2080612379) (lf 9371648634557661675544) (lf 2080612379) (lf 2080612379)) (node (lf 466993) (lf 9372081032898448162936) (lf 466993) (lf 466993)) (node (lf 138003542139083) (lf 127552879132686) (lf 138003542139083) (lf 138003542139083)) (lf 14020102025499227619420)) (node (node (lf 99517145063557) (lf 8043564129339985739806) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166948361) (lf 1157552657113350158) (lf 48933166948361) (lf 48933166948361)) (node (lf 1827033) (lf 9224317877447106904090) (lf 1827033) (lf 1827033)) (lf 3375389)))) (node (node (node (node (lf 1613957) (lf 3424553) (lf 1613957) (lf 1613957)) (node (lf 1035927981128999046) (lf 9150566932148176764958) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443769540) (lf 17248321572) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892547) (lf 7748524313849688014884) (lf 1892547) (lf 1892547))) (node (node (lf 86321394720901) (lf 3342691) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686313) (lf 7822347324439237607470) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378695822) (lf 1157559258746617938) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1135039062795190444) (lf 134155988795496) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 679963) (lf 9150269686876188377104) (lf 679963) (lf 679963)) (node (lf 16845873339) (lf 7896161336625625464904) (lf 16845873339) (lf 16845873339)) (node (lf 14564384967) (lf 91268860657676) (lf 14564384967) (lf 14564384967)) (lf 1117028512710705334)) (node (node (lf 837756402579759242) (lf 9372026936926361485336) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1663171) (lf 882794046778015752) (lf 1663171) (lf 1663171)) (node (lf 8389369947) (lf 9224470993237368012814) (lf 8389369947) (lf 8389369947)) (lf 1056893))) (node (node (node (lf 40134926082057) (lf 3522881) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335497) (lf 7600959370658021179432) (lf 101716168335497) (lf 101716168335497)) (node (lf 129207314784459) (lf 13153894433) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781959) (lf 111061815083046) (lf 16577781959) (lf 16577781959))) (node (node (lf 43432789811215) (lf 3178869) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363716799950966136868) (lf 9150666020136072118318) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948557) (lf 6051171642093026263048) (lf 16174948557) (lf 16174948557)) (node (lf 16175145137) (lf 9224317903835385970762) (lf 16175145137) (lf 16175145137))) (node (node (lf 10671562887) (lf 8043537100045640073232) (lf 10671562887) (lf 10671562887)) (node (lf 12685058221) (lf 8855401038958056620110) (lf 12685058221) (lf 12685058221)) (node (lf 8120901705) (lf 9002893890470824935436) (lf 8120901705) (lf 8120901705)) (lf 9445854497302812360888)) (node (node (lf 8117414157133615939724) (lf 7527055294175667142684) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412670172895966150788) (lf 1157515273583230988) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832738461) (lf 7748380193164053757978) (lf 14832738461) (lf 14832738461)) (lf 3514795))) (node (node (node (lf 110512261111941) (lf 3162443) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318390243469) (lf 9371909852132142661672) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849541) (lf 16375513121) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835899593) (lf 9224263840848648126502) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113811198697611) (lf 3244411) (lf 113811198697611) (lf 113811198697611)) (node (lf 16577405111) (lf 8855337975369133785142) (lf 16577405111) (lf 16577405111)) (node (lf 120410953392339) (lf 9076491713382424199176) (lf 120410953392339) (lf 120410953392339)) (lf 13724936101522781667380)) (node (node (lf 1261038684137005064) (lf 7600977371862391160848) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 12819325087) (lf 9372062998708729348180) (lf 12819325087) (lf 12819325087)) (node (lf 67626341195859) (lf 8560027918612425900046) (lf 67626341195859) (lf 67626341195859)) (lf 140204713140459)) (node (node (lf 1319071) (lf 9298140883638609985564) (lf 1319071) (lf 1319071)) (node (lf 8486430125394151096454) (lf 9529729038) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114587343) (lf 9076680874462378754074) (lf 17114587343) (lf 17114587343)) (lf 3326223))) (node (node (node (lf 13624369291) (lf 3490133) (lf 13624369291) (lf 13624369291)) (node (lf 104465417232526) (lf 7379517380278345973806) (lf 104465417232526) (lf 104465417232526)) (node (lf 52232104534031) (lf 1157562556342026308) (lf 52232104534031) (lf 52232104534031)) (node (lf 2056427) (lf 137452107808836) (lf 2056427) (lf 2056427))) (node (node (lf 82209907429036952849072140) (lf 927848737299611694) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 8043708259921224646714) (lf 8120639529) (lf 8120639529)) (node (lf 134704470319301) (lf 111059801817096) (lf 134704470319301) (lf 134704470319301)) (lf 69826975260727)) (node (node (lf 50031738724379) (lf 7822131139562495524888) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564857) (lf 141300800765985) (lf 1564857) (lf 1564857)) (node (lf 138003676356819) (lf 7453367389375915655182) (lf 138003676356819) (lf 138003676356819)) (lf 16980599029)) (node (node (lf 1026915284316102788) (lf 7379517371482252951582) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 114912455614661) (lf 10335035418) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810649) (lf 9224470999834437779482) (lf 1810649) (lf 1810649)) (lf 3490077))))))
set_option maxRecDepth 524288 in
private def p33467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150c2d6833502ea06bc3fc87b90fd6059401b8a031ff6047412a8957007228f2501c7a50f522bdc2a1830103b61e9c57c89c90b5a0cd40ba81af0ff21ee43f58165006e22243d58af512061e6c3068397072a01dc0068a710d0e2b9405884ab023617cc06a80d115d2173c5014a71806e18643d587a70f4a1834304839507221a7c538846f1ef310a412a8ae3007e28f2538cffb0106191c3d287a915ee1e9c57c87ab0f3629c434b869f0666187433b867f089e11bc336866b0e360f947fe90050dd61bb40958131131e27240ed83010a8616b439c81b31ef2233a802ccab18f632b436590038752400630a88431fff236444a4ffd8f4a1ea457b87a715f2240c3068609072e0e541c583850da61b545758acb02620ad419380771f560034032811b005e3ef27fdc7a50f522bdc3d38af90f5618343018395071609b434b869f0c3a1a043358473075e1bac5758ff98da631827fbc7a50f562bd430685fb072a0e1413f849d150e1aac5744ff5864a0ad27f9c67b0d9618527f8c6351e213fbe03d81a69fdb0bb438d4feb864a067a7f4c1cb03413f9e03b800c9e17114c7854fe58c1a182400d800f08513f8e0228fe190261f1646c87c48f631e9c3d287b10ed13d5640e8f5507913f7e1ca8385006a00bc13c4fdd8a4e3f327edc0331f993f6603d800c9faf1e942ef86109fab16d40c981be9fa70d7c0cb81d29fa316842e18fa49f9f0a7c0f9824a9f531e8429a85c30be51cde29a87a105ee0d5437e837b0e6e3ea441c4fcd873a0f8a7dec4bd1f793e967d281b29f9717ec24f4fc9870a17ec0e94fc7832200327e2c629077d3f0e0f0833b06b60e627e0c62b04013efe06080bf12f13ef61d7842094130e6c25b85d31f722824308843b0a9a0efa7ddc3af0b6e11ca7dcc5af0b620efa4bec97d017a26227d7c83706f5282625b8faf0c2127ce50480c1017e27ca504ca09017a2a4a7dbc24b04aa3ed631e82209f670e6c1de4fb183e609527d7c40109313eb61ce83d100193eae03b80ae91271f044494fa98f7623427d2c5f30ff2239c444459d8b3a3e92411c8e710453e962e18fa49f4f07842df80ad037d3e9629884cd0be613b44448fa391ce21e2447c7bf111e17ca437c89110dd23c647988f09c6338c42b48e2e9f43094c01a84269f3f18a41de4f9d8cfe1a727cdc3231f330b8c15a46698cd21d127bec9850daa260a412cf7d10492efe33f8698977b0a7c19f81f3177e2ef41cc4f97853e0cfc0f9826c9f2b06cc15f87fb11a620aa7c9c63d0c453e4631286229f1f0cfc14f83989f1b30b461783989f1700d40064f7587363dd27c4c2cb02693e1e1ae83269e63185479882089f0b032c7c1c7db10a53e0676988609ef70cd47bd4f7f902e1f6e46387da87b70e741ed4f7d91761ff27bdc79f0b5a0dec0d988371ef3239c3fc4f7786f622e445d883a9eeb14042724f73918e237a68ec2cb059e34727b8c8f311013dbe3d587a70f4a2d5c3548b4e9edb09d45f14f6b8d8e18527b4cf4f078d215e44288569ecf08240f78f659e3e204a7b1c0150a023d860b381369e4f01d47934f5d8f561e9c7ae84329ebf0b2c2808f249ebb113c34a4f4b8f561ea47a547b78f6e21327adcefd078d3d663db881c9eaf20741e58f558f6e21623ecc8dd0fb13d4e293803302b53d463d587a90cd619b41f28223078e08247a7c857110a206a7a6c01500192bce3d587a90c9a193c5794f4b8c9a193c5b14f49802a3b9a787cf0f0c293d1e46388629e771e9c3d2867f1e761da27a2c7b710213d0e1cf8f418cfe188a79dc7b11e76315a797c7ab0f4e3cba79fc39f0036118c1df4f3d8c7218ec655851319153cee08f8c029e7304cc0064f37804a003243ac88510e921ce45788729e6b00cc1ef4f338c2a3cc640a88dd112d3cbe23086949e5b08ac0f74f2b84ea08323d8c67f0b0e1ec2794c3eb078d3c9e00d800c9e4b007409e4f238c2e1eac3d4860d0c1218ec21086749e4313fc3754f1f91b2202278ec8d90f9d3c6e78484369e333b544314f158f521e9c28186ea94c70414011807501cd1ec653186170f561e9c34a86970f623c4e33d8c508f63095c227855b0f613b3e3258c94901b1c0456347b19e261ec444c8853102e20343d487a50c1a17ec6288ecf092e312423d83cb078e143c1f28f151e2f0bb438e4f158c2e08143d587a90f4a319c32286750446082c38086fd16a93b3e30b863b0c7e319c7718c611e22307c76781ec9e27218c21b8c509e231ea43d382cd0dd93c3e44e886708713c3644c8ee294c70e8453186229e1710dc77c83a890cf22144334f0990ce18543da889c94c708141c2839504f6183430485fb072218b431786310c4a09345318ef5092e107c6288c431d9e3174624847b07d628fa531cecf07220e54102824d18ce298c630872518b9298e3d587a90f4a29a453186a914653c1e03a8f05805e0032781c47b1e0310e477fc3cb1dfb3b744304efb886e0eb477cc85f1def23644214ef58f521e9429287189de701d4778c02b00193bbe3d487a71ddb0b3c3764eeb801e1884774c0751dcf008c0064ee580ea0032771c6c50c293b8630a83cb1dbf225c76ec8dd10a13b6e3d88ed99132185253dc7a90f4e29ec55386d515513b5e645847b192d3b5646388989da7237440a4ed1823e315a767cc5d0456307a766c3cd083d) (ReplayFast.packedGroup 6 0xcd43d9877d0bde23ac35d90098f7a22e2803c7a90f4a2cec3d58b390c960a4c17f869f0f36258c05884b30d7622dc3dd88d10e7214ec0988b34a00b1e9c3d5869b01061a7c3d289070f522cec59e8b390f3618341cb83950da62cd4098812b13a6264c0ec85ad066a06cc2a183010ff21ee43f588b502ca3fec527829300721aec4b184a7012a046c5998ffd81aa00327fdc7a50f4e2cf43d48b3b0da62cd41c887ab0d3609a409889d3066a16b43cd81d9010606cc3ff87bf11da1dec34f89070c1a0e5c1ca82551f9e189434a86811ef201dc00680b11f4700b408d4f798e8e1e943d38b3d0c0617ec1c58385064e165457e8751166d1a7e3d387ab0d36005c7bc469b8d3e186434d4f79803a3c8e1ca838b04d919d63d587a90cda019c33546738cea185c3394ef3974a2e841f58bae9dcf0e541c8824d04a6004c7734c318f561ea40fd81f30ce92bde3198af5803e0efa578c01715df00cc0064aeb8c4e1ea43d386ea95c7005c0064acb837e28f603f800c94071f8c3dd89c98fda058a4c7c09b0019255e1e4881f87561ca677b884e80bf1e943d48af70f4e2be43cd838b070a3ff402f86170c4a18b438d8b81194e329439486d30daa1c9c5758acb026204ac4e482b5131e16b419a881f02ca1fac3dc87f911ca06bc3bd81750e8e0c9a40fc7a50f4e2be43d48af700be18947fe862d194a1b4c57586d5159618bc304812b131e18c43068395072200dc7bc405f9ffa280c3d287a915ee1eac57a87a715f21e6c30486030d2e1a5402f881f0bd617bc29d853f0a862bac571898f075e1434368812513920cd43be88e502ce1ee440888b512ae240e14a86ba903f017c3d587a714061a543d287a915ee2be43cd86090c0617ec40f86d10da61b545758acb0a1a04ac0988461131e27240ed85ad066a240c3dc87f911ca06bc3bd81750b222bc42b5856d1921240e3d287a915ee0c040ed87eb02c1207e7fe87a50f522bdc3d58af50f4e2be43cd860d072e0e5440f89c903b216b419a87b30efa0ddc17f830111ca23b451e898f0f721efc45a87ff0d7606cc25784b301062b8c4ab80670239207e3d587a714061a5434b8ffd0f4a1ea457b8af50f36207c39c88cf11a2235c3dc87bb0f7e239445b87f11206263c0ed8165006e20444ab8a87852a12cc35d49038f4e1e9457c879b024a048c5758acb0b4a2356197877c903f0c0417d898f02462b2a3d9c3350b5a1ce43be88cf0be3239c472405f8f4a1ea457b805f147a0bfc26587ab0f4e280c34a86971ffa2be43cd87b715d61ecc46a89030e721b5456585f1103e20444ab80390256263a408c60d072e0e54408481f8f561ea45d785011e4619b22f8c7a50f562bd414987a915ee0bfc7fe879b006e08c440f88210f761ef445b87ef0d7617c425784b302ca2b8c4ab8063131d240e3cd87a70f4a2be43d48af71ffa132c02f8a3d05fe1edc3d98aeb0f562bd41498a030d2a240c30686090bde14d429f86bb15de2b8c45b83af0f76188c40f83d3046200dc21048d58f4a1eac57a82930f522bdc17f87a714061a5434b8ffd0f3618341cb839511a223543dd87bd116e208435d8231096600dc4ab8811815204723dbc6d30a76169439c84ef1f46233a3d9c05f0f561e9c5018695089e1a5c12b8ffd0f4a1ea457b8af915d61edc2818501194a31e436a87b307591ede3d28aeb0f522bdc22787a715f21eac336863d0c7219d41f283af0f6e0adc36a86ed18721ec4656867920091ede3db8c311e2a1ec463d8c7f0cf23dac44a87ad101207c23dbc3a70f6721347a281f080bf3c5402f47af9eca082a138c80f03d72214425405f8f4a1ea457b805f15c614fc3d582230f4e280c34a844f0d2e095c7fe8af9120609c456581f30c460ad418c87af0da62bac280812b0262263c4e487b3184a31e40f588110f6e0eb23d9c7a70f4a2be419a85ad0f522bdc18081db14061eac34b81f3072218f47e7803702ca1fac3dc87f90366020c7fd47af994a18f431c8c3919561ec4656820b0d9619e440a88190f5e1ecc46d88c90eba1c242ad850f09cd09c63d287a915ee2b8c29f87ab15ea12bc3d38ffd15f21e6c1ca83850daa0bec65287390cd618f44688c390f7622dc35d827104f62a1a02fca030f4a240c02f865d8cba188a02fc7a51206280c3d587a70d2e1a547798ffd0f522bdc57c8ca50daa017c5654ef38f521e9c30686090dd6188c1d7865d1de53ff63d287ab15ea1ea457b864915c6192c51e86471406240c3068609072a0e441c282b100be185c31786310852093401b806500aa019c1108957131e077414a84b30602150c0b287ed0f761f8c08080bb04fd017e3d587a7072a0e4434b869503e6095402a805f001a02747cb4ff791a623a2779c41f0f521e9c1ca83910c461bb432181f30499305e1d786ea95d301ec7784ae58d02187430c87ab0f521e9c306866d0cd607cc7dd869e940718643d287a915ee1e9c57c879b1406079c00e8ae91596080c36a832f05f61a1c15f8ae5105616a43dd88e90ef92ba61658a0395d21a0430c87ab0f521e9c3068603072a0e2c136869f08e6280c28586ea9407280c6304ae98d021e9448180171de63fda538c17f0ea2305a501c67f0c321e943d48af70f4e2be43068397072a0e441c583850da61b545758acb025604c409982b5131e272419381db0602)) (q (ReplayFast.packedGroup 6 0x26844b6806302390cae3d487a50122007c1cd84e90c5e0ef4310846f0656179c2f785310a7a2d9c4d084f102ea1e943d487ab16e61e6c3068609072e0e540b3814902860474213805f144e25b4323835708ed13c63d280910f520cac2988b670a7a26842f785e70f562dcc00f839b09d218bc1de862108de11842d2879b0c1a182430185fb072e0e541c581bf13ca0cd427885910b2a1d1c3bd88e50f7222d47b1811d084e25b4323890289e31ea43d28b6f0f4a1ea43d58b730f3618343048397072a059c0a48143023a109c02f8a2712da191c1ab817b08ef0a5435d81c511660cce479880286571ea43d280910f562dcc3108461003e0e8c1cd85a50f3618342fd832b066613c423b85f289e318841cd83a3003e1184048832b09d211bc3018397071617a42af81bf09e1157e3d487a50c1a17ec2af8b6f0b3a289c2e785c5892e2d522cec199031e003409f81368abf1ea43d2860d0bf617142e38b55144e126407080dd001913c62d287a90f4a1e6c30185fb09e22dbc2c8859509961d1c276877b1fee21ea278c4e90f521e943cd859d0b8e2d9c5138479828604da23bc4a709660dd45aa896d0932033c00643338b4a1ea43d2879b0c0617ec443888911161f0c3dc87bb10061fe443c88e50fda13c4276877b0db2132c3a38adb0b1e2dbc3a8856b0ace157c58981af181627940c68123144e26840e2836f02c10cae3d487a50b4a1e6c1c5836d066a0cac19989e5162629dc7d38175032a06347e38b6f144e171c1ba85f3110e1f0c40181c486eb1e943d487ab16e618342fd84a709662d544b680d509310246317862108de11841d1844f0b4a1e6c369853b09e221e443d87b90f762224474877d0eee0dd419a83331dde1e6c6458c9717a219f423b843510be1eb43e7809088ef11dc23c85f28c4313a43108675873640d2310cff90f4e1eac34d9025014a1e9430686090bf60e541c8838b0c42186c3188625083e19d43698c8b18f632941d2864b1496093412a8027002209b4006807900ea325c5fc849908fa2c7233ad0331885188681287a70f561a6c05284e90f521e9430685fb0d2a18743108681092e318436986d916aa2b6c33a903318e211ec63946758f561ea430686090cda19ac7cb8421001e19d402a8137013200327fcd0250f561ea43d28ff916e540d63178af49f8b007c7e250338f521e94306860907460e9420f8b2c8a230ccc3be88e511d21ee43dd888910f617cc27784830a220f12818c52709c540be0b28afd0365231646e88c4a0570e5c110815301b640aa816c3971f9a055406e902b83163f2279ac60d072e0e5479a806b0126033c08c501f8f521e9480f5029859e409e17482b0a04b0b3c0d850238f521e9431f871aa04301dc7e4501f8a5a1c6280ec16702b12bde1cd8af6a00b3bcc1fc9004a03701e4006427184e20eaa80cc64f14c9405e31a8200a02b00c412950138c96292a808c7a90f4e049409186ee9323183430484290f561ea43d2899f1342401c4c8500f807a2eba806c7a70f4a1ea45bb87ab16ea18343048429165e192401d8baea0171ea43d387a516ee1bf45b450078c923bcc63c900587da32227fdc7ab0f52182430684210ce61e9459689a114d200fc7794fa38f561ea433987a516e6267c5328b290c9e00fc5d74fa18f561ea43068609072a0e4412584210c7a19aa57bc50b15ed01363068397072a0e440268fa304953e5636a832f057a1ce441488e7119d3de6178871c9e4700c400646f78dee185278cc41907753b961d68c0f84e207ba59dc7ab0f5218f4120866c9673016402d8672966f08a461b4b3580722eba599c39104aa0934013800f00192c5e76f861495cb09ec13f802d1dc92b3e0ec8f94953b150c0b24a4f8c1a18241ca839100aa3e82509c62b0f561ea431e82390cd9258e30a8f19086902963d587a7072a0e2c34d80a512c63fc41364963814a1e9c3d5869b072a0e2c4b1826d0f4a1ea459d87a7167a1b4c59a8a13014a1eac34d8b3903e607ec52786950c962b9462e4963942602943d387ab0d361e943d48b3b1672258c0f981fb149e1a54325861d0cda3292509c7a70f4a1ea459d8b3d159e06c44e9c6d518c1264e016800c92c71e9c3d589079e461a6a34fc3a9038709c40f641b18f521e9c31686ec814b1e9c3d581b10f4a2ce430685fb072a0e14052862d0d2a1a04775827f093a2a743558b32814b020c3d387ab0d3606c401b8b37014a1a7c3d289070f522cec59e8b39072e32945c186490c962c5c527805500ca019c0068963132601dc03a8099052a0c047e48c0f17f2274c7bd81c314252cde3d487a516761e9c59e86d50da62b3c59a81310256274c4c981d90b5a0cd40d985430602059457ec7f911ce1faa0d8c7a90f4a2cec3d38b3d0f562ce40d886d5159e3fec802864b149d06c63d387ab0d3609a43d487a516762ce41ca8391014a0954527864b194a18b434a867f0d021bb4654900700ee3de2052c7a70f561a6c04187a516721e6c30685fb072a0e1432386250d2a19fc34081b113a602944b181dd052a12cc35d88bd0f7e1f9c07f80bb04fe127454e80c1166506c63d287a7167a1e6c30185fb07160e140ec85ad066a1df447687bf0ffe06c40ba83270b2a2bf40bf8b36a00f1e9c3d5869b0f521e9459d8b3d16721e6c17f82930c96401c05289d30b5a) (ReplayFast.packedGroup 6 0x163c27884550f7222d40488379023a3e5c4e987ab0f4a1e6c4a9890315b10de63d387ab089e1a6c2d487a90f4a1e6c30485fb072a0e44041826908b2092c43687bd0ffa23ac056837506f214bc23bc2f10e350de656a813113b10dd619a81b2812318342fd84970f561e943cd837916fa2dfc35d847b16a1013602886470c5e007c1d1839b0f561ea43d3860d0c12180c2fd8397072a0dd47de8501014a1a6c34a85a90c3a19fc34084970cda163c27884550f72222445a8091023a0254134804d0019024629a87ab0f4a1e6c04885c90be607741bc86bb12d502465a5896703ba024222ac4f10b521e943cd886b11ca02b423b845908aa020c2168f9715a113c63d587a5095612945a844778f561e945b68ad709563e5c041845886eb143c1cd87ab0f4e1e943cd860d0c0617ec1cb839516ba40d4230846f023a25a40ee84b3052a1aec45a88b90f721ef43fc888d01222d6c271858f0b2219fc3b58175032a27542d68335035d02b636a88d48123167c7d44061a00a3bcc63883f118f101463d487a709d2188404880510da60dd403084770c12183421087ab0f4a0e541c88bb118f6322c1f68b29015a13c452582550c4a3e82278c7ab0f52088c3258673194902b63d28905003a18c4056800c80c30dd4028853b0da60244310844f09d21e943068609002213c420f85391706329463d8c8b0abe0fac482800d00c2309c31880ad85961834301838b027a080c056859d1f4d01863d287ab1652088c00885a509d21e6c1d4884310961eb43da884f101e07bc0f682b70a2204ec259806112b913c63128eef0c4a004422787ab0f4e18343018c7b191617a430e861f0d2e059c006809d09e117a659d8c391706191c3d587a90cd619b41f28223048e309c1d4884310961eb43da8813109e203c1058209079207bc0f68287065e1cda1bac02500a21b4c04884e90c1a18241ca839108420dd40298539194a40542af45398f521e9c23bc62d0dd50dd63068395072e00ac08d80910c121084028853b0da6188427487a50f360e4434883750062051c0a2805f05ee11dc12985390246157c6448c79175e1ecc1f689ce8abf1eac3d2855f0c9240622afc7ab0f4a404c594453987220e5412986090c1a108400087a90f4e1e9437782011762329463d8c8b1872309c11483eb149511de29d86d309d21eac3d487a50f360e443238aeb0cd619cc3db8f3d1f9e3e5456a43758c12183421080010f561ea409d83750ce630c47d043758c12183421087a513220cac7d1900712ba071c525432b872a0e447d841c78c962cd2029c7ab0f521e9c312866b0c3a1a5a028c0910c42169427487ab0f521e94306860916e6242c23b8051134214f40298001000e04dc09d832b038e020c23380ad014e06d453b896d051e14e4011802d06ea10847fd8ee70c32187433545398f521e943cd860d0bf60e5c7e48499144e2d542e780bf0be603fc2b7888c838f0cac00387a90f4a242c3cd860d0c060e5c1ca838b08e606fc340817506ea14e408c844d16aa25b40c78195144e2c4c2e780bf06a217cc0e38333110d14e63068fca86eb001c3d487a512161eac3d38391004600b47fd8ee71f9e189434b432b8f4a1ea43d58b730c1a0e5c1ca84a709660dd45aa896d08ce035408c40538c420cac00880530f4a1ea448584e90c1a180c278c4730c060e5c1c58acb026d0cae3d287a913421eac31084e90f4e18343048603072e0e542108ffb165a014c239811d0d0225b401d8ef30c4a2bac34b8fa1176230c419540538f521e944858621002e263c274813680a311dc3d487a51216024431085a50c1a180c1cb855f13ca0cd427886d915b6049c028800d0a72289c0b3805308e6027404b8fab00ea3f222cec07f08e514e63d487a50c1a180c1cb83950a7200dc2ce847300fe17a421e807d17ae2d5408c80bf12d916763d287a90f562dcc041809d012e06cc53b896d0ffa0a3c25981030adf1ef43f245398f4a1ea43d58b730f36183430486030bf610845968539095e014c239808300ea3e9424c85cf16a9014e3d487a50c1218342108b2d00fe17a46028c0907da2e42028c7a90f4a27943d58b730f361834304813f144e01442108b2d028e14e42578b670b9a3e9404180530add01463d287a9027e289c00389e50c1a17ec011805116aa126421d8467034215ba029c60d0c0611cc00387a90f4a070402981a108762d522b7c60d0c0611cc21587a90f4a04fc513805316aa10ec5b7817b0b8e30140d784eb100215bc3e0888280a71ea43d2860d0c120e5c1ca805108420474596896d028e00ac05f8b6707862faa028c7a50f521eac5b9804b0046014c028896d165a29a433980bf0c9a2fda278c7a90f4a1884048855f13ca0cd423b890b0b4a13a43cd860d0c061df447687bf0ffe06cc0d7808308e6167409385e9001a409427845e982ea1ea43d28397088201f45b78fc902f6289a2cec7a90f4e1e9430686090dde31ec645813d002210845d883ed1659157e3d487a512161834301839707160484808812315b61b64278800d013611cc03f81be89e3322c63d860d0c1213c4029842089e31eac3d487a5165a0fb41f58bb1194a014433944778f521e940ec81db13ca2684808812317060cae36c8ada8123188427487a90f4a18341cb83950736007c317846f077a024419581db03ba))) (q (q (ReplayFast.packedGroup 6 0x1e6c30686030bf60e5c1ca839102ce04744b58087014a1884594855f0962094c12a85f30062079c00e8f25001a0afc12e882b0a021eec3fd88e9035e1de40ba85650b49188630686090852007c1d7813c865f191c3d287a90f562dcc17d87a716ea1b5419a85ad01f60e541c88acf02ce079c5c38255045e299207ec2fb03b2150c0b040fb8f4e1e943d58b750f522dcc04180fb133e076c2a183010c421e943d5801701fa2424197800c88ef1ea43d2864108ed1eb63f788bb10411dde0ed902e8e6f1ea43d38f208e67234c3f6462193c616b41ba8afd02c117a641c837a8b8b0e5c03a90208b4b1d1c2c98b6c89532c443a88b6c88b318a433540fd81fa00ac3068397072a009408d40fd804a1e943d5896b01f6267c01980fd165200ec0158b8f174a1eac3d2860d0bf6127c2428b5081fb00ac01986090c1a108422c8fcb01fa1e943d5896b0f522dcc07d899f0a86076c04187a716ea1e6c5a884a9158603041448beb01fe120c23d87e517de1ef4231888d014a16a42f944a9872a0e14108c211050103f63d287ab12d6001c00080fb133e076c0418a6500720a440128fa30b4a1eec3f1810301fa12a405d8b511f5a11622d2c0390f4a1ea43d58b730602150c0ed89c88b3b2d740988ad88ac318b478a45118f7e21fa278c62b0cd511663d287ab0c1a0e541cb811b12d618242fd84a9096212b45a88b29014a1264231842081f7020c3d387a50f562dd43d48b730f3618341cb839508b204fc0128145028e00ac1bc8a2500be1c745b2811b13c6075c17b83570a6a173437e896b0b5a0cd47bd8fa501f62ed222cc083002e1eac3d287a716ea24243cd800d065e278c0ec85ad066a0dd43ff87bf11da1df422ac7a70f4a1eac5ba87a916e61b4c36a8b5d02562b621f7c8f3105d0de63d387a50f562dd43d48b73024a40445ae86d30f4a1ea43d58b73028a051c02f871d16ca1bf4655432f8f4e1eac04d80990d3509763d587a50c1a180c1cb8395071611cc220807d00fe10f45b68119037e3f245a8896b13c6289405f817b17ad034e46b809191221fc2029cc4318920fac62e404d8f561ea4306860907224094026842101221894335867300a618f47e786090c1a10840698c4918860fb45ce40d38f521e9459689d315990246304860d009a108481280510f561ea43d28397072a01844828b29165a2c8c0488b81194a1b545668131025604cc4e78991060209745258293038e257408e811b010601d47bd800d01a2034c50683591531097602680610c12183421087a50f522cb48128091194a1b5456687ab0f4e0e541c88255065618c412e86968123180c02690250c121e94306842100c21ea459689050f561e9c1ca83910abe0954129801d0c62024412e86950d2e2044195826912ba2b3423986d517a203c45fc828f80fa264a12ec7a500a21824306804d08422c8c3d48b2d204a17ec3408497163a097456686d51dad09760f387a50f562ca43d3860d0c0604c40f989cf0d3629cc0ec85ad066a11cc147808304ba20941ba40918f521e945968bb10daa0b2c566404d8f561ea43d2860d0c120e5c1ca83910736007c317804d084e0eec1de846108de140408e809116e62cb44b6837314d2094c1978379174a1ea43d2860d0bf611542e243798f521e9430185fb07e22f246428c8301e200c45f5800d00f61644604856916dd0cbe1c883950f521e943d58b730c1a18242138b2d072e04744b6837314d2094c14a81dd095e1e6c30185fb19122ebc64e8bcd0d760fbc078803b116a22e45fb89a10f721ef4016812b024a1fe4446800d15b6279403d832f0b5a06bc2c885f30ac22dba1b9c64d201d0246317801f07361834304804d084e0eec23085fb092e4094026860d0c12109c317801f07360ef41ca8397077611bc08e837308c21eac3d487a507220244129837908b22ca43558a990426083c278847b19161c9438d8c8c89e31ea43d28c970e4a1c6c64c44598f561e94324896b08aa1eac3d28c8b174a1b5401d8ad90256267a22ac3f108f62ea21bccc8908f632521b9c7ab0f4a2c745a889670c922ebc652803b0daa26540958ad08123183430484270f4a157c6448baf192a11ec58e8a55007a259a026c62f003e0e6c81287ab0f521e9430686090bf60e541c88385009a0eec7cf866b0ce6014c23085010c7a18e424b8fcf0a5e09ec0488c4906e60de43558b2907862d921bcc7a516862b4436a8f3d193d0dce54c8aab07862ada048c7ab0f521e945b98b550d562b1a026c62f003e0e6c02887ab0f521e9c3d2860d0c12180c2fd8395070a01345b98b5f1f7a140405286950cfe1a0424b858f16aa2dbc2168c83193632442b584850d56302c5f78ac700f6264c13d404d8c8e01443d587a50f3618343048397072a013404880a508de3ef408e8b5d16b225a40ee84b3052a1aec45a88b711721ee43dd87bd11ca1fb4468883b06f22b4c1b9845908aa0c0417b89990292017a22ac7a50f36058422a44598f4a1e6c2a1873308ab266409181430292275450c805f066a0d5c1bd43738f4a1e6c1bc8ad308b21df41b983350e7227542a1845488b31e943cd85eb0b5a1ce44ea830108ab048c4cc43798daa0bec05685eb0e710246323862f07460e6c81287ab0f521e9c30686030bf60e5c1ca844f0d363f1434a85010c3a19fc34084970cda) (ReplayFast.packedGroup 6 0x76c2a187ad02c906a681287a70f4a1ea45bb804d072a0e141b9864b14d608dc3978c3903522fe2397c7a50f4e025c3d48b77009a0dcc3258a6b00ce268c11b896f03ba17b41498037072a0e14398872f02ca1fb446987e302020a0456487b784ea30ba3b7c08716791cd653580670ede268a118c2ff04610dce3bb8097081e00741088373046e059c034437397ee1e9c3d28395070a0dca04bc01d0eee08443d387a50f522ddc0268395070a2cbc32484f117ee025c036823706e730dc0d4c27506e5025e3bb84f10f4e1e94597801d042224341cb860d072a046405487350c6e025a054c01d0eee08443d387a5121a18342fd87b7001a0f7403c849c812f00740d483bb012e02a479c82028e6b01343d387a50f522ddc32490250c12180c63c850d0e6a2d823dbc5270eed1cd63d387a5121a0e9439a8b3c89e31eac3d4863b09e11dde1ca83850c1a17ec24f827f0ef917be2318079016117b601b87a70f4a1ea45bb804d072e18341ca85ef0bda12cc255896f167a046403280630152029c0418a6b134629e44f382ff06621dda3b7c30115390a4e02687a70f4a0a4c14a8a6b00ca25ba108c025006608421b9c2811591084602687a70f4a1ea45bb876f165e192430685fb04222fdc6448373192a126423e8b56842318341ca876f0f561ea42fd83850ce6127c108877d8f4e1e945ab804d0d562b221b9c7a50f4e18341ca8397023625bc02687a916ee1dbc5978649000224345fb8baf06e6018407886370776118c5e6476f8ede1e943d3877d16ad1ed645e87b391221f9a3bec7a70f4a01341ca83850d562b2401882808edf18342fd83d1093d1ce614a84b301fd058e0ed81628e6f1ea43d286390e311cd604b800c838f25bc0e38a6a8ddf021453c45cd992a1644606856916e1169603389a28b3b00440064565824e003229ccf390dd512c631384a98c72188a1b9c04d0f4e1e943068609072a0e4412a842714d60dcc597445580ee2b8a1dac01f00190de6293815486ef0e7400a840507750dd6319873681a7076c180854302c2034c39c437191221ffa1a8c63b08510cbe3d587a90c7619b20c7c40500dd06160c789e1139a06144da418f831e281c0bd8b0c80b7016c08e42fb859e0aca15fc7a70f4a180c2fd85950cfe1daa12ec62d0d2d07267bb86ba831f05fc0bc8a2281f718cc31140f38f4a27143d387a515922af45388a90809b40940268025071603ec30183970f4a1eac07989e3009a004415f81bf0f4e2dd4484800d1f8e3f545888b6d0ea232b433f876e809b0afc07d804d031e2f42026c1c901f61e943d580f313c61e9c5ba89090f520bec19786ef0a160974577804c865f1e943d580f313c604c429c42fb8f521e9c096812f0ddd063e0e487a50f5618341ca839701f604744b582bf0c060e2c07989e3037e24243048bb101e22fe403d82fb133e00ec594832f0002007c23984210d021244226818f01c90cbe3d287ab072e03ec301838b01e6278c0df807b12123bc217dc7a50f5603cc4f1890905f507263d287ab0c1a0e541cb80fb023a25ac15f8603071603cc4f181bf121240945d88bd101e22fe40e4807b14ca00e44cf82fb82420de400642bf8f4a1eac07989e30f4e2dd43d48b730da61b542ce429180f63c120e4c7a50f5618341ca839701f604744b580f70716180c07989e3204a06fc3d38b7512121ea45b98f9715b21b545d88bd101e22fe403d804d005e003400e826c8267004c00640fd84da1a5a07bc7ab0f4e1a6a079c7a50f5603ec1ca838b01ee03cc1368a7481e71e9c3d287ab16ea16b40ec80f30f721fe43cd87a916e623940568ad9066a1df41ba86d316ba04cc0e480fb121218341cb839504ae02144b58119023a008c00680fd076a09720e4c0f70f4e1eac07d8906835318dc1de40fd8f4e1e943d58b75066a16b43cd86030bf60e2c1c2807b00fa1a5c3bd867f0b2a0c9c25440f783ce03cc3dc88290f4e1e943d58b75066a1ea45b980f705962b6207cc07d001903de36a82fb057d03d619a85ad03b206ca079c7a50f5607643d48b730fd603cc4cf854306020582079c0fb0f4a1eac3068397072a03cc4b58167023903ce3d287a90f562dcc07e8b650a6a222440287a716ea16b40ec80fb0f3603cc1b782f700be05040b38a250b9a17cc0e480f901ea2e1a079c8cf0f4a1eac0798ad90f522dcc07e8b650a6a03dc41b87a716ea0cd40ec879b06f6115439a86fd00be05045128351055a2c4207bc7ab0f4a0ddc148828d14ca29d43d287a90f562dcc3cd845502ce03dc39c40fd8f4a1eac0798ad9119e20dc3d38b75066a076407d87a916e61e6c3068397072a050c0a48a2500be0bdc1ab837b08aa059c095811d16ba25ac29d8291051a1ce45328a7501ef191c19540f3906e20143f587a70f4a1eac5ba833503b203ec3d48b730f3618341cb839505f603f44cf81a90bce14d45b281430292289402f835706f6072405d811912d603dc3d587a506e203cc0e48143144903de3d287ab0f522dcc0d4853f165214d45b285e70fd603f44cf82fb106e20143d38b75066a076407d879b02860524512805f06ae0dec0e4829101ee29940338b8683531e943d487ab16e60bec3d38b750daa1e6c46787390fd603f44cf8889065e191c3d287a90f562dcc17d87a716ea1b5415b83350b5a07640d480fb1212)) (q (ReplayFast.packedGroup 6 0xa4c033896f134612cc1808543140604020b2c3a300c61e9c3d287a916ee2434026879b072e180c2fd838b078200bc16b8b2f095e192429f83fb1702216c42e88d31176222c43e81651e4e00345e6807b00fa30340df8c9513ce06ac2f9856316e21644265850109da2d820b2c0150042059216bc40507220e543d287a70f522ddc02682d70c9629ac129816505ff0b2c81342d780c600bc202816500421e9c3d2890d072e1834301839507160b2c793800d023a2f3403d896f037e279c310876e82cb1e9c3d287a916ee01341ca839104aa29ac054c64b18b9018e3d387a50f522ddc026839507221ddc03180a902ca06a45fb86490c962cbc535840504a906a63d587a90c76100c22c416581521ddc81287a70f4a1ea45bb83970c1a0e540d48211065605944b7811b006e103c17f42118c7e3bd20b2c0a916f601343cd864704220b5c0b280830e721ed454342d789d2018c0548bdb17ce1e9c3d28011002e04a40978b8f1772268c4f3803b007202140e1c1c3075508460d487770f4e1e944869030835302a45f3902517f21e9c3d286090c0606a45f941658f4e1e940b28a290422243400680a91772018c3d387a5072e1834301838b05ae06fc5eb89e702f6021c5b88b3d088211ca16bc7ab0f4e18343018395071601fc0d6c26d08e61a6a0b2c0a900c608443d387a5121a0e5c2fd839507160e140e98fe7001a2ee40c589e704da1bba054c77704221e9c3d2890d0f520e5c30685fb072a0e140548165081e046c4b781ad05ae074c0a1814115f21c748058bb501e211545e942d780c61ddc0548165081e0e441ca82d706db092c197c625065d0b5e3d387a5145202a43bb860d072a0e5c0b2840f023625bc05f8b57079a0844118c2e902b506b60318391072a1ddc0548165081e1e943d389a30c1a0e5c08d896f08060dcc118803914d6092c10280f10f522ddc2a1830103ba08442fd838505d2058457c81530fd21fb40e988f311a605d441787fb05ae0db41a681ad162a06344f343738f4e1e943d48b771346150c180877701520594207860d072a0e5c08d896f03ba18ec1e082110bf60e1426585271fba05845b481550fd2074c47988810a2a170c5b885890939071e00b813a82cb1e9c3d287a916ee01340b2864b14d60844031839507221ddc1268643070a0ba413f822082cb02a403187a70f4a0e541c88c2502ca268c0b38baf04aa071c59b8a6a82cb1e9c3d287a916ee150c0b241c780c64094652877704221e9c3d287a916ee0e541c8864308ee0ba4653821f0e4e09542d28165838e00dc2f68164838f018c3d387a50f522ddc02683970c1a0e541c8811b04aa071a0b2c7a70f4a1ea45bb8301170201343cd8baf02ca0a4c3f88891117a1aea054c77707821e9c3d287a916ee013459784af0c9214fc05483fd10ba22ec3f782ff17020dcc4d1830102c90dce3d287a7009a1ea45bb8b2f0c9202a417f8167175d0bfe3d487ab0eee18ec33586290f4e1e94486821107c2409430486030a4e08c4286801102ce04dc79a800c81531e9c3d28b2f00c61ddc3d487ab072e18341ca8391006e046c4b7803d14d6095431d80978c4a19aa031c77704221e9c3d287a916ee243402683970c1a180c2fd8395003a018c08d896f012e003417f8b2f09e219245fb80f1179a02a47f380790b9a327217fc2ff02ba025c3bb90250f4e1e943d48b770f560f941f1863b0c56100c336822306e62fe45f380470f9a20cc42683ab0dae0b2c56e43738f560f8c31587a90eee18ec336840306e60f9417f815d04221e9c3d2890d003a003404b860d072a0e5c031811b12de079c1c280f10a6a17145148279017a2b2229ac223204a1e9c3d287a916ee0e441c28bc717a2011c3e68833109a0ea41d5844f0dae03dc5de8adc87c70dcc17f82110f4e1e94486801d001a025c3068395072e018c08d896f0f522ddc0268609072210a4129863714d608040ff864b02562fdc1df80f1013a2f321b9c2ff04221e9c3d2890d003a003404b804d0c1a0e541cb8063023625bc25981dd0eee40943d48b770f3618242fd8385142610a41b983cd16d214d41f181d30316065c0a0819913ce2c5438e8b7106520cac0788fd087c718dc50982ff04221e9c3d2890d003a003404b860d072a0e5c031811b12de40943d48b77009a28a40ad82f1065603c405e8ac9041e29ac10081ff0c9604ac5e6809d077d0dce50987770c860bfc3d287a70c1a0e541cb8063023625bc10890250f522ddc4868b5707c6050c2968a29017e0cae5fc8bf70e4a2fea17fc2110f4e1e94486801d001a025c3068395072e018c08d896f0eee268c01d8039165e29ac17f8643047240341b983cd0efa083c815832a86e740b4195c137026a0ebc19580f685ff1e943d3860d072a0e5c031811b12de07743d48b770a860c040b087f1112222f404b803914d6013425982950f360e4412986470d75025e0318777012e284c31582ff080613c217fc0970c7608c4293902517621eac3d4866d04462e5c3d387a5121a1cdc5da86c52016082c40e8833113e188c33b861484632e848128bb10f4e1e943048603175606a628684eb16c1025e8128bb10f4e1e943d48b77009a0e541c88baf0c961c945358bb504a614b47bc406383ce1e9c3d287a916ee013401b8097052606a4032806314d6268c32582ff0462) (q (ReplayFast.packedGroup 6 0xbc34a8697001a02ac239802104d913c61ca838504f613c23fcc61f00e60034158812702a51fc618c82b489e318342fd84f08fdf2a343a78ac08fdb29445298649147d1fa63d487a50abe29a202fc7a90f4a017a3f3c7ab0f522a9c552864915251f963d487a50abe2d523e7cb430d522cfa278c4970f85017e278805f0df61be4541405f8f4a1ea4278805f0dfa2ada3e1c02b039603b23e0c8dd11551efe7ab820c8f6b01cc076819b0f691ef63248a5c86eb32ac650837518f91ed6039861f0f691eee44f86148f73225c30a47b5856600ac0e5800d025a067a3d6c50f07951df6039861f0c1a182420f8f49084d1cde3aa875100c51cbe30185fb072a0e2c1c283270b2a1cdc6368c51180615b43be86430c7e09ec3978c668efb31443d387a50c1a17ec624849708f61dde3988b4b0e9e2d22397c78d0e5d1dbe0078f368e6f180c2fd859507160e14193861d0c2e31b46288c030ada16947ae8863118e22643b7873715fd1dbe628860d0bf6125c31f8ff318cd1cde2d287a51ede1d3c5a547358c3e185c00d83ba8e631e9c3d28aff160a1d34581472f8f4a018c55e875115211c9e353894f017e27e2377c60d0bf6190c24b46b387d60ea2310c23703fd169635786ab009903764a5895f018624c2039c61d0c2e1eac3d38395071601cc2d286950d2e1184227826d18a219ec06e8be30102120421a8863118e22643108c6d1ed63fc463046218c3a1e9c3d2876b033a1da206ec7ab0c2e1e9c30e869500e6118462885a5072a0e2c34b826d0f4a0e5c30686030bf601ec0df80dd185e190c3208c49092e319c23d80f30ed23d7c2c840f3980631443d286030bf631b42ca856d0f1a2d2a06ec60307160e5c2d2807b037e300c3d586170f4e187434a807308c2314433d844f0f5218342fd8395070a081479d827b18da0c9c2ca856d086e218446e885101ba1e3463386390c7e3174624849708f60f1c5a28649168d037603d87a5009a03cc0c286ab01ba2d2a2e1c6151dbe0f1a2d2c0730c3a185c3d587a708de1a52039c5c300ea2f8c03c8c5100e6317462187ab0f4a183430485fb072a0e1424e827f09021694624841f07d617365498b1d0d522c622d2c39500ea0e1413f83910716190c31f8f8d0b4a319a2e1c61d0c2e1eac3d3860d0c06170c23986948b8701cc62e87a90f4a0e5c3068603072a0e441c5838500fa01fc08c8be3037e17342e1827f090a3124321863f1f1a319c7b68f3b18da1e3456390250bdb1c9463045cd8c3a185c3d587a7087a1a522e1cc0317c60e5c7e48c5d188618343048395070a09fc2e18c2f0c86312420f83eb0b8b27cc4ac45c3872e3f241c583851eda3cec4fa89c1064e05e4544407398861e9430685fb072a0e441c583850c7618f431c827b18923e3463385a5178a170c628807d00fe2f8c24f8f6d1e76121403945c38f56183430185fb085611ec229849708e62cc405286a9153516963d2860d0bf601e403a807718a212745f18f6d1e761204039caab0f1a31b2038c073000201c22b1c2a1023114fe33d86b5086a219c45845358baa1e62278ca85101a2ad2276c6b30c961c12212c2e5056a0d7c0a944238846181c21244af897a16c43084477898a046222cc6e90b721e221fec7a7061e1b8c3a043fb87320b0413643e3866a1dea1dec0150c523c621b9c62f07750cae31783be85af151c2ec84b70c210a2e01580e285130a244a8828b12d50a2614a8289158506ce00e8fc082cb077404385ab036503de1d0850309c9018e031802b01ee005c0318075065503de07b80110c0618340b282d708e6018c03e80f700460cae3d387a5121a003216bc04d0f4a1e9c59e84ab01ee1ea45bb87ab072a0e2c34d826d0c621a5430e868105ae25bc1958065048e2cbc3248c5c865705943d387a50f522ddc02687ab14d619b4325837285af03dc01b806301761e9c3d287a916ee01343cd81dd052a04043f387e5112222ec45e87ef150e19243258735165d03de0b287a70f4a1ea45bb804d0f561834304839507160b5c59e80f704da0cac31884290d2a2cbc340864906e7325463c845317990cae32387a50f4e0b5c59e860d072a0e5c08e896f03ba059403180bb009a1eac3cd8625150e1a5445e868111221f9c39c8c4308a6314216bc60d072a0e5c08e816500c61e9c3d2890d0f561824301838b070a11cc03e868105ae00bc24880e704f6190c1ef84290c4a284c07e42d7809a1e943d3860d072a0e5c08e896f09660a540ee816500c602ec3d48b770f3618242108b2f0c922a1c45e88910fce310c62483ed020105963d287a70c06018c00f82d700f60e2c1cb8075037e279c30683950f521eac0b2832b023a25bc02681d901761e6c3238a87117a22443f38739010a29e40438b3d035218a43048373077a19b47de8f9702790ef602687a50f4e18341ca8063003e0b5c0b2807d035217ec1c2863d04f6125c56486ab16ad0dce031801f05ae01f40b281a90c521e9c3d2890d0f561ea430686090bf62cbc1de866b0a0218e4297849716d22d5c1e18c48865718a420c86730cd6091c30e80fc85af018c3d387a5121a3bc2149cf55041505960b287a70f4a243400f800d0056018a0b2c16500c602ec3d387a50f522ddc02683970c1a1824301838b00ea01ec0df89e703b23174324864b165e29ac2138065006e) (ReplayFast.packedGroup 6 0x30f43df8c8e81e7016c30e80f3106f1ec461740f380b2218c2fd860d0176127c054863901e6319a1eac2d50fe10ece3238395070a016405d827900b601cc30f860d0c120f543db83b287ab191c05443b384320f541e9800d09c60ecc41b4397872e18341ca811b001e04623f6c6430c7a01cc30f860d0c12107c21380271e99193e39287068c9b1eac3f6864d0c9e192c58c464d8f561ea45a6864d1635205602c886300b618743d887a90f4a19146448ca9192a1a843a6843910c22374428881507963cac28782d50e39210e116820a90571624226481d95021cbe3d487a515561bec55346f980b61874278c7a70f4a161c3b443b1915e232207ec8af11c1017e006812902a9016e02f805b0c8618ec397405f80b2016c32187b709e202ec1c28395050218fc31d80730c3e187441583b100be329c37b84811932113442180fc80bf016c31d86430c7e016405d8385072a0a0427887b71056017c1d8c7a90f4a30dc61d86f70df2226207ec82b00b2016c32187b701760e141ca82810c7e18ec039861f0c3a185c3d587a70c1a18241c5889b00be329c10c83d50dee120464c8449001a3f941d88429002603f237bc7ab0f5228b4553864b1549017e415805900b6190c3db84f10a1e02ec1c2839505021ea43d2805f05aa3cac40e8833113e22ac37c804d158e1a8c37b46f98f561ea437c86a7157d22ae3d487a515561be4553489b8f521e9461b8c3b187a1e3444cc04d158e192c51a482b80b2016c32187b701760e141ca82810c760f3c4154883809a2d543258a5489e3016c32183950c7601cc30f83910bda13c2421c58d1e7513c602c805b0c861edc05d8385072a0a0431d84f107a620ae10c8c5c89e3016405d8643070a0e54140863f0c7618743d387a5156e20ac61b8ca70f1a13c465445ed849a094c009855f8052003202dc8430c82212c02c88430bf602ec30486410a5e0e541c2827f00b6085c10a855e80b701cc30e861f0bf6183402c80bb093e016c43184490c7a222c30485ed084e220c44bc0270019222e2428c889107183430483b1083d220606080c3126508663d482188fdb1eac3d487ec9097212c633487f9912329c2898c9c9087210c31c80a98e5e02a443dcc49090a0162054c0590f6e02ec1c28395050217ec306849f0f561ea45528aa7015228b2421c87b18cd13c6278876a843308644218a330c9228aa43eca610c92290a43dc6090bf614bc02c80bb072a0e1413c87b7109617ec30680590176127c3d587a515422acc3538ab69097315c2898c488e5f01cc30f83950722093439782528bdb1ea42f6884a90f3187430b87ab0f4e0e541c5826d08ce1a52431c481090a320a42ec2cb05651ef616582b08bdb1ea42f68f4b0f79212e2f68b270c96290241cc1f1101318547ff8808906f0044214482f856e1bb2408c121033d20363d587a7009a2dac3a78b068b9b1eac3d285cc90073da41064801918e22b23fcc6790d961e343be47e99da621123aec6cb0f1a1d723f2d00107591f3e33e856d08711df63ae8edb11bd1c5e09581568dff19e477046ef802e0e5c3068395100508663d587a91071084e015883681db2d5455386a91699016e3d587a50f9e2a8202cc05b17c603b46018ed10f4a18743d387b50c8631243208c670c7a31743b4855b0c2e161c3778c510efa016433d847b0432084c3f28f5d1002218c37f8eda81db1ed43208c670c86312431e8c5d005a1e9430e87a70ed21dac03986090bf616340cd858b0dde315c29780ed0a26086438b47b58f4a18743d3876b072a0e441c5838509e23e3238bc02d00e61ea40768213105e1c5c3538ae70df62d0238bc7ab0f522d8c37d8aec8bdb1eac3f4455f8c3e01cc006839507220ac410d81f71095016630f802d00e600341ca839101ce0ba4158821b03ee01647db44f1864a3cea02dc395070a13c45f1855f0c8609ec3da805a8abf1ea43d2855f1e2e0e2c1c287170ff1157e6248c6d0c3a185c3d587a90f4e1e943068609072a0e2c633878d101a18f462e86950d2e11842338c43083e09b41f5855f03e62cb437685ec901b31b4633878d0d9631243d28395070a09ec322887b10f20b54406881118ae144c42e48118c3e139c21d881090f701cc287802b10f20b540a7870901da232c23a885a90f30e2c1c287f9856a1fe4193485d809a2adc38486ab1196216e42b83ca8fd3296c7a58b248abf1ea43d2804d0abe1fa43268b2c909700447db47b580e6187c30e8491005e1ed4226482b8f561ea441548438c96193454b4839957e28c43278a948ff3072c01587f8906f072c0ad482f8f521e940268b670c96297a415cab5145e192c559482985da0ad2099c24d04a60154099405b80e6187c30e83970c1a180c2fd8395092200bc226844901ce164c293800d07ba028c02d482585d20ad2410c8971dc52046039861f0c3a1eac3d483970c1a0e54224802b01ce00340518b390239203630e86170f561e9c34a480591361852401c057023920063d587a910022bcc56f864b15c120063d587a9147228ec3248a368fff005479b47fb9e66082a397c0131e6d13c630e86170f561ea43d387a50c1a18243978be318da3144278863d0c8619043778c5d1892319c23d878d009a2d543248725163a318434a8c17083d13c6039861f0c3a185c3d587a70c1a180c1ca838b09e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e629388d307c212dc1f084e70816296a05ac0b9000602d2543c7710ed60d9c29a4a8586121d02541c3e504461a7a53cc07515c529d676c86151e8e07ac21b855b14e929de28088b094eb1394539c4e9075929c629384e694d718a420183ba94d3162c2724a6589fa139246cc3e511b1297e1e58a418a1e290252dc5730afe184252ac01b0775294e27c84e494a314042714a4389fe138a520c55b09cd25b676c86151e8e07ac4b644d389a60eb2083c107015d28ee3e380429473185423e885a94670c944604a31823e36a2517c44f138928a642b83c8944f1e2c384423d847a08720ddc1a103c206ec3084a258e8219ca50cc6270c452836391866c9407106445849f9802a10147d949e7860220fa4f2c3ff07bd278e31d840307bd278611481ec93b32c5c4e749d5802a22c24e9c4b50775268e31d89a2939f11ec1e549cd8ab610e24e4c3e509d222c24e2c01f0775268e20183e093432c5c1e4499f8a921d024ccc39b0c52188a4c9c16713230044037498f9df210d24c4c22d1e6125f61148f3092df0fac1e4496d875a134c21b496b87e20f2236ec7250db925a623e8eff0869257e0e5828a92bb0c7c159495988ea258a4a9c5570275253e15b86f092970fb41e44933859e231a46cc8d907bd24c611781ec921b01ec0e587c301ca09dc08e490b85d20882484c3191049241e1748ff4920b01dc00d839b001903ee1cd80fa9207006c45748f38e4a239e3dc88c50e0d239616a8ff491bb18dc01083be91b311d421a48c7864a0aca460c077036a0692457c39d115d22fe202802900d522ee08f8dc0915f00cc7f348a388fa0f2a448c1b5002e04f21fdc33f07f51c9e0ec8fa48d5f1abc393405180a2018a442cfbf12f91e8602a8f50831f00540c743e38f3e0f8a056c7a1015920ce1858f8e8cd31ea433441af83b206ba3c8c79d0f21040e0ee810281ff077407f46bb8f461aea0b0c1db02c1057e0ed815e8ef31e7c3bc477b8f3e1dea403c891100d1f5641987d48f9b20cc3e647f5910a1fd23e9c8850fa51f2e44287ca90db22ec436486b91ce21aa450c8af11811f4646387d0913b237445147c791ba1f1a446c8d9117d222646c88a08c2b227430a45f3911a17ca443c8890be520f644385f286f720f41bd483b90760dea470c78d0cf21ada46fc39b1e4d07160eb81c48203077408045358f4a14d222cc7a708b1158e0f2856288ef079423b45ef803617ba1b9c39b06e50cae1cd832a8e73077439c48d78f462a1a46ac39b15e9234e0198fdc91a3015480f48cf87363ee2464c54d1f7922e60f08fd4916f077c7e948b3897a3eea458c39b1f3d22b62d28f6e823b079408e411783ca045a08ac1e50229046e0f2811a87770e6c1dd411983ca04620dfc1e1037d11261cf84488d871eac36143b987360ee21dfc39b077d138e1d084e289c30e8427043b787360eda1f0c39d07c10f761ce83dc87bf0e741ef44e587421392223c39f088d11361cf844c88970e7c22548ab8d023cba3a2c7a90e891e663d287988e871ea43a147418f521d0239fc7a90e7d1cf63d4873c83a7077c0e947978f4a1e5a3cac7a50f291e4e3d287928f131e9c3c443bd87360ef2449c025203920fe1bd85f3112620fa41ac83506f521061bd8841107d227e0e580e4913700bc7e648998456082a3e1c07b0f85225633e85130ace3c02250c6151daa22b224dc2751c790a0e25085f9093509f613e83810505222e27483aa90f7218421c4879942601543d587a90cda2cec7d0486380461672428c3c710573b74405481f901207b240ec8950c29139e1d084e6902b19ec7874231806208c23f6c7a90f4a01345aa864916391f7e431847b17dd1f7677e84388f6b207c1e347778e520ea2398c20b0e5f0b5415845ed8e621cdc2f646f980aa1ea43d28fec876701343d587a7076517b63d387a50eed0ece580874f169d0e9e02a86228503072c7f74217801e3f9a0fbc3eb026713ac1d540d387d60e9a054c8330fbd01ce44287dc80b7004479b405984563b9202ac0a900e6187c1ca839100aa18f410b8215001a0ac40fb801104a9015605480730c3e0e541c880550c7617b202ac87b00b21edc2fd860d0176127c1c283950502016c05480730c3e18741c8805510560ecc069864702661f9a1d9c61d0f4e1e94192876a80ab1e9c30e86170f561a5c1c5838500b21edc3da8327056617ec30680bb093e02a402a864701a607cc43c405580b202ec1c28395050202a4039861f0c2e0e4412682531e2207cc0fa8a7b001a329402a87e6815302a432185fb0c1a016405d849f0c7a1fb41d986f910c6193462e43b381521fb41ca838500b202ec13f86430bf6183424f86410c7a1e941d982191116329c654878d15550ece054863d18ba02a43f686430bf6183402c80bb093e03ce2d2864c81530ecc054863b18b902a61d9805b00b202ec039861f0c3a1e9c3d2860d0bf6127c054882b01a6162c3b440d38bf6183402c80bb093e1e941ca838504f21edc4318aab0f4e2aa43d58aa501e618e40698c6681e7205461b40d38bf6183402c80bb093e1ea4553879b103a1cbc455885115420ab40a48a7b01a62622054c0590f6e17ec30680bb093e0e541c282790f4e1e941c580f30df202a41938639056a0b5443d8aab15522a24428874f196121463d387a515562aa454488ab0e9e) (ReplayFast.packedGroup 6 0x1a6a031c101073a01ec00686030bf6163c3068395029e0a2c0d0809f00220472026c10100aa18342fd849d1f9a03b4031804d0f4a1e6c1748149029e26544c589fb157a29f455581db0a86173c2cf80ad094e17c444340a58c061d1c2fd858f070a0e2c5588327009a1f9c080839d00aa1e943068aef056200cc1b6849d132a2a9c1ef8abd1556028c2398ab5014a0cbc51a842d1d9d0db60e5807b15d2054c377828a81470e741ca839100ee00347f28019001e0db2050c0a101461a6a55ac7ab0f4e183430184731f2e1a6a558c10111a20ad463386cb0fce310c026867900aa1eac3d487a705aa2ac4630862d0dd613a44028615076207ac38283ab07ca19243358c5c95630b5463386cb0fce314433c874700aa1eac3d48ab118ba189433583e516222aec62b856715692aee55d84e29623310c2748abfa0020eaa55dc50f15521c2255ac6d118861e9430486030bf6163c62b850d09d62d6a54fc6a9153d1f9e08081a918ba015455d87a90f4a1c6c6338abb0fce2a668128c608fcf1ea402a87a50e360404577839d0c5e188c33f86770e4a1b1455a8aa7005e1f9c3dc805515de2afc4b38a98957f231444e805512ce081c3818a939526195a076cabf0f561ea43d280ec954f2afc3d4860d0bf612744ca8aa69577040446882d5156a18bc3d487a71dda318255ac10103523174080839d0c5e0154311867f0cee31b4558cc670d8e1c943c68aad8e0a2aa61d88804953306a43d487a5158e01341ca83910c96192451a8ab515312a7e3a78aba94f732742758ca494c71eac3d28ab1155a1a9c54f4a4f8a5a3f324cac39507220e2c1c28f6d1f19259e636878d18cd07d60fa8013065e10a2485c10100aa22b61748aee8def03c449c44ab8f5e07b2144c7b9113a195a080c1010c4a1eac02a87a90cd60f943d3839507161bdc2558289142609b434d844f1892220e23d867b0fc73d6c21a47df98da318436385c28513040431287ab00aa1ea433584ab0dee19ec336822307ca1e9c1448c490fce0f1c42988591e8e3d6421a820b089e0b5434d8f9705611e8633f899889571ea43d5805502021894336866b095618342fd84970fbe1f8c1238a6311063db43d08c4891071f7c3f3c39507220e2c1c28f8c8fc71eac3d3860d0c120e541c88421049611bc134869a8fbf1bdc3d581010c4a12ac3d3887908de006c34a83bf0cfe312430685fb092e11ec3ef803112091f7e2fd838b070a2bd419385ed18d91ede3e688588f431ea43d580550cda0e541c882050f42092c53187de8def12ac62841018956040462845cd889e1a6a080c101051311ec6244101962218bc1cd80551e82040210cc2370431040637b8b110c1a18242fd84ab092e1f9c2e68427002a0e6c02a87a90f4a3174636810104321edc5f180230fc6220a080cc6d0b9a0154527806500ce1f8c080890b0f6d04063d587a5051200dc08047e3915a1eac1c583850d521d341d98b25168904063d487a5009a2d544b389950966040418085430fc61ccc0b146f79622183430485fb0956125c3f385cd084e00541cd8c5d0dee293c53d8c6d15131e9c55487a515560e2c1c2874f0e9a2a245518b25864e2c760ce800c94f718342fd84ab092e18bc02a87ab0f4e19fc34a869701f631842378f9714f51f9e255860d0bf6125c1f28c4908f62c743f38c5c963b317430685fb0956125c4568c4908f60f9433d8b110fda2c7463687490e9a3c3a58ec62f073601547a04abf8b4a1eac3d487a5157e1a9c5634b118c12183420f85fb0956125c5884b1b8ab61da258cc6310d292c566478c7f07d632a2589c7a90f4e20bc0f741ad8f561e9c3068603072a0e2c0d644ab8fc221ac25586090c1a107c588c0530b992c36340807908ce1122583c681152b0e7c1d34219804e0872079c0f3043117363d587a50b9a169454a86a7153122ae30a81eb1886014c1d4486b8fc21a0402a87ab0f521e9c3068609072a0e2c312866b0d2e1a54336842108ce091c13644ab89561f8631788aa8e730fac39c47778e520f1a255c4ab08ea014c6218c490e731ddc1e345a98c62188a255c5fb0c1a127c03e8681073e1eac3d38609072a0e2c227869b0d2a18c4317826d083e12ac2d48b070e7200b4011886a8e73015410e8c1f0e721f82583c055020a035410e886b8fc22e4c60c822d18491f863f08baf04562e5a3f0c229045e30da255c7ab0f4e113c34d839507160e7c215807d0d021a54318826d0b5212ac0508ffc8957020c304860d083e02ec255806100461ce6007806c8b530e5459944ab8f561e9c5228a49127612ac2d4873908ae21ac3f04b058d021122581c3090e852c0600380030232045c152806e95ff06fc1a0813a95fb16ec57cc33b037d2bd62d7859495e700841dd4aef806a0882576c27d04fe00d414c821e95d715342a283da8ca71c943294ae787ca19ba56fc29b02391c1e391870695bb144c1e54adb85d2086a56cc513139d21a623d84348fab1f544344ad78a1e2b5627484e295a7162c2734ad18ece0ad2567c3a11fcd2b361d08fd895970cfc14b8398959300740ff4ac38e4a195a55bc4eb0dbd1b6e39286da956b10141294ab3800a188a54dc63d15352a960b3813a954311f421a4a9d8a260f2254dc23904392a5e16682b095270f9428783e09523185c1ef4a8d8c760f7a4eac41913a9)) (q (ReplayFast.packedGroup 6 0x19fc3358419005a18341c5838511be243419382b486eb214c1e341b186ea317204fc37518ba01341ca83850c4a027c43c827a813f06c422783a7142618943d580550f5219b411187a7013e19dc34b8257094e310a04fc1b1089e310c3d487ab00aa189433683a71426088c3d384a704ae1a5c33f8c1f075221340f58f451626027c63086c70c2914e63628614813f32b404f8614894f1a7c60f41b18f521eac02a86250cda01341d3820f1426088c3d387a50d361a5412b86770e3606c46308c67183e1b1440f41b1894e01341ca83850c4a09fc03a87a70f523f7c1ce85390361129e02881ad14260e9a1bac6f906e90e4623a87be86eb01443d387a50c0617ec1c884cb06ea19fc25344f19eca08221d9cf5911510dd61ba8c6c87230dd463683b318ae13c42b08c67072231822e1c67b1e350e46392867f074201543d287a707160e143b486230c5e0cbc2ad87b1072a0e447c6864700a201343d487a5072a0e14789827f1db21ee401680751e8e227400684390ca23f943538b2c8767319c3d287a70cfe1da43b580510c0617ec1d986c50ac231822d2c62d0c45167616a855f856e0ac2278c05118a1129e3b5876907670c942c843a78abe0132076c6c701d90dd66338a990d960144628867d0f1a1c9402688050f720ec444e87050cae0b541118055072a0e1413f827b005a087a197c0510f561e9c306860308e62c640d640f38c5e1eac3d3839507161a6c5798373003609b2076c6cb0d9e0dd2028c7a90f4e1e9430686090fc203cc076886b083e1be402883a700a63174633872516561d2c59640518df20cbc304860d0fc203b4435841f01e61b4434086030bf6129c0288ca909e21434297887f14f62c7a028c68100a213c46364051894e0ecc07686090c1a1f84435841f01e61b443d587a50c0614340288b230d422c82028c5fb0df21824076852f0fc203cc435832f094e01342af860d083e1ea42758ca100a21c94593870105d22b82253c7e101da21ac02943b38df2129c1d98cb08abf0e541c2827a87670cbc25383a700aa0e7c34087e101e603b4304860d10d6107c1d98b150b5230a43d587a90f4e1b14392881d16563bdc1d483ab089e1b6434d82571071129e30187e10c1203cc368868109e21434076886b065e183420f85fb0df214bc0298c57109613ac58f43b38f4e1e9465484f1193a1b24402887307662c6c05143b380aa1ea43d2850f0e3221fa1d3c0f30d8e1f84076886b0d021eac3d383a70c621a5422788aa874f03cc363832f0fc203b443587ab0f4e0e9c34d844f00a6400a1d3c0f30e8e1f84076886b0da20e541c5826d161a11d462480530fbd0e5e1f585c2865f1f8462141f588ce09b2076c7e103ea0cbc63f867901e61b1c0268fdf04de2c1c31283970f1a03b21cbcc790f7223143e080550d6e11d47e6850f01da0db63928702865f07d43f08681065e13c463a432f8fc21a043d387a50ed2163408f8c04857f162453842178cf218520fac0f3009a1a047ef8055072a0e1413f807d09220f7c7e68449089a0f94287844f0ab60ea442488730146234c62b410190ae0f1a079cc610d0218b454a404d81e601343168c60809b040402688d118cd03b64688c7c809b01343f08c430da203cc312804d0fc21a043d487a70f4a182430180ed0cf231b462e87690b0e1c942868c5709d62d7c3568aae81db1b14026810100aa20744028889076207d410b872501da12444ca803515de087416a82230e0a1aa4329421781e6189462e41f581e6189462e86c50dea1ea43d2872501da2b1c4b387a70f522b140fa86d1009a1f8434087ab0f4a182430187690b0e10ec286869b155e095c36c883883eb0154080839d009a1a042d48c1e81e701343408101073a0e9a056c6c50c9d029613a820880c70e7403140a38d9213ac26e40a180520f82031c0290b390136080839d00aa183430486030bf60e541c887e700c6013433f890b01460294125832f0852188c316850d014212744ca80f314c629ec63c40a180c604043f387a50f4e013433f876b0ed2180c2fd80a30b22066c0d68077073a00bc07180a11fcd02963d287a7009a19fc3b486030bf6028c2c887e700c606b4080839d0052085a051c90b009a19fc41b404d809a31b204fc6c50d9232c41088ca280c70134080839d00aa18c4311867f18d901360808033015a040402a80a5009a22b44ca404d8202013430685fb015a029424e81f500c61e343a387ab0f4e180c04f86a715821d3455c858f033608443578bfa813f040402a860d0bf602b4052849d07be01343c687470fce0e745448c67013e408c17580a283eb1e343a386030bf607d415f86a70bda319c108858e857f1eac3d387ee83eb169435483b2815b01343a387ab0f4e0e2c1c28327057e02b439b874d161e1aa454740ad8f4e20343548a9f151502963f38101073a01ec00680ad014318341ca80a0809b1d1c3f381010c1a0e541c5838515620c9c02680a5005e2b340fa80a1814206b4009811c81431eac3d380a083eb1d1c1c2838b15620c9c080804d014a00bc03d80ad8396038a052c0550c1a17ec24e88d280c70e7430683950232046c1cb80770abd01363a3838507162ac41938101014a0ab401986030bf6163c3f38101073a0154026807b001a018c1f08455013f1eac3d3860d0c12180c23981ad03ea) (ReplayFast.packedGroup 6 0x182c0ef82fd05f227ac4fe86e706251de6305838f03be23d447787910dea1d0436886e110691c2e2fe83830e161e621a9c1df03c20d341a98a010e1a06121fec1df03c205e4386818503ca24d425983290c1607541fe8a8516e228843b686d1195e1de4476878f111d1c362fe83830e1a1e6241ac779144100ee01d8162830306044d743ef906a0fbc16c4a1f93ba05e450f4b7182f216b4510498183be07840f1898102f225d23aac1df03c21d543a7860296df2c2c3084b6d863a0aca55ecb5f15792dae30f8b6980463f625b3c3eb13412d962da81be96c70c3c373874496c311842254b5f87c212dc7e64b5d868e0a5c1364b5b8cfe1dca5acc44b096a11325abc67f0efe1dc25aac01507712d4e44e880a96a312e436140a1880a02825a7c0031fd12d362f1879496970b343794b498b12139a2fbc2b306060ad21a8c5f70bf23f341a883dc932b0d6c1018995202d2d1e2008fb290d712d43d384e710d61392217c3a9085e0f1a5a2c4f70a3613825a1c32305ce0ad25a0c00f1dd12cfe3f785d308952cf631c8998967719e47984b3983ca077c1c9838301d20394016827a966f054c0ab80330a5d2cd61f282230ce12cce0f281df166300bc24880e4965f0f9403544f1845213c44f04b2d84521a7a1bcc1df03c60de2595c73b0dd906be62383ed1735027e04f81ae9653095c0f84b278e6605823b2c7650f2d2c961fc83eb17452c8e1858303043d06ce1fc872507562bec32b40eb859606ca074c0e9000e03aa590c40f00520f7a58fc06900de13142b14b1b85620cdc15a4b19890a3ca2434c67b10d12c562a3852e96270c1414c820f04a52c4658882b506be074c587c523161d2c461b2814f03a62c3e2eb84e68e6b118c39a4b0b8a9a15141f04b078bea180424e426784ce09841cc426584be09941cc471586ce176c38a879888b30d0c22c4afb83d6229a577c07d09221122572c63d0cdd2b86320862295a3152439e4acd8ba6127a565c63d043d2b1e11b8013004e18ac31e8a9b0402037c562c21f06c60c0c0264ac18c6e08021bac7db06e92af621483e0957712ec08e4ab986ce1e5a503c5d1140d263e229898f07592ad63e3884507550916009824504012ac61fc83a8955f17740e94aa981e20112553c4c30d852a7e1a18886867f004c11b81ff067e080254cc52d02b12a5611c863d03fe000410f4a8f806a3f32545c0df046e185c10f4a898e361c8453ec5490e8929ee2ef879694c71f344264a5b87da0ea252ac64315dd293e4558656946b174c2ec84e69427161c2734a0987622292503c547095d27be240843893db16c423949df88be100430849d186b626561828339853e0ce41cc498b847218f4338496783ca078c013801312cd17c60ef81e30be1259e11b806892b300740f081e31f111f8e31f87e2921b007c09b490b83c2078c09b45bd8d2e1a641a185bd0f11234625c829d0d8522b61f58655078e22ae42b88a6910f187430b869d0d2e21fe25f86c290f300947f3486b8a8a212e2ec861090930bb4568871c906f000476e87c71da60f24023820b0a1e20ce0ae82d502b120c62c3844a903f3b4c76e83c90dfa082a406c70f1509201e2a487428cd314a42714313862619a23fbc82304b51fc62ed83670e2a1e523f7c4611609198611686570766082a2aac5470aaa056232ec6610cb91fb60de87e7802e04d23f1c033149d1f862ee88b68fbf155c3a247b18c3e186c33647ab8b0e13923d4c46f14a91e9e2d885b709c91e9605b80b10542046a3cdc67f1f2101360268aca8173013405c41bb809a06ea3a6c04d14b512be02684ae85af013416b43fb809a0fea3a5c04d14111d2602688328e6f01347e14611809a18421ccc04d07311c0e38086b68df3113c377c47508911abe40388308c07180c51046ad875a07ac46146a9981e0eaa353c079073e2bc234dc491089919464e88a1102f22bea0bfc9a713de05fc4f6464f820a01aa326c5671e35192611682088c4300840ff41a9873606a2306c07b113d182636586148c072c2c0bc89de8bf7165427245f185d2054a2f6cf1f03dd158622989628943238436584a08a7f1fc43fc44a7806a087a02ac6cb155201521e2c88910390e9e0f583aa872b01dc0da80b687173ccc795438584520a4a199c07f0b12112a197c74d140d084603c8463089106c628184e2835b113c3f140f38a1e0f12076c03507c1037e0098620813f1fdc19981c480c300cc1ef40558f1a1c0a029c88d103901462858fb2809b01446288053073a015402683a30c5e188c33f806118da1b3c076821118ad0186026809f07ca03cc227867b00a62564030409784560822026c053009a3f7c030860d00a217ec24e80df073a00340288097002e06b204bc0970026317404f8c4307f22e72030c09f07ca013402a8fdf07bd014e04b809f009a0e541c280530c32186c3178061065e003c5724053989211ec1d381b1012e027c1f2804d04de1eac3d487a7072a0e2c0298c5d01e611bc1f8844f173a19343f682370cf614fc13686490d2e2d4c4b1867f0e9231b20d8c0510c1a17ec24b41a98042003204bc09f07ca01543d587a9012d027e02687ab0f4e0e541c58385013e18bc0d881a90d2e1a54237826d142609ea0d4c7a900aa1eac04f862f036219b4026839503520e1413d820f00a218342fd849704fe))) (q (q (ReplayFast.packedGroup 6 0x28063128dd093ef3bdc35949eb8b1a11323bbc3ed0eed1bbe22786ef078d277e391865693b70adc0f747778eee296a4e5c22300d11b7611786dc93770fb41e3499580d62a0c034498b87da1ed24c0c29b073111c6238861092b7174c57a4935845608a466448f9836a04da47ac2ed02b123c622684490ba216c42c948ef861e1d12476c67b13b1238e1fc88e291d7400419748e98db635ca471c22f0d5102be0f081e5015d235e22485d30b2522f611181ee916b0bb47fa488f889e3b922f3c7750bcd21e6247852106a121be30b886e90d71d8c435486f8a2e2c2c271486b867a1e22425c67b1ae521062b68f1a907711345ac884a9063009c10f4827804e08fc10f482383c6078409a480d85e2087a3f0c29b02351f7e294871e8f6728d424c426b84d6098c1cc47a987ca03b232fc65f0e3d1e5617582b08f232ae438f477b87da0eaa205c0330816147c1f047798b5e16dc225476d823e35523b3c51b09ee138a3aac7c5109e0f22394c3ab0e522a723a8c3ed12ad150e2c385430e6721ac22647318a9e138a388c5af0c211c3e3dd8f590e611c363dd82d51eb2082a385c017115d1c26014840f07c11b8e296803307c11b8642b81eb085d1b760f786d70cad1b6e33e8d7c8d770fac55f468984560fac354466b87da08a43544665940e1132331c5871069196e37c83ac8ca3076c47a40558cf20152327c1dd0f2902e631d80b8837701dc0dd464b8c6a2652301c3ff13bd17ae3648ab68bcf1b1436d45e58d8a1b722e5c461167d16ae00788788b4f003c32745998c7219aa2cbc6390ea109463408b6080a318cc00f8050849f09441c6824e8adf01f45984395802e0e522a1c683106115060138a8a8a7b18ac54a45378c56262a0c7c029031d06ae01881aa82f318c40bc40ff86c203fa256c54f16c50de60198378890f01f4599447f8c862a3a1fec63b16410f8e1b58b4c81db190c076437b92ce2b1a1b8c3150fbd0dbe2a4880c86a718bc3d4434f8c6e2bca1a6c81f0cad0cbe1fc83aa865312ec08c431b873a190c3114313890a09d43df42f58b46115a146c6cb0e11096e2cc85f50b2d083e003816711261f840a941ab8c820bc4110418785da0ac20c2c5b30f11060614b827882ff0a9c32d8b5082f3006413481fe82cb362c23d8d9282c70a641b1820f04f1040e30e861708b60eec25b844881ff1d9c2ea8796812317f41c186390f3100ee2fe83830e221e6201ccb750072061c01c8b7502fa2dd401c81df03c2060c4d5403983c200e44e58b7503be060201ccb7503be256c4c0817902ca0614048836f06360d4c50f854301fe180c5b883e311d21ccc0b18b7512b605e40ef81e5126a26040b2818501220dbc18d80ff16e2180c1f188ed0076282c4759009069e27dc1a68a01006e00e44f58b130c8e199c46b866481ff2dd44ad898102f205940c2809106a6287c2a181df03c20d3c4fb834d1402079449a83290bfa075430781ab0cca12cc081817f0d26284404385ab04b622f43d9886f111e03fc22b847f017610ac24e8a1484b707940ef893509660e4c1c186bb0c9627ac107827a820712cc042825b104e208c3d988b502061aec01b80390c8e2c4c4f541ab83be079449a81e10d121a2c50880b5010e2f0a0c2c1e503be2dd44ad8179126a07843d1879f0cca2884344868b142202d40438b7882cb07940ef8b7512b605e449a85fd03c20e0c146829502fe1994342868b02ca1dc43cb416583ca077c5ba895b02f224d414a866503c20a340bf868d14221a2c5b8860306520cbc1f188ed06e20592048c1df16ea256c0bc8329130207540f083890c0a02442f385eb0a6e14f42a185411436285c50f8a0b0e160c4c0c288410ef21d1c3aa86e10f1102460ef8b7512b605e44c081e101220bd418082f91402287c4fe870d030a06ac3018b710eda1d541f188ed11c623c41bd85cb14361c3c33183fd0cc90dee0f281df16ea256c0bc893503aa223c25987910cca1bd433141ab871218143718b5b0f1102460f281df16ea256c0bc89350652260430581d503c2183c41d8faf06f621b4048803b141612b40d58487107e2dc42d585a70ca2058c50b8689006e0ebc33284290c8e1e52243cb7512b605e40ef8a0b0bca02ec0ef8b7512b605e447c81e5126a17f40f0860f0706121c50a849d093e10ac34083cd079e286c2e581850f2e1dc45bb8a11010e115a0d5c1d512b60ca47d784ad108223bc41d856f03ca077c5ba8179126a17f40f08383035603fc2f28085010e05fc32886930c061dec3a38797065d12b60f281df16ea256c0bc89350652078425684b30ca21994346817f010a1fda0d5c83b107e15bc0d580fe92b72dd40ef817714091e5614a84b3039119960ef81e113b605e450e466383be07845ba85fd07061e540c2860b071e1d0c4c081e503c61994331807113762c2401c803f12b526ee0ef81e1137605e44f54b09976e1e345d94a1f96ea287c584460396ea077c0f08602943f077c0f08a1e96fb077c0f1800102a92dee03c844a96ef19fc347c68f0c45128633c84a096eb077c0f081a318012dce29484e69447149427349e787260e0c13f48f58a86279a384c78d0e1120d6340807908ce112a3c7c4ff09c919ae313873b0cd51d46313873b0cd90cbe19787510e9e288a197c32f140905860488160807702442a0803a8627) (ReplayFast.packedGroup 6 0x13ea288c1b709fb047c5ff436f8fda2bca199c4370faa023a0fec07900b5043e199810f05860b1c0fe816706de04c45b284e486df076c0ec81d503ba075c4b8890f06ca2c44084839883fb0e840ed81d903ae2d0458881fd02ce25c20fec3a103b607740eb80370246244404984ee821f004455283330a220acc1ad81d903ae140c62f810f09ce0dbc27e833d0c96076c0eb85ab024a07f44bd45ab802207640ea81dd03ae04d4490817115e5043e15986d30b5613dc0ed81d503ba075c19d8125064e2444087874c8b5707640eb85aa8da7075c0ec82b30c972bf42d5c1fd1351144615980110742053c58884e316822bf40b3813486670e8419982b316da231c28880f709ce13945328c5f06de1e240a784fd83b2075c27d8125135226cc36a89b089f7076c0eb8f7d12f50cce1d081db03ae0b1c16782ad18be097c2c5818518d20ccc27d81310246138c4bf898506de1b4c4c144fb83b607640eb8971135626cc095874f09c61fc44da43338332016a12fc2ad09ce1394098814f0345090e27d84e483fb0adc15882b3074216ac5cc8011066613bc16e8167183604ec09a84fd0676064439b81bf0486097c0fe45ab856e0ac416a82b303aa0ccc0c382e91836318c615801d13a2192c31b862b18be30fc62c872507f2198229dc1450019144600881d903ba075c0ce81950336003409a804b12410cce15b82b105aa0acc1d081db03b207740c382e918c630ac288820b10363b4c3e587d30fea01045cc853b118e16ac6348bc10d96023c22787b90cee19f41998c4a8a770ac4159831903b607640ea81dd03ae2ffc0c4855b0022059c27384e518722d145328135029e184457e810f1221144615b822303d208a45cc80250a2213bc0088167026a01a409d809315f914460c38c6303b2077446385ab18d22f04365808d0fa219e476c44ef80b62e6217bc22b07d61ce445683c70f6a213c42c8edd0b463c7c4448f5903de195c1058209065a0bdc29d86d7057a20b428884ef0d4a135626a87b896af1dfc33f8b570ed617542d7859085bf0b7c16182b0963f00940088167163d314609a813b0b7606fa624c63b0c45274615882b3040227441014c4384523d9a61ec1130492106c038456b8ad636d46d685671b5515ae718856d0ad638a25b7cb6f093d30ee0188152958300845604c398a46139a5bacb751cd636fc2b68e6096eb2dd42b585671b792dd65ba8dc698131de46044c3785da1c8238bc6690a520bb438b8186985f0b6c0188c2f056130c643087c111c130be16e830d02a530a60cf8c2786ca0ad2612c5c1037d307e2df81be95b700c456d4c198552046260bc64b05651a1627180010c66281a29ec6850a79303e2a9873c81ab02c425d80d50f49303634c8695068e302e2dc87888e671874399844a9813151441d4c058b5e15142e88610940f281c7d94c0388a610da184c30306121bb25fdc1b50341281e1df8a0709c92fe62e9861097ef09d471d40eb848e03aa5f9c2751981038607081a697df18d43158e9e97d701fc6d2438587da0e122bcc07f0af1193e3d1864e817300cc05c4b7988562de210cc0270431150e341854286db1b141b64ba18c562e82595c62716551bae31386ea8b971a042e545a78046169a45fc015117d28d603f8a3493d701fc4f5440b8c76102a384c63b0e111b8e31f86e28be300c42f84be7801e0414011806c97c701fc6db4bdb873e00bc07c4bd7836a067a5e9c39d1e0d2f463bf8768979b1fa41974bc9926202240224bc78c5a381a54dc62b153520c61cf863d0d062862120c63d048220c25d0c00500122a6a332c07d092200bc332428f873e0a3a44dc49111352b9e5d08ae6978b1dfc7ce4ae79dba3b4c1e38ae7041128d63418a3493d71a0c4f54bbd8cf6387245ec2b711792ee627486f2976f0fac1158292959708e45654bb58d0238323cfc6811d011e763ce879f0eb12dde35c8b76953718f454d46eb8e761baa5d9c6791d151d5e3c687569763113c34e4baf914e195a5d5cf2b1aa12ea62ed87928af31a042bc4ae784462b9a1b5c36b0f312e96037806b17470a94126428d8cf20a325d0c6b90d692d363bf8b4d16ad2e763bf86f2972f3b4c5c9c22304152e4633c8e48971f19e46844b878cf23a725c1ce8d0cfa3a725c0c0f11a012dfe33c8e9496f319ec33c8dee8af31224247861108ca15e422549df856e277c3784b77889e1a625bac5691cd12dc658186f096272c4c5b1c6cf0d9a3aa25b0ce010d9a2c825adc7990ed128762ed87968ccb0f7c3328fcc92cf287438c494f8e46253a146c80507620a3210cc96704312b1639d86f08ccb121c248866515dd0cfe2b68436852f3afc3658ebc84330cfc10c823701be087c100829706c62c8c1cc4a9b953608e41008ac503fd2d363b48b3f86c21e62599c6f30dd60c3c4034b3187ca0f72590cdf50d9637da589ce9b0d963a72584c6170a5a1c7a579c10d073111c62358470958f18b46a34ab98cf61eea55bc62d1d0d2a5624a848d0c2123660f5886711b20ea2547c62d1d312a2e33d8a8389023c3a53dc67b0c2928d62c6844a943f390c3138e44943b1c7c1b38a7a8a3b14741f04a1b86121d123eec47d0fba228a2f9c86d0be52856318862d1c25284670886271c251eb623a87ac93ef27dc40e4a0b854a0ca223bc06908ee01ba502cf85078d)) (q (ReplayFast.packedGroup 6 0x2ac0358069083e190c12640ab8c16183c21489e70bfa183c24e8be104a603a2048c393071209b401d81e503c206ec0588075001601dc243867f0386188c4f38c41071e16b4048863d0ab6092c0f986950d7218ec30585fd0c1e126421084b30cf602ac327843910c21f0435a827517c1193e23d848117d107ce3bf81f28b5b07940f080b100ee121c33f800b000e078c035865d00d112ce6408bed0bfa183c24c860b07260e0c2108ba707da09fc07441bb87260e2400b826c81230e4c1c4826d0bfa0e3c0dd867f0f3612a431e8091169a092c3b481f38d1607ca0e1c03b07260e2413681e503c2070c259425398b60fe45cd41c384ae0e4c1c4826d188218b43128003000e01dc2d6860b03ca078430281e3026e13a428682530386203c03581eb07560de40d741c38c16079430781e307ca10a44e581c28b5b2ff42d6811f184516b60f081e3026e077c0f1882302a6055415684df007112ce00b80b0890f17f43028595037500ee1c9838904da00ec2378c4083eb0e241c981f486b312141e542958022225a134c2b709d23b92129c1f1056e208a0fcc6cf101106062758ee480770e8c2fe81df03c20e24307860507260e0c04e826d08e61a1c3488693073e00ec0c0843b087a00e40d0800d064e07e41588f430ed21c4c3cc418187120e4c04e826d03020074134418187260e2404e826d003a06020f9c60b071e183c497418180761a7c302860f07460274239839f07121a3434986910d0e182c2fe838f0706003427d844100fa00e41938f430ed2279c04884290e8a07cc0c081af0c7e1e620c0c38f0726094c0c0829483e717f41c18ae10f3100ee01881f3013a181430783a308e60e241c986870d221a4c34f8001000e09b41c781df03c20e0c0f182530402121c1ac84b3087600e40d083271e860ab43b4803b02ad12ce1d1860b0c1e10a40158181870606040748bdd17ea08b45c540e983ca077c074435983e61a7c1ac448787260274348838f03e61a7c12986050c1e0e8c23986930d1a1fd4305874508520e0c259838f0726094c1d1860b0c1e10a41c18487035e09ec14a44b383020a541acc033035d0c0631f8622852b07940ef81e103c629144c389e913722924523893b14561e8c14a83010b5a0cd425983590ca2193c2e385cf10fa10ec51f41f3813a181430783a308e60e241c986870d221a3434f87f5073e09b40f98948815730cc5ca80ab17b92526305838f0c1e16a4497c63b0c72108451247f580020e4c1c4826d03e60b4c10041f3800207cc411469f813a181430783a308e60e4c1c4826d0d220094009839f0c1607940ef83890c1e0e0c0f1806b00d2003427d82470882107c01c83271e8617161e9815481f30e7c07c426985a6208a0ddc0390c1617f40ef83890c1e0e0c0dd409d92b202720d7cb25175a0fb464340ab890a0fb405540e993e602ac4a480c3125d02ae0f281df0b89027604e80ab01d2113c23386910d1a1fd2074c3a304ae113c3078605085611cc13480ab013a03a460e899d1e46187c0048995085617f430783930706125c59c827f043a088c0d7869e837706ec19340e98c0a183c1d1842b08e602740558269089e10ac2fe81e503be183c1c9838304f6265c07180e9005e125a4cbc38f072630744cb824b0bfa183c215849d07260e0c13d838f07122e6c7c68be1090209d41148a2c932f095c4cb47f584ae30844cb87f4932b07940f189948feb30843fa899b133b0e747c5499b974e0e8c305860f084232041f6869f044608bc5728c92932f07940f1802513291fd65d38c21071e0e4c1258c35165a0f941fc83ed19261fd464049859c1e260e08f8da493031414284861092ff00cc54c40f9804603e24bdc361064d1d863b086ec92e70b0415849538c5219c248fc54f12a5247610a82b092370ad4018838106ba109456d81671f6d23de3f6822106d20e62477c3eb12ad22b62298efa900f0d7c61347f58c7619ba2eac5d509cd1fc632082eb0fd90b363f88795095a0b3453e84e28fe31d0c40387308fdb087c14c82208fab0cf419345358f3214d42ed84e68e9f152c2a884e28a931524477473f8a8e3b3208ec2a502391cde2a285b90c211b561b281588da7074c01581588c9700940a945ab8a223ad42b68de28a2315a42b38dea89f70e7c51e44ef83a617d40df44cd8316074a1b7c01118a1075630b861d0d29064e1b18980831b0a84136411983260032089c63703fd029e26080a7070e0462053c0a7183d043e2638c188127059c0498113004a043c62981db03ae047c5ff82cf026a0acc0c688f71f8d053e1668c16822700dc0894093806e024c089c003000a13ba049cc5f021e314c08984e909d630fc0b3813b026e0e6c18183411406316404982ed18c5024e0b381db03ba075c37a873f0e4a260c48f814f00b6266c04988b9099a2672089c2e9185600940878c5303b607640ea81d705da0b741728c6306de044c0b382cb058e306c1cc82a500de0f9427d814f12fe04c44b844fb856e076c0ec84fb188a144c4b98131132d13ee384818f18b230fc11586a886df059c1768c63004a043c62981db03b207740eb806b121e244448d854d029e16ec286891d117e144c622411385da0b9416e8c5f004a043c62981d502ce04ec09a836f0b7614441cc81bf02260a94463806f0f1215345428611039a) (q (ReplayFast.packedGroup 6 0x19bc33986390a9e1b9c187874083bf09841538112838b184c4c741bb80720054202852707ba0f8430b81bb1f6629c43d384b509e62fe20e1c67f15c106ee30b83cf077506be31b862082f718bc23087ef00060eea0abc00700d5054623d87ce81d31184340869481bb159c21b40bd8a060b3c37940b5859e3142057c62d178902ae7a289da813f004407c409d802204da048c6810d39021e13a84a0810b08a47f1820a807f08a40f7403b873e016a01cc03f0072077c0f1803b0006001c04e815280770214043803b012202bc5e14091810a005c5e140858be20e4c1c1827b03be078c042802b02a600fc01c81e501c6000c04e408597c202144ac8087007600fc1c781e503be07841c48393070617c413c824b1f1a2e6c60e822901e224fc491892b127224dc2d0833102f6171c139809e810b02144ac838f03ca0e4c0f18025002a070c03484190be20932042c08312b2021c307860508e617c40428be1188231342298393071e092c60e838f03ca0e241c983831f1a2e6c11480f1127902165f081e303be021c012815507260e0c2f882790c0a183c0418473007617f40428499079a00440e14087812200cc3078087000e00fc01c83830712077c0f081a1064e1a0c22685fd093d024601f803903be078c0a982ad0122000c4114091807e00e41c1838903be07840d083270d06112c226839f03c605540f980870bfa183c24f879907ae1a3c3b4408783ca077c1c9838300fa0a2c2f8827a807f07940ef8393070617c401f808700fa1fd2043c03f07120e0c04383790b12161c19382b5188e02d4055802502a20242055c03f010e0de42c3858907060e2419382b505aa311c05a80ab017a03742598b8a81bb25643458bd9070a2f9205ec087016a02ac01f8379188e16241c183890b0e0c9c15a82d5062502d62f88c2c815717c401f808703be0de462381e30a1e05540128c2d012316241c183890b0e0c9c1598b9b0d16138c27482b7188219ac4ac8c1c810f021c62a81e303be143c0aa800702ae2df40f08091033e027615688228123078c0ef850f02aa00cc0ab82ed0156144c08f8c06810f00fc043800103e6000c2ad81df03c2319462a811f180216340cf8c6b01170c643fc40878be230b40f181df010e0b543258b9b03c6182c2fe81df010e0b5459b81570a5a311c0438be106b20b540f1860b0bfa077c59b803f07260e0c2f88279030e055c296864b02a6001c04586f5178602441f280b507e2027462d409190a61f6c42787c503ca07840788043008a0bf410380c5019224942e7835702ee071435782d8810f17c401f81df03c6021c17681f312fe192c5f0860b0c1e024421084270d022cf2048c393070609e405e80b50c5e0eec21d809103ca077c0dd409d8c7218a404e83ba816b001c1cf80b5035e110c06e40bd83ca077c4aa8a7f017a27fa06ec60b0c0a12c4286890a816b03a40d78639160a02761cf843f1f21022e1cf860b03ca078430785ef0f4a02bc04e842103ea10ec21f81fb17ca03a43118639035d021e01f81e503c2021c03c85ef013a3102043c3930712021c4ac826c810f078c30585fd03be2cdc1c983830be209e401f839f011613ec0068441088a021c5f8811f17a9021e0428bcb023e2eea042c1e503be078404380dd016a29b404289be816b02f40608a0e81170e4c1c185f104f200fc0f281df03c200940a88be117862e6c05a80f1110224a44a28965011610ec4b040b583ca07844e1894d010a29ba055c11f182500fe2f8860b0bfa077c0f0860503c600fc2c8858f01563fac7fa88c70722001c16a82ed02aa14bc287890b185a3194274855b0c16079430281e318aa1b3426e88711da62564167820b183a143411488bf173500fe6268379007617c42ad838f03ca077c1c4860f07260e0c0f18c471f1a094c3d9827917c211f405a84330d0e21842878edd1da6055c0aa83c705aa00941058b9b007a00fc48c40b583ca07842278087016a2f0a129c383071e0e242f883931f1a0de462381df03c600ac0aa81530a1e137c16a869f04a51fd613d828a84a700ac0f281df0516094c072469f8006242a349c62f0d391a462278efa813b07940f080af013a02c20e1c1e503c6070a345c1e103c61404486468788fa228c77e84328ca31404334464f88c20dca2e2c0c91efe08222d2c67f0b4916b620188b0896700440f281e300d201ac24ec22307ca0a4a1c8c0030bfa077c0f086050072067c2c841f383be078c24e408783ca077c0f980870722022c49680c312810e460f281df03c224940618920810f077c0f08089017e021c4d341f38722021c0f9439183ca07844a1808b124d06be1c881af18dd12761768152890f1c943304391835e31dc1f88b9e84a709bc1c841f383be07844e080bd1359070e012806a83772a044a380bf13e100ee4ac803a815717f43028591064a163a048c38f07120e4c1c181ba807707940ef81e107120e4c0f1826d007602441cd862f00360d4c1df80b1000e01dc243867f0c4602ac2e2862f0cfe0e6c305860f084e12a430585fd03be078c0aa85010a5d06ee13a8f8c815707940f0801b01620e6c03b84870cfe18bc311800706a60e3c0ef839303c61064034824d042a192a048cc4100760e4c1c4826d0c160e3c0f281e10c1e078c0e181bb0162001c005807700ea121c33f86230122) (ReplayFast.packedGroup 6 0x7640ee81d7023e2ffc3aa8c45073a00cc22a8bc112ea2e64046810b0006007409381211836064c1f1892101b2047456d89a5045230aa1f1c11f17fe1d546228975011a00cc1ce84551782042c09383e28327231c63487e303260f8e0a082b08327318c0cf81a10632156c3fc410b873a13ec7ec8c4b13622f7a046c03303b607640ee81d7011a05544b881531222147c29581b703720ba417282dd04a6064c1398c2b12f2042c13a8bde811b2e64019839d08aa2f040ed81d903ba075c0e58bdf1362312c27d801d18360f8c23a8489018e045c3eb890f0f8a3c740968041011a07a448a43e3803a306c0e58bdf1362312c0ed81d903ba1f8c4f58c6307c631a410b878d0f961f4c4bb804300820234047812d025e07a41d2898c936307640ee8453011e3c7442f843492eb1d546228033023e2ffc0ed81d90126059c008806302a63fd427d818b033231a4625856712e91d560ed81dd13662e641f689b1008613443aa49b3823e2ffc049802502ce00440a98ff509f6072c6348c4b17be19f423e85909363076c0ee83ed135b2ad402140d9897603624d5c2cf030d26a62dd850c934f0b3c158499d8596061a4cdc5d10b290246233809086cb0d6c1b2819e923f247c39e499787d62a72083c4c10d3101d603a81068f5b1f0c3d68212932b264c76386cb1d89264e36786cd1d95263e08f8dca92e70b6c4b949878cf627ba34dc07d0d351fc616f80270f2a190417587f1056a1cdc1104981800225a631f852512cb139c27187659f9a2d7c2e985af161609ca2efc63f1f9a1c842ef83610ec9085e3658216907b094c30b8267153e080a28ac83d1ee214524b0ccd31b960fc46e845538aa61d022fec629002a1c244ea837707fa15142db85d90bfa09ca1c9c62b07263e4a4adc39d189123d600388f486730d6c1018201060a0ce24acc6370431255613b821a929b11f41e341fd873e07f23f0c9a313c6100c28cc5d912890cf627284e30ae2146413941918c661bcc1cd801f02760acc158813d067a30940c8853a8a0f0b3c316877f0a0e1bca06cc0d90fc125263628725051110d6240867b08a610d2498c2ad150d210633e8840894f190c2534115854a045223cc18b08f121461f888511261251e0788040928b007c1dd8fb3096a11c24a1c81b10ae2c624a0c529142524fe16a8b92927b00944c9441f804a00440b3806f00d2131420f493b8b0e3dd249bc92b0c2924be2298d34925b0fe411781ef16a6195a3efc6170fbd1ebe3d781ee9257215c0f589298792249e2878ad50755249623d810114f51be642b81eb078e1be41d446ef8f7227dc76e86ee924708bc3e28f1f17910e9e421866110361b5c1d340d58002035244bc589112e139a486c61510ae297c787490b95ae02b20fac52703e923de2ba8a64826f2bfc09b48b18c2a0fc451448978c32162403f889681830824060804481ab06d406a41f583ea139a399c167004a185c3999026913f139c44bc43f09c918463088b110e2d22061748a548b830cf42e081bf00223f1a345c449088e01fc3d9411b8d061a2a027c4c5009e046a43ec3230ee60d9c15a437d86fa0e1c13f487180520ddc2028a9090df1a545ae86989077151c139482d86b60ce2411c0090016227a404c61312d1053e0a78a968ccf0a9c3338aa6882b10544584495884212541a847f5805629e23d9c5d703a5163e0cf81a300fe163a3ccc52b06a11d365a78ae88e9716dc25ec4bd04e50c562ab83150e8105860b0882c8e9309d46be4737866e0d74129464d8d9e19322c8c6cf0b211cce59182e9058e0e640a947118fde18bc12882d90c9d0f461e884b7084d1b563668b17153910ce27f8432823b12ec08e46af890a09d42e2469f896e09ca297c5dd0a5d1a3e2ee864a84e309c40f8468d8daa074a345c57708951a1e0e5819e8d0b37b46f985671bfd11fe00f85010931097e2c58ff504be231a1b7c5d306a10d16321847f16be174c1394095800e000c0b38b1f012a01a204cc00302ce04d404c834506dd19ae2e985af09e60e1413982d913a5188601581cb02a9184638b85291052066c273460f8c7600cc4698a710a4e02e420585d30be22d7c2ba82728c1719e41c546058cf2120461884388c07059c0aa423f847608fc12945fd896a10441dd45f189c6256c27345ef89fe12622e7c3a10f35171e5b086cf164116862a2852e8b23159c78745799b96047c74145438d06199224cc49909c512ce7ab8208895f08b40d940f381e6138a01cc03913a1053e01c814e893300e450341938072064a238c0391301110e01c8736887f00e4604443b807220ea219c0390d090fee01c873287af00e460243cf80722dba1ccc03911ed0e4e01c8ba0872300e4238438f80722a6a1c4c0390af10e1601c8a94870700e42a1426b807209aa132c03904c9099e01c8266867300e419c43798072180a026c039009902e601c80b886af00e43a64331807212ba16bc03905ad0bf601c83fa85b300e43a5428b80723f5a13cc0390e9109ce01c861084a700e41cc41fb89d63bea0fac0330072185c7e685d316be138c437871083cb116c0f281f3800611220f2c3ff08b611241dd80071521078e01c84610c5e0cac1db8003080610041ff85cb04a218442d986950d3a0a8c55341e19fea0c9416a8a270ee5044e0108113158218ac1a78fb30d1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x244a37fc4850dfd0f6e31f852507b51e5651486088e2f06ac2c082728bbf0bb4414852901fe0c720eec79505d619040ee431d8562139c27184fd0e4218e425641b780660e7417688290c7e177c311419f85d200c403d81cb185e067c15a832104a6255413b82a501c5067e0db831d033d0b2616282c904a51b4e0078bd2838f097c5a186690a520bb40c3871709ce04ac2eb86d2829306c416782b1029206ee16782b30362140c07b8139038e06ec2da8af88fe71a0c2c384468eaf1b2c3ab47f188c218bc327854d077d1f9e31784610fde172c3eb475f8ebe266219ec48f091209cc2a7833c8faf23544e284b708e11bbe1f586ee8fa70b4c792410187e2040430447d1909a3d144228ed30f93082c20cc59d03dd0e3e01a86430439091e018838e8227091c20c81128f6f06d47d54379891e122400f8471128a0de41df425d8efe097226ac3c70f6a3b7426a415782ce055a2f7c0030c6617ba3b7c447089201fc2c941578006055a3aac2a704991d0e34681548e6708a41158d028e3b001c0ac46e59c1e384c2758e088cd700841c7464b80620ba41f1443f8bb610fa2d6c683088d169e4308edd139d1236246802f07fe0f722ccc45b04e516463168b9c8b1f08ac3d745198a9e12b458182b089fb0ad407f871c84971cec30c861d0b3219c4153824a88f31b3c40e443f8cfe2f4208ec7e30a5a18fc4c0866903ea29c4335811c87c70ac40eec1dd05690f3e3c68d0686eb15f419cc681113d079624481e4866713ac4ab4329829204d409c800309be10fa178c71f0e360d8450e41dd8fda0884591873683b718a423f41d9858e25720ebc1b50fcd06ee26f8195027106e603e83828357139c272852109f209ca0ccc6c500a617920c4c01f0c6e0b2c19c82b0824f18cc23f40e5889e02ba06ac4b7098a0392063c6170e3e1b94158408f87d6249c4b7408d89161122024c04918a6023c271808d07ca031c61f80d51732076c0ee84e9135904760198b0b157a2d7c469860f14e2226c43c8571079d02360468c450066012462980c7187e03545cc808f03b607741f0863b09c6316427483f9065e298c02140d5811e0472068c0290375031e06a804918a6138c047c08d188a01242938c52811b0344046812717bd02360478b99018e0f940468bc102ce169a063c0d1011e2e640468bc10092314c1d0818903ba075c1ba80c681a3023c5cc80d1189602345e0804918a60e8423e818996822f7a047c04918a6023c61f81db03ba06220c5cad7079103460478c3f0092314c0ed81dd01a22e640c4c3ed00861f1c3e28845109e24a2068c04918a602345e0807907421dba049c51b02de0562046c08f187e062c5ef80d1031202345cc804918a6024c04183a103b607640ee82b50022016c0b380f90c96312c0668453121e245c57e85bf15fd0236287808f011a30fa0c9c1670c9506260c58bdf00f6012462980d10a1e023c61f83a1011a218c5cc408d87da0232068c18b17be023c61f804918a607640ee84e309ce156c0688bff0b122b4c6258c6908a619f419940d18092314c1d081db03b207740eb8189026204ac0688971019a243a0c4c08f187e076c0ec81dd03ae0ac4159809306322e640c483ed14761fca068c13102563ce448780d112e1063e165803883171214093c08f187e07740eb80c70fb6214c1e589bb0a1e04745cc40d98a8e138a047c08f01aa00540248c530c5e1262047c04918a62e6404786290c6e316460d822f01b204962878a50811f0124629808f1782140400d80490932314a047cb9903b607640ee812507ca010c3e487d1011e113c06a88d4824b035400f8fb281ab01242808c52811b076c0ee83c90f6e010a024c08d187e007c02440c581aa1122024c049188a03140468c3f0736047c5ff8ae917be12140ee81d7018e3e0c1e541218cfa164206dc01f1126059c3f887330d1e2c547d940d983b607744b587b7008103160248c450a26318c06c86410062203411181ab04de0bc4287808d187e0e6c0ed81dd03ae007c449815b001a2e6406d8bdf018a1f5c3e2804081b30124622851318c6076c0ee8c2b01b2306c0908b99045201043e3880b02150486287811d8126224a08ac02b11bd042e0f780ed856e061a06cc049188a144c4ce8c62814300a4050851907bd0126019808d187e036408589a302b2316416a8093173203b41f2804905d230aa024c1db03ba08b44218fe1009103b64d18c5903b607740768c2b045a210c40d87cb0081042e06c808d187e042c049864b09fa00541cd8033001a22fc0c782a5080a072c4828b0106521304438410b81b2023461f811f17fe045400f852b00660e6c0ed81d903ba003423c818b08e2042c4874115803e00cc1cd81db03ba075c48888af1fb2045c085c3ff098218bc4e240d989fa00cc0468c3f01b2050c4d181411fea31a40e681cb0286023461f839b03b2007c0b5816909f6003462588b7031606642b38829138e275c63187430dfa277206cc0330216306c16580d8821700cc0468c3f120a0e6c0ec81dd03ae007c0b380d91fb22e6409581230b5a248462c8115045e269206cc8c718d2023461f89050736132c0eb801f02ce13ec7ec8c4b0ace036409281b7037204640c887891442285c4fe86d918bd036600f8905073607640ee81d7027a24844d78509022e2c742fc858e811b) (ReplayFast.packedGroup 6 0x3d411582bd0b4603d4115822f0446019c355820902c214cc65941618c5e05842758335032e07ac09983e187ca24f219ac5331a55065e4618011005218bc31685e5056e065a0b0c5331a4103d603386ab0c5e18b42d1820901ea058419a8d4109d600440148167085e0adc1f086a8866b00a4252833503d604cc1f0c3e5019d0cd630b880f114e232c0f7859d0e95058607a80670d5618b40b082bd8a6634a20b0c209005218bc316816105aa1ebc15b8011032f059c2174161841218b415a80630326065c08f8d1681eb019c31685a301ea26fc6a58cbb0d9a0fe42998d2902721cb4395816105aa0ac415b81ef10163c7c769889d103a025c352865482c30fe442184ab0f5e206c19687cb057a058402340f581ea129209cc6610cae0b5445480ab81560ac207ac0670d5618bc31685a30c8e08240f3861709d614cc019824f02721c940d98b8507c22b4428f8a570a1a166c30085b70b5e16ec2dc8429149a29844de8a67148e03d419a83f307ea1ff4393886d0aba115a1f0c3e1157a303c5858a5682731c7469540678d5618bc31685a3041217245638d490e4a019c65c83a70fbd019e4528067019f24f4014861707be018c0ab80cf1415019e0148d490e4a191c30d83e5181e195c45388a903d63d141d587c903de13a403382b70db204e453385c10565229611587df8a6634923e4c1ef056e004421746dd91123c7c1fc822f0dba06ca04ec167013904e632b88a91e8a07bc15b816702710e9e1fc83a712591b5e39286d70cad1e8e40e87bb1e3e3d643e447298d9619f43dd471f845e06ca38ecd411a9632f41fc83a711c50dc617683708d5707d4104465392aa20ac4b544cf89d61ca2104c53304110bd611783f1149e25aa104c2f50412168c317862d1a52133c6928d231a420fac3298d2b0e4a1b5c35586568daf229c45281eb0762242c1d546ab8c8e088c11786a1883e32ca329c62d0c8e0b7c3b3874505da1f7a267cd231a42186c0fb88451dba133c6908d2307d613ac32381e71966093c211822f036628dc1768d2a899f0fac02d81670792265c28788f51a550bd62d1820905ea133a2f9c16718a1133e44c822b102620647698f1f11120ec40f782b7099e061c6a244cf8c5a194c6a142f58b46082444c881b10ae07ac17a808f05ea168c104889910320ec440988891036215c769822b137e18bc26785f31a82194e36287250ca61c1435087b88be7143c27184f70da2191c30b82df0e8a1c7a267c9bf0c3625ac0568cb71a82016c0b382ed0a521c7217ac5a304120bd426785c98c5e34f2267c5a30412163c15b85c90a26133a2e4c8990b1e0adc4df8819076202b4267c62f030e350217ac8991026222478f881b03d63d64115862d07d62edc0f783ab0caa195c3d186d7179e351c17a84cf0f750836106847512fd082610485a38c4a34d2104cd1f04121292298c2c304a5082616a82b104560adc0f7880b1a5e3b4c104889d1dba0fac1e386ab0ca912963178d2c885f185c4d442f5909a21641f583c707921acc21783ab0b92129417a85a30a6217ca4dac011136913360b3802502ae01bc15280cd049a0dfc18584cd026926a609d8135161626a24eec80f10361f224bfc26f0f850dc64bf83711611276e17b885093af24f40ab89d585ba2e8a4e9c4e912ad274611583eb0fa20eaa4e5c22b13621f444e3c859011d270e1648992937f18b43178d3e83230b3c0c841a580060c94463858d025a069211dc23b122d26e61638b6c90ef01fc1c14431909a21dc05186c909a610c43dd441f8ece107a4dac61b16d11c7e176871e936707040c949b19eb23d143e4453380620ba429945e7856e179c49845338c2e0f8a28ac5c9078614cc28a49af860a0c2c158472f8982045a1d3c2b70e5e0e9a4d6c07717ad26961cf901a933b0fe455449998e4a1b14556499392ba0ac416d8252931b076412982c313030b74158497996b2112c23282728ef31de42a68493892609ca28ec24904a51006200851c84ab0dfc12a49778ad22a2a35ac7c10d6925d61af80e292e32fdc6b749598ae209ca464c6ed0de6153c581474b8e4a2a4c05645e1805214b43f1860302ce1784346434d87e208b444e834c892b08a43d743af8e960ebc464802f09290d162d78b0b0689062e00f8a7681a70fac0c580d292ab08bc0f744958bf212524a2cb570b21246e172891a91e71b1447949298cf63c0a26ac3eb09a9193633e864c831f00740c747578cf21d5a050c405014106462858190868b00d41a24927864230a2166c973059924865f78a108127009404947b7802e1eda48cc6c91325245e0168954922b00544ac47e18c521f82301c0250c05078e34081e281d318bc07441df8042077a39fc4b70e7d0866009821890d7189c562482d860a20b23a5c54d0e95178e2d9886a86d7178c1b5428d8d960a32351c6c50ca60f2c351881c92271c7c2ed871a922300c41748158876b0e6c1da490f856204ac0a944c790fa2d6a1b4c0f9073e0034035807916010d8e1b4836302a5041e2638106831b1e0c0c6490589d623ba46fc38704f5234e41581ec828305040eb4299853209ea45fcdcb0a26373a45bc35709cd22162c282728baf3ccc44c41d38bae0d7c0cd81d290f3176c59f404d86ba0132361c2a30d8521c62d885d104e516461678590901b221448c89110186)) (q (ReplayFast.packedGroup 6 0x25946d4839708fa0d346a68ccf1682344422986b2811f3734037808f1b6e373c31282d516f2375c36587290f723d643e088c512ca372c10582230f1a11ec35887050d722832047cdb71b9a269c5038dcf061236945bc87bb0f723b4c76e83a10c4a0ac415b86d70c46023c0cb43098d8a1b2c6ff41979b962eac68a847b1dd626ec669408f9e8a07bc1038dd71b9611ec250406f9b923754047830900de065c6d243a7856e163a0cbcdcd0e0e36dc16a843105aa065a047c30900de0b541d38db31b8a37d46fc822b0416206c42b81eb011e25946f443a7861201bc38383a68daf114c53a43a79b4a36dc33f82d5074e373c6e88dd31b9608ac1f586d68f631ee476987b0874f20b45018dce832f37446e9819704561c9445488cd074e1d2c0148cd2916708ac3d14197832e3742416c3a11b9d1ec644c8dd08e0f1dfc2d2862d11920e841568944861301bc5088dc91baa373418489c31b6e0b54218c4cb1b9622fc6e989e708620ccc6698f5907ca19c410546e78e0e26f22afc3e50ce10c56312867f12b50c26312867f0b9e16443bf894506b60c2418f82530d7e097434a882d04d622cc337406f9baa283c6db8dcd0abe01bc18a8dc905620adc4d38a168ce3088c49e43158d9a369c6d78da90a262452037c55f1b4a3724312867f1b9a0ac415a879b15660adc19180090592372c28989a30a26374c66984cf08620f947a281ef044619c418a806e859319fc2c882c505921b9c35f825d0f6209ac7cb455f9b9228442af8da4943708ac3e886b28abf157c15882b7142f37446e58dd304560fac496455f8b4a16441d084e91bc637c42af86889423173c6e74a0f9386281c6ea8db71b9a369415882b70d9a37447968f45157127ce4f982b0940f25946e74a0383ea188a4efc78104e5270e1ce879a92a708a43fd4495856e1252489c15d18a11e5e1f886d48ebf00d43f0471b9f36270a276c7bb103a2afc7a2888909d2277c0f7438f85660ac446483190eea1d62182c223071e129c13782d509d906260c4885c849718e41cd873b0962092c4a9837f060a0c2c489871b16561d7c3cb43718a5a0dc40db48ab91562a72351c1ef10163c7c76e889d0d4514ae202852a92d7144c1f8896b115722ac56140ab85aa02aa259c48504ea12ca4ffc0330fc1026e00f839b0c66269c16782fb0a1604ec09e833b11aa026c29d49fd963600940b38893084a143c129833304920f824fcc10d049201a24f9c2b71e592416289890493ab018c295c157127a275403180111126064c29584cc93e304cc57d8ac293df004c0a749e787da133a4f2c2290f7220747698f1f13c7082c4a7c59d007d0bd617a894f0ca524b65618b5303dd150659984e50b2224b2026c237004e1504026821a937f18f432549bd9dba3b4c1e48b35041526b628d89a98b4e26340b38c3c9347252c415c82b007d265e16a89a68a43185c23f44b58a4a148428b863309fe129425a827292ff2f3442147e9865e1fa43244967870a0f724b2c527006625924acc3e5157d24b62d9859485a30ba454b424585a20912492c4eb033124561f58b6712ae0ccc33e84e91b6216446da406b8cf61b243dc8edd122a25ac667801111463534011861503d607dc1e482ed1b4e0f940b3819300d60ed248ac50f05da24544498cce922b1b24479c3f11249177e28988f2848715cc121441784ea2cea209c417082516fe2ef84e6813716fc04d81be82cb059424284811d6520ee2e8883a921711ec2b045159eae082a228c4510a2923d61f88f690c91237e175864100620f8a46ec02b073a29e2465cff5134e374a461ce0f14e2382a390c1cb13591c6638c8a1b0e4119863308a6a914b01fc3f346938d021a4a1a4c349184918661ff848903ca1cac30c489b8a5a056a438c35d11be0c9a436c3610f2d1ff625c84c302f50b5e31984ff14860b5c1db43478c5e1a040748251068e1a623efc62f0925186630c83ba851712dc14544938d023032245c48b092519ae1a788dd122a19ac2a684268faf1a6434a8347868e06123e4c52714a11cb66b982751c7d1cae0008003089218741ef472796a205ea38ece4104ea35d206cc54d01b11b662b88a5289f313e428e82730b92139a352c6a515dd1836015860c8d5f00bc1ee46ab8d361a9630e889a8d3f007c09e44e18a02138219ec63f067a259a330c0011345166600d89a4894b18cc59985b30f1d0ece1d984a4896b0ffc7d983b7000212d44f24413882609ca22fc45f09f21fcc34f83ba88bf117c2cc43d780fe0f5c21dc68100fe0e2422443d78d02119422e887108750f3634081e308c207941eb8251088e000c1e6864e8bb3118431787d7161917262e885d9088d023603e808c83e70edc1df84b703e517062348413002a0dca2d8caef0b621a6a2ddc44f0c9916e6317847e8b4f09cc1ab8c388377059c0dd45a38b4e21a2066c01f005210144fc812b174901ae066806a857b190c27182bd09cd166e03f858907f5157608f8dc88a931fa4558451d8afa256225ec46508ba09ca252c22d0ca9115e23280611fb614ac25e4235846608d4129442f87d61be220cc0f10d5d0fd628988a287e71b144ca4345935e1472033c0670c36185c30c85a91a350cd62a4871a857b00d41a2406780ce18b42d1864706e208220cbcf451eb2058611580f588322262033c62d0b46) (ReplayFast.packedGroup 6 0x11ec09042f788f62432173c3c70f6a214c2748f47139a1392030cdb700c2100a15cc50b032211bc33a410b886617bc1cd8f4c80df0b5424a40618572018403783a502163694173839b0c52188c33b818710520bb419b832706be064c4f28cd285cf1b3c3648dfe8217026c03040c79aae0bdc670406b85e20ad2030c2e7069a031c0378dcd00c2369c6f08ddd0cfa08ac23c8f1f0215018603782e7018e0d346e6854100c201ac33e85670d9e20a419a83190f161df2035cdfb1bfe13ac0c38371056e1a246f540619b9a36d46d78db100d601846d44541935601ba288c22b1ba10b9e1a680c700de37341738da71bc21b3c33e81b71bb2048423e8d5313ca335401181871052059c19b8425064d0b9e1a680c705ce01ba1e4c56701450f0e26883c885cf37345bc84cb036e0f0c28882e70d0a13ac36487e50c2a135c216885a87870b9c5bc83c3024211ec6e543c39bd637fc36480a38c2a07ac43a81331e1e0f0c05140c7818e01bc12d8dda836f0bb429686e30cbe06da214c2290fa2296a17bcb411a31081e11582f6818f0d340378da5018e081c6e68dd10456372c17bc3eb08f60f1c17b88d2840f373c2928428832f140c33440c780de0d346d280c70c4a15046e78dcd16f20e8431185950f721b5c3d18ed31dba372c0cb847b040e062a2a0c06f069a0b9a063c541018e16566eb86c71ba50b9e17d82cf134e2cac17387d48a8337345bc8dcf0a4a138c2f884e912b20f6a214c4e709c617c457a876507b62bac2fc802908510d361a68dc889c30dc4063c52d05da031c0db434d869a100e03782b91b4a37344d584030d92374a201c67b030e0adc40e8f1f1e5a37421a6c06f057236946e6867b0f36132c201867f0c4a256c6e58dd30d920d32201c6250e761dfc4a286ed06460b221a6c9e5069a334a1efc4e909d616446e9434d85be0bb44fe88ca85730ae46e74335830e0bb419a8c36857716443e8888a857301bc12dc5290b7d062e3e08ae680df3734037839b057237140c58dc1057636fc2a08dc704b62dd433e87291e8a026c6e1801f069a0f7c6dd8a070bbd0d366e08dc51b861c946d18cd1049e08bc48f89548577062c03783a507dd062e15c8dc500de37340c58dbf0f42371c5ba867d13fe36ec30488751391062e15c806f1b8a37342e78dc7057636ec365867d0c52007c0c58501077e0f9422787951e36143c2ad84e0857701bc201818a857337342a0834d1c0219f46d98c15182201bc1cd809b1bfa1b1c15d8df90f723b4c00f83ef1bea0ae466f83df140e226215cc6c70f763d143dc8ed30c9225544a989e106aa0ae21f7c7c90b290aee6e681db1bea0aec5018cde85771b1c33e8c15182208a43dd895312fa3d141aa81ef03da0ae615d82b9050e0fba37dc3e50bb90d362a089bd0996096c3668da500de0e6c6e689c3013627cc38088ab0cfa1ca42b387b91eb223141a680150df61b3433e84cb0ff6281e16a85479e6e064c44985dd0a8e14ba37dc67d044608ac6f2851307c21e521a6c24f19ae33741a68cdb0a2608ac37d836c91570e6c6708dff1bd637ec00a822b11560f944b5cf370bbb275c2ee47018d9a00dc114824f0e0237fc6f5896b1bf527ce6d289c31b9a01bc2a089bd0996096c4f9809b003e281c39485671e8a28341efc40500520f7a506c24f19ba336c392822b03de247e53082b7123d281e670840513a927ce6d2854113e626f2380c67d0e52159c4a98f4505aa1c040f749f38d9a37345bc89e4938726f43668da50a8201bc6e689ff138627cc33e8567100a21cc5018cd71393007c4e44a038b760ef24e4c6cd0a261e544e484dc93e737345bc8deb0a261b344ec8dcc93872de436689e4937b36940378541137a270c184839b1b9a27cc6fb8df11be619f4394822b12923d641f2801f1406378c10583f105aa336402d85dd8326224c2ee84cc940727544f28cd893e725942cac01f0a023dd4271851b0a46165430087a70b6a0ee47b08426938701bc2a08da5137a18cc1cd86230cee12942e388b31be126f60ed8dce934708b43fd4915805e1f82252c4ff14861e3c252899a874f0b541d3470789ca138c373c55b0a1e24a22a0c3a500dd12d625a8a42874b0e6c3178f4081572314373406f80de3722047c72901561fea037cdd500de023c26585c71b9a15046e38b750cfa0e946dd861510ce300c689801717a62a2c6a743a58cfa144c304887507491506037808f0a821c1a387cf2d056e1c3a383cdcd11521c1a466c67d100a21cc2b38513074b1b5426e83a50c9922a63598dca8e0f37346f584cb0b8e2de4382c51313b115062a0806f011e132c2e38dcd0e0a22a46eb43df8e0e0f7a454c67d105b22cc6e84701856e0abc18c877d0df71bec3808a6115a22962382cdcd1bae132c2e387048f630ff4383c47502411c1633e84791e3e048423a83fd19a6253c4a9454180de023c2658dcd1b6a15ac2a08da90d6711ec44a45419b6a19f426585c70c2a219c6018d11002e2f4c5458d4c80c319f4275847902423bdc23a83ab07ca0182047c08f1ba910c627284e30ba215021a6c89919b5023e0378dcd011e36dc5bc834d05aa36942188df10b8e175a218c2d512ca10c43658deb1bf608ac255847b05ed10c65bc87b0869b0d346e88dd70e523d144f9434d96f236b46d78db507421b2c3dc881d1dee))) (q (q (ReplayFast.packedGroup 6 0x281421e817713810f66532887d1359043e008829880db10743038003000e0da40368557021e19ca073c11f01cd0b66014851f02de1d0a0c6c617021e1a640c681d48533076416785f28423005c4d241438036118c1088b7b0c520b641dd411b80fa1f9a038cb1500e1040e08186170e6a006c231821105b22dea081c0790c2e1cd479f821102061de2073c5430b56197c31d80e7000601f403c8e971aea08ac05288131e3e206c3e5817503de0adc4ae8c511a6605740b389471a01039e31d863f040a1a0c0ba8143053208ac0738aef0236112413e8d7508ea1c74052881b00e6032c0bb81d900c606fc12789b681cf0f6407386830d36160c0178e9b1a02118425e8e7702d6141c1fc851f02b23a6416a848681cf1a0c34d85830b621244017820501ce09cc206851f07b90f66115820504fa1c746ba8063049e1cbc49c8b811a650a6631d8e9682871a0c1cf846708920f6457140e78052124420484c10d5e15bc0738143039e0a64038465f9d0616ae2d585428caf185c2e345ab8b0e139c2728683113e001c331887d037205d4588856b0b5618e4309c5350ee62bf4302c90f055a0ca22e3c58709ce13942a28683113e000c23085c908bd16ae10281b90c2219122b5c58714e1150e7a186250ad63a0c7a185431aea09d474b80971026206478f8889076208ac0f78a8f056e0ac40c3803305aa1d2c74d456b92ca3d0c1c180070006198c3d581b91d0a0e942b5859d8c223a222b5c175162213a411581751ce615ac4058ed304160b54487456b845607bc55b82b7036625742f98cfc818f08ac1f886530b3a0a4a045c08b0cae373402880c6887f11ec40a40c7866a375a045cdcd00a2023c2858061011610fc37a80c71bd616ac32289090ff1031e03080c70117195c6e6808f00a2142c030808b0d1237542e38dd10cf6375c2b385198ff2135618c822b0e1a0ad205ec2750c09022e6e6808f00a2142c030856b0cbe36d46d7867b0f1a022c15a82fb05aa26646d84051817a023c28580611b9a1b846e7805108f61b3436484d51b8619046fe44d58d9a1c04309809b09aa1462380cdc10c8237e2028c0bd1b9a142c04786e11b9e3694364847b0c2637441038dc900a2374a376c29d054e2b6a370c0bd0a16018432b86cd0d921b8221fc43f1bd2190c6e246e18dc218fc4d58de68dc3185c17b8dfc8cbf36a431f8db28caf023c6e745199b7219046ef427187ca28ba05ecdcd0cf6018405e82710c8236da138cdcd011e09c43dc8edd0cbe372a138c0bd04e10c2600a896a85ef1dfc2c885191dd903ce3dc881d1da63c7c07a40bd9b9a19ec6d288b30cad023e12d8dcd00c202f40478b790cae142c07982f70c860c247008de90d8e11ec6fe84a50806377a184c061017a023c07982f70c8637345bc86570a161b2c1848deb094a11ec6f0840387d60b9a17bcdc50d96371a079cdcd017a2de420180f305ee37a2079c403011e195c6d280bd00c2185c6e6881d1e3e03cc23f8de11b72376423d84a104de1a4681388bd15b503ce0798dca8807023c138c061018f190c6db408f80c2185c23f80bd04e2023c6f086cb1bbd023e04786571b4a08ac05e850b080638046f486c707d637f43e880c68807023c32b8da5045602f428586cb061237ac3e883eb018d09c604786571b4a08ac05e850b1b9a22cc33e8e011bd637841f58271103e1c944228dff018f222c201408f80c2185c23f80bd1b9a2de432b8da50456031c6f08ddf0d96023a063c0bd00c2195c6d2822b0c2e1a440638e010d8e16fc6fe40c780c202f46d2865704561a4436583090dc200dc0148dcd16f2187c53885270ab6138c2f883dd09d22bd41f283ab161e21144238f531da63d1c16a8f2b1806031a370c0bd0a1600cc538852708060dbc57a46919b9a2de43d146578a16374227ac527036110fe320863f1b75090e23a8b31157d02f612d8061017a185c34840bd817a142c6e68243087e3742079c3eb01e6185223cc0171de110fe1f58dd51ba611e433d853901e71aec23d885709d203ca138c3eb04561e8c32b86e1114d090e6d280bd0a16018430e86171ba20fac121877f0b2213a428c84f50dda0adc1388257015e097425f835704e610fc45b40bd80c202f4344c63f1b9502f66e580610c8636dc6e680610a163694344861708f21dfc05e46e78efe16442748519105e238a348c47f1b911a2633d882c8d0b13cc2d341c588f60712324c27511c10b1616289808b7f02f407b81b10f0a266a2a0c0f70dce06c2290c67b05ed142e03086391baa3734030863b0a16148433d8dcf117e1b344ec45218a820182285c0610a423734030867b0c7618e428585bf0b8e185442b86490cbf373c56c8dd48c9337a46f588a91bc516fe31c8dd50a8219ec17b86cb1bad142e030850b1b9a18e46ea867b0a8216fc30a885715b2373a2efc6cd0e0916fe3668dce8a1737340308dc90cf6150424a867b0c72142a2cac6c505ed150631d8dca838b071427487068a1711e417b4495848618e430e85910efe13a427a85a70bf21af426381d50ab61a4223ccdd50d8a374a187c5030b2106b63a08a85061e0ac2028c6330a16014446a83e5035910ce28084e30dce3dd211ec02d04ee08f2218c4810241100e3168430873315cc532437d86fa0e640c9435f8a1e0d32030c64b00c10d3616a828c866b) (ReplayFast.packedGroup 6 0xa140be40298052058a17ccf2b1f02261a142c02902ea058e538852702ce057c2bf868c82bf149c301406580ca05f417b8015074208147ba83990afe104c4b5406582fa0bdc0ba8011162200dc1d0806d040a059c02d85dd0326180c172841f01021cfc16a898d0446058c03280830f5e0a14255880d065a0be40af87f70fd50bde0be817516220b661cc802502ce10944d6860282fb047c0be8d74841f18b417b417d82fa0b64036811f1d1a11f41e08283040a09f413a882905da061c47f82b718863404008820f1e6d05f616c806d023e3a340be82051d2e03d442b894d07ca0fac1f88e771a020e6c18440f5845603d20bec2d900da047c7468e9b07820814141867b04fa19fc23e817504ea117c4308aa10872113c2ad818302fa21f44fa89c10c4a07644c684ef0d7e098c5df445f84ea11f476e8ed30f82228c3818f2a886b18bc1db4419890a09d40c542d9823e0b646ba43718c7e169216cc11f08323a0c0368e8d1d2e08ac05a867b1d320dc413a82d91e61106618a8e82881b003c0b38025084a27e44c643df84ea19ec4be42d98d8a3a6a0bbc6cd0d92367207dc4350cf63c2205ac315073a269c167862d0b4a1dfc31f88c8814f076405a406d80da198c03681b901f6029c0368beb070503ee03685870d0621f40ba8b110706001c27284e70c22184a01dc07f007501b6053806d01f605da0d2c07f00c505de08b8dac81c3218c68040a782ee03840bb81b9014e01b46e7417782ee198c053806d022e373a0bbc11702ee029c0368dcf0b0e139c27283831b92146c29180030c5e117a0bbc117034a029c0368dcf0b0e0e0c27384e50a3e13a466989d102ee37420d2c117034905de28d8176834b029c03681a483cb284c3f9851b0a4612f20d2cdcb0ad6373a036c11700d9052e1d483ad07ca13a42ac406d8b8e3694036814b0d06118c5bd85830bb1052e2e3806d029601e46e481fd0a0e334a0a5c079073e2bc46e5406d8b8e01b408b8da4821f00ac1da406d821e046c0364143845212aa087c06d021e03862c689eb00fa0e7c0d2832501c23f62037c8c700de3fd2087c10f00da171c03e839f10c6334c2838dc8821f01b42e386831b9610340a186650c2e37246ea8dd117b6004466983df0dce1c7c6e9406d822e01b42e38d1480db045c036814b021e0f042e3839f040a35446e8822b03ca10642d68cd283cb007c1f289610bba1ffa036c14b021e171c3418b3d0782132c6a88dd50a2612cc189822304520b540368cd28297045c08785c71b92052c6e883df13a1052e2e38d51021e12143238683073e28041ef84a90f6a37541f283ed0a26334c33884b2821f043c08bc07f0295043e08785c71b9600cc34181e50b8e08146a88d15076a1f84295827d022e093c669873304ea1bda087c5c7021e0b64244807f1b9112260a58dc885b3171c16c807f0006354468a8cd3045203c40ec80a504ea206c62187cb056e244c02042d98b8e0b640a5c58d073e06947fa8325001a052c0d342d99aa21a0c68a8cd3045203c40528275103617140f583df0cb5043e2e3803b00fe372403f800309961a0c6e581670bc207640878c511ba60adc27585110aee111c247848905b2277c263457780fe000c45c85770b063d8416c850c8a2301fc227843d1dca0ff428845c7899603ea206c63f0cc90cc620683308b5b121413a8803140a0b544d9456f845a267223cc3ed0df1050e31d8664827313a42c886e481f7029c073c11f1c1d029e05380e7073e01e423c40e7814e050c08f80e70ade198c00b86831cee3a5c2d58463020603ec11583f1018e2dec74c81390a1e1c9439188491d3503d6407881b01e9050e08f80a70d06050c2b786631ced15be08f80a701ce15bc33185ab83fa34022b7c0790a0d14be41b8844814f029c08d852e8a8f12a474d452f814e039c08f852e885f10bc407452f837239dc04f81b900fa3404283c683053308a41f686f9031b203c40d89e2814f0a640538d6f023e24ec6ba40a78ade029c08f893b1a65029e2b7862f01ce029c2b7811f073e05d47a1852f0c220634283452f8782151c32b87331d2e3a6c68080f107e2031c042852f0089151e102839f002a195c74b81d902ce151c1d38c508adf029c14c80e71cf208ac08f8e770b0e139c28784b28aaf055c02d40a78532047c0538d6f03b635d2053c0a7023e0a6407385570c52171c283cd010452141a2abccfb1a5a150e11484188a6b0f941b9452f8f961bf45d7441d8c721e6a14cc0e70532047c3418175083a14bc3088d00883b039c3418175083a14be11483ed1362216442683c707560ea423a84e9089e11242d680030aee076409b88b902ba04f402382b70f8e202c01f451f94261eac28784e90ea1141e20c8d32883b0a6408f817503b21a0c680858707062c4450987ab14ca21f400381bf0a6a18143b940c1845226ec1f680c08533029c08f839f031a039c102829914260e0c3d5850f000613a437d8956853305d474d8e9704560fac008829903b2059c74c841b98a20f6615b892c831b016c176820f105105de2e7858714ca1a0c29185a7097a106c0c6815680db0e7c02d8893032601b429740a7823e029c6ba85870d060f6427340a7873e1e6c073820504fa185c341839f02ea121413a8011004a3cdc0b38425131a1afc124893d012a01a41f28699014e)) (q (ReplayFast.packedGroup 6 0xa047f587af0b0a0d04111801104a634d4574810917ce208c06a8496815b01b4056832f823e014446383a71fe902b605680731cf20164039806d08a601941978d02815b02b402c417780e601b474740ad80da02b473a80f510ae25bc26889d0815b01cc029806d1d5605dc056802b1d8600440b38425041e26347608109165e133a1fec07b05cd0fd632283a487b3113c29a41e187ca106a02cc0590303014c015806d076a01ec0be417780e601b41978d0c80b305dc02c40a789c239ca02cc05900e6014c03682051ce639e473e822b014e0cbc67d40a79cf223741ce81d90022059c4ea8ae9014e31441f283d91cf505de03680ad916a05f202cc3f502ee014c02c81e1064a01ec05688dd00c632d2056c7211a5d0166039805308a6078403d88c7056e0b3c02c80630e660604682405988a63a14056805882ef05dc1fac06d065f01bc0be417780a601b408f805100f605da15dc8d90c2904be23d809a80e701cc02982bb0742162c5348ae9025e1d3215dc32f00e60aec0378d0085ef0bb474442bb857601bc03942bb80a601cc15d82f7118e0c941678d050d920a042ad843e86c7249c135807504a50bde18a8cfc857701b467f41578a1e0b5410940ad89d213ac056409b8f723c3c76e84d7079501ce039862908fe01cc0f0806d00a63a34164839b0cf6340404d8e990966107474d407380e6055c03680531cea0b2433d8cfb04b60c3c73e84b31cf50a261cc85a680e70aec0ab82f700a60b2433d828907da01cc24e42bb82ae0bdc036832f19fe063627782290319019643488830b4621841f2850f1da601920abc32f05ee078473b81e100da3a3468083ed04520aec74c867b096611ec74d80ed02ad0bde18a832f05ee0d8c187867b19fa3a1c259825b1d110d8e0f08e8286671da443c8770865f0b2402943139a5e0c0e33d86d685ef07840368e8d01723a02173c39b1e910b26015801102ce10944c68249021201a20f0c06d02fb047c02841779d02018c67f416388fe3a5a0abc82b1375049603183fd081e055c505893c815b16447434065927a24fc4494053824a02b4036806500a2231c7fa825f056e0b5402981630b1e366a0b1c06d00ca01441928829015a0494029806d00ca01444638ff5056e19fc42589310efe35dc11581ef1e3e05dc40e405380da019402888c71fea0b5415b825f0b1e3a5c036806500a23fd416a88c7056e163c192867f00a611f44148ea107ea1b3428988550a2a0ec4111873303c224f42bd858505f60f942098e9f066639e2029c06500da0144192882900da01447fa82d5118e0adc2c7830304be19fc102816312621dd43bf8ea10d9a014c73c862f019a0f7c68140538d9a3a7c2f5867b00a50496056806d00ca01447fa82d5118e0adc2c78e8e815b02b4092806d00ca014412f817d1aea01b40328051118e3fd419282c9024a01b40328051064a212c6bc86c90f723b7441489cf0a2635ea0bec0ad024a0c546b8412580ca01b40288ff502fa0f0412f8325118e081413e828305920494312867f08fa3a6413a845f11fe151a092c06d00a20c9441488c71fea0c9416482d50626144c0928ea4859319fc3bf82c909622a1a0bec06d00ca01447fa88c704be0c940be42c98cfe0b243bf83670ed505f618a882902c719fc16a89310efe3a0c74381258d9219ec1c540ad80da0194028825f00da35cc056806d1d1a01b403280511fea0c9416a83130a2620a4749411d90220d8a056c06d062a3a02032c06d040a05f403280ad023a00dc0b1824f024a0b64187822904b61d9c39e85b9006e0f046c084231b0636141f88488824b364c4e58d7f024a031a0b1c11d015a01940be816303b635bc16cc3ed051311ec33d82e682c70474032817d00da0c3c6ca825b1b2e1b1442589e4823b05f40ba806d16220e640568065023a058c660411d82ea096c1878b1105b2331c6668ccb0d8a1482061c9d115ae25ba056c06502fa01b40568d71018608a4019852709c605d4538857f0e860574095855b05620b54425820b10361f2c0f58867008e0f941ee847508720cba061c17d00da01943078d70815b01940be806d040a02b46638cc50c1e093c49a8cc907322e245c684cb0ece04740fa8a710a4e169c666847f0ab6138c0d884a3198613a4665873d0d8a1c9433d87e5051229742288f0e815b05f40ba802905ee05d40be8b1100ca0e841028d8b04560c2412d81930c0606ec1f28d8f05aa143c6c68ac3141202b2039c4950b9d0196032817d00da01cc06184ab0452118a061c06d02fa019403984ab02ea081458884c7049e16e41e08423045239d474783ed1286276c4f480c3012d131e0ed84c689df0fb449544c7845239d424280a51e9e26ea255c4ab19fd117e33d845f104112ae2a0849d8cf6341412d85951a0d01ce032817d00da01ca244c725148d01ce244849d095608a403944b38d8a2792255ce81045205d45888f5305aa082c40d81eb065f07d4293847f09c613a473a832f1d1d127667f84890e6601ca244c48904521274039c275090201cc052449d8c1e3a02039c81b00e6219c0658183130d12263078cfc88c70294259881b0a1e219c273855b130d0c26008896a850b143c42f84e31dee29ca0b1c3a1040a180c0b183090a46104a0b1c01107820e84102860300b6064c20f850f0bba0b5424e406580ca) (q (ReplayFast.packedGroup 6 0x380a053c3f5014d0cf6340862512b5057e05c863b0a4a288c2718571067a0f6c5758406814f00a415f80a707aa184422f841c814f029c0d5805302be00a21eac0530356029c1ea802902be2c4430582d51ea50f560148b910a4e00cc4b28a7109c6166c2748129157e08241f2844507b9057e7518e490a4e25943a484e30b3613a458887e902be3422121cba90baa1e4a0b1c58900fe227a053c1630782029c73e41638356014c4b88e7f0d9638ec73c80970cf23cca029c56b0053058c293861114e20af42ad80531aba386c7168e05005238bc36587f907aa182a014c1630a4e0af4702860f1c56138c2748d5d04ea1fa4674825f0051014e538855b0a4e0af4307861102c6090c6cb80531ad636646c986cb0ff219e426a42438a4e138c27482bd02c6184401983fb04be1cb473a8e951d2619e4365824309410fee29382bd0c22058c58883fb1cce016424643fb96223d4c16a852709c613a415e803302c60fec20485f107ba0f941d5884503d63b4c10b8f2b1cd110260b1860f0a4e0af45888f5305aa0fec27184e900b2398c01480590a4e058c67a81b10e3e39921fdce4d00b2110c7574129800625941fd857d0002149c27181290e85101e203851c85f3154c33640539ad6014c6ae42558fda129c12a8aec83eb38444d18ce283ab07546d086c71b39058e0b181d383ea063a0b1c16303a6016417c825f1622149c05c87c91ea6138c6af8d5b05aa13a44bf8029197d0be60e9825f1622058c02c84cb0782230c7a9855b05aa0be20e9c61103a50e2e33e8e7e83a7074c36d84870716358c6b28d5f0d9600cc2938a7109c6156c27487f906320acc15b81991ac2290c2288d5a8717074c6bd848703a6117c36d81630856075476c89e51e8e149c0198a7109c6156c27485af0716160421c845108ea0f7406c827307fe1024661438b96220fbc24641d58d8a07520e9c1d3090e117a0e9c1d30cf6058c2438ea51c2a12244598ea083a7058c33d838b05aa0ad453881d31ea50e2e22d86c507151236293803314e2138c57a815f020512263638ea8890f10ac307445b9d4e110e365860a8853107475386c51d51107636586c71d4910062818890809f098c02741638356058a1a1c2db05c60c24129834312610f4e14f821c83ab1b2c6cf416382c60e742938965006629c45698b111ea60b94187861d07a62c440aa874f0ae615fc13984e30856263402f812b056602042f186c1072207521e9c58b15a60c947fa87150ee5058e3088162876f138c16f81b109ee1d143c8871882c70fd42158487080210a420e8443096a18cc52184ff0a2e0f4c0b18469076d10061fa842b0a4e00cc53884e30ab613a433d845b07de100222dca71090e160422d448787ea118c22f842888c719ec29384e309d229c42ad803308a1117e28181b10a2e18b44d382cf16e1116e33d852709c629c42d7855b00663c3c23a83dd01b209cc1ff8e3a88a3090c78744438852129420e4429885239b43658e6e88531b1c3628e70883b39543658e52883708bc1fc84ec881f09bc25042bb88a60aea200c81d1e1e3bdc23a83dd07ca0eac5458d68860b3c3440087250d961e3402a83050a1e1ea456143f58c7625921f9c019029d076622981d8875f1b3446643a789e613e21c2c62d0b7d0dbe23087de868f11841a3434185fe246a0c0c5f503010cfe019889a83e7116c0f9432f954e1c9a189c68112f10c267cd8992850315341d7427189fa139a081c5d106dd006e00d8102836f18ec0db426988c21a4a12ec6f507e508261d0800c840f18fc20041e18cfe09720ecc67d067d06fe22d861880b3079c02c40db85d2036a0d5c6430c9506062d9844309c9058e38b8575035503d63648e3681ab0acc2f382b4818f016470740c38b223a62039cd2d168233ea02cc0d503c201644e5805307420f0403980c3022a082423f40c38fea34b2039c0590456097c12d805300560e84039808301ea215c3e580c303b20c3c1cc81bf02c6140400f84e30d3e3d8428782b7018e34143518d0682c708ac1028e7d1cf6058c0c08cfa82c708ac06383f1090e143c419804680b301b412f805300b201cc1038e790c5e058a103c3a1040e1fd469a420787463a3c1e0808308a607641cc81bf040e09a42148d0284d300440b38f6104d23142103c223083e1cca0f0c0d503c20a04103847b00b239dc07a885710ce18bc1e3827110d10a0602c80731d2d078602c806d1d190606008816703c20c220bbca710ae6149c246868481ab06040bb80d500e6014c140802f045619ec187839911ba0c4c69b84e10a4e1d9c69c838516622522189c22b0cf60e64187802f09c2149c0fa8a710ece138c23f855b070a13a41ee88ad07ca39f44a48e7a8503096c74483a1040a0c3c3fa8e870d8a0fd41898e72830305dc06a80591d06016403984e11d3608ac33d8205016a3a644a484b307ca2754680417781aa19ec02c807300a63a5c742852703ea29c4271855b09d23a140b18e7911ba24bc77d40d582ee0164036805301aa043e746825b1d2503567468e810a4e138c2748a710ae600bc0fa847f0a061d9c73a8e91116e0e1438f83dd081233fa056cd351682340a02cc18100b101be03d810e80b30164056806f00da0cba037c06d00a601cc08f805100de340c01583c100f6231c7fa83250bee072c15b82d505ca) (ReplayFast.packedGroup 6 0x9ee16a860a836f06dc27042558d02112a104c0350c860ba412a888083a7074c3e1415d8cf21d7208ec56d087d038e1d08242811f0fb410440878a261bfa021c7ef0b960d1c3fe849e802b047400a8043010e096c70a40879c12021c04780e3061e1b1470940e39c1a19ec6ac848504be0e84071839719c6384402d840d0101023e704806d0f56284c70184e90a1e23bc4df8e10810f06e47068e090742023c0dc8e0d0cf611ec70483a101c6021c67140e38cf60192047c1c51a362d0416c8ce2810f2d042b08d1a80cb0fb449b40439c2e0a7c00a8e09023a096c70a86cb0086356424283971c2226fc0438e028087385c08e825b1c2a005470483a107a209ec70180431682019468d405780ae038a021c47b085600ac00a8e09023a0f0467183ed1376213c42987c51e8e20043e788e1011e09bc0e5807b0f86038c07784bb0086125c0ae85230c410f460988e0c86eb0dd4189c3130ae203421dcc63d0b9d0ece1d087f480cb114c032427b833e09ea1a0c02d03b90cee28789d28663192c01882e9204e166c588815302561eac13d429b86760c9a13dc2e9204e0ad458d82c306820c9a0cec58900f20e8422a81b5034205345a4418b87da1e5208ece0f023a260c00a8e090cf6062c0c388b5059e385c70983850791062e33d83b8823b383408e80251306004427d411d802a382467183ed1c1e047423d867b023e26ec6d2884f10a63bdc7a381330872220c2ad856708a6062c70b411d9c1e260c7068ce31c1e00547048117053e385c367811d1c12338c1f688df0daa385208ec0db00fe0e7c23a84851ab200ac57481cb0f86183414d827b06ba04720c5c8c714663472023c50f05d208c448881cf02ba011c1119027122e0c3458d8252825318e41cf86811f21036e58b89ba80df11f44864015866238340948331017201bc00a83311c1a11ec1cd83c107fa0a0c6ac80db1c0609f413a83d11c2a3cdc45a8829033a385c2b38aa2825310cc707406f80de383c19883b280df0cc405c83311c1a036c701867b08f601bc6ac812904ea384431483d11c2a22d431c8e170316159c43d43d188f6144c35987bf11ca385a1dcc5df1c29036e46f8e150d66047c70b89071b49009e1e082e9004e07740b380db11261a3c2d043b78c7a1e6a1dac19f01710ece2198e0c874f01e43f343858d921b3c71c4331914a0cc4314847f13090cc621583c106620002178c73b05e10d7e242864886630b5c19889848673121456e433180fe00c41da42d78a6611fa0bbc4610bde1b640bb42bd8b36192a000ce0d057a00020c8c39f0cee18cc311801b03210afe230862f002a17041d383be857b380c036829f8cf2385a140c02509f5093e03f805a848701f4778417785ae1fba0b7c3eb02ee2d9a000ce0d02de260c00041299ab204a4671416f9c0605bc00042098df218520b7ce111c16229403f816e83a72b7c306416f80da382470b83eb0d9e18545da86f88003000470641038766210a000c001019e383a000c0011c19034e18783848003382c7078e03020601b40b7800101a6074c00a82090a023dd436c857d0882104c5aa41d38206034c000806d076a074c00185011eea138c220850f0a520ee41f287951c29040e000807d076a034e098806d02de040c70480d3083d040e036824f0846040c0e9cd65025233b2081c06d0c22090c0818ceb197e1b2c242839719c905de56b8abe826301f4340889f0ae215f43b380d18d0201f424584bd08910006003800101a204c20b7ce351abe121413a84a10c2238ca0afc001000e1fbc3f883d10c9d04c6015813100da00940af40d387d601b411189af049a1d541c08387053e0c9c15982b505aa082c149881b0a1e215c0f584e301a611642e6415f997e33b4308848504ea1284675413180da00dc12784230c22090c0818e351abe38cc242808682070fc41168a4b020604a6242827511e9040e6b2878d1ac503460158710819f01fc2c483388173047c04540a188a625b202fc405019e028202ec631178d014e16a8192805300a4017852709c6017424886a500a60a041ee405d8a4e138c014802f073a017c02e89650c76149c27184e7017200a4017810280bb149c27384e30b5e02e401480d100ba04a2029c527005200bc24886ab00a61a92081c3ef02062bd202ec527005200bc1ce8ae90c4205bc02e896682532bd40e8848c80bf072c03d805e8173149c2b582bd017238fc02c81d31c1902e60e9812909ea149c27184e9017200a40178969026201647088e151c2619ec36284af0dae338c3698d1a826304a427a8527057a00a401789691c8e391436284628253149c01482bd09c605dc0e98e3b00b2382205fc5491085029e34086648053074c014405387ba15f419840298f9200a40538053017e35ec31f85251446057c2be83b6817f029c6ac80a7017e04a4365867913ca33042938a710e12156c28c8d768253029c0298d7c817f029c02980bf1ace190c01a82bd06be0f8a05fc1ab1ad9029e05380bf0c22385205fc02907aa029c15f839d07b61b2c05f85890b3601fc44b83f509ca068431186770262018c15882d503e902fe01482bf07aa0f6c03686f5048608141ce82750f1a149c0198a710252055413e800d0e9e27ec222851d15560f7405f84c512a10f6e053802907aa01b470b42bf857e2c421eac0a70356))))) (q (q (q (ReplayFast.packedGroup 6 0x1c043c2e9121d00d6198801b806a35d400d80350385010e08687b68037010c01a80870036026c5c180a308fa0ba437a821a81472e0c37a829705d2121406d839707ea342a04dc043006a021c00d8e8d0cf611f4325863d1d2e0fac1cb87b50d8a030a021c11d006b00d40be80430036021c072817b0136237c2b3867d0d9e0ba405189a71b3905ee36688e90e09039602180871ae500d6021808702fa039401a8d910ace0ba446f853f1b1d00d6043804302fa23a400d803503ba05ec1ce80e5023e022c22a80a11a1d03960d58d888087039413488df0086021c74940438316144c36686f5010e010a0bec08702f903960c580e511be3a22072c03503ba03920c5c0870d9a192c3218e8112ee10c404589071d15021e0438d750316021c0e1c8df1d35062e0c580870036070c37a848505d22e1c10dcb1304360e5c1208e9683871a0c7cd84850a66192c31e8e9716321ce4427844f1e3e1a444c683dd053a21ba0c5c087023b06ac741409b91be3682043c11d0136006c04388df073e047c2168d7b1aa21b5403f829507da3302043c8df0036026c08e839f090a047c589808700fe062c28984d10f6a0a541f68d06831712141e586ff1dba3aa43dc82e9052a2e3c4d383d2810f37540438dd6823b237c04d801b022e0ba4325863d023e37546e883eb134e133c6e9409b91be06ac7449029013606ac00d82e90c9618f415882b717663a1c4928e8481371a0c08b811f013503960d58e888137372c299831a8037006c73b811d0036062c04d81c31afe1acc08f8d87120e354a04dc8df0316006c08e821d01361014072841d1d59039620280e4843b241c2ae411d803639dc00d811d1add070e46f8d84823b237c00d818b023a026c01380e51cf9047608b855c81cb2c5c19c409b8d9e0472013c6791cfd006e0c580270136062c00d8d7511be03945c18485043503966ba839b076e18bc0e18d011d363a3474b848511e60fc442886c51106095c0728e9884373a7474d803105d2086c2078fb484373a746808e9b02023a5a04dc09b004e062a104c6d50ed907e608f82d882f71b3c3668da08137237c04d415f8d9e1b24753409b8316006c0af809b10960a3c6cb409b9d26121404d415f873605ec4258d7302be1acc1db8d7c82f71b342898043808605f4202415f99821e5c6bb40439472185442b843280370e6c0c583c1003618f43148f430d02118450c80430006001c1b983bf06de199c35f821f043a0b8c13f401b82f6185c30e801b0782057c23080e905d2409c22c843503e61554213417b873618bc340862280371a0c325861700363e6c0af846101d22094174902702f61d8c10d844702fe3e5c34c418b831606ac6b8417b80621664299846107a21ff44688449088e05ec3458003119e20ec118418b84123a0c0c5820917660944745863d00620ba411087ed043e09fc111835d055e0adc0fc81ee84a3237c128820903163a0c74584311d010946104818b1ce63a247418bb307aa3b647b98e8b01d20ba43ba84610c5e1e343ab87590ab60c6412882af000611641df420984121d7c73b818b06fa08243af8e75086239fa221c11f0a150df619e8209806a190c104888105d2209c1be418b831606ac0be8e828317045c0d5857881d303a43fe818a888321344e344339d260ce4746442d8cf235f2211c07f0e2109a633d828e813709a433d809a883b11f404d40c389d2030a062c07901890f76018821086870f94491433b88c228d218fc1bd04a508f61c38c50845f0cec272420f8cf23aa206bc6791d4d03564318cd280e3400455840478356035474180470cfe00b40ee820f047a3a6c74c8e970d8a035c74688f300e2340206bc0d5008e19fc11e8e97041e3a6401681dd1d363a0c203839f00fa046c73b80e107d611e411788a7158501c67cd8825204e0c7c03840d5805a077406b80470cfe083c11e83431d123a1c74283dd1d0219ec40288a101aa0c944c743dd822e263a1a1c6cd0d923ada06bc04701ae00b40ee890707b9074633d8e7481af011c2048907068602e2038c2e9005a077411d823f04a6086c1868c2f02b2074406b8070881b3a3c3298cfe8687409c15b864b0c3e241c33f823d023e01f42898dd10ca6016c669430986120d0c1f1cb1b0a6108f601681dd0c7a08f41a183e282fb241c0be4409802a382a107c02d03ba1c6c11e820e81eb1b3407a43b58a72028c0f5809b085a134a147c12f04d3136426d8928831709a436180e8823b1b347584047805a067c0c5804711ba04745c1808b03ba3a747468d331d362c4c2b6828f1d320bec182c31908110a3e42088050f72114c1d8889d1cee0c143f08e96823b011c32180a6808f067c0c58047011600b40ee8e9d1d063a34589811c808f062c1478011003e00b45c38e9d03ba39dc7418d0116263a6c1f687bb0f2a1f34023418b83560ed4206819f005a0a3c008841d023e07746e58dd519a622fc33c818a883b047c6eb44138ff23a22206c19f0172067c147801f0ab90f4e4f38ea685b701ec0168455002e06d430f892707c626e416d825304ee0f4c03a44098ff23a6a203c0151c3d101633d8b7e87f7047c03043f584823aea1f7c105001e01a21eec11f1ba90f6e35a87b887ab1b343678eb884bb09744ca86c71d9108f631e823c85f30be433743d18c5e21ba16cc6791bad) (ReplayFast.packedGroup 6 0xdda171c44b159a112216bc8d708950b4e3638e12858311d454641bd8ece147209ec35b002e224409e81bd064d05c611483ed106d034e167840101a5010e02182c302e2075a15fc07b10c5010e4dc81b5124e094c1358042857b08ac387429780562c6c15a815b0426073c19341cb8c720bc2029c1cb00a50a560cd80b8851f01f4189428b802a3862125c78f148613fc0cd820504961bac20887851075037633e80dc841b0fe405084db1e15055e76e820d02ae252a13fcd3308a63a3213dc2c1130109d673b86cf1cfd09c61cf86810b5105360a684e684d3148473a41df804218dc1d0868106de193c31181df0cb22a9a12ecd3b0d8e34da128c61d0cdd08c61918230848706646c7423185ca0ad20d1c77306d6068a117c0030705088631d840b08760e2422b421f845e139a10dc68100fe086c224421d83a61304306420d9dba3b4c10689ba843711740e941e387d6086a0d8ce8b0d8e3a1a0b9ce7f0d8e39ea07bc63503c606c41f980f70691026e0b985ff013506c62818b4a82330e2c73a40f78742007428182d301ee06c40f1813b028e04620a6c14d034102661cf805b00fe026210dc3ed1a05082616582b10c36007403b853b03ad081e2b388ac80e701cc6b741e38a061f4a0e1c47b1ce907061ce8290833718c40c7418988a6019a0bdc26703fd039e0738b18818f072c015815280a316e40bd818900a2031c028805900da066a0bdc18902f6014402c8e0a837f007c2828b46835706fc34181e308c211c42c1844682f7014402c81890029058667180f587fa02e2079cb1f03fd03a674a86c71d2101462dc805081cf3d3c05240a98152275c0c940e583560392028c18900a218bc00f82b901ea03a407a82b902be039c202881d0f763c7c7ac80f302c23a5a079c2b902be03d4073817b04561014079417b880a3b647a3801f07363a8c7478567130e047c6bb8ae91ba104be1e2865481d311843278675092603a455383870f1103d615c80e70c5e007c097846102360e9c211864f02f604a433a83bd09260f9407a86590af2070c0fc81c0838734cc6ba85431a0107063dc8419041104be20282b902be007c0e1812f1d1a11ec3dc89631dba0702097c1c30572057c00f862f073604bc3dc8edd023e142c5748d73083218e421941c38572057c07381c31d063a3448a85fd1aea0f7c68041c3838627fc74041c3838617f410341c382be3b647a380e7003e0e6c0e1821b0ace19344c3844f14d635c210dcd0907be35f2103ce8b14063a020afc15f1d3a1b1c74c41f593ca33020eec26f0f59070e574844281cb007c07241c187b20f1a0d5c46908220dca0c5c46103072bdc0bd40e7807a08140c580e70856060c00040e7803e0e6c01e8ae901ce022a0cdc03d003e0e6c0178fd90171062e01e811b007a245400f839b15d2022c08f84068307007c5ed405f8cfa017a027c39b009d060633d890a8147028c158417d8d020afa07ac91904b9008e01183ee819b0e7c12140cb8c020602061c01711f1006e0f3801a808f011c01a40a98006133202fc6cf079100f66ac80c31c1e00f401a8e0280a318bc054403d802a014401e805f05f60c94518405f9c4e1b3c13d89a680a3014405a803c80a300f44d38e1705aa1b3c305404f88aa0d4c23781b500ee02c40278394807b0054705803d00da383433d805f00a2032c70480fb1a35014601e806d036e1c2c07a805081971b24709405f80be00f40368e0c80bf19ec02f405180a215a4541405f807a01b408f8051120627fc06580f5006a0c944638ff50bee0b5402f8617019a07d202fc05f03e9032e01e806d13fe18fc01986e30a5a1f8c1038b0705161c6201ece17086200f2054c46d0a12235201ec17d1c1a384c70b8385002a382c14f86811c1200f408f8bea807b13ac30a81eb0f7602a40318abf075a113c224847504ea182c20b84a10192032c16a803d03820cfc675417d9c1a10240bdc1e3079a11841b78661065e03a41c38c0a826f047c4998050823b11f478740e588e2105413940db85aa0aba061c0290811026e27b8136806b06ac204801b8036184401a40819ae2330417a8d76806b006c01a808104be0af40148d710186143c06d88ed1ae5020601a808105d20ad458d842d01b63e1c072881c8103006c1d08f9b1622026c33f803105d214cc8138825046230bc61d811d1636146c3b1825306ae1b0434a856508d6020204dc01b1622026a06dcd7b0d9635f2051c4e3095a09c201ac01b0c22006c01a80c30a1e028a061c2e9056a139c0cd82308147028c1ac88531002213c78f88571dba121400d803504be0af420289bf0f72036c0bd869104de1adc06187dd08061d4c75140c381863a4a0bdce7d0c1239fa08ec0310239021e362806e806b006c0518b11006a021c04540e59e3e1a42043c029090a021c1d189bf204e08c415b850f06b2213c4298f1f0fb607bc348822304de032c0c18929083e1032043c03105ae39d4043870681873a5436586fe8147006c05180e50186006c014848102f61a4413784a11d1505ee7a287291d15039600d80c304be2c440518c2f01c9047604384e481cb3e6c1748b1b04a6192c30e802901ca1b141878e8681cb409c15b85330cf6120441c8ab912c6095c7a2844f0d220a7434c40db85ae006a061c01b00520cc474040a38052167204dc3830f56)) (q (ReplayFast.packedGroup 6 0x1140ea881d018e03041f2834f0c9e113c6c9816512c5031e0138035017e008431b8039093204ac27482b7005202046bc804503aa20743dc8edd0182077c0b283c68183009c44685e5199a22c42878910817f02fc6b380350f7a02fc1748d66817f00a405f8d70810300a40608d67033600f46b880c7017e042c27f8a430c66143c04040c78182359c0148d71033600f40638d6f031a06ec66040c7804e01140608d67033600f46be810b049633046bd86cb13c903061688034817f066c01e8d6f139635da057c19b0079011602280951acd026e013816e812b066c02c803c811b18c44b983b7039e05ea018c3131c79009e0138031080a0a4402c819b01bd02161d980348063009c202867b017e009c6e6811f004e00c40e88e8d00520ee47408e8f08823d1411882ff131a0214348827700690216013809a806316e433d8027017e373408f8e8c804f025401b8031011a000c003807d004e118419587f106e60214057842701820dbc32c80ed0cd600d2060c191004d02be23086770c0217e43fe84b706de05dc3b74085804e11840188182804f00c405f80af004e023403e804585fe00d2013c19b018201140188026808b023403e803d00622ecc046807900fa02fc04a8085008a354408f818d1ae9021668a811f031a34ca022c09507da08a4046807d000e02fc33b80f1010a011416a87c70f8a211442783a91376252c22784750a1e111c0ad88070f6503060188b90811b00c405f808d176602be01481f9170d02360468031017e19dc1e080af004e18bc23087ef05c612e430081f3068e13fc16b40af87820254018808d017e19dc057844908960b8c25c85d30c02164c0608035053e0a645c840c18cee18c407b87d6815f025433b847910360fb4018808d089e0ea4422819b0f8e3b742168095006a0a7c0608b90811b00c404a86770236009c057802917660234227845d0eee11d40de844c811b00c404a80af00522ecc08d80270cee1124225808d08ea14744c5851b15a902be018811b004e00ac05f8095006e19dc06680c7089e119406b8b9103360a7c11480e317661a6c057859281c702541f6852f0751035e0158178818f00c45c3811b004e00ac05f80950cee1124225808d15de0b5c23a8bb30b6611e44c5880f09d6035c316869d0d2a095c36180e31722011c0638aca81c702540cd89e1053d02be2478798806300c40a1812d106202bc0f086ed10fd00c60718163087a0e0c0a1803102f30e7c006801d008d058e0a181e5008e18c40968677104a25cc0bc902715b607fc39b8003053a11342f1869681c7050c096867701c607942248047000618c40bc81fe81c7050c09680e3045e011c3188271177e05fc56440e382c6011c071803482c718c40ff8247177e08cc5a8414380da02fc6db816308ea06ac08f8e4100521eac2748142835701b449d828082c701b405f8db703ca0a02096c06d02c600a449d87ab03ca13a423a812d0287025471d898b1c7904b60a1807d0259058e0a1807d02c604b6096803482fb18bc1bc81aa82c701b4720814300da0cc20a1c06d017e0e0c0838261008e0ce2096c23104f6099a063c2e101e502fe0968117012a066c1228b91018e10b40b18229017e095c4f0880b1da60292063c163025a066c12280bf04ae2e440a182d5018e084c0be854b07ae2eca0bec09502c602fc12b89e110163b740a182d503ba13c20a1c1430129058e096819b022e0a7a081c07b02fa0a844af40ed80a22e4205fc19b025a045c1228b91017e014401340bf833604b408b829f012a09145c882290cee058c5c380bf046e04a4110820f1766144c4f383ed0526265c06b40bf812a08a433b83f901da035c31682cf05620b540818b77017d03b604a83f913e213ac10780ed0d5104b62028907118e0c940968059052319ec71f412d8336026c01e839d052201ec0968686848b067c01a417d8f862aec4af416d85fe011a04ec1670022139417a809c82b30dfc01282dd02da056455781528233047c668406d833601b2083c2311319026e00a8bbc812b026c04a819b00da016406fc67b1c19025620281190742037c5c78095049e0b6204ac1fd02ea18941d086770c46004402d876701f22c443018523097a026432e8659012a1a6204cc167002200942ab893d06d2041c7cb809881bf046401480df0136066c14f8bb3139608da08ccb87080a2e3c08f803b05b1037e04d811901be026c06880511cee00ec2ae40df880a2e3c0be802681a3014467d409b81be026c0cd8047006a06e406f809b0336011c01a807d0cee2e3c44f85710afa03441748092846f19e475142359a0e340c67e8d051a02241467d41cf8466099c11a8783110d05e61188825204e0cdc11a40df8cf6037a079c2ef04cd037e04d8cff067e004e318833b002608dc1bd80df02f20984122883d046e004c079816705de073c61d433f880a00d47cd82e904760f8c158433b8c62086211ec223056e08f423b409b99de2e4433d8e3f013638ec19d893b067336dc140c11f1c81026e5c882811c8219ec71f88770b0e20d40148e3d045e0e7c1cc809b09ca06e42748d67090a1ed41f281e50b4e12ec2ab4331823e2f8a140c67b1c7e00441408322865f011c701411980a20462191c11f1b6d0c6e5748cd08627066c70580591d150bd62da8afe840f19f410342f18b76) (q (ReplayFast.packedGroup 6 0x10ac07780d90192126c72086c9087d030e215804f0ab60e042278175001a0b3c72282c3036a005c13587b700ea22bc0778d6701b2042c43087d9019225c40bd8e40809f00240958017028e2b3a004c2c7058606d403b80c3001213dc4938253033a0e44587858103410026061807701a6013c004805a81a70b0c0da80770b6e0e54493826a809f0b1c16181b500ee005c1b180c3059e005c069804f0a19034e0ba800d059e391406182c7058606d403b80170c0e14142a7854d0f4a113c493826b04a61edc15282a90ce6034c7278cf11ca21b2447988af1c95034e061854f0a8a00340ba8d6709d2005c041814b02ca211c7a381cf115e08cc72c400d803206d403b801700a2034c08e89b9124e05a415b82c3059e094c0ce844f001a030c27485b70a1a153c2a6804304d61edc03a82a5055200f433987331dc90036069811d02d20b3c00b81b5137201dc49382c304a606b403a809502be0674227800d0ab6170a006c1ad001a01444dc8077036a249c16182530f6e04440b58017115e10841678075012a057c00c803d05520a9446081a1055a073409f8ae30c3e186c337886d1512075411a41ad937201dc0da89270586098c129419d836a01dc00b819c82d301dc0da89271372005c15881d7060e094c0b4819d81620a841ca416980ee06d402881410342231c44885af03ae154428684e9089e26ac589815882830504158411d81a6014473b80191c12016473f856704ea005c0b48d6f023a22bc739416980a2034c00c8e0900b209d4007814d83aa33ea069c0510856006404183a10052097c069814d1ce638240b981d500de01ca0a6c017159e05340618147828e138a0a6c017159e06d403b84e909ee053403b81b5124e26e447b842b01a6005c2ad858102ca09cc22780b10222096c12981ad05860b744d78169062d04360ce81750032043471f417580320b6c01a410d80ee00a47408e0d031a010c67f409d821a0a0404e83a307820c3c1cc8e450d8a090c0328e4319de1d9c11889a8813b0274086ce4704b60a0204ec175023e390472486cb07460f040a48e45048601947218cef002200940b38425013a0acc14d8134813b00940b3842500220b0c163834504a6264403483e5021a077c274809c848f019467742439c7a1b143238e3b120a0fac720818300ca088c20f8cee81fb38fc229824301fa391c366864d0b8639242b489331b6d03f671f845304860e7431f85a50c9a392206ec0dd023e08846db40dd81ba27fc71d40dd9c7e114c32380291c820c5472486cf0ace081c06e817b09d221947228a1f01fa0bec16786f306321dd407b42459c82090e1178e44801b01dc3db804b001908e64678884846f13ac0f942338ab6348c51988351cbe159c71f422f89d6063e364815880bb079c02e818e804f009c15e420d804e083208ec0270239086601388b080e3009c0384213804e0aea107c0271311021e0138086811f009c047406f804e01ba104c02707b5080e01388ea8403009c1da41ff804e106a0fdc027126d07e601384188143009c05041f5804e175a0f9c027115907960138f0a83c3009c47341df804e2afa0eec027071d076e013895283ab009c4f241d1804e1e8a0ccc0270331073e0138aa0837b009c4cc41bb804e25f20d7c027180506ae01385608203009c0804191804e14e20c1c027129105fe01386d482f7009c0fd4179804e1aea0bbc0270f3905be01387dc82cb009c77d4163804e27da0adc02716cd056601387e48287009c3dd412f804e2012096c0271039046e0138ed88217009c21b4105804e10e207bc0270eb503ce013875881e3009c35840ed804e20e2032c02700c9037e06c8d668033006403b81b50596082410081d704060c44132832106ca0aba007c00916810036007800d0013066c004400b80162fea06cc4850902395a05bc27d073a0e7c1418d67073639344b8848111fd02ce01389a080c3009c3fd4023920223ec0f488fc8013037c004815905ba008c1584009873e187c06f8061023e02cc41480d9073e187c06f80610742383c02c80088167009c06c839f0c3e037c03083a1073a03b47078e831d1a016474e856d00120bb40c38b1b064e25ec1c08c3701e2143c3ee8d748013009c1cf83a11d1a3a742b68b131e36113c004800b001e059c212826b016602dc086831e81b30e7c30f80df00c2047c1d080d91c8103c6082800900160cdc011873712ea094a011c30d0616008a076c39f0c3e037c1fd40e382be26ac58940df8016010a06cc61b0c3e086402340d7804e1852063c027025d030601390028103009c3dc406b804e1bba026c611009a011404081d5005214846b8404d80d601340fe8d72809b01340ed8027009a01ac05f8d67033600f4022808103aa00a40608d7f1b121e8c2af89368183009c0268625008a02040ea806b00520e843408d711ade24dc1f28098817f0dec01a4081837601ae040806b1acd02060268029006a25cc040863d04720e4c31582f9017e14dc06c84c3084214f407981ae817f267c398874080d7009c022819b007a02040ea81f4809b01346b38051017d01360228035059a013432082eb00d5013601a80bf004218dc01c82b7093213a40408d7900520304174804c8183009c1218d8a809b009c01a80bf004218dc01c8499056a25cc026812b09d20adc01480811af2) (ReplayFast.packedGroup 6 0x109400180f8817b00840a480e9025210a200dc04500360524005802101ca0972057c0cf0336002c00a8045031a02bc67f80e5196902be15a832116360ac416182530d7e0524067800b008a00841d08345057e013402b80e901de097202bc19b0016005431282b7004203b40fd825707ca09442de40458336002c00a802100a205240b981d519f601140678268808b008415a8b1b01bd006e290800b805202f402282b51636006c0cd80291c16015c6978205006200840578e85001607541818cfd1d02033c06fc327100e064a005c0290362072c00540af808a0ac415b801b033600a470582050062008411580750362065c0054045803600a41028031008a1b2c17b40458036066c0148e0b008a3a1416a81f4808b0b54176801b0052189402b8d2f040a066c705803100423a2402286cb051a085c18c812d0a1e07ac43382b31e3e138c27382b703e213a422c855b04ae02bc05ec5b91ce502be0d783ad0f3e2ec202bc08500ad011600d8029040a00c40108e89008a2904146408580420bec16789a70a0604f202bc01b033600a47058205006200840d881d519fa003c02680091b96096c0fe8e89017a3a0200dc19b0035011601484131d15006e0228085008a409c02289bf008a006c1748b1a80370114814801b1f2e015c01a814104d9015e7cb897304ce3e641ae8ada8037006c215804b8c96008402786170c3a221c2de869d0d821e9c2dc84728037006c0148e808037006c09880ae803704c400d4045805238f2010c5b90336008402b8747005200540184021808a01640108057009619a45b9894109d2156c0f98e3e80970c3c02b8021008a0164041867f000e3914025812f0606228471f858714261eac19984e90eea0d2436f82b706520ac2025c0591c8a1b14723404580ae016471d40218096016402b80211a42198c06f80451c7e00a4725806f04b6052472986c51c89037e1d98d2080973824010c021007a0e843fa8d1a8043015c02c81c7061e391401084e71426138c2ad8e3f09d2012c723805907421b14043806502f2359c3fa8cb30592349a025c0591c7e00a472e8d230d8a0ecc06f88148043015c02c80211c7e198c68f402180ae016428d8289038e0c3c72280290042348c69581910d8a021c0f580651ace012c1648cb280430e843fa850f00b2015c7228029008a0084272855b02de39743628a8a804311ac02b867f0052008430b81070d321af4322410784c6041a010c4df08d610ac02c80571c8a00a42e7810704c61b04088828304fa132415583e50446087c0104057806a0d047cd803503720ee433f864b0c2e015c1c38277028a088c48e821504f208fc15382b7059e0ad45df8697089e178c27284e90052051c0a5828b0d22203c4338e7510d239ca0a5c0291dca00547128e23036638820a3c02919f63b9400a8ce6828b00d402b814184ee2b6a02bcf9b0cfe0c22001c00300ad04fe3638e44827313a40cc412b9ee6046a091c06500de0c0c677804d001e347a08ecea30d963a82077c45301dd045e0a18f45004d02f62b680bc81ff03fc1b08a1d09cd04560048cb2821b0024690410b88a608ba077c1cf050a2022072c1c50a4103660078d2a81a70e7c6dd805b011e3342064c60d043a074c262872a818b2c3410d40c38d92391204ac0950e9102fe0cd808a816f003c05f40b18d920802046c029083d01de35c820880eb17b4096404f88b20614272404b80520e8c6958d2707d60eac27485911c8a1b140c1806504461a82021c0070645008672d81831cb9006601981cd02a5001e00c839b074a001c7cd825f008e00840464019822e0c94004885d1266097c00c80591a3604e47068e0f1c263824364845302b1006612f832510ba011c71d804304be0c9442e80471266391408b8e3f009600244638ff5056e114c0c48d2500321dd402785ea803319fc3b8876b00321a541b382a305f9013e12f832510ba011c4998e450012045c71f804308a6349436488a1025d010e12f832510ba011c4998e450cfe010c0238e3a8097097c192885d008e24cc33f844f009e391471d8043808e045c71f88c7056e0c94021855b0ee21dd4025404f80b204e47078e13031e3822025ce4109d61ab42f54043808e39040bd8e3a80331a7434b84bf13d900361ce8300800f0e944638ff5064a19fc0068781116a007c00c864501ca16143b981a306d6176c0918155000e069a00cc01f0cfe231c7fa8325074a18bc00688b50f0206fc00c823904e61dcc0d1836b0bb6048c0198154803318bc1ff84691389003649887130ed5002e3658e88801305d4004800b009638fc028810d1ce9002e0048175003206d403b800b001a0adc16182c7059e012c71f89270086383473a8e8d1d22094c67f84eb033a08a4447404b8d02119c10881fd018900360da8077002e075c006868108ce0844058804b0189003603b81750012002c71f81691ce9002e02887e71c7d0026005800903ae06d403b82b11372249c183825280170024448819d089e0e341c084e9001a05d40da8077002e013c57181410016156c135807502ca02da027c009056205140eb4009836a01dc16182c7124e094c0ce800902d6013c03b81b5034207341c8404f889e156c061804f02ea00341678e45056e00640da8017022a22bc01e810b10c2217c3ec8f1f01922ca47d540c99ace)))) (q (q (ReplayFast.packedGroup 6 0x6e000804f0336014c6808e0f00b22c4c01a8e7707fa006a01ac0010069014e02780550d9a015c02f80631d02144c0ad80811d1e0a5400889b516d6014c055406387461b34013405f833633f46718cff00b20ebc68440578336015c02c81611c11015e068819b00ae03d473a40578336015c07a8e7280af047c05f83fd1cfe070c44a40558336013c683805500f602e202ac2e7033639f470a8e93004e01645b1404f809e027c683404f80fa0e7c027886319f9013e000807d073e038404f85130d9a035c08f885719a60f2c23a80c4809b000413f404b9c7e00a62b485670116001c724400b8002393c08f800a804f00cc0228029001224cc01380a11a75009e01c819b0052002402285670096046c0a18f471e8a06bc68d80271a69012e022856700660bec18c812b01ee1dd41678627177200e401480450066159c02580090ace0bec18c819b0256269c16a804d03aa077c0f980610abe32d2026c15d1c29012e17d83210632269c16a89b9059e0b7c59582530eea1afc07b8597172e236a019c039008a00a400cc19b001200640198e0900b239fc0908475009633ec3d881c31ce5012e10281bb04de1f0c4b840338336012c0cd84eb0216346c02c8d3b0ace046c0ef805f1e8e0f94697810500660b0200cc19b0012013400c8e111a6a3a7c02c82370ace3a8a00cc00903360064025ce131a6e0164229804a8033035c0f5800903360814275822f026607dc101845307ca34bc65a806302ce275c00c80a8809b066c70481171cf100e6000803902da38ea01cc045005200040048039008e347c22980fd009a38f449982cf02c639247218207075e13a44358e468073002400e82cb009e062401c404f803a053c17f804d80020912025c64d045e3a9a022c0011cee00d67468029000200246998453030203ec0d580c11d0635d423a83e5073a00bc15f8a8d1a020fe474b40298002008405f801b052a39dc7468e410336383c08d80591e8e3a743e781d902a212046998e8311ba35d200dc01b004300040b6401b817e047c00ac00100a23902005c10d1b71000e06c8cf8800316e4000802100520134001800b1c92390c12186cb1c8a011431680568017005400580130069002e0cf8015009a0ba4005809300fa0dd2005c00f0042004c174864b204e2c6c11d829704da148c443804b0dd2032c2fd4003809a013c46f8ea10036002c1f590290005013e000804e809b0004026804f009a189400d801500160e8446f863d016e188c69c868101ca3a4a026c9bf00aa0134365862500af143c27184e900360054000800b0742048c0ef8e3f07ca1a040fe809880ab189400d80150002002c01083a11c9218f405b86231a761a040728e94809b005402a80458d96002c00d801500020a3437f82d5009a0ad400783191a3e1fe42ad84e509ce13a42a28159089e114c71f8681008901561a68240803716e40008e3b137e16e40008e3b11be39f40108e7f205239e43c68e7b037a1c9416a80550562143c15b813909c5000e00181fa802b015c00d88df002a16e467d8e7d00ca26fc73c40658b72008473f878d0da2000c00581bd0202086416a84850a1e0a5c02640578016006c46f80150da2000c0108065025e342468383b10f1a015c0f18d0303be2b5c1b64057937e006e00a86d1000616e4000800b048e38ea00ac001004200547248cef00361b2c027c25b1c8d006e00580010b72019471d4015a052002c2dc8e7b0006019468240038002008421488df027e3922000c5b90002000c005809b0002000c0cd81171c11000600180150036049c02786cb0002096c73e40018c8e002c0cd82050052272c1f5821f0002156c0f2404f8006066c00580211cfe272c70b401b8006002c0cd80210852006c4e5865102e50056001819b001600840a4801502e6272c00dc2d31c2d005600d802102920974001800b03360d4c1f280150456277442b847b078d006e010814904ba000c323819b040a002c014800101d2272c1d381728007000c010801b02920bb421440458b920a3a00dc2d50b72018411180450262006c1f0800b01023b740fd81c3078d006e005819b002a075400d404581023b4c795804c8037002c2908cfe800716e400180830016066c1d0801b008a38440e881d50e6602b4026806f03fa3a3a022c0830562002c0cd83a10c4a005404281d5023602044008045009e01cc1af81f90c7239f2027c00b023620040cd801503aa00841588b1b009e0ad407f8625056e0744076822304ae015c04886b900ee003c67f88ed08f6143c078831d079d01de0058205009a01bc396848504110116005819b002a07540108e7f1a1207440078223009a025402b848500ed006e0018021010a096c21440038042000c022801b023901160018d35008a3a84043819b0006384415a8b1b040a0084193837f0702093402881d1011a1cca043c19b1c22002c0678e8f02920c0c74f8e79010e075402683fd1a050116001801b8a52028a001c2b506320ac415b8b1b0016066c10280490042132c00a8045015e0c9c438834b003602f40e880ed03aa07ec08d8223044a089c1f283e907ce20047b9800304b203cc06f80ef0252043a079c93d1a11037e0bb81c901bd03be49e8d0681bf05dc3c6815d01e603c42cf8483107d000e403800b004234ec65a8d31025234e41af804d004a) (ReplayFast.packedGroup 6 0x35d41e080190036020400f8003006a05c4066401f8002079c0238007001a35d400d8059030e0bb40ea82b7052e340403a850f04460f84059401b8002079c023800700b2038a00cc00103ce011c0038e77001a35d40058059045600645898a1b030e013415b807d03de1a0421740198002079c0238117000d0036006800103ce002c02380070176016400c8b130236200400d8013022e075468081251d2d006e0008e9b03ce011c003805906be3a7200cc00103ce011c0038e7700b206dc17688290026006474b81cb02be04a402240198002079c02380070456039a006c00103ce011c006400b8002079c023800b001b002400a400b80120004006800b03ce011c003805900320112006c0010016079c023800700b2003400cc9ab02bd0036000802d0b55002e00081e7008e001c02c8b130012050c7a2800b03fa34044a781da801700040f38047000e01645898045001300040f3811f008e001c02c800d0016022c02880090092006c00c8031189e34c4748822f09d6077c1f2801f19fe24f411181d0803f00040a18f450f9a079c02380070452076c0dd89e1007e0fdc1aa8287065a022417985e9164e010200dc00103ce011c003805900a20034005801b023e022c00482cf134e0bec4d582c5022e26e416a82e50632094c00f8e751cfa39e42b3802119f608a410588171ee60572010c02502ce004461e824900d204d408485631f8e0654011401f8002269c16a82cf03ce011c0038051004e07540308cff0446059c008893d02760f9427481de80373a540138e7e801b0004071400b8002079c023800b003e00040f38047000e002c028801b001200a4010800d0025002e00081e7008e001c028800a8043000400481e7008e001c02880210052002a010c00103ce011c0038051023e01f40178475018a334c0108dc8805f000434081e7008e001c028812d0102035c0058ef71dba1be41e584d1005d0026000811f03ce011c003805900a200246e4808b1bae1b3c00d4031806639d2016c00103ce011c0ea8006805300040f38047000e0e8c00d802909d213442758031005a34da018c00103ce011c00381d5059e269c31686f1030e0b5439181e11a0d00b6000868100fe050c3e681e7008e001c6828d79011e15bc0168012805304bc4398159089e0e8c00d807f04aa156c26e81df025a3bdc0a18f59005e004c014802c805f1dec28981e30252341a016c1431eb200b405282211aed00b611087328053080c5f98096803f001c1d1803b0037020476e81431eb23d1400f811f0052354400d8cd3002200940b3802d005e07bc79682231ba224f4092812907ca004c54e8dd4805f0adc0f4813b026a082c57e80da805b00440f8823d03d900a61cf807d01aa0086000807d00b200dc340808f002600bc24885b10d3623c41a88592803f047c0a18f59073e07f4669801b0fea354200dc2290149002e005855c801b1244062400b80fe0e7c003805b0299001e0058e3f0062001c018800d0026002c19a8e3e8017007c00680310d02002c01080290d9e006c724402980f2020c00980d3011e07f408a4021823e00c2005c01f074e020c005401f803e00c436780431c91007e340801f001a004c010801f1c76003400980811dba00c401483c303bd00a60068013073e00c40218e490c4a191c014868107ca0fb40018d67005a144c04c8cf8805b003437f8012805300340098681003e04a4010ce3b1c8602745f1806a803f1f9c1988030801b007c018802100523914364804f0d0204b477b839d0d4e019c690800d026634ac1f2809919661b7408f8d270442344a014c03100521b3c0254029803e0cf408d8f73003e008405a8e490e8e269c17d835b059e1a04316800d119207743c3832700121e34695401f805a38fc01881e70572007c061811b1e8e047c04581c11ace00a44c3402d9c7e00c402980388043008472280551c9200c402980dd1c8604b40168e3f00721934317801f089e0bc41dd834319dd00b60278e3b09d6080c08f8cef034a36da010c0550062014c06e862d05f60ae416789a706b638ec010802d034a1a04193800d0f0e232202ac0430061014e1ce86c90d9e1b347228e4906e2391a003c0071c9100a671f81e70051013e0be818a809702d4724403180023902003c1e70856047c003808a805b000407e8e40804338ec72181ff19dd006e0038db6802700040cd8013008e38f2009c00100263a0c0cd804700621b3c00d8d2f00a202847394013802600040cd8e0b19fa3a0c10280310d9e075200dc0011d06047c0048dca80273a04000839f1d06047c1278dca800700b4009802d0096008400d800307fa044c45d4003809e006c71f804b005a003c010805500ae000c0298e5280af27bc72280b101d6394202acd231c96014e4f7810b1c89012e000802d001e008400d804f008e38fc0298e5d1a461b3407a8e4b08a6012c2e140538002006c0238e47009e008408f808b0002011c010804f003638fc00386b31c9100b600080210036013c016804719f238fc679805319e20ebc0588e49026e3912029c001008e007c1cd811f063500b6010801b009e00b471f8cf300a633c401581a900f60462029ccf901620172016c021005a047c0cf82e91596336a010c0010036014c0108cf680270004009804680a7000402980131c81014e00080471c81)) (q (ReplayFast.packedGroup 3 0x1cec17d82cf0ec1001e00e8011002e0004001800b023e36941978ce31a3600f400480a1010238340ab800700250036000800b0012000c00e801700220cbc01e8e111a36338c11683f9041a38340368e170d9e080c1078071018e047c275826f089e1ae46d28a15176a040c34c400b8002000c0cd8e0e8013000c004819b1c11002600080030336014419740038012000a003c49101922f6a001c00103ce011c00a8001001a35d401581e7008e001c02c8e9d001634cc73b8003002606dc58981431e8a006474b8f2d056e011400086810d360acc2ad83048033000431d8213014e3a32001c00103ce011c0038e77001a) (q (ReplayFast.packedGroup 2 0x241d1800319c60fb400686e51c261b240ef400d800e004c00480050006338c1f6800b135605fc70a4005800a002c0048003033600f400780f91a3638342298063045e38544d58e12800f066c002800b000600f45ed81c1052900160068647000a002c001801d000e1b2436786cd1c26248470b8e150952) (ReplayFast.packedGroup 0 0x19b0002001400380130016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33467 : (runProg 6 (evenMask 217) (s33467,get4 s33467 0) p33467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h74 h75 h85 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s33467 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z933 u81 81),Z5253,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1846,(R (R Z6302 u21 21) u85 85),Z1846,Z1846⟩,⟨(R u112 Z2478 112),Z7488,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z244 u85 85),Z3716,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R Z1199 u119 119),Z5524,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 Z1993 55),Z6570,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7652 u21 21) u85 85),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z378,Z4452,Z378,Z378⟩,⟨(R u32 Z1432 32),Z5728,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2171 74),(R (R Z6822 u21 21) u85 85),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3018⟩,⟨⟨(R u9 Z630 9),Z4932,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1645 96),Z5930,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2334,Z7131,Z2334,Z2334⟩,(R u118 Z3192 118)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3512,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z988 u81 81),Z5305,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1866,Z6370,Z1866,Z1866⟩,⟨(R u113 Z2516 113),Z7533,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z285,Z3793,Z285,Z285⟩,⟨(R u96 Z1241 96),Z5560,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2029 u119 119),Z6648,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u55 Z2789 55),(R (R Z7676 u21 21) u85 85),(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨(R u74 Z496 74),Z4751,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u89 Z1504 89),Z5770,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2226,Z6961,Z2226,Z2226⟩,(R Z3051 u121 121)⟩,⟨⟨(R Z666 u73 73),Z5055,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5992,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2352 48),Z7172,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3620,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1025,Z5376,Z1025,Z1025⟩,⟨Z1906,(R (R Z6454 u21 21) u85 85),Z1906,Z1906⟩,⟨(R u113 Z2616 113),(R (R Z7571 u21 21) u85 85),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z310,Z3847,Z310,Z310⟩,⟨(R u89 Z1335 89),Z5582,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2071 112),(R (R Z6736 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u118 Z2882 118),Z7805,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R u75 Z544 75),Z4799,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1557 96),Z5825,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2260 48),Z6999,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3101⟩,⟨⟨Z724,Z5107,Z724,Z724⟩,⟨Z1765,(R (R Z6053 u21 21) u85 85),Z1765,Z1765⟩,⟨(R u112 Z2390 112),Z7417,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3339⟩⟩,⟨⟨⟨Z184,Z3663,Z184,Z184⟩,⟨(R u118 Z1134 118),Z5409,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1956 118),(R (R Z6484 u21 21) u85 85),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2670,Z7605,Z2670,Z2670⟩⟩,⟨⟨Z344,Z3870,Z344,Z344⟩,⟨(R u75 Z1394 75),Z5669,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2130 u121 121),Z6792,(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z2984⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4870,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1602 96),Z5852,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2308,Z7092,Z2308,Z2308⟩,Z3140⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5186,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1815,(R (R Z6122 u21 21) u85 85),Z1815,Z1815⟩,⟨(R u112 Z2436 112),Z7452,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5269,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1851,Z6316,Z1851,Z1851⟩,⟨(R u112 Z2482 112),(R (R Z7502 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z263,Z3759,Z263,Z263⟩,⟨(R u32 Z1209 32),Z5534,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2004,Z6580,Z2004,Z2004⟩,⟨(R u118 Z2774 118),(R (R Z7658 u21 21) u85 85),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z385,Z4720,Z385,Z385⟩,⟨(R u96 Z1446 96),Z5744,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2180 74),(R (R Z6828 u21 21) u85 85),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R Z3025 u51 51)⟩,⟨⟨(R Z642 u5 5),Z4971,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u96 Z1650 96),Z5957,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2339,Z7137,Z2339,Z2339⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,Z5312,Z992,Z992⟩,⟨Z1870,Z6400,Z1870,Z1870⟩,⟨(R u113 Z2551 113),Z7539,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z289,Z3800,Z289,Z289⟩,⟨(R u96 Z1247 96),Z5564,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),Z6672,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u55 Z2796 55),(R (R Z7687 u21 21) u85 85),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R u74 Z500 74),Z4762,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1522 32),Z5785,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2231 75),Z6968,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3056⟩,⟨⟨Z671,Z5060,Z671,Z671⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6000,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2362 48),Z7402,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3637,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨Z1034,Z5380,Z1034,Z1034⟩,⟨Z1920,(R (R Z6460 u21 21) u85 85),Z1920,Z1920⟩,⟨Z2645,(R (R Z7577 u21 21) u85 85),Z2645,Z2645⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3855,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1340 89),Z5586,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2079,Z6742,Z2079,Z2079⟩,⟨(R u49 Z2901 49),Z7832,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u75 Z548 75),Z4816,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1561 96),Z5830,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2274 112),Z7020,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3106⟩,⟨⟨(R Z749 u11 11),Z5137,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6068,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2406 48),(R (R Z7424 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3353⟩⟩,⟨⟨⟨Z188,Z3670,Z188,Z188⟩,⟨(R u118 Z1140 118),Z5416,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1962 118),(R (R Z6489 u21 21) u85 85),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2674,Z7611,Z2674,Z2674⟩⟩,⟨⟨Z350,Z3876,Z350,Z350⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5686,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2136,Z6798,Z2136,Z2136⟩,Z2991⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4888,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1606 96),Z5862,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2313,Z7097,Z2313,Z2313⟩,(R Z3152 u121 121)⟩,⟨⟨Z894,Z5198,Z894,Z894⟩,⟨Z1820,Z6134,Z1820,Z1820⟩,⟨(R u48 Z2458 48),Z7459,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3496,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z968,Z5280,Z968,Z968⟩,⟨Z1856,Z6341,Z1856,Z1856⟩,⟨(R u112 Z2487 112),(R (R Z7506 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3763,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),Z5541,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,Z6604,Z2016,Z2016⟩,⟨(R u118 Z2779 118),(R (R Z7664 u21 21) u85 85),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z395,Z4734,Z395,Z395⟩,⟨(R u96 Z1456 96),Z5749,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2200,Z6932,Z2200,Z2200⟩,Z3042⟩,⟨⟨Z652,Z5020,Z652,Z652⟩,⟨(R u96 Z1654 96),Z5972,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2343,Z7144,Z2343,Z2343⟩,Z3234⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3578,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1015,Z5336,Z1015,Z1015⟩,⟨Z1879,Z6412,Z1879,Z1879⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7551,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z295,Z3824,Z295,Z295⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5571,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2048 48),Z6712,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u55 (R Z2808 u51 51) 55),Z7768,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨(R u74 Z504 74),Z4775,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1533 32),Z5792,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2243 48),(R (R Z6974 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3067⟩,⟨⟨Z695,Z5070,Z695,Z695⟩,⟨Z1751,Z6020,Z1751,Z1751⟩,⟨(R u112 Z2376 112),Z7408,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3322⟩⟩,⟨⟨⟨Z175,Z3644,Z175,Z175⟩,⟨Z1039,Z5393,Z1039,Z1039⟩,⟨Z1929,(R (R Z6464 u21 21) u85 85),Z1929,Z1929⟩,⟨(R (R Z2649 u50 50) u51 51),Z7591,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z331,Z3860,Z331,Z331⟩,⟨(R u74 Z1347 74),Z5631,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u9 Z2087 9),Z6780,(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z2946⟩,⟨⟨(R u75 Z558 75),Z4825,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1575 32),Z5834,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2281 112),(R (R Z7070 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3115⟩,⟨⟨(R u75 Z768 75),Z5160,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1798,Z6092,Z1798,Z1798⟩,⟨(R u112 Z2428 112),(R (R Z7428 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3375⟩⟩,⟨⟨⟨Z192,Z3699,Z192,Z192⟩,⟨(R u55 Z1155 55),Z5453,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u118 Z1970 118),Z6536,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2678,Z7632,Z2678,Z2678⟩⟩,⟨⟨Z354,Z3880,Z354,Z354⟩,⟨(R u75 Z1406 75),Z5701,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2162 u10 10),Z6808,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R Z2996 u121 121)⟩,⟨⟨(R u74 Z605 74),Z4904,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1629 32),Z5868,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2326,(R (R Z7109 u21 21) u85 85),Z2326,Z2326⟩,(R Z3156 u121 121)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5223,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1828,Z6142,Z1828,Z1828⟩,⟨(R u48 Z2469 48),Z7468,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3503,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z980,Z5297,Z980,Z980⟩,⟨Z1860,Z6352,Z1860,Z1860⟩,⟨(R u113 Z2507 113),Z7522,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z281,Z3769,Z281,Z281⟩,⟨(R u96 Z1232 96),Z5550,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2025,Z6624,Z2025,Z2025⟩,⟨(R u118 Z2783 118),(R (R Z7670 u21 21) u85 85),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z403,Z4743,Z403,Z403⟩,⟨Z1466,Z5764,Z1466,Z1466⟩,⟨Z2218,Z6945,Z2218,Z2218⟩,(R Z3046 u121 121)⟩,⟨⟨Z659,Z5041,Z659,Z659⟩,⟨(R u96 Z1658 96),(R (R Z5981 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2347,Z7151,Z2347,Z2347⟩,(R Z3262 u119 119)⟩⟩,⟨⟨⟨Z158,Z3616,Z158,Z158⟩,⟨Z1019,Z5359,Z1019,Z1019⟩,⟨(R (R Z1897 u5 5) u33 33),Z6440,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2603 113),Z7565,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z299,Z3829,Z299,Z299⟩,⟨Z1322,Z5577,Z1322,Z1322⟩,⟨(R u112 Z2064 112),Z6724,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2840,Z7796,Z2840,Z2840⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4785,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1547 96),Z5813,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2253 48),(R (R Z6980 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3078⟩,⟨⟨(R u74 Z704 74),Z5078,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1760,Z6032,Z1760,Z1760⟩,⟨(R u112 Z2386 112),Z7413,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3331⟩⟩,⟨⟨⟨Z179,Z3651,Z179,Z179⟩,⟨Z1112,Z5403,Z1112,Z1112⟩,⟨(R Z1950 u54 54),(R (R Z6469 u21 21) u85 85),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2660,Z7598,Z2660,Z2660⟩⟩,⟨⟨Z336,Z3866,Z336,Z336⟩,⟨(R (R Z1383 u11 11) u25 25),Z5649,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u9 Z2099 9),Z6786,(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z2965⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4860,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1580 32),Z5842,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2292,(R (R Z7083 u21 21) u85 85),Z2292,Z2292⟩,Z3127⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5182,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1810,Z6114,Z1810,Z1810⟩,⟨(R u112 Z2432 112),Z7444,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3708,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1195 u85 85),Z5508,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1988,Z6548,Z1988,Z1988⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R Z7646 u21 21) u85 85),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨Z360,Z4236,Z360,Z360⟩,⟨(R u32 Z1425 32),Z5707,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2167,Z6816,Z2167,Z2167⟩,Z3005⟩,⟨⟨Z621,Z4923,Z621,Z621⟩,⟨(R u32 Z1639 32),Z5879,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2330,(R (R Z7115 u21 21) u85 85),Z2330,Z2330⟩,Z3181⟩,⟨⟨Z926,Z5231,Z926,Z926⟩,⟨Z1834,Z6160,Z1834,Z1834⟩,⟨(R u112 Z2474 112),Z7477,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z934 u81 81),Z5257,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1847,(R (R Z6304 u21 21) u85 85),Z1847,Z1847⟩,⟨(R u112 Z2479 112),(R (R Z7489 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z247,Z3741,Z247,Z247⟩,⟨(R (R Z1200 u85 85) u119 119),Z5526,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u55 Z1994 55),Z6572,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u113 Z2724 113),(R (R Z7653 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z379,Z4512,Z379,Z379⟩,⟨(R u96 Z1440 96),Z5730,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2172 74),(R (R Z6823 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R Z3020 u51 51)⟩,⟨⟨(R u9 Z631 9),Z4934,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1646 96),Z5942,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2335,Z7134,Z2335,Z2335⟩,(R u118 Z3193 118)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3528,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z5306,Z989,Z989⟩,⟨Z1867,Z6374,Z1867,Z1867⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7536,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z286,Z3794,Z286,Z286⟩,⟨(R u96 Z1242 96),Z5561,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2030,Z6652,Z2030,Z2030⟩,⟨(R u55 Z2790 55),(R (R Z7677 u21 21) u85 85),(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨(R u74 Z497 74),Z4752,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u89 Z1505 89),Z5773,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u75 Z2228 75),Z6962,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3052⟩,⟨⟨(R Z667 u73 73),Z5056,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨(R u48 Z2359 48),Z7398,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3632,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1027,Z5377,Z1027,Z1027⟩,⟨Z1911,(R (R Z6456 u21 21) u85 85),Z1911,Z1911⟩,⟨(R u113 Z2617 113),(R (R Z7572 u21 21) u85 85),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z320,Z3848,Z320,Z320⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5583,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u112 Z2073 112),Z6738,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2891 u119 119),Z7806,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R u75 Z545 75),Z4805,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1558 96),Z5827,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2261 48),Z7006,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3103⟩,⟨⟨Z738,Z5109,Z738,Z738⟩,⟨Z1770,(R (R Z6054 u21 21) u85 85),Z1770,Z1770⟩,⟨(R u48 Z2402 48),Z7420,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3341⟩⟩,⟨⟨⟨Z185,Z3665,Z185,Z185⟩,⟨(R u118 Z1137 118),Z5412,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1957,(R (R Z6485 u21 21) u85 85),Z1957,Z1957⟩,⟨Z2671,Z7606,Z2671,Z2671⟩⟩,⟨⟨Z347,Z3873,Z347,Z347⟩,⟨(R u89 Z1397 89),Z5671,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z6794 u21 21) u85 85),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z2985⟩,⟨⟨(R Z590 u11 11),Z4875,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1603 96),Z5857,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2310,Z7093,Z2310,Z2310⟩,Z3141⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5189,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1817,(R (R Z6124 u21 21) u85 85),Z1817,Z1817⟩,⟨(R u112 Z2437 112),Z7454,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3489,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5272,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1852,Z6320,Z1852,Z1852⟩,⟨(R u112 Z2483 112),(R (R Z7503 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z267,Z3760,Z267,Z267⟩,⟨(R u32 Z1210 32),Z5537,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2007,Z6592,Z2007,Z2007⟩,⟨(R u118 Z2775 118),(R (R Z7659 u21 21) u85 85),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z389,Z4728,Z389,Z389⟩,⟨(R u96 Z1450 96),Z5745,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2182 74),Z6856,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3031⟩,⟨⟨Z646,Z4978,Z646,Z646⟩,⟨(R u96 Z1651 96),Z5958,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2340,Z7139,Z2340,Z2340⟩,Z3211⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3566,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z993,Z5330,Z993,Z993⟩,⟨Z1871,(R (R Z6401 u21 21) u85 85),Z1871,Z1871⟩,⟨(R u113 Z2552 113),Z7540,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z292,Z3820,Z292,Z292⟩,⟨Z1250,Z5565,Z1250,Z1250⟩,⟨(R u48 Z2044 48),Z6704,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u55 Z2797 55),Z7742,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u74 Z501 74),Z4768,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1523 32),Z5786,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u75 Z2233 75),Z6969,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3060⟩,⟨⟨Z680,Z5062,Z680,Z680⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6004,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2363 48),Z7403,(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨Z172,Z3639,Z172,Z172⟩,⟨Z1036,Z5381,Z1036,Z1036⟩,⟨Z1922,(R (R Z6461 u21 21) u85 85),Z1922,Z1922⟩,⟨Z2646,Z7588,Z2646,Z2646⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3856,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5597,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2083,Z6745,Z2083,Z2083⟩,⟨(R u49 Z2904 49),Z7852,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u75 Z555 75),Z4817,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨Z1572,Z5831,Z1572,Z1572⟩,⟨(R u112 Z2275 112),Z7034,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3107⟩,⟨⟨(R u75 Z761 75),Z5143,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6074,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2407 48),(R (R Z7425 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3357⟩⟩,⟨⟨⟨Z189,Z3672,Z189,Z189⟩,⟨(R u118 Z1141 118),Z5417,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1966 118),(R (R Z6490 u21 21) u85 85),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2675,Z7617,Z2675,Z2675⟩⟩,⟨⟨Z351,Z3877,Z351,Z351⟩,⟨(R u89 Z1401 89),Z5692,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2144,Z6804,Z2144,Z2144⟩,(R Z2993 u121 121)⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4900,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1608 96),Z5864,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2314,Z7099,Z2314,Z2314⟩,(R Z3153 u121 121)⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5203,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1821,Z6136,Z1821,Z1821⟩,⟨(R u48 Z2461 48),Z7460,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3498,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,Z5284,Z969,Z969⟩,⟨Z1857,Z6342,Z1857,Z1857⟩,⟨(R u49 Z2499 49),(R (R Z7509 u21 21) u85 85),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z275,Z3764,Z275,Z275⟩,⟨(R u32 Z1219 32),Z5543,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2018,Z6606,Z2018,Z2018⟩,⟨(R u118 Z2780 118),(R (R Z7665 u21 21) u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z398,Z4737,Z398,Z398⟩,⟨(R u96 Z1457 96),Z5751,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2203,Z6933,Z2203,Z2203⟩,Z3043⟩,⟨⟨Z653,Z5028,Z653,Z653⟩,⟨(R u96 Z1655 96),Z5976,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2344,Z7146,Z2344,Z2344⟩,(R Z3258 u119 119)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3613,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1016,Z5337,Z1016,Z1016⟩,⟨(R (R Z1893 u5 5) u33 33),Z6414,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2556 113),Z7555,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z296,Z3826,Z296,Z296⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5573,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2050 48),Z6718,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u55 (R Z2809 u51 51) 55),Z7770,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨(R u74 Z505 74),Z4778,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1534 32),Z5795,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2247 48),(R (R Z6975 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3068⟩,⟨⟨(R Z697 u10 10),Z5071,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1753,Z6022,Z1753,Z1753⟩,⟨(R u112 Z2377 112),Z7409,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3324⟩⟩,⟨⟨⟨Z176,Z3645,Z176,Z176⟩,⟨Z1040,Z5394,Z1040,Z1040⟩,⟨Z1931,(R (R Z6465 u21 21) u85 85),Z1931,Z1931⟩,⟨(R (R Z2650 u50 50) u51 51),Z7595,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z332,Z3861,Z332,Z332⟩,⟨(R u74 Z1353 74),Z5637,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u9 Z2090 9),(R (R Z6781 u21 21) u85 85),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z2958⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4837,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1576 32),Z5835,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2285 112),Z7072,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3117⟩,⟨⟨Z774,Z5164,Z774,Z774⟩,⟨Z1799,Z6096,Z1799,Z1799⟩,⟨(R u112 Z2429 112),(R (R Z7431 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3378⟩⟩,⟨⟨⟨Z193,Z3703,Z193,Z193⟩,⟨Z1165,Z5472,Z1165,Z1165⟩,⟨Z1972,Z6540,Z1972,Z1972⟩,⟨Z2679,(R (R Z7643 u21 21) u85 85),Z2679,Z2679⟩⟩,⟨⟨Z356,Z3881,Z356,Z356⟩,⟨(R u32 Z1414 32),Z5702,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2164,Z6809,Z2164,Z2164⟩,(R Z2997 u121 121)⟩,⟨⟨(R u74 Z606 74),Z4915,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1632 32),Z5870,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2327,(R (R Z7110 u21 21) u85 85),Z2327,Z2327⟩,(R Z3157 u121 121)⟩,⟨⟨Z920,Z5225,Z920,Z920⟩,⟨Z1830,Z6144,Z1830,Z1830⟩,⟨(R u48 Z2471 48),Z7471,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3505,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z983 u81 81),Z5298,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1863,(R (R Z6353 u21 21) u85 85),Z1863,Z1863⟩,⟨(R u113 Z2509 113),Z7523,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z282,Z3771,Z282,Z282⟩,⟨(R u96 Z1235 96),Z5551,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2026 u119 119),Z6628,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u118 Z2784 118),(R (R Z7671 u21 21) u85 85),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z404,Z4744,Z404,Z404⟩,⟨Z1482,Z5765,Z1482,Z1482⟩,⟨(R u75 Z2219 75),(R (R Z6947 u21 21) u85 85),(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R Z3047 u121 121)⟩,⟨⟨Z660,Z5044,Z660,Z660⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5982 u21 21) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2348,Z7152,Z2348,Z2348⟩,Z3264⟩⟩,⟨⟨⟨Z159,Z3617,Z159,Z159⟩,⟨Z1021,Z5360,Z1021,Z1021⟩,⟨Z1899,Z6444,Z1899,Z1899⟩,⟨(R u113 Z2604 113),(R (R Z7568 u21 21) u85 85),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨Z1325,Z5579,Z1325,Z1325⟩,⟨(R u112 Z2065 112),Z6728,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2866 u54 54),Z7797,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4789,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1548 96),Z5815,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2254 48),(R (R Z6981 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3080⟩,⟨⟨Z706,Z5083,Z706,Z706⟩,⟨Z1761,Z6042,Z1761,Z1761⟩,⟨(R u112 Z2387 112),Z7414,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3333⟩⟩,⟨⟨⟨Z180,Z3654,Z180,Z180⟩,⟨(R (R Z1119 u21 21) u54 54),Z5404,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1951,(R (R Z6470 u21 21) u85 85),Z1951,Z1951⟩,⟨Z2661,Z7599,Z2661,Z2661⟩⟩,⟨⟨Z340,Z3867,Z340,Z340⟩,⟨(R u89 Z1388 89),Z5651,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u9 Z2102 9),Z6787,(R u9 Z2102 9),(R u9 Z2102 9)⟩,(R Z2968 u50 50)⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4863,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1599 96),Z5846,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,Z7085,Z2295,Z2295⟩,Z3130⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5183,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1812,Z6116,Z1812,Z1812⟩,⟨(R u112 Z2433 112),Z7446,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3710,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5513,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u55 Z1989 55),Z6560,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 (R u49 Z2693 49) 55),(R (R Z7649 u21 21) u85 85),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z372,Z4296,Z372,Z372⟩,⟨(R u32 Z1426 32),Z5720,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2168,(R (R Z6819 u21 21) u85 85),Z2168,Z2168⟩,Z3006⟩,⟨⟨Z622,Z4924,Z622,Z622⟩,⟨(R u32 Z1642 32),Z5882,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2331,(R (R Z7116 u21 21) u85 85),Z2331,Z2331⟩,(R Z3182 u54 54)⟩,⟨⟨Z927,Z5234,Z927,Z927⟩,⟨Z1839,Z6164,Z1839,Z1839⟩,⟨(R u112 Z2475 112),Z7478,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,Z5263,Z936,Z936⟩,⟨Z1848,Z6312,Z1848,Z1848⟩,⟨(R u112 Z2480 112),Z7493,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z261,Z3756,Z261,Z261⟩,⟨Z1201,Z5529,Z1201,Z1201⟩,⟨(R u55 Z1996 55),Z6576,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u118 Z2764 118),(R (R Z7654 u21 21) u85 85),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z380,Z4588,Z380,Z380⟩,⟨(R u96 Z1444 96),Z5731,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2177 74),(R (R Z6826 u21 21) u85 85),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R Z3021 u51 51)⟩,⟨⟨Z634,Z4935,Z634,Z634⟩,⟨(R u96 Z1647 96),Z5955,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2337,Z7135,Z2337,Z2337⟩,(R u118 Z3201 118)⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3531,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z990,Z5309,Z990,Z990⟩,⟨Z1868,Z6380,Z1868,Z1868⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7537,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z287,Z3797,Z287,Z287⟩,⟨(R u96 Z1244 96),Z5562,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),Z6664,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u55 Z2791 55),(R (R Z7685 u21 21) u85 85),(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨(R u74 Z498 74),Z4754,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u89 Z1511 89),Z5775,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2229,Z6964,Z2229,Z2229⟩,Z3054⟩,⟨⟨(R Z669 u73 73),Z5057,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1723,Z5996,Z1723,Z1723⟩,⟨(R u48 Z2360 48),(R (R Z7399 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3633,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1029,Z5378,Z1029,Z1029⟩,⟨Z1912,(R (R Z6457 u21 21) u85 85),Z1912,Z1912⟩,⟨(R Z2626 u119 119),(R (R Z7575 u21 21) u85 85),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3852,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 Z1337 89),Z5584,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2074 112),Z6739,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u49 Z2895 49),Z7830,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 Z546 75),Z4807,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1559 96),Z5828,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2269 112),Z7007,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3104⟩,⟨⟨(R Z747 u11 11),Z5114,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6056 u21 21) u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2403 48),Z7421,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3351⟩⟩,⟨⟨⟨Z186,Z3666,Z186,Z186⟩,⟨Z1138,Z5414,Z1138,Z1138⟩,⟨(R u118 Z1958 118),(R (R Z6486 u21 21) u85 85),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2672,Z7609,Z2672,Z2672⟩⟩,⟨⟨Z348,Z3874,Z348,Z348⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5679,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6796,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z2987⟩,⟨⟨(R Z591 u10 10),Z4877,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1604 96),Z5859,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2311,Z7094,Z2311,Z2311⟩,Z3146⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5191,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z6130,Z1818,Z1818⟩,⟨(R u48 Z2456 48),Z7455,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3491,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5276,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1853,Z6328,Z1853,Z1853⟩,⟨(R u112 Z2484 112),(R (R Z7504 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3761,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1215 32),Z5538,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2010,Z6596,Z2010,Z2010⟩,⟨(R u118 Z2776 118),(R (R Z7660 u21 21) u85 85),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z391,Z4732,Z391,Z391⟩,⟨(R u96 Z1451 96),Z5746,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2183,Z6857,Z2183,Z2183⟩,Z3032⟩,⟨⟨Z647,Z4984,Z647,Z647⟩,⟨(R u96 Z1652 96),Z5959,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2341,Z7142,Z2341,Z2341⟩,(R u55 Z3222 55)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3569,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,Z5332,Z999,Z999⟩,⟨Z1873,(R (R Z6402 u21 21) u85 85),Z1873,Z1873⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7544,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z293,Z3821,Z293,Z293⟩,⟨(R u89 Z1281 89),Z5568,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2045 48),Z6708,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u55 Z2802 55),Z7746,(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨(R u74 Z502 74),Z4769,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1530 32),Z5787,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u75 Z2235 75),(R (R Z6972 u21 21) u85 85),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3061⟩,⟨⟨(R Z692 u10 10),Z5065,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6006,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z7404,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3318⟩⟩,⟨⟨⟨Z173,Z3641,Z173,Z173⟩,⟨Z1037,Z5387,Z1037,Z1037⟩,⟨Z1923,(R (R Z6462 u21 21) u85 85),Z1923,Z1923⟩,⟨Z2647,Z7589,Z2647,Z2647⟩⟩,⟨⟨Z328,Z3857,Z328,Z328⟩,⟨(R u89 Z1342 89),Z5616,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2084,Z6746,Z2084,Z2084⟩,(R u49 Z2907 49)⟩,⟨⟨(R u75 Z556 75),Z4820,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u32 Z1573 32),Z5832,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2279 112),Z7068,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3108⟩,⟨⟨(R u75 Z763 75),Z5147,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1796,Z6080,Z1796,Z1796⟩,⟨(R u48 Z2408 48),(R (R Z7426 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3359⟩⟩,⟨⟨⟨Z190,Z3675,Z190,Z190⟩,⟨(R Z1142 u85 85),Z5422,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u118 Z1967 118),(R (R Z6492 u21 21) u85 85),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2676,Z7630,Z2676,Z2676⟩⟩,⟨⟨Z352,Z3878,Z352,Z352⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5694,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R Z2158 u10 10),Z6805,(R Z2158 u10 10),(R Z2158 u10 10)⟩,(R Z2994 u121 121)⟩,⟨⟨(R u75 Z599 75),Z4902,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1627 32),Z5865,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2315,Z7106,Z2315,Z2315⟩,(R Z3154 u121 121)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5211,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1822,Z6138,Z1822,Z1822⟩,⟨(R u48 Z2462 48),Z7465,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,Z5287,Z971,Z971⟩,⟨Z1858,Z6343,Z1858,Z1858⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R Z7510 u21 21) u85 85),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨Z276,Z3765,Z276,Z276⟩,⟨(R u32 Z1221 32),Z5547,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2021,Z6608,Z2021,Z2021⟩,⟨(R u118 Z2781 118),(R (R Z7666 u21 21) u85 85),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z400,Z4738,Z400,Z400⟩,⟨(R u96 Z1458 96),Z5752,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2211 u11 11),(R (R Z6934 u21 21) u85 85),(R Z2211 u11 11),(R Z2211 u11 11)⟩,Z3044⟩,⟨⟨Z654,Z5035,Z654,Z654⟩,⟨(R u96 Z1656 96),Z5978,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2345,Z7149,Z2345,Z2345⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1017,Z5339,Z1017,Z1017⟩,⟨(R (R Z1894 u5 5) u33 33),Z6418,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2557 113),Z7556,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z297,Z3827,Z297,Z297⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5574,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2058 112),(R (R Z6719 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z7781,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4779,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1535 32),Z5801,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2248 48),(R (R Z6976 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3075⟩,⟨⟨(R u74 Z702 74),Z5072,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1755,Z6024,Z1755,Z1755⟩,⟨(R u112 Z2378 112),Z7410,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3326⟩⟩,⟨⟨⟨Z177,Z3647,Z177,Z177⟩,⟨Z1041,Z5396,Z1041,Z1041⟩,⟨(R Z1945 u54 54),(R (R Z6466 u21 21) u85 85),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7596,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z333,Z3862,Z333,Z333⟩,⟨Z1360,Z5642,Z1360,Z1360⟩,⟨(R u9 Z2093 9),Z6783,(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z2959⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4839,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1577 32),Z5836,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2286 112),Z7080,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3121⟩,⟨⟨Z777,Z5177,Z777,Z777⟩,⟨Z1801,Z6110,Z1801,Z1801⟩,⟨(R u112 Z2430 112),(R (R Z7432 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3704,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u55 Z1167 55),Z5505,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1977,Z6544,Z1977,Z1977⟩,⟨Z2680,(R (R Z7644 u21 21) u85 85),Z2680,Z2680⟩⟩,⟨⟨Z357,Z3886,Z357,Z357⟩,⟨(R u32 Z1419 32),Z5704,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2165,Z6810,Z2165,Z2165⟩,Z2999⟩,⟨⟨Z618,Z4916,Z618,Z618⟩,⟨(R u32 Z1634 32),Z5871,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2328,(R (R Z7111 u21 21) u85 85),Z2328,Z2328⟩,Z3158⟩,⟨⟨Z921,Z5227,Z921,Z921⟩,⟨Z1832,Z6146,Z1832,Z1832⟩,⟨(R u112 Z2472 112),Z7472,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3506,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z985 u81 81),Z5303,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1864,(R (R Z6354 u21 21) u85 85),Z1864,Z1864⟩,⟨(R u113 Z2511 113),Z7531,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z283,Z3773,Z283,Z283⟩,⟨(R u96 Z1236 96),Z5558,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2027 u119 119),Z6632,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u118 Z2785 118),(R (R Z7672 u21 21) u85 85),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z405,Z4745,Z405,Z405⟩,⟨(R u89 Z1498 89),Z5767,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2223,Z6956,Z2223,Z2223⟩,(R Z3048 u121 121)⟩,⟨⟨Z664,Z5048,Z664,Z664⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5984 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2349 48),Z7170,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨⟨Z160,Z3618,Z160,Z160⟩,⟨Z1022,Z5362,Z1022,Z1022⟩,⟨Z1901,Z6448,Z1901,Z1901⟩,⟨(R u113 Z2605 113),(R (R Z7569 u21 21) u85 85),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z3831,Z308,Z308⟩,⟨(R (R Z1330 u10 10) u25 25),Z5580,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u112 Z2067 112),Z6729,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u118 Z2878 118),Z7801,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4790,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1549 96),Z5816,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2255 48),Z6994,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3099⟩,⟨⟨(R u74 Z714 74),Z5085,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1762,Z6046,Z1762,Z1762⟩,⟨(R u112 Z2388 112),Z7415,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3335⟩⟩,⟨⟨⟨Z182,Z3656,Z182,Z182⟩,⟨(R Z1121 u54 54),Z5405,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1953 118),(R (R Z6472 u21 21) u85 85),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2664,Z7603,Z2664,Z2664⟩⟩,⟨⟨Z341,Z3868,Z341,Z341⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5652,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R Z2104 u33 33),Z6790,(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R Z2970 u50 50)⟩,⟨⟨Z565,Z4867,Z565,Z565⟩,⟨(R u96 Z1600 96),Z5849,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2306,Z7087,Z2306,Z2306⟩,Z3131⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5184,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1813,Z6118,Z1813,Z1813⟩,⟨(R u112 Z2434 112),Z7447,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3712,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5520,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1990,Z6564,Z1990,Z1990⟩,⟨(R u49 Z2698 49),(R (R Z7650 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z374,Z4352,Z374,Z374⟩,⟨(R u32 Z1430 32),Z5724,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2169 74),(R (R Z6820 u21 21) u85 85),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3009⟩,⟨⟨(R u9 Z625 9),Z4929,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1643 96),Z5918,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2332,(R (R Z7117 u21 21) u85 85),Z2332,Z2332⟩,(R Z3184 u54 54)⟩,⟨⟨(R Z930 u81 81),Z5242,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1843,Z6294,Z1843,Z1843⟩,⟨(R u112 Z2476 112),Z7486,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,Z5267,Z941,Z941⟩,⟨Z1850,Z6314,Z1850,Z1850⟩,⟨(R u112 Z2481 112),Z7498,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z262,Z3758,Z262,Z262⟩,⟨(R u32 Z1203 32),Z5531,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u55 Z1997 55),Z6578,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u118 Z2770 118),(R (R Z7657 u21 21) u85 85),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z382,Z4620,Z382,Z382⟩,⟨(R u96 Z1445 96),Z5743,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2178 74),(R (R Z6827 u21 21) u85 85),(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R Z3023 u51 51)⟩,⟨⟨(R u9 Z637 9),Z4942,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1649 96),Z5956,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2338,Z7136,Z2338,Z2338⟩,(R u118 Z3202 118)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3533,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z991,Z5311,Z991,Z991⟩,⟨Z1869,Z6392,Z1869,Z1869⟩,⟨(R u113 Z2550 113),Z7538,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z288,Z3799,Z288,Z288⟩,⟨(R u96 Z1245 96),Z5563,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),Z6668,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u55 Z2795 55),(R (R Z7686 u21 21) u85 85),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R u74 Z499 74),Z4760,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1516 u85 85),Z5776,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u75 Z2230 75),Z6965,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3055⟩,⟨⟨(R Z670 u73 73),Z5058,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5998,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2361 48),Z7401,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3635,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1031,Z5379,Z1031,Z1031⟩,⟨Z1918,(R (R Z6458 u21 21) u85 85),Z1918,Z1918⟩,⟨Z2628,(R (R Z7576 u21 21) u85 85),Z2628,Z2628⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3854,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5585,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u112 Z2076 112),Z6740,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u49 Z2898 49),Z7831,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u75 Z547 75),Z4814,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1560 96),Z5829,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2273 112),Z7019,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3105⟩,⟨⟨Z748,Z5133,Z748,Z748⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6064,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2405 48),Z7422,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3352⟩⟩,⟨⟨⟨Z187,Z3668,Z187,Z187⟩,⟨(R u118 Z1139 118),Z5415,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1960 118),(R (R Z6488 u21 21) u85 85),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2673,Z7610,Z2673,Z2673⟩⟩,⟨⟨Z349,Z3875,Z349,Z349⟩,⟨(R u89 Z1399 89),Z5681,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6797,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z2988⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4882,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1605 96),Z5861,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2312,(R (R Z7095 u21 21) u85 85),Z2312,Z2312⟩,Z3147⟩,⟨⟨Z883,Z5192,Z883,Z883⟩,⟨Z1819,Z6132,Z1819,Z1819⟩,⟨(R u48 Z2457 48),Z7458,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3495,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z967,Z5277,Z967,Z967⟩,⟨Z1854,Z6340,Z1854,Z1854⟩,⟨(R u112 Z2485 112),(R (R Z7505 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3762,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1216 32),Z5540,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2014,Z6600,Z2014,Z2014⟩,⟨(R u118 Z2777 118),(R (R Z7661 u21 21) u85 85),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z392,Z4733,Z392,Z392⟩,⟨(R u96 Z1452 96),Z5748,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,(R (R Z6889 u21 21) u85 85),Z2189,Z2189⟩,Z3035⟩,⟨⟨Z648,Z5001,Z648,Z648⟩,⟨(R u96 Z1653 96),Z5960,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2342,Z7143,Z2342,Z2342⟩,(R u55 Z3228 55)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,Z5334,Z1005,Z1005⟩,⟨Z1874,(R (R Z6404 u21 21) u85 85),Z1874,Z1874⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7545,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z294,Z3823,Z294,Z294⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5569,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2047 48),Z6710,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u55 Z2807 55),Z7747,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u74 Z503 74),Z4774,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1532 32),Z5788,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2236,(R (R Z6973 u21 21) u85 85),Z2236,Z2236⟩,Z3066⟩,⟨⟨(R Z694 u10 10),Z5068,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1749,Z6008,Z1749,Z1749⟩,⟨(R u112 Z2375 112),Z7405,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3320⟩⟩,⟨⟨⟨Z174,Z3642,Z174,Z174⟩,⟨Z1038,Z5389,Z1038,Z1038⟩,⟨Z1924,(R (R Z6463 u21 21) u85 85),Z1924,Z1924⟩,⟨Z2648,Z7590,Z2648,Z2648⟩⟩,⟨⟨Z330,Z3859,Z330,Z330⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5624,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2086,Z6779,Z2086,Z2086⟩,(R u49 Z2910 49)⟩,⟨⟨(R u75 Z557 75),Z4822,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1574 32),Z5833,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2280 112),Z7069,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3109⟩,⟨⟨(R u75 Z767 75),Z5156,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1797,Z6089,Z1797,Z1797⟩,⟨(R u48 Z2410 48),(R (R Z7427 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3372⟩⟩,⟨⟨⟨Z191,Z3677,Z191,Z191⟩,⟨Z1148,Z5425,Z1148,Z1148⟩,⟨(R u118 Z1969 118),Z6534,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2677,Z7631,Z2677,Z2677⟩⟩,⟨⟨Z353,Z3879,Z353,Z353⟩,⟨(R u75 Z1403 75),Z5697,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2159 u10 10),(R (R Z6806 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R Z2995 u121 121)⟩,⟨⟨(R u75 Z600 75),Z4903,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1628 32),Z5867,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2317,(R (R Z7108 u21 21) u85 85),Z2317,Z2317⟩,Z3155⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5217,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1827,Z6140,Z1827,Z1827⟩,⟨(R u48 Z2465 48),Z7467,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3501,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z972,Z5293,Z972,Z972⟩,⟨Z1859,Z6348,Z1859,Z1859⟩,⟨(R u113 Z2506 113),(R (R Z7511 u21 21) u85 85),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z277,Z3767,Z277,Z277⟩,⟨(R u96 Z1229 96),Z5548,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2024 u119 119),Z6620,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u118 Z2782 118),(R (R Z7667 u21 21) u85 85),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z401,Z4742,Z401,Z401⟩,⟨Z1463,Z5760,Z1463,Z1463⟩,⟨Z2217,Z6943,Z2217,Z2217⟩,Z3045⟩,⟨⟨Z658,Z5036,Z658,Z658⟩,⟨(R u96 Z1657 96),Z5980,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2346,Z7150,Z2346,Z2346⟩,(R Z3261 u119 119)⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨Z1018,Z5353,Z1018,Z1018⟩,⟨(R (R Z1896 u5 5) u33 33),Z6428,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2558 113),Z7564,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z298,Z3828,Z298,Z298⟩,⟨Z1307,Z5576,Z1307,Z1307⟩,⟨(R u112 Z2061 112),Z6721,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u55 (R Z2813 u51 51) 55),Z7794,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4784,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1546 96),Z5810,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2249 48),(R (R Z6979 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3077⟩,⟨⟨(R u74 Z703 74),Z5074,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1759,Z6026,Z1759,Z1759⟩,⟨(R u112 Z2385 112),(R (R Z7411 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3328⟩⟩,⟨⟨⟨Z178,Z3649,Z178,Z178⟩,⟨Z1095,Z5400,Z1095,Z1095⟩,⟨(R Z1948 u54 54),(R (R Z6468 u21 21) u85 85),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7597,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z334,Z3863,Z334,Z334⟩,⟨(R (R Z1381 u11 11) u25 25),Z5646,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u9 Z2096 9),Z6784,(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z2962⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4848,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1578 32),Z5837,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),Z7081,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3126⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5178,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1808,Z6112,Z1808,Z1808⟩,⟨(R u112 Z2431 112),(R (R Z7433 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3706,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1180,Z5507,Z1180,Z1180⟩,⟨Z1978,Z6546,Z1978,Z1978⟩,⟨Z2681,(R (R Z7645 u21 21) u85 85),Z2681,Z2681⟩⟩,⟨⟨Z359,Z4056,Z359,Z359⟩,⟨(R u32 Z1420 32),Z5706,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2166 74),Z6811,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3002⟩,⟨⟨(R u9 Z619 9),Z4920,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1636 32),Z5872,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2329,(R (R Z7112 u21 21) u85 85),Z2329,Z2329⟩,(R Z3179 u54 54)⟩,⟨⟨Z923,Z5230,Z923,Z923⟩,⟨Z1833,Z6148,Z1833,Z1833⟩,⟨(R u112 Z2473 112),Z7473,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3510,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z986 u81 81),Z5304,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1865,(R (R Z6356 u21 21) u85 85),Z1865,Z1865⟩,⟨(R u113 Z2513 113),Z7532,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z284,Z3774,Z284,Z284⟩,⟨(R u96 Z1238 96),Z5559,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2028 u119 119),Z6644,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u118 Z2786 118),(R (R Z7675 u21 21) u85 85),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4748,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u89 Z1499 89),Z5768,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u75 Z2224 75),(R (R Z6959 u21 21) u85 85),(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R Z3049 u121 121)⟩,⟨⟨(R Z665 u73 73),Z5053,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5990,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2351 48),Z7171,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨⟨Z161,Z3619,Z161,Z161⟩,⟨Z1023,Z5374,Z1023,Z1023⟩,⟨Z1905,(R (R Z6453 u21 21) u85 85),Z1905,Z1905⟩,⟨(R u113 Z2615 113),(R (R Z7570 u21 21) u85 85),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z309,Z3842,Z309,Z309⟩,⟨(R Z1333 u10 10),Z5581,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2070 112),Z6734,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u118 Z2879 118),Z7802,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u75 Z543 75),Z4794,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u96 Z1556 96),Z5824,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2259 48),Z6998,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3100⟩,⟨⟨Z721,Z5106,Z721,Z721⟩,⟨Z1763,Z6048,Z1763,Z1763⟩,⟨(R u112 Z2389 112),Z7416,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3337⟩⟩,⟨⟨⟨Z183,Z3661,Z183,Z183⟩,⟨Z1133,Z5407,Z1133,Z1133⟩,⟨Z1955,(R (R Z6481 u21 21) u85 85),Z1955,Z1955⟩,⟨Z2668,Z7604,Z2668,Z2668⟩⟩,⟨⟨Z342,Z3869,Z342,Z342⟩,⟨(R u89 Z1390 89),Z5668,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2110,Z6791,Z2110,Z2110⟩,(R Z2971 u50 50)⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z4868,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u96 Z1601 96),Z5851,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2307,Z7089,Z2307,Z2307⟩,Z3133⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5185,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1814,(R (R Z6121 u21 21) u85 85),Z1814,Z1814⟩,⟨(R u112 Z2435 112),Z7451,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3713,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5522,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1992,Z6568,Z1992,Z1992⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7651 u21 21) u85 85),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z377,Z4392,Z377,Z377⟩,⟨(R u32 Z1431 32),Z5727,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2170,(R (R Z6821 u21 21) u85 85),Z2170,Z2170⟩,Z3012⟩,⟨⟨Z628,Z4930,Z628,Z628⟩,⟨(R u96 Z1644 96),Z5922,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2333,Z7129,Z2333,Z2333⟩,(R u118 Z3189 118)⟩,⟨⟨(R Z932 u81 81),Z5248,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1845,(R (R Z6301 u21 21) u85 85),Z1845,Z1845⟩,⟨(R u112 Z2477 112),Z7487,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33467 ok33467)
