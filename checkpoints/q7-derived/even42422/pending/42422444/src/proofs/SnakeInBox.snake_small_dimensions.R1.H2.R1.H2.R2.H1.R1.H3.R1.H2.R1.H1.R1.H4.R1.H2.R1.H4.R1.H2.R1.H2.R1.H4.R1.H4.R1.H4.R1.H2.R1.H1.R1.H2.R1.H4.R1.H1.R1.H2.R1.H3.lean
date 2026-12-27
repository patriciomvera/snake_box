import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s25823 : Store4 := (node (node (node (node (node (node (lf 106505) (lf 7896134284241535614992) (lf 106505) (lf 106505)) (node (lf 1433647) (lf 7822320309438543102010) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 747674510937079820) (lf 14027432077) (lf 14027432077)) (lf 16309182643)) (node (node (lf 1187857) (lf 9297978751853001097240) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 1157515274120101908) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 9224254823753788719124) (lf 134704470204565) (lf 134704470204565)) (lf 1144052860663513306)) (node (node (lf 50029859676187) (lf 7600896313666168111132) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911211163) (lf 1108000967859552338) (lf 105015911211163) (lf 105015911211163)) (node (lf 138003676356763) (lf 7231925407792333471780) (lf 138003676356763) (lf 138003676356763)) (lf 3522841)) (node (node (lf 1319065) (lf 8043744273325080887326) (lf 1319065) (lf 1319065)) (node (lf 1056817) (lf 765686708141637640) (lf 1056817) (lf 1056817)) (node (lf 1826977) (lf 97863514767410) (lf 1826977) (lf 1826977)) (lf 3539285))) (node (node (node (lf 91269532598408) (lf 7379409281792660979736) (lf 91269532598408) (lf 91269532598408)) (node (lf 11745419407) (lf 137449759055994) (lf 11745419407) (lf 11745419407)) (node (lf 5436465169) (lf 9076743917160580661260) (lf 5436465169) (lf 5436465169)) (lf 139104664461525)) (node (node (lf 1220629) (lf 8043708241229526974488) (lf 1220629) (lf 1220629)) (node (lf 65425170161687) (lf 1125988427461771284) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426780905495) (lf 7231862349700968775702) (lf 65426780905495) (lf 65426780905495)) (lf 115457138711704186634616894)) (node (node (lf 1286173) (lf 9150566931048665137180) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 9224002615577585745928) (lf 4094124061) (lf 4094124061)) (node (lf 6241820749) (lf 9224480012531250675748) (lf 6241820749) (lf 6241820749)) (lf 3244331)) (node (node (lf 11745435815) (lf 7379517376979811090472) (lf 11745435815) (lf 11745435815)) (node (lf 5704884293) (lf 74773770584072) (lf 5704884293) (lf 5704884293)) (node (lf 16443547813) (lf 1126007667170279492) (lf 16443547813) (lf 16443547813)) (lf 3309941))) (node (node (node (lf 1155085) (lf 7600815246673852039192) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 1157506477490077708) (lf 16174686353) (lf 16174686353)) (node (lf 185823237144659) (lf 6272586620770541846548) (lf 185823237144659) (lf 185823237144659)) (lf 140204444672215)) (node (node (lf 954862087519273109) (lf 7379409283991684235292) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3825639449) (lf 90170758578212) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 1098960780235685910) (lf 5973286937) (lf 5973286937)) (lf 2105599)) (node (node (lf 121506572181645) (lf 8043555122140730982430) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091053) (lf 6567707497755597504520) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 9076680881059448520742) (lf 1826911) (lf 1826911)) (lf 3309875)) (node (node (lf 32438747504683) (lf 9298059825442386935848) (lf 32438747504683) (lf 32438747504683)) (node (lf 114362699776136) (lf 9076897037348888281096) (lf 114362699776136) (lf 114362699776136)) (node (lf 16174915757) (lf 1108000964973756498) (lf 16174915757) (lf 16174915757)) (lf 3473789))) (node (node (node (lf 1171471) (lf 7822203197156533583896) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 88520082128908) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726246480931749908) (lf 7231871355800711905300) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1153058410180837560)) (node (node (lf 1253401) (lf 7822194192156302082076) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 1098971778372239402) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1098962979258941466) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)) (node (node (lf 105014032031895) (lf 7896044219945569435678) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325179) (lf 7748326140072920563720) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 1125991174495862822) (lf 17114587343) (lf 17114587343)) (lf 3260747)) (node (node (lf 97318390292645) (lf 8043681231726390607918) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458688581) (lf 7231817308207136849932) (lf 51132458688581) (lf 51132458688581)) (lf 16107815086) (lf 6420178585559972954128)))) (node (node (node (node (lf 172045) (lf 6715317487938654404632) (lf 172045) (lf 172045)) (node (lf 34637770743823) (lf 9298059835337991585850) (lf 34637770743823) (lf 34637770743823)) (node (lf 8117504253868195217548) (lf 7231925394598193938444) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727597867061)) (node (node (lf 44531361882121) (lf 8043618169236979400728) (lf 44531361882121) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 1157518572655034388) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 1107966880113016852) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1144052310303523002)) (node (node (lf 1270064574955225115) (lf 9150422815860589019164) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 138001260109995) (lf 5460866824533992112136) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407790235) (lf 7453367401470543560740) (lf 138003407790235) (lf 138003407790235)) (lf 3293467)) (node (node (lf 1315079681447624741) (lf 9371927861033094037534) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564849) (lf 7748434226463977652232) (lf 1564849) (lf 1564849)) (node (lf 1777873) (lf 945853785262669874) (lf 1777873) (lf 1777873)) (lf 3408225))) (node (node (node (lf 4899086345) (lf 7895918115857467949080) (lf 4899086345) (lf 4899086345)) (node (lf 3288702993) (lf 725162012505718792) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 7231862345302922264590) (lf 14027448525) (lf 14027448525)) (lf 9150688575524852891828)) (node (node (lf 3556974613) (lf 7896161310237346398232) (lf 3556974613) (lf 3556974613)) (node (lf 105015642841255) (lf 141297311350806) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116164759) (lf 9076536757075279380502) (lf 135804116164759) (lf 135804116164759)) (lf 17114816735)) (node (node (lf 33537051025421) (lf 6420223629252828135454) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107765) (lf 6051171642093026263048) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 7748398214159633039398) (lf 6241755165) (lf 6241755165)) (lf 3375405)) (node (node (lf 1384489) (lf 8043600163634562908200) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 7748542312855034740744) (lf 125908377215173) (lf 125908377215173)) (node (lf 860199) (lf 115455700910150) (lf 860199) (lf 860199)) (lf 3424633))) (node (node (node (lf 42333143965709) (lf 9150341748868272947224) (lf 42333143965709) (lf 42333143965709)) (node (lf 168228903354419) (lf 738678858970333196) (lf 168228903354419) (lf 168228903354419)) (node (lf 133605361361107) (lf 7748326146669990330388) (lf 133605361361107) (lf 133605361361107)) (lf 1144050661371822294)) (node (node (lf 47832447000599) (lf 7895918118056491204636) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 945846092506480676) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 7231862351899992031258) (lf 16711885015) (lf 16711885015)) (lf 3219847)) (node (node (lf 8117414157133615890572) (lf 6862999530218191224862) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228341807) (lf 7748299118475156291592) (lf 4228341807) (lf 4228341807)) (node (lf 6376087583) (lf 91266445000742) (lf 6376087583) (lf 6376087583)) (lf 3359035)) (node (node (lf 163831125229611) (lf 7379535393577343860780) (lf 163831125229611) (lf 163831125229611)) (node (lf 1663051) (lf 6051198665889813790732) (lf 1663051) (lf 1663051)) (lf 16980222125) (lf 3383707))) (node (node (node (lf 43433863667727) (lf 9371729699350954491928) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025198314593222676) (lf 1125988426924900364) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530389) (lf 747678908983590932) (lf 119311307530389) (lf 119311307530389)) (lf 68727731871803)) (node (node (lf 84628054252200188107194376) (lf 7379481341585722294300) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67623924949019) (lf 97867340251186) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072629275) (lf 1125984577426096154) (lf 67626072629275) (lf 67626072629275)) (lf 3440913)) (node (node (lf 122608365592731) (lf 9297996769550045495326) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819226783) (lf 6567779555349635563528) (lf 12819226783) (lf 12819226783)) (node (lf 778329) (lf 9224254835848416624682) (lf 778329) (lf 778329)) (lf 3391821)) (node (node (lf 95119232770189) (lf 8043618184630142189620) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249052440094493409292) (lf 6272631652368769122316) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 13577380161131920359472) (lf 7526983229984559317008)))) (node (node (node (node (lf 565269) (lf 7895909108658213191704) (lf 565269) (lf 565269)) (node (lf 11879702699) (lf 8855419042361449857082) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 9076680866765797359628) (lf 14027448523) (lf 14027448523)) (lf 1675407238955171892)) (node (node (lf 79724190736521) (lf 7896107267041817853976) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 1157532866306408468) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 9224281845351552991252) (lf 48934106587159) (lf 48934106587159)) (lf 14020102025499227619388)) (node (node (lf 120407194837147) (lf 9150485866255372320796) (lf 120407194837147) (lf 120407194837147)) (node (lf 9224227824150620029098) (lf 6567671468958578475016) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 945846087204782116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440925)) (node (node (lf 98967590600869) (lf 7600842277067709333544) (lf 98967590600869) (lf 98967590600869)) (node (lf 1548465) (lf 7453367386077380771848) (lf 1548465) (lf 1548465)) (node (lf 1712289) (lf 945863679390826564) (lf 1712289) (lf 1712289)) (lf 3514795))) (node (node (node (lf 10268844169) (lf 9297870665461944008728) (lf 10268844169) (lf 10268844169)) (node (lf 11879702697) (lf 88519813414920) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 747675610448707598) (lf 14027432137) (lf 14027432137)) (lf 8523817079)) (node (node (lf 99516339658901) (lf 9298140881439586730008) (lf 99516339658901) (lf 99516339658901)) (node (lf 7010591510958326464662) (lf 1157532866709061658) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568621101206) (lf 747680006213517334) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 17114783935)) (node (node (lf 85837127663781805736280076) (lf 7379454321087469649950) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107381) (lf 639585918575034376) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 7231925408891845099558) (lf 16980353243) (lf 16980353243)) (lf 3506477)) (node (node (lf 97318121808009) (lf 7896044225443127574568) (lf 97318121808009) (lf 97318121808009)) (node (lf 125358554316997) (lf 9224281838754483224584) (lf 125358554316997) (lf 125358554316997)) (node (lf 8121098345) (lf 137447141605446) (lf 8121098345) (lf 8121098345)) (lf 3219847))) (node (node (node (lf 42334217805837) (lf 7379472332187444281368) (lf 42334217805837) (lf 42334217805837)) (node (lf 133602945179827) (lf 1157518572118163468) (lf 133602945179827) (lf 133602945179827)) (node (lf 133055538446547) (lf 7231862348601457147924) (lf 133055538446547) (lf 133055538446547)) (lf 1144050111280234678)) (node (node (lf 1252047979033067543) (lf 9297870667660967264284) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416622761) (lf 1157518573862993958) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 7231871359099246788634) (lf 14564368537) (lf 14564368537)) (lf 3350935)) (node (node (lf 52228882915351) (lf 7379517371482252951582) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228309023) (lf 9224038644374604775432) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 909818391173873702) (lf 8523603999) (lf 8523603999)) (lf 3440961)) (node (node (lf 11678351531) (lf 9150485875051465343020) (lf 11678351531) (lf 11678351531)) (node (lf 120410416455883) (lf 7231790286609372577804) (lf 120410416455883) (lf 120410416455883)) (lf 138554572898476) (lf 6715299469142098378768))) (node (node (node (lf 10671497359) (lf 7896017195049270280216) (lf 10671497359) (lf 10671497359)) (node (lf 103915996995749) (lf 88520216068110) (lf 103915996995749) (lf 103915996995749)) (node (lf 117112149942421) (lf 765693307493105684) (lf 117112149942421) (lf 117112149942421)) (lf 140204713140467)) (node (node (lf 101715094446217) (lf 8043591149838238384156) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916399648923) (lf 141300398358596) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439131) (lf 747687702794911780) (lf 121510733439131) (lf 121510733439131)) (lf 3211543)) (node (node (lf 8191210140627843072142) (lf 7822320294045380313118) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516157) (lf 738665112659066888) (lf 516157) (lf 516157)) (node (lf 1056861) (lf 9224281857446180896810) (lf 1056861) (lf 1056861)) (lf 3162451)) (node (node (lf 97318390243469) (lf 7379535399074901999670) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849541) (lf 738667311682322444) (lf 121509793849541) (lf 121509793849541)) (lf 16846332147) (lf 7379481334988652527632)))) (node (node (node (node (lf 1368201) (lf 6420178589958019465240) (lf 1368201) (lf 1368201)) (node (lf 11745452199) (lf 9150539933640156676168) (lf 11745452199) (lf 11745452199)) (node (lf 13893197967) (lf 1098955282677547020) (lf 13893197967) (lf 13893197967)) (lf 139104933028053)) (node (node (lf 114908697043081) (lf 9371846792941266337816) (lf 114908697043081) (lf 114908697043081)) (node (lf 30239992635415) (lf 945844442366623764) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 1125981278891212820) (lf 47834326425623) (lf 47834326425623)) (lf 16980599029)) (node (node (lf 119857371906203) (lf 8043708243428550230044) (lf 119857371906203) (lf 119857371906203)) (node (lf 9224227823600260169882) (lf 7748263089678137262088) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869909) (lf 9224281854147646013476) (lf 6241869909) (lf 6241869909)) (lf 3178789)) (node (node (lf 1368103) (lf 7822230227550390878248) (lf 1368103) (lf 1368103)) (node (lf 2105529) (lf 9076680864566774104072) (lf 2105529) (lf 2105529)) (node (lf 2007269) (lf 1126007667170000964) (lf 2007269) (lf 2007269)) (lf 3482023))) (node (node (node (lf 13490135177) (lf 6715371531134182948888) (lf 13490135177) (lf 13490135177)) (node (lf 11879686289) (lf 1107974028146950152) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 1107963581578412046) (lf 16174948497) (lf 16174948497)) (lf 66528440148023)) (node (node (lf 98966516727957) (lf 6420178592157042720796) (lf 98966516727957) (lf 98966516727957)) (node (lf 1515577) (lf 765702107411333156) (lf 1515577) (lf 1515577)) (node (lf 8120901719) (lf 7748434234160559046678) (lf 8120901719) (lf 8120901719)) (lf 1056895)) (node (node (lf 121506572230805) (lf 8043537107742221467678) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685058221) (lf 9002650693891923230728) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 882796791127900198) (lf 14832803997) (lf 14832803997)) (lf 3162419)) (node (node (lf 792726454291169416) (lf 7822320299542938452008) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729259986953) (lf 9224317867551502254088) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175112397) (lf 1107996566927245386) (lf 16175112397) (lf 16175112397)) (lf 3375485))) (node (node (node (lf 112160656195725) (lf 6862972505321892069400) (lf 112160656195725) (lf 112160656195725)) (node (lf 133053390684339) (lf 88520081850380) (lf 133053390684339) (lf 133053390684339)) (node (lf 64327135158293) (lf 9076536755975767752724) (lf 64327135158293) (lf 64327135158293)) (lf 113643749955257345633878072)) (node (node (lf 14429659287) (lf 7600815248872875294748) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 91270270484518) (lf 16711622825) (lf 16711622825)) (node (lf 9150562459341049888920) (lf 882790196339834906) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3514795)) (node (node (lf 34636696838159) (lf 7379535385880762466334) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341855) (lf 7748308125674411048968) (lf 8523341855) (lf 8523341855)) (node (lf 14967070879) (lf 9076743931454231822374) (lf 14967070879) (lf 14967070879)) (lf 3547567)) (node (node (lf 24741897609229) (lf 7527172397661583638574) (lf 24741897609229) (lf 24741897609229)) (node (lf 14631403723) (lf 9224038646573628030988) (lf 14631403723) (lf 14631403723)) (lf 16174932143) (lf 6715317483540607893520))) (node (node (node (lf 11745353871) (lf 7822239225953552613400) (lf 11745353871) (lf 11745353871)) (node (lf 134702322573477) (lf 725164212334313492) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771093) (lf 882786895523250196) (lf 134704738771093) (lf 134704738771093)) (lf 140204578857179)) (node (node (lf 7969822190145161576584) (lf 7896026204447548293148) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001394393243) (lf 10805379142) (lf 138001394393243) (lf 138001394393243)) (node (lf 122610245066955) (lf 765702101304426532) (lf 122610245066955) (lf 122610245066955)) (lf 3408153)) (node (node (lf 270361) (lf 9298059819944828796958) (lf 270361) (lf 270361)) (node (lf 499761) (lf 747672309632122888) (lf 499761) (lf 499761)) (node (lf 1827037) (lf 1107978974741200938) (lf 1827037) (lf 1827037)) (lf 3293523)) (node (node (lf 12684992677) (lf 8043681236124437119030) (lf 12684992677) (lf 12684992677)) (node (lf 121509793849485) (lf 6272640659568023879692) (lf 121509793849485) (lf 121509793849485)) (lf 16577880275) (lf 7896026197850478526480))))) (node (node (node (node (node (lf 172041) (lf 5829873772398985314328) (lf 172041) (lf 172041)) (node (lf 26941189349415) (lf 7896107285733515526202) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793800333) (lf 9076545758776975998988) (lf 121509793800333) (lf 121509793800333)) (lf 9224480056519836713138)) (node (node (lf 26939175854089) (lf 7379535382582227583000) (lf 26939175854089) (lf 26939175854089)) (node (lf 103915996881045) (lf 747686058761961492) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406084) (lf 909808493555925012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1144052860663513274)) (node (node (lf 50031738724379) (lf 7822257242551085383708) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001528610987) (lf 1126015366369067090) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003407855819) (lf 801730898323456036) (lf 138003407855819) (lf 138003407855819)) (lf 3195163)) (node (node (lf 1319057) (lf 8855419026968287068190) (lf 1319057) (lf 1319057)) (node (lf 96718788214909369626001440) (lf 765686710423339016) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810649) (lf 1098976173398474802) (lf 1810649) (lf 1810649)) (lf 3359067))) (node (node (node (lf 1122313) (lf 7526983234382605828120) (lf 1122313) (lf 1122313)) (node (lf 12819226767) (lf 725156514947497992) (lf 12819226767) (lf 12819226767)) (node (lf 5436448785) (lf 1107962482066784268) (lf 5436448785) (lf 5436448785)) (lf 139104664330421)) (node (node (lf 1946361877) (lf 9150512885654113337368) (lf 1946361877) (lf 1946361877)) (node (lf 101717107957927) (lf 738672804677034006) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 738672806958759958) (lf 135804250415315) (lf 135804250415315)) (lf 14093889002893577273406)) (node (node (lf 15944730714125) (lf 9298140883638609985564) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107771) (lf 5460875831733246869512) (lf 8389107771) (lf 8389107771)) (node (lf 8389369941) (lf 6567806593440074252326) (lf 8389369941) (lf 8389369941)) (lf 3260715)) (node (node (lf 12282306727) (lf 7600878305864728363048) (lf 12282306727) (lf 12282306727)) (node (lf 1459212463857270853) (lf 1098953083654291464) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 15369543845) (lf 111057654333510) (lf 15369543845) (lf 15369543845)) (lf 3252619))) (node (node (node (lf 1946296333) (lf 7822176175558769311768) (lf 1946296333) (lf 1946296333)) (node (lf 1466419) (lf 725164211797442572) (lf 1466419) (lf 1466419)) (node (lf 185823505580115) (lf 7231817312605183361044) (lf 185823505580115) (lf 185823505580115)) (lf 140204444672183)) (node (node (lf 1237015) (lf 7526983236581629083676) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 141298250596388) (lf 8120639541) (lf 8120639541)) (node (lf 8120901657) (lf 1107967979624644630) (lf 8120901657) (lf 8120901657)) (lf 2105597)) (node (node (lf 8117288054694580748428) (lf 6862972508620426952734) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980091037) (lf 7231790284410349322248) (lf 16980091037) (lf 16980091037)) (node (lf 6376087639) (lf 9224254833649393369126) (lf 6376087639) (lf 6376087639)) (lf 3326259)) (node (node (lf 1342104577880981547) (lf 7822347321140702724136) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 118760746287240) (lf 9224470989938833129480) (lf 118760746287240) (lf 118760746287240)) (node (lf 16980418765) (lf 1126015363751673938) (lf 16980418765) (lf 16980418765)) (lf 3506557))) (node (node (node (lf 25840603766799) (lf 7895990173451506008088) (lf 25840603766799) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 141296640262156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400518164) (lf 747678906701889556) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2056315)) (node (node (lf 13745439023113) (lf 8043555121041219354652) (lf 13745439023113) (lf 13745439023113)) (node (lf 67624193450011) (lf 1125993376136511530) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626072694859) (lf 909811794104107034) (lf 67626072694859) (lf 67626072694859)) (lf 3260687)) (node (node (lf 122606218076311) (lf 8043618172535514284062) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819292335) (lf 693629116385280008) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 882798990151155754) (lf 14966972575) (lf 14966972575)) (lf 3293515)) (node (node (lf 97318390292621) (lf 9150485876150976970798) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 7748326142271943819276) (lf 42336231399437) (lf 42336231399437)) (lf 139654084542638) (lf 6715326490739862650896)))) (node (node (node (node (lf 303117) (lf 6862891440528599253016) (lf 303117) (lf 303117)) (node (lf 11142112670088899674150) (lf 8043699252721969889338) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 1695823) (lf 801717704183922700) (lf 1695823) (lf 1695823)) (lf 66528305913909)) (node (node (lf 82209907429036952849072140) (lf 7527172385566955733016) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9002857885867424759972) (lf 801729254290505748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 1125981278890934292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2072701)) (node (node (lf 1270064576834273307) (lf 9297996768450533867548) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 138001260109979) (lf 5534653800828964536328) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675210) (lf 882795693897973796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326235)) (node (node (lf 99517413531813) (lf 7379472340983537303592) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564833) (lf 801715507442368520) (lf 1564833) (lf 1564833)) (node (lf 2105561) (lf 1107983372787712050) (lf 2105561) (lf 2105561)) (lf 3440993))) (node (node (node (lf 4899151881) (lf 8043492068447412797464) (lf 4899151881) (lf 4899151881)) (node (lf 3288670225) (lf 738678858701897736) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 738668408912248846) (lf 14027448521) (lf 14027448521)) (lf 9298262528114529304756)) (node (node (lf 46732801155093) (lf 8043744270026546003992) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322675) (lf 1107974029086474262) (lf 135802505322675) (lf 135802505322675)) (node (lf 999917878962176150) (lf 9224110709665224228886) (lf 999917878962176150) (lf 999917878962176150)) (lf 17114816703)) (node (node (lf 51129237069837) (lf 6641584558137745408030) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094009373) (lf 6272532570977943535624) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 765703203097755686) (lf 8389369885) (lf 8389369885)) (lf 3391789)) (node (node (lf 97318121824421) (lf 7379535391378320605224) (lf 97318121824421) (lf 97318121824421)) (node (lf 116561924391109) (lf 909801898499457032) (lf 116561924391109) (lf 116561924391109)) (node (lf 974919) (lf 1126015363751493702) (lf 974919) (lf 974919)) (lf 3449251))) (node (node (node (lf 42334217707533) (lf 9297915701458217795608) (lf 42334217707533) (lf 42334217707533)) (node (lf 168229171789875) (lf 1157515273583230988) (lf 168229171789875) (lf 168229171789875)) (node (lf 119861130461395) (lf 6125057704176870785044) (lf 119861130461395) (lf 119861130461395)) (lf 1144050661371822262)) (node (node (lf 47832447049751) (lf 8043492070646436053020) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639145) (lf 90170758856740) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 738675005982015514) (lf 14564384921) (lf 14564384921)) (lf 3252619)) (node (node (lf 1302559) (lf 7379508364282998194206) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 666607518621007880) (lf 4228341791) (lf 4228341791)) (node (lf 8523604055) (lf 1098969576328708134) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 102816082665643) (lf 8043618180232095678508) (lf 102816082665643) (lf 102816082665643)) (node (lf 181424653697099) (lf 6124985642184786214924) (lf 181424653697099) (lf 181424653697099)) (lf 138554573095116) (lf 3473791))) (node (node (node (lf 1215997190170869775) (lf 6715425574329711493144) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 101716973740197) (lf 725162012908371982) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330785989) (lf 9002758786880050085908) (lf 121510330785989) (lf 121510330785989)) (lf 69827243499579)) (node (node (lf 84122774184073) (lf 7600842270470639566876) (lf 84122774184073) (lf 84122774184073)) (node (lf 67623924883483) (lf 1125997774183022642) (lf 67623924883483) (lf 67623924883483)) (node (lf 104576584825608357357961290) (lf 6272640672762163413028) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3457297)) (node (node (lf 7010483411371519295630) (lf 9371783745845017919518) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325167) (lf 7231862342004387381256) (lf 17114325167) (lf 17114325167)) (node (lf 778321) (lf 93465468256298) (lf 778321) (lf 778321)) (lf 3457357)) (node (node (lf 11611234469) (lf 7822320306140008218676) (lf 11611234469) (lf 11611234469)) (node (lf 114912724082885) (lf 6567779557548658819084) (lf 114912724082885) (lf 114912724082885)) (lf 1974481) (lf 7895918111459421437968)))) (node (node (node (node (lf 565285) (lf 8043483061248158040088) (lf 565285) (lf 565285)) (node (lf 11879702695) (lf 9150566947541339553850) (lf 11879702695) (lf 11879702695)) (node (lf 114912858300559) (lf 909804095509413900) (lf 114912858300559) (lf 114912858300559)) (lf 136905641320629)) (node (node (lf 97316511015053) (lf 8043681219631762702360) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339772796951) (lf 88520618721300) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106488855) (lf 945837292588253204) (lf 48934106488855) (lf 48934106488855)) (lf 114852675792889672658288700)) (node (node (lf 120409073885339) (lf 9371846795140289593372) (lf 120409073885339) (lf 120409073885339)) (node (lf 9224227824150620029082) (lf 7231754255613330292744) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224362949183415074970) (lf 90166933372964) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473693)) (node (node (lf 125355869667493) (lf 6715425583125804515368) (lf 125355869667493) (lf 125355869667493)) (node (lf 1548449) (lf 7748515291257270468616) (lf 1548449) (lf 1548449)) (node (lf 9445732885817342951584) (lf 107759119417412) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539297))) (node (node (node (lf 11342585993) (lf 9371657641756916432920) (lf 11342585993) (lf 11342585993)) (node (lf 11879702673) (lf 909815644542287880) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 882783596988366862) (lf 16174948557) (lf 16174948557)) (lf 69827109511255)) (node (node (lf 117108525703317) (lf 9372062965723380514840) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925158) (lf 88521021374490) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 7748380190965030502422) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114587327)) (node (node (lf 85837127663781805736230924) (lf 7527028273677414498334) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107373) (lf 7453124191697502322696) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 801731997835083814) (lf 14832853149) (lf 14832853149)) (lf 3522861)) (node (node (lf 101716168319113) (lf 8043618178033072422952) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839069255) (lf 945830695518486536) (lf 5839069255) (lf 5839069255)) (node (lf 8121032777) (lf 1126034055449444422) (lf 8121032777) (lf 8121032777)) (lf 3244411))) (node (node (node (lf 112711552868493) (lf 7600833261072361553944) (lf 112711552868493) (lf 112711552868493)) (node (lf 133603213615283) (lf 801729253753634828) (lf 133603213615283) (lf 133603213615283)) (node (lf 1744981) (lf 738671707447132180) (lf 1744981) (lf 1744981)) (lf 66528440393833)) (node (node (lf 1252047979033116695) (lf 9371657643955939688476) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416622745) (lf 882796797234806822) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 747682205236772890) (lf 16711885001) (lf 16711885001)) (lf 3416479)) (node (node (lf 34636696870927) (lf 7822239229252087496734) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341879) (lf 6051207670890045292552) (lf 8523341879) (lf 8523341879)) (node (lf 14967070935) (lf 9224281855247157641254) (lf 14967070935) (lf 14967070935)) (lf 3473729)) (node (node (lf 12483657899) (lf 7822338316140471222316) (lf 12483657899) (lf 12483657899)) (node (lf 119860593524939) (lf 666609715362562060) (lf 119860593524939) (lf 119860593524939)) (lf 138553767592108) (lf 7895891089861657165840))) (node (node (node (lf 11745239183) (lf 7379517368183718068248) (lf 11745239183) (lf 11745239183)) (node (lf 103915996995733) (lf 88520216346638) (lf 103915996995733) (lf 103915996995733)) (node (lf 134704470319253) (lf 9076563777573532024852) (lf 134704470319253) (lf 134704470319253)) (lf 140204713140411)) (node (node (lf 119307280490633) (lf 6863008536317934354460) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001394393267) (lf 1126007669787672644) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139083) (lf 747687705076613156) (lf 138003542139083) (lf 138003542139083)) (lf 3227927)) (node (node (lf 1318945) (lf 7896107270340352737310) (lf 1318945) (lf 1318945)) (node (lf 516153) (lf 9224110701968642834440) (lf 516153) (lf 516153)) (node (lf 1056857) (lf 945849387216158762) (lf 1056857) (lf 1056857)) (lf 3195219)) (node (node (lf 11879686309) (lf 8043618185729653817398) (lf 11879686309) (lf 11879686309)) (node (lf 13758980293) (lf 9002749775282748817420) (lf 13758980293) (lf 13758980293)) (lf 16443662547) (lf 7600842263873569800208)))) (node (node (node (node (lf 1237135) (lf 6641539518842936737816) (lf 1237135) (lf 1237135)) (node (lf 12819226795) (lf 9150548940839411433544) (lf 12819226795) (lf 12819226795)) (node (lf 14966972559) (lf 1107962482066505740) (lf 14966972559) (lf 14966972559)) (lf 139104933028021)) (node (node (lf 7674638256168252850316) (lf 7600977376260437671960) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65424633258023) (lf 1157540562887917588) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003799) (lf 9224480003735157653524) (lf 65426781003799) (lf 65426781003799)) (lf 16980598973)) (node (node (lf 981886983952629915) (lf 8043735265026314502172) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548349) (lf 630578721601978376) (lf 1548349) (lf 1548349)) (node (lf 6241869901) (lf 945846088681275428) (lf 6241869901) (lf 6241869901)) (lf 3211559)) (node (node (lf 3691372583) (lf 7896017203845363302440) (lf 3691372583) (lf 3691372583)) (node (lf 1450145) (lf 9224254817156718952456) (lf 1450145) (lf 1450145)) (node (lf 1876165) (lf 909834883848290372) (lf 1876165) (lf 1876165)) (lf 3506545))) (node (node (node (lf 110512261177481) (lf 6862945483724127797272) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686381) (lf 725157614727577612) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 675621314945531924) (lf 1728595) (lf 1728595)) (lf 69826975031351)) (node (node (lf 116558702772373) (lf 6641539521041959993372) (lf 116558702772373) (lf 116558702772373)) (node (lf 3825655861) (lf 1157518573728776228) (lf 3825655861) (lf 3825655861)) (node (lf 5973401625) (lf 882787995034877974) (lf 5973401625) (lf 5973401625)) (lf 1056893)) (node (node (lf 103914386186381) (lf 9150341752166807830558) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058205) (lf 5534689829625983565832) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 7748515307749944885286) (lf 16980353229) (lf 16980353229)) (lf 3195187)) (node (node (lf 828759099802173576) (lf 7896107275837910876200) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 114912455598217) (lf 1098953083654569992) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175112365) (lf 1126010965705162826) (lf 16175112365) (lf 16175112365)) (lf 3391869))) (node (node (node (lf 112161729937549) (lf 7379481339386699038744) (lf 112161729937549) (lf 112161729937549)) (node (lf 133053390700723) (lf 141296639983628) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327135043605) (lf 9224110708565712601108) (lf 64327135043605) (lf 64327135043605)) (lf 1153058410315284664)) (node (node (lf 12282224791) (lf 8043537106642709839900) (lf 12282224791) (lf 12282224791)) (node (lf 16711622809) (lf 1107976778603741222) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 9076680874462378754074) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 52228882882575) (lf 7527109338470707314718) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325111) (lf 675614717875765256) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 9224317884044176670758) (lf 14967038159) (lf 14967038159)) (lf 3293509)) (node (node (lf 90671650296583557193433100) (lf 7600959373956556062766) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14631420107) (lf 6051225687487578062860) (lf 14631420107) (lf 14631420107)) (lf 17114456239) (lf 6862891436130552741904))) (node (node (node (lf 13892837519) (lf 7896026202248525037592) (lf 13892837519) (lf 13892837519)) (node (lf 134702322573461) (lf 693635715132768276) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206597) (lf 882786897804951572) (lf 134705007206597) (lf 134705007206597)) (lf 140204578857147)) (node (node (lf 7969822190145161560200) (lf 8043600157037493141532) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015911276715) (lf 135250735710278) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 7453250307880231714852) (lf 122610245066907) (lf 122610245066907)) (lf 3424537)) (node (node (lf 270353) (lf 8043699237328807100446) (lf 270353) (lf 270353)) (node (lf 1056829) (lf 747672311913824264) (lf 1056829) (lf 1056829)) (node (lf 1827033) (lf 1125993373519118378) (lf 1827033) (lf 1827033)) (lf 3342675)) (node (node (lf 11611185293) (lf 9150485880549023481910) (lf 11611185293) (lf 11611185293)) (node (lf 13758980237) (lf 6567788564747913576460) (lf 13758980237) (lf 13758980237)) (lf 16577880243) (lf 8043618164838932889616))))) (node (node (node (node (node (lf 303113) (lf 6198808653873847435288) (lf 303113) (lf 303113)) (node (lf 26941189349391) (lf 8043681238323460374586) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758931085) (lf 765688907164893196) (lf 13758931085) (lf 13758931085)) (lf 2007157)) (node (node (lf 44531361898505) (lf 7600896311467144855576) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859460773) (lf 1157516373631746068) (lf 134702859460773) (lf 134702859460773)) (node (lf 8117540287063797563540) (lf 945837291111759892) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1144052860663316666)) (node (node (lf 50031738740763) (lf 8043618171436002656284) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001528610971) (lf 135250735710312) (lf 138001528610971) (lf 138001528610971)) (node (lf 120410684874907) (lf 801730900605157412) (lf 120410684874907) (lf 120410684874907)) (lf 3244315)) (node (node (lf 1351717) (lf 9150566932148176764958) (lf 1351717) (lf 1351717)) (node (lf 1564861) (lf 7231925392399170682888) (lf 1564861) (lf 1564861)) (node (lf 1810641) (lf 1107983372787433522) (lf 1810641) (lf 1810641)) (lf 3318163))) (node (node (node (lf 1677860873) (lf 7600770210677578252312) (lf 1677860873) (lf 1677860873)) (node (lf 7010555477762724118670) (lf 725157614459142152) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436416017) (lf 6051198666989325418510) (lf 5436416017) (lf 5436416017)) (lf 9298276040563618513076)) (node (node (lf 29139004497941) (lf 9298086838244058185752) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669491) (lf 88520752939030) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748119) (lf 7453223278585886048278) (lf 119311441748119) (lf 119311441748119)) (lf 14093889002893308837950)) (node (node (lf 33537051025429) (lf 9371927859933582409756) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094074925) (lf 5534662808028219293704) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 7231889380094826070054) (lf 6241820701) (lf 6241820701)) (lf 3309867)) (node (node (lf 12282355879) (lf 7822239234749645635624) (lf 12282355879) (lf 12282355879)) (node (lf 117111747322053) (lf 1107960283043250184) (lf 117111747322053) (lf 117111747322053)) (node (lf 974953) (lf 1098989367538040902) (lf 974953) (lf 974953)) (lf 3375481))) (node (node (node (lf 5167521805) (lf 7895963151853741735960) (lf 5167521805) (lf 5167521805)) (node (lf 32439284441139) (lf 693631317086257164) (lf 32439284441139) (lf 32439284441139)) (node (lf 185823505596499) (lf 693635711173345300) (lf 185823505596499) (lf 185823505596499)) (lf 136905775308983)) (node (node (lf 30238650343447) (lf 7600770212876601507868) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 909817295487451172) (lf 3825541145) (lf 3825541145)) (node (lf 14564384981) (lf 9076743922658138800150) (lf 14564384981) (lf 14564384981)) (lf 2105593)) (node (node (lf 8117414157133615939732) (lf 7379481342685233922078) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564735) (lf 666607516339306504) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 909818389160575014) (lf 6376087631) (lf 6376087631)) (lf 3391797)) (node (node (lf 163830319906859) (lf 9150512894450206359592) (lf 163830319906859) (lf 163830319906859)) (node (lf 118761216090248) (lf 6051171644292049518604) (lf 118761216090248) (lf 118761216090248)) (node (lf 16980418733) (lf 1126034055449444456) (lf 16980418733) (lf 16980418733)) (lf 3539325))) (node (node (node (lf 43432789811215) (lf 8043564126041450856472) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593337364) (lf 1098966829160628236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530437) (lf 7453232284685629177876) (lf 119311307530437) (lf 119311307530437)) (lf 69827377979483)) (node (node (lf 84628054252200188107210772) (lf 9297933718055750565916) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 32439015923739) (lf 882803394304573490) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 945840591123136538) (lf 50033349713947) (lf 50033349713947)) (lf 3375377)) (node (node (lf 105014032031887) (lf 8855274911780210950174) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292319) (lf 9002704737087451774984) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 7453367404769078444074) (lf 17114587295) (lf 17114587295)) (lf 3342667)) (node (node (lf 11879686315) (lf 7379517383576880857140) (lf 11879686315) (lf 11879686315)) (node (lf 100344237589254090412032012) (lf 9076491715581447454732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17047339182) (lf 6862900443329807499280)))) (node (node (node (node (lf 565261) (lf 7379400274593406222360) (lf 565261) (lf 565261)) (node (lf 11142112670088899641358) (lf 8043708259921224646714) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 43435743043599) (lf 882782497476739084) (lf 43435743043599) (lf 43435743043599)) (lf 68727329169461)) (node (node (lf 82209907429036952849072136) (lf 7600959361861928157208) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9002857885867424759956) (lf 1157522970701611028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 909808495569223700) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 68727732084829)) (node (node (lf 1270064576834289691) (lf 9371783744745506291740) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 138001260044443) (lf 6051162634893771505672) (lf 138001260044443) (lf 138001260044443)) (node (lf 8191345281055680184474) (lf 9224254832549881741348) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375389)) (node (node (lf 125905692598437) (lf 7600833269868454576168) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105535) (lf 9002812823478508863496) (lf 2105535) (lf 2105535)) (node (lf 1777825) (lf 1125997771565629490) (lf 1777825) (lf 1777825)) (lf 3473761))) (node (node (node (lf 22541666230281) (lf 8855148807692109463576) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703057) (lf 801729253485199368) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 738668411193950222) (lf 16174948559) (lf 16174948559)) (lf 9298276040562678857908)) (node (node (lf 5704491029) (lf 9150548914451132366872) (lf 5704491029) (lf 5704491029)) (node (lf 135801968418983) (lf 738678859909857306) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 6272640665065582018582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204578693311)) (node (node (lf 85835946946058649289785356) (lf 6715371534432717832222) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107757) (lf 6567680476157833232392) (lf 8389107757) (lf 8389107757)) (node (lf 14832853205) (lf 9076563787469136674854) (lf 14832853205) (lf 14832853205)) (lf 3440941)) (node (node (lf 101716168335525) (lf 7600896320263237877800) (lf 101716168335525) (lf 101716168335525)) (node (lf 125358017413317) (lf 9002920909869565952008) (lf 125358017413317) (lf 125358017413317)) (node (lf 974887) (lf 134148204068934) (lf 974887) (lf 974887)) (lf 3506553))) (node (node (node (lf 5167620109) (lf 9371702677753190219800) (lf 5167620109) (lf 5167620109)) (node (lf 168229171806259) (lf 747686058225090572) (lf 168229171806259) (lf 168229171806259)) (node (lf 133055269994707) (lf 6272631656766815633428) (lf 133055269994707) (lf 133055269994707)) (lf 1117028513516011702)) (node (node (lf 1252030385236410391) (lf 8855148809891132719132) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416639129) (lf 141298250874916) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 738675008263716890) (lf 14564368585) (lf 14564368585)) (lf 3285391)) (node (node (lf 17044242358287) (lf 8043591150937750011934) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341883) (lf 9002677715489687502856) (lf 8523341883) (lf 8523341883)) (node (lf 8523604047) (lf 1107976775717666854) (lf 8523604047) (lf 8523604047)) (lf 3375425)) (node (node (lf 102266259734699) (lf 7822320301741961707564) (lf 102266259734699) (lf 102266259734699)) (node (lf 181425459003467) (lf 6272559594774731063308) (lf 181425459003467) (lf 181425459003467)) (lf 138554573095084) (lf 3539327))) (node (node (node (lf 1216014782356914191) (lf 7379508360984463310872) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 101716973740181) (lf 747686058359308302) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330785941) (lf 7231889370199221420052) (lf 121510330785941) (lf 121510330785941)) (lf 1702428837122097210)) (node (node (lf 101715094462613) (lf 8043564128240474112028) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558541550665754) (lf 107762944622660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 6567788577942053109796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490065)) (node (node (lf 8191075032088930599054) (lf 7527172388865490616350) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 738665110377365512) (lf 17114325151) (lf 17114325151)) (node (lf 761945) (lf 1107978974740922410) (lf 761945) (lf 761945)) (lf 3490125)) (node (node (lf 103915460059277) (lf 7896107282434980642868) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027432139) (lf 7231862344203410636812) (lf 14027432139) (lf 14027432139)) (lf 1974449) (lf 8043492064049366286352)))) (node (node (node (node (lf 1171593) (lf 6198817661073102192664) (lf 1171593) (lf 1171593)) (node (lf 105015105904807) (lf 9298140900131284402234) (lf 105015105904807) (lf 105015105904807)) (node (lf 14966972619) (lf 945832893065248780) (lf 14966972619) (lf 14966972619)) (lf 139104664576213)) (node (node (lf 114908697059469) (lf 9150485864056349065240) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508503) (lf 909815645347594260) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232641470487) (lf 9224317874148572020756) (lf 52232641470487) (lf 52232641470487)) (lf 14020102025499227422780)) (node (node (lf 120409073901723) (lf 7822338307344378200092) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150619963546) (lf 630578719320277000) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 1107975676206039076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490077)) (node (node (lf 125356406538405) (lf 7379508369780556333096) (lf 125356406538405) (lf 125356406538405)) (node (lf 1515697) (lf 882780300735184904) (lf 1515697) (lf 1515697)) (node (lf 1990885) (lf 1098986069003124804) (lf 1990885) (lf 1990885)) (lf 3285391))) (node (node (node (lf 13490069641) (lf 6420223625954293252120) (lf 13490069641) (lf 13490069641)) (node (lf 16174686383) (lf 945844441561317384) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 78072305467406) (lf 14027432081) (lf 14027432081)) (lf 69827109511223)) (node (node (lf 117110136316053) (lf 6198817663272125448220) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 88521021653018) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 747680008495218710) (lf 1777753) (lf 1777753)) (lf 9445881521099733975230)) (node (node (lf 86322065875085) (lf 7600815249972386922526) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107357) (lf 7748272096877392019464) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 801732000116785190) (lf 14832804045) (lf 14832804045)) (lf 3359023)) (node (node (lf 6789194545579406164104) (lf 7527172394363048755240) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5839118407) (lf 9002956938666584981512) (lf 5839118407) (lf 5839118407)) (node (lf 66528037642313) (lf 945866979402203210) (lf 66528037642313) (lf 66528037642313)) (lf 3277179))) (node (node (node (lf 112711552966797) (lf 6641611576436974796824) (lf 112711552966797) (lf 112711552966797)) (node (lf 102266796671155) (lf 1157522970164740108) (lf 102266796671155) (lf 102266796671155)) (node (lf 64327135158341) (lf 7453223277486374420500) (lf 64327135158341) (lf 64327135158341)) (lf 113643749955258445950812216)) (node (node (lf 10671562903) (lf 6862945485923151052828) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 91270270205990) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 747682207518474266) (lf 14564270233) (lf 14564270233)) (lf 3449251)) (node (node (lf 52228882915343) (lf 7896026205547059920926) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228243487) (lf 7231799291609604079624) (lf 4228243487) (lf 4228243487)) (node (lf 14967070927) (lf 945847188192903206) (lf 14967070927) (lf 14967070927)) (lf 3506497)) (node (node (lf 12483674283) (lf 7379508373079091216430) (lf 12483674283) (lf 12483674283)) (node (lf 119860593524939) (lf 666609717644263436) (lf 119860593524939) (lf 119860593524939)) (lf 17114734799) (lf 5829873768000938803216))) (node (node (node (lf 13892722831) (lf 7527091320773662916632) (lf 13892722831) (lf 13892722831)) (node (lf 134702859460787) (lf 1098966829294845966) (lf 134702859460787) (lf 134702859460787)) (node (lf 134704738771141) (lf 801722102230433812) (lf 134704738771141) (lf 134704738771141)) (lf 139105067229371)) (node (node (lf 6789122479188201341064) (lf 7379517370382741323804) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916399583387) (lf 111061479538758) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733373595) (lf 9076545771971115532324) (lf 121510733373595) (lf 121510733373595)) (lf 3277079)) (node (node (lf 270367) (lf 8043681222930297585694) (lf 270367) (lf 270367)) (node (lf 516145) (lf 6567788562548890320904) (lf 516145) (lf 516145)) (node (lf 1056849) (lf 9224317886243199926314) (lf 1056849) (lf 1056849)) (lf 3227987)) (node (node (lf 11879686285) (lf 7822320307239519846454) (lf 11879686285) (lf 11879686285)) (node (lf 112713566560397) (lf 9076536751577721241612) (lf 112713566560397) (lf 112713566560397)) (lf 16443662515) (lf 7895990169053459496976)))) (node (node (node (node (lf 1368207) (lf 6715326495137909162008) (lf 1368207) (lf 1368207)) (node (lf 11745452175) (lf 9372062992111659581512) (lf 11745452175) (lf 11745452175)) (node (lf 999913480378728590) (lf 1125976880844423180) (lf 999913480378728590) (lf 999913480378728590)) (lf 136905641205941)) (node (node (lf 7674638256168252850312) (lf 7822347312344609701912) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424633258007) (lf 88520618999828) (lf 65424633258007) (lf 65424633258007)) (node (lf 52232641372183) (lf 6125057705276382412822) (lf 52232641372183) (lf 52232641372183)) (lf 9445872513900345000124)) (node (node (lf 119859250954395) (lf 8043744272225569259548) (lf 119859250954395) (lf 119859250954395)) (node (lf 4094124085) (lf 9002641686692668473352) (lf 4094124085) (lf 4094124085)) (node (lf 8389369947) (lf 9224317882944665042980) (lf 8389369947) (lf 8389369947)) (lf 3260711)) (node (node (lf 1324087980348211239) (lf 8043591156435308150824) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 9445588753034933305504) (lf 909801896486158344) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1876133) (lf 945863680867319876) (lf 1876133) (lf 1876133)) (lf 3539313))) (node (node (node (lf 110512261243017) (lf 7379454317788934766616) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653521) (lf 725160913262510092) (lf 11879653521) (lf 11879653521)) (node (lf 50033618231379) (lf 6051225691885624573972) (lf 50033618231379) (lf 50033618231379)) (lf 140204444672243)) (node (node (lf 116560313385109) (lf 6715326497336932417564) (lf 116560313385109) (lf 116560313385109)) (node (lf 3825655833) (lf 882795697723179044) (lf 3825655833) (lf 3825655833)) (node (lf 8120901717) (lf 882787997316579350) (lf 8120901717) (lf 8120901717)) (lf 1056889)) (node (node (lf 121506572230797) (lf 6862963501421172195358) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091061) (lf 6051198663690790535176) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 882796793409601574) (lf 14832738461) (lf 14832738461)) (lf 3227955)) (node (node (lf 828759099802157192) (lf 8043681228427855724584) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 118761216090308) (lf 1107960283043528712) (lf 118761216090308) (lf 118761216090308)) (node (lf 16980517069) (lf 9224480033421971603530) (lf 16980517069) (lf 16980517069)) (lf 3416479))) (node (node (node (lf 112161730035853) (lf 7527055291976643887128) (lf 112161730035853) (lf 112161730035853)) (node (lf 1482805) (lf 945844441829752844) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 6272640663966070390804) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445854497302812229816)) (node (node (lf 14429708439) (lf 6862963500321660567580) (lf 14429708439) (lf 14429708439)) (node (lf 1531963) (lf 882798996258062378) (lf 1531963) (lf 1531963)) (node (lf 51133398278171) (lf 909811792090808346) (lf 51133398278171) (lf 51133398278171)) (lf 3383707)) (node (node (lf 86441664369572614550765582) (lf 7600896314765679738910) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325103) (lf 9002686722688942260232) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 1098969576328986662) (lf 17114587351) (lf 17114587351)) (lf 3195211)) (node (node (lf 11068316686594672508940) (lf 7822320302841473335342) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1679437) (lf 6125012663782550487052) (lf 1679437) (lf 1679437)) (lf 17047617742) (lf 7822122127965194256400))) (node (node (node (lf 13892968591) (lf 8043600154838469885976) (lf 13892968591) (lf 13892968591)) (node (lf 101716973625493) (lf 1157509776561881108) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 9002893894868871446548) (lf 121510330671253) (lf 121510330671253)) (lf 140204578660539)) (node (node (lf 1269787) (lf 7379535384781250838556) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 111061479784522) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003676356811) (lf 7748398213060121411620) (lf 138003676356811) (lf 138003676356811)) (lf 3473689)) (node (node (lf 1319071) (lf 8043708244528061857822) (lf 1319071) (lf 1319071)) (node (lf 466993) (lf 9076545756577952743432) (lf 466993) (lf 466993)) (node (lf 1827025) (lf 882803388197666866) (lf 1827025) (lf 1827025)) (lf 3391829)) (node (node (lf 12684992653) (lf 9371846809433940754486) (lf 12684992653) (lf 12684992653)) (node (lf 14027432133) (lf 7231871351402665394188) (lf 14027432133) (lf 14027432133)) (lf 16846315731) (lf 7600959357463881646096))))) (node (node (node (node (node (lf 565257) (lf 6420169582758764707864) (lf 565257) (lf 565257)) (node (lf 25841409253391) (lf 9150485882748046737466) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738445) (lf 9076563773175485513740) (lf 14832738445) (lf 14832738445)) (lf 68727597867093)) (node (node (lf 26939175837705) (lf 7896044216647034552344) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322458773) (lf 765700457271476244) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 81370840350740) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1135045111048782010)) (node (node (lf 1270046982769180699) (lf 8855274910680699322396) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 102816351084699) (lf 5239505895649074839560) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407855771) (lf 882795691616272420) (lf 138003407855771) (lf 138003407855771)) (lf 3277083)) (node (node (lf 3557138469) (lf 9298140884738121613342) (lf 3557138469) (lf 3557138469)) (node (lf 1564857) (lf 801715505160667144) (lf 1564857) (lf 1564857)) (node (lf 1810593) (lf 909824988243640370) (lf 1810593) (lf 1810593)) (lf 3375457))) (node (node (node (lf 2751602697) (lf 7822131139562495524888) (lf 2751602697) (lf 2751602697)) (node (lf 3288719377) (lf 725160912994074632) (lf 3288719377) (lf 3288719377)) (node (lf 7583965201) (lf 666610814874189838) (lf 7583965201) (lf 7583965201)) (lf 9298276040563618382004)) (node (node (lf 46731190542357) (lf 9371873814539030609944) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 88520753217558) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068499) (lf 9002749780780306956310) (lf 135804653068499) (lf 135804653068499)) (lf 17114816759)) (node (node (lf 51129237069845) (lf 6346436652957855711262) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094074909) (lf 5682236760618164142088) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 765703200816054310) (lf 8389369933) (lf 8389369933)) (lf 3326251)) (node (node (lf 100067236446375) (lf 7896026211044618059816) (lf 100067236446375) (lf 100067236446375)) (node (lf 125907840344261) (lf 1125974681821167624) (lf 125907840344261) (lf 125907840344261)) (node (lf 860231) (lf 1107996566926999622) (lf 860231) (lf 860231)) (lf 3408249))) (node (node (node (lf 24740957921293) (lf 8043537104443686584344) (lf 24740957921293) (lf 24740957921293)) (node (lf 1378133375436881971) (lf 1157509776025010188) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 120410953392339) (lf 7453178241490100633620) (lf 120410953392339) (lf 120410953392339)) (lf 140204310192311)) (node (node (lf 47830836387863) (lf 7822131141761518780444) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639513) (lf 909817293339967524) (lf 8120639513) (lf 8120639513)) (node (lf 14564384969) (lf 1107967979624923158) (lf 14564384969) (lf 14564384969)) (lf 2105585)) (node (node (lf 8117414157133615939724) (lf 8043564129339985739806) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341815) (lf 7453151213295266594824) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 945847186716409894) (lf 8523604059) (lf 8523604059)) (lf 3424565)) (node (node (lf 163831125213227) (lf 9372062974519473537064) (lf 163831125213227) (lf 163831125213227)) (node (lf 972891882211803272) (lf 5682263784414951669772) (lf 972891882211803272) (lf 972891882211803272)) (lf 15369609389) (lf 3359103))) (node (node (node (lf 43433863553039) (lf 9150368770466037219352) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025196665124454420) (lf 1107974028415385612) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704738771155) (lf 7748380189865518874644) (lf 134704738771155) (lf 134704738771155)) (lf 69827377979451)) (node (node (lf 84628054252200188107210760) (lf 6862972507520915324956) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67623924949035) (lf 97867339972658) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626072694811) (lf 1107970178648178714) (lf 67626072694811) (lf 67626072694811)) (lf 3408145)) (node (node (lf 122606218076303) (lf 9150422816960100646942) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325175) (lf 6125057697579801018376) (lf 17114325175) (lf 17114325175)) (node (lf 778333) (lf 882798992432857130) (lf 778333) (lf 778333)) (lf 3375437)) (node (node (lf 103915460059301) (lf 7822257255745224917044) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249052440094493458444) (lf 6125057699778824273932) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1657395039200477232) (lf 7379409277394614468624)))) (node (node (node (node (lf 303125) (lf 7600761203478323494936) (lf 303125) (lf 303125)) (node (lf 97318524510375) (lf 8043735281518988918842) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232104534031) (lf 882782499758440460) (lf 52232104534031) (lf 52232104534031)) (lf 1675405039931916340)) (node (node (lf 82209907429036952849055752) (lf 7822320290746845429784) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9002857885867424645268) (lf 882794047583322132) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 9076707892761608142868) (lf 1761367) (lf 1761367)) (lf 14020102025499227619420)) (node (node (lf 102815008792731) (lf 8043681221830785957916) (lf 102815008792731) (lf 102815008792731)) (node (lf 7010609527555859234970) (lf 6124949611188743929864) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675162) (lf 909817289648947236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391773)) (node (node (lf 125906229469349) (lf 7379481348182792060968) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548473) (lf 882780298453483528) (lf 1548473) (lf 1548473)) (node (lf 2105553) (lf 909834881834991684) (lf 2105553) (lf 2105553)) (lf 3490145))) (node (node (node (lf 40133852274697) (lf 9150296712871999160344) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702701) (lf 882794046778015752) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 747675608167006222) (lf 14027448465) (lf 14027448465)) (lf 2023543)) (node (node (lf 46732801187861) (lf 9371909843336049639448) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 1157515274522755098) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270019068054) (lf 7231871356900223533078) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 17114783967)) (node (node (lf 85837127537679366701088780) (lf 6862945487022662680606) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107741) (lf 7231763262812585050120) (lf 8389107741) (lf 8389107741)) (node (lf 14832853197) (lf 9224137740059081523238) (lf 14832853197) (lf 14832853197)) (lf 3457325)) (node (node (lf 92919941079177) (lf 7822257249148155150376) (lf 92919941079177) (lf 92919941079177)) (node (lf 125358554284229) (lf 9076707886164538376200) (lf 125358554284229) (lf 125358554284229)) (node (lf 581671) (lf 135247849914438) (lf 581671) (lf 581671)) (lf 3187075))) (node (node (node (lf 5167751181) (lf 6420241640352802766872) (lf 5167751181) (lf 5167751181)) (node (lf 102816619602099) (lf 765700456734605324) (lf 102816619602099) (lf 102816619602099)) (node (lf 133055538430163) (lf 6567779561946705330196) (lf 133055538430163) (lf 133055538430163)) (lf 1144050661371592886)) (node (node (lf 1252047977422454807) (lf 9150296715071022415900) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16711622839) (lf 765703206922960934) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 9076536759274302636058) (lf 16711885013) (lf 16711885013)) (lf 3318163)) (node (node (lf 34636696870935) (lf 6863008537417445982238) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309039) (lf 9076464691784659927048) (lf 4228309039) (lf 4228309039)) (node (lf 6375989279) (lf 1125991174495584294) (lf 6375989279) (lf 6375989279)) (lf 3408193)) (node (node (lf 102266259734699) (lf 7896107278036934131756) (lf 102266259734699) (lf 102266259734699)) (node (lf 181425459019851) (lf 6567707499954620760076) (lf 181425459019851) (lf 181425459019851)) (lf 131956697825452) (lf 5829855753602429288464))) (node (node (node (lf 1216014783430770703) (lf 7600869289869380583448) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 134702591025331) (lf 801729253887852558) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470319301) (lf 765693305211404308) (lf 134704470319301) (lf 134704470319301)) (lf 1702429936633724986)) (node (node (lf 119307280507029) (lf 6862999529118679597084) (lf 119307280507029) (lf 119307280507029)) (node (lf 103916399648939) (lf 141300398080068) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733439179) (lf 7231871364596804927524) (lf 121510733439179) (lf 121510733439179)) (lf 3522833)) (node (node (lf 8191210140627843104918) (lf 7600959365160463040542) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9371806279240076607646) (lf 7453223270889304653832) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 761937) (lf 909820590197129258) (lf 761937) (lf 761937)) (lf 3539277)) (node (node (lf 11611234445) (lf 8043681235024925491252) (lf 11611234445) (lf 11611234445)) (node (lf 114912724082829) (lf 738667309400621068) (lf 114912724082829) (lf 114912724082829)) (lf 16577896691) (lf 7822194185559232315408)))) (node (node (node (node (lf 1237129) (lf 6346391613663047041048) (lf 1237129) (lf 1237129)) (node (lf 96218744414351) (lf 9371927876426256826426) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439694991) (lf 76972793839628) (lf 122609439694991) (lf 122609439694991)) (lf 134706483601589)) (node (node (lf 97316510998665) (lf 9298059816646293913624) (lf 97316510998665) (lf 97316510998665)) (node (lf 34638307680279) (lf 1157536164841340948) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426781003847) (lf 1107966880113295380) (lf 65426781003847) (lf 65426781003847)) (lf 14020102025498824769596)) (node (node (lf 102265185861787) (lf 8043699236229295472668) (lf 102265185861787) (lf 102265185861787)) (node (lf 9224218816401005428890) (lf 7453115184498247565320) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810525) (lf 1125990074983956516) (lf 1810525) (lf 1810525)) (lf 3490079)) (node (node (lf 125356406571173) (lf 7600869298665473605672) (lf 125356406571173) (lf 125356406571173)) (node (lf 1515681) (lf 9002893888271801679880) (lf 1515681) (lf 1515681)) (node (lf 1982692) (lf 1107993268392083524) (lf 1982692) (lf 1982692)) (lf 3457393))) (node (node (node (lf 11342651529) (lf 6641584554839210524696) (lf 11342651529) (lf 11342651529)) (node (lf 11879686313) (lf 88519813693448) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 1107963581578133518) (lf 14027399313) (lf 14027399313)) (lf 8121147447)) (node (node (lf 117110136348821) (lf 6346391615862070296604) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 747687708901818404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401685) (lf 9076545764274534137878) (lf 5973401685) (lf 5973401685)) (lf 2105473)) (node (node (lf 103914386186389) (lf 7822176178857304195102) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980091067) (lf 639585920856735752) (lf 16980091067) (lf 16980091067)) (node (lf 16980353237) (lf 9076599816266155704358) (lf 16980353237) (lf 16980353237)) (lf 3457327)) (node (node (lf 828759099802173604) (lf 7600959370658021179432) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 57729259987013) (lf 9076743914961557405704) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980517093) (lf 9224317903835385970762) (lf 16980517093) (lf 16980517093)) (lf 3309947))) (node (node (node (lf 94568470151309) (lf 6715398552731947221016) (lf 94568470151309) (lf 94568470151309)) (node (lf 133053122248883) (lf 882794047046451212) (lf 133053122248883) (lf 133053122248883)) (node (lf 46734814781461) (lf 738671709728833556) (lf 46734814781461) (lf 46734814781461)) (lf 113643749955258445145505848)) (node (node (lf 12282175639) (lf 7379454319987958022172) (lf 12282175639) (lf 12282175639)) (node (lf 12416524441) (lf 909818394999078950) (lf 12416524441) (lf 12416524441)) (node (lf 16711884953) (lf 882790194058133530) (lf 16711884953) (lf 16711884953)) (lf 3482023)) (node (node (lf 52231030431771) (lf 8043600158137004769310) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341871) (lf 675614715594063880) (lf 8523341871) (lf 8523341871)) (node (lf 17114587355) (lf 9002956955159259398182) (lf 17114587355) (lf 17114587355)) (lf 3522881)) (node (node (lf 1417261) (lf 8043618181331607306286) (lf 1417261) (lf 1417261)) (node (lf 13826097355) (lf 9076464693983683182604) (lf 13826097355) (lf 13826097355)) (lf 17114734767) (lf 6420169578360718196752))) (node (node (node (lf 96217938927759) (lf 7600878297068635340824) (lf 96217938927759) (lf 96217938927759)) (node (lf 99517816152213) (lf 1107974028549603342) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307415701) (lf 801722104512135188) (lf 119311307415701) (lf 119311307415701)) (lf 139105067032763)) (node (node (lf 7969714099905612644488) (lf 7527091322972686172188) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001394393259) (lf 115459526115398) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139035) (lf 7231889378995314442276) (lf 138003542139035) (lf 138003542139035)) (lf 3375385)) (node (node (lf 270365) (lf 9150485867354883948574) (lf 270365) (lf 270365)) (node (lf 499769) (lf 7231871349203642138632) (lf 499769) (lf 499769)) (node (lf 106390194915959185433296928) (lf 1098971775352242218) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3277139)) (node (node (lf 103915460010125) (lf 7896107283534492270646) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832738507) (lf 9224110704167666089996) (lf 14832738507) (lf 14832738507)) (lf 16846348531) (lf 7527091316375616405520)))) (node (node (node (node (lf 1368215) (lf 6862900447727854010392) (lf 1368215) (lf 1368215)) (node (lf 12819226791) (lf 88520082333708) (lf 12819226791) (lf 12819226791)) (node (lf 5436465229) (lf 9002956940865608237068) (lf 5436465229) (lf 5436465229)) (lf 136905641074869)) (node (node (lf 7674638256168252833928) (lf 7896134288639582126104) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 1107974028952256532) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317907479) (lf 6272631657866327261206) (lf 65427317907479) (lf 65427317907479)) (lf 2089087)) (node (node (lf 119859250970779) (lf 8855419025868775440412) (lf 119859250970779) (lf 119859250970779)) (node (lf 4094124077) (lf 9076428662987640897544) (lf 4094124077) (lf 4094124077)) (node (lf 6241869853) (lf 1107975676206317604) (lf 6241869853) (lf 6241869853)) (lf 3195179)) (node (node (lf 100617059377319) (lf 9371756729744811786280) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 945830694041993224) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 1107993268392362052) (lf 16443547845) (lf 16443547845)) (lf 3178869))) (node (node (node (lf 900812294652559497) (lf 7527028270378879615000) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686377) (lf 666609719321985036) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157846528083) (lf 6125012668180596998164) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 136905775538359)) (node (node (lf 116560313417877) (lf 6862900449926877265948) (lf 116560313417877) (lf 116560313417877)) (node (lf 8120639543) (lf 1157532867380150308) (lf 8120639543) (lf 8120639543)) (node (lf 5973385241) (lf 82470351978518) (lf 5973385241) (lf 5973385241)) (lf 1056881)) (node (node (lf 103914386137229) (lf 7379472335485979164702) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 6124985639985762959368) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 9002893904764476096550) (lf 16980353181) (lf 16980353181)) (lf 3277107)) (node (node (lf 1400875) (lf 9150485872852442087464) (lf 1400875) (lf 1400875)) (node (lf 972891882211803272) (lf 1125974681821446152) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16980517037) (lf 1098993765584797778) (lf 16980517037) (lf 16980517037)) (lf 3441021))) (node (node (node (lf 918828892453732493) (lf 7600842268271616311320) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 64324987412517) (lf 1157540562351046668) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 6567788569145960087572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153058410315055288)) (node (node (lf 963870386419859607) (lf 7379472334386467536924) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 67624059232283) (lf 93469293461546) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626206978075) (lf 84669375234074) (lf 67626206978075) (lf 67626206978075)) (lf 3211535)) (node (node (lf 87421577519247) (lf 7822257243650597011486) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325087) (lf 693629114103578632) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 1107976775717945382) (lf 14967038111) (lf 14967038111)) (lf 3244363)) (node (node (lf 11068316686594672459788) (lf 7896107279136445759534) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 44535388921925) (lf 6567734521552385032204) (lf 44535388921925) (lf 44535388921925)) (lf 17047617710) (lf 8043483056850111528976))) (node (node (node (lf 927837191354318991) (lf 9150404799263056248856) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702591025317) (lf 738678859507204116) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206549) (lf 9076680871163843870740) (lf 134705007206549) (lf 134705007206549)) (lf 138005018534075)) (node (node (lf 32437673631771) (lf 7527109337371195686940) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528610995) (lf 1126010968322555978) (lf 138001528610995) (lf 138001528610995)) (node (lf 122610245001371) (lf 9224137738959569895460) (lf 122610245001371) (lf 122610245001371)) (lf 3490073)) (node (node (lf 1319069) (lf 8043735266125826129950) (lf 1319069) (lf 1319069)) (node (lf 1056825) (lf 7231889363602151653384) (lf 1056825) (lf 1056825)) (node (lf 2105567) (lf 882803390479368242) (lf 2105567) (lf 2105567)) (lf 3424597)) (node (node (lf 6936768500368374268044) (lf 7896134305132256542774) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 747674508655378444) (lf 114912724033677) (lf 114912724033677)) (lf 16846315699) (lf 7822338300747308433424))))))
set_option maxRecDepth 524288 in
private def p25823 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc00380051ab636dc6284d5b9a3a03e4090814d018600a401280270102008c02b80fd00c2356c1c28dab1ae202e26d5c6df09a202fc6b8c28b1acb16642cb4d5b992a354c40a82370379354e0c086df0b16134426a80bf1262350e19c82370739317664a8ab90666317268ec121010234260fd805699ff16740cb4cfd82661c4438a86d50db21dfc3e184630d2612f4418861b105d33ae0c080f499370e2c030816d06d215ec2ac85630dbe219403388a0992b05f40b54c91899a32062188c65874a0f1a62fc38b00c205b41af83690af6158c36f8859910a019c42c4ab9861e2ae40b58c5d903e31b44ac4add925e0b5c40f4ad198be0b9462e4a8d950e0b945458a8d07392b1e38a83830db21d5255dc21f0d56179255cc17d0302207a542ca83150a0e7254dc6ab0bbd1c7e5678ad107391c1e35586828d9b09f40d681948d4b02e454d80be892b2514636881881f3048404080f903de015a07cc4950242053406180250006001401180f90b2a17ec2ff86010e0e1a9469086cd1a391c1e64d8c950d9b126c06784451bb61bc2352c277017202fc0ca84eb85ae2a6a0e1c7950e4503e624a87a102420534012806101f22b1c56e80fd018600940138081000a070c14880cd0de21b24381871f0eba043416e82590d4a0b240eb8339038a33ac55c8abb055205ac275839c838703f4013808104b6095c16e8d71021a1c1c36687230ec21a9419882dd000600140eb84eb038633fc6268ab915760bfc136839c958f03e424a87a1024205340128061158e2b760338e06958f030c012808100062b1c14880cd0de21b24381871f0eba043416e8259059209c413b86a503ae07c40e28c5d05522a1a563c0fd004e0204001825b04ae0b746b8827704d6043438386cd0e461d8456386a58d4a017a563c33105ba075c0f8818b038624a41ae8a8689d708bc11b892881f303e40908081000e0014684805881f312543d08121029a018407e80c30052009401380810006001c011805700b207dc0f880f9158e0a4406686f10d921c0c08682dd04b20b2413b8a9118c22a3c6d544958f4204840618003000a008c24a84e509d616542ff86011a3a32546ad8277032a02e405f81ad1537134436f44eb892a139427580670206136c3d08121029a03f40308a9a951309dc05c4a87950e2a241ce4a9b818602040018007000a008c02b805903ae0f7454d8aff19fa2b7257fc3cb15e737240e34a9b810201641ee805701860094013800300462a6c14880cd1c021bc254dc25b04ae35c454d449589d608043d08121018602040018007000a008c63285ff00b2125468c83f51a1912562ff8af30b2a12541288d6495e7354c1fa8d42892b2bfc1fa8d4319022bcc24a4aff9aa6324457f8495834e09dc0d680b9092a02fa6dbc59b0b2d31960908081000e001402c8c651a1310141fd8d0898cb0484040805703ae016408187a1029a03f40618029004a009c0308003000e001401181f703e203e414880cd0de21b2438f8ac7038e2b72563c3f5158e0b2413b8c65152e2a546d5c2a907392b1e2d183f504b206546d581a3059602e405f8ad7092903e612d8257158e35c413b818b04d60fd44988815151e03e26d5c3f50b4631946488a97152a065417f81ad073935d60d5839c98db060407cc4d501f12a6e1358a9b0316113c2288815098a1b7e0c080f889d7147c08187a1024205340618025010a05ec0408003000a015c02c81d718da070c38f86c90dbe1bc403780cf019a0a4424785450816136c1ed84eb09ca10346ba85ff0c0236aa6bac45104b6095c6888a9b866607c413b826b192a2a6454d8d7489d713ac56385fb0bfe18046de849b1b6d2b1e12d8df904ad13ae56384eb1a1d37e619981f104ee09ac6488a97152a35d617f839c98db000c003800500462b741fa8c6c9ae305f41af816a98db000c003800518d935a603783cb0dbe1ec43ae4d6583460652636c4db1aca139463685ff0c0235d2636c5970b4633f256ecadd1a4a35a467b8c6d0bfe09dc12b80bf01720a8c24a4d659ae233ec6b285ff1bf138462218e0f879a38363af87748f6f1e143db4e0b819a1bc4364873b049938262fb8df89c0f0f3c6f5875d05ba1b2412d86f105220332702c5950bf6299c5eb8bf504ee02fc05c819509a20b5c07c4e03865e37c224ac4d101f1124624a84910aed33f667e8ded18993806364875d079537fe2ff85969bfb0fd46834dfb861207526fcc5a30b2d37de35386509beb1e6438946a587ba0f322a6c6b90a9a1a926f9c6b90d4937c635d852b070604cc3a78def8f7a1c3a6f6c471089d37ae08687070d9a37a63b083ce8f671e8c3d944eb8932124c27585770f061f243c34de783d2015a3d0c0c300c21e826f2c5a10b2d1e860cc802300411de62fd85968d9f17ec12b461188861de430886cf0f41378e12a825b0bf617fc690827719351c7614381968ae31d143a386d30daa1d3c38883830ae204ca37ac19d019a1c743ca86f48e4f081c0e446d18da21c9a6f0c3cf1b9207226efc7b10dbd37762fe85969bb71ec43b9475f8f461d7a6eac6c70d8637526ecc3f5076137461258dd10885375e3c287788eef1e543bb4dd587e6172a6e9c445049a37463bc87850e811c663d787189b9f097c1254dcd88e202fa6e5c7950e7d37263928dc78f0a1d8a390c7a30e41) (q (ReplayFast.packedGroup 6 0x1e8607c87a1029a030c0148025004e020c042817b010201840018007000200140118ad114a220544108abf149629045e88bc9147e28f45e585a3035629541ce8bcd1036062c40b832b17f2209c2928be8979b0d141938bcd104e1494099870f0da61d3c1c182bb0586207441782af09a6197a5e6c327068a13341d288230a5204cc38786d30e9e0e0c15d82c3103a20bc157865e94ab29540cb827106622f3c174881e94ab0ccc0f3881f05d62f32525c8210006001c00080231496198c09080bb099a29541e14a4b8006001c000800500462f64525827306620a0c40f82e917d5292e703881710420484525827701762fe45f64bf788861e8e08687750e0b1e8c3824abf804600940618ad1029a00a40028001000e000c040817b010a009c07c8a51157e008c0128027102a0e2468e81bc94ab0e341c2847d0902295434e832f10612f6609080b8957f008c0128ad1005220840138815024202040018007000a2f645fb8abf18a2317c62e4abf82422afc62fc33900ad2afe0908abf046e015a55fc121157e317c05d4abf957e2af41ce4c5f824231361d2805897ef205409083a897b3009401388150102000c003800517ee02e46288c5d00ae07b41998bd91899317653f8a81073a08dc202805e97ef379c02b823703ee02e433180fd150e0c545ecc2eb103d294609080c3030203d436f84d109aa317c05f8931071229440de83a98316015a07cc7a1029a03f40618029004a009c041817b00c2000c0038001000a008c07c83a9070e32540908bd9102a0b4405c8bc9035a2f2a5ecc397072a0e3c09080c305a60b5c1668dbd125e24c449584d5064e03dc05f8bd90322249c5f683a517ee24ca5eccbfb03fe2f645f34bfb8b3a06525ecc1cb034d29561d288230a5204cc38986d70ed60fa21d4c023000a0004003800302f602140418027004a00a43d080f901862b441d4838502420534528882114aa205c70a832b17b22fec5e48a3f051a181462e88270a4a33f262ecbd10b46324431185d297f7048405d84cd102e0f0c5fcc32b074a208c5fbc52917d304cc38986d70e5e077a5eccbe904ee2f6417f8bca97d32fdc17f8be694ab009401180c315a2053401380050002001c001817b010a00a407c80830f420ea45288815024229540c58bc917da2fdc5f380bb05fe12046fc4a55804600940618ad1029a00140008007000605ec0428027005203e404187a10752294409080b910362f645e88bc91796168c17f8a55042a0c0c0ea4a55979e053407e8bcd05ca207c64d859685ff0bfc15485ff04b529461c58121018603d436f84b509a2135426b84cb017e24c44b9897112ee149435e8a51127e0cac7004a5183162fb41d785c707550ea60a680610751292e1958821149606fc0ed872f0dae1c4c09985250a5214ac413882310620e943618bed14ae35d45fe43a98242030c62f88151042317440b832b1c2a0ea45288a4117922f3c51e8bcb03560e74198833d103e20c4172852b03b604cc6fa872e94a30cac41081210176133452881bf03b61cbc36b8713026614a4640882294a3292c198828317d2207a525c0fd1572292c5288a55073a06ac5f4cbe905ca2faa52aca5305ca293a528cbf905ca2fea525ca5505ca29421d4ce15075229045e48a3d179609c46ba43a9817609dc1398a4b14922fb41ce83a5075208fc2e74e1581722f445e48e138b46065a62ec23718ba381c05c8a41179228f40f3839c9c0f08dc19c818b149629241ce4c5d846e03f470980b91c0e2f345e782e518b9384e11b8339031607fa703c0b917b2290451e85ff073a0ccc12c4c5f8242030c36f8c5f096a134426a84d7099624fc4b9897112ee0cac29286bd1c0304cc38787110da61b543c4877f092211726d5c3271b5537c62028c509ab70e942414d5383021b7c2c5839c951b1eac3a340f981f204840a680fd018600a40128027010201840018007000a008c546805700b207a46a98387192a356c40a882105a20b2c05c881d189e316c628829d074e31646e4c5f70b2d356e1cb812105a60b5c49884d5086203dc63280be9aa70484040805703d2078c5688d53037a20526a9c12100ae07a40f186df09aa06f44984c5f8302354c07a4ad181fa01840be8c5f02d52a3607c814d01fa030c0128027010605ec03080030002001454682b9070e0e3c64a830f15ba0c846de881505a20b2c40d8dab10392a366ad80f90f4204840a680fd018600a40128027010605ec04080610006001c000800500462a341c58dc918be20544108e011be22b4402b4df1870a03f46278c4d05120b9440d8c9b103d2b4609080fd0316206c64d881f02062b4441580590b2a10c429781a303420f041e2836f074a37642bd86790a21326e1938385068a0c5c1ad8675103a20c415d8df098bf03f462f8103193537262ca812101ea1b7c2bd84d109aa05b405f8931075e015c0c58df90be23432546c12101fa030c64a8dc9102a2084700805701fa317411b8a8d03ee313c1728c4c9c0302ec05c8617099a37e4640805e9bf3062c6edc33905153726090818101ea354c02b4d5b81f204840a680fd01860094013808302f601840018001000a34746ad8387071e32541878add1b7a205416882cb0172206c40e8245189d36f619082b905a60b5c166892b125a36ae12283471ae315c41314d5b9a3a) (ReplayFast.packedGroup 6 0x30c030837b18be209401081990342125428b81c103b61ca436e87350415145e1c2880301fa05fc29e81470006001c011881f020e0d8438188330d921ae437880cf0a96145c64dc431083a0fd41e04c5f8712019c24a8461834206ea1bdc023000a0004003800302f602140418027004a00a407e814d01f223040b588030212118c1c2817f0a7a051c40a8389105a205c05b88271042030c030837b063e207c083836106ba1c0c41984950d92019c3788825019e152c23085178aaa20ac28c843c88c310c41fd841c87cb05fc29e8055028d04262318385029a009401180050002001c001817b010a020c013802901fa03e4460816b100605fc40d8109028a145c29985390a7a14fc41583e5104d042601180050002001c001817b010a020c0138025005203f40a680f9118205ac231881b071220540848460896f2f34411446199fe06f2084c463070a05340128023000a0004003800302f602140418027005203f407c88c102d6200c0bf8c5f104e04240a385170a6614f429f882b07cb208c4188c9b0d76183467e86690d261efc3e086d50dae1dfc3b5846109ca0f92084c14d004a05ac01180050002001c001817b010a020c013802901fa03e44608c5f104e2084061846319021254033882508560e34401817f028201544118521193633f416e8d1d10660dbc35c8291019a1bc436487030212151c21e8829098e156c2c9443d896e10f42bb845d0f121df63de877c9a3b10ac1c6834506ce158440e85930ae2134c35e882e99fb0d1440f810706b60d84381881d10661b2415d86b90de20e0c0678755096e152c3c7c6d90f1e15da640c35d1902207a64dc52108c60d140b58023000a0004003800302f602140418027004a00a407e814d01f22304061837b063a207c083835b06c20d74381881d1066125436480670de2033c25b854b0c7615dc3c387890dba1b4c3e387690d420f942748dea98bf118c1c6814d004a008c0028001000e000c0bd80850106009c01480fd01f223040b5880302fe208440a80c300c214e42668c5f05ba320424a8067104a10ac0108593034615841b74c81868a0d8c1b5881d106631f635c857098bf008c0028001000e000c0bd80850106009c012802901fa053407c88c102d6208426684630186207c1ae849518bb019c41286b788560f12231c14d004a008c0028001000e000c0bd80850106009c01480fd01f223040b5880302fe205435b833b08c6051429e853f18be208c41888170ce70cb462e4463829a009401180050002001c001817b010a020c013802901fa03e4460816b10061adc19d817f104220540618061016e209c62f881708c60e74118849500ce20943398bcd104614f455c8146979b14845e64ab988560f041e283f50e5b15ec20e46738046009401480c3004e2054401833b02fe0e74118823f18be205c07e831f065a207c418853f0e5a09ec34e86730bbd1cb60e88ab888c71b0c3628831105e148c1968607097a118c0ef877f0f561cb262fc237105b062c0de46b7804600140008007000605ec0428083004e009401480fd029a03e4460816b10422054401881b0d6e20b4640831b07220cfc1a188171062317462f88230a7a326c413860d037a065c2d185a118f9326e1d28c51091a16840cb4c8182fe05141ce853d0a7e08dc4118831102e0ca462e482d829a009401180050002001c001817b010a020c013802901fa03e4460816b1036208440a8803105a0c6c1c8833f0686205c4188c5d104610c462f83c7074e065c0de4c5f896a131c26984cd105220bc41382c30c16148c24f4c5d8a4e2f360ef83e90e621db63c8876c905b05ec0418025029a03e401180050002001c0018085004e00a407e88c102d6206c35b880302fe208440a80c3073a08dc11f8231102e20b424a83250d7e019c4128c5d179a051c28b85390a7e209c418860d03be1a5c39787990f812f360bf81411799317635f8325000200142a085550ac2156c415883310520d5c5f580cd0de21b243818107038219ac0ed86a317b21ca25f5c2bb0c760e0c6f98be98e9a2f663e487c6979b10ac2c984cd01791ade00180050d6e1b0436186c5106620c441783290c120b0c13487450da61d3c1c1834d06a6041c0668ad18e061ec63d886f0957f18243d0416b804600140008007000605ec0428083004e009401480fd029a03e446080c300c205f40b5816d06d215ec2be85631496295642d80671119294631a863b1159292e01183c48ae30c7415d8245070615c413149798f7a1d12434c86900ce229a4b6c85700ce21da49fc85500ce21ba497c80700ce203a460c0c300c2060407a86df096a15ec2c1858b09a2135426b84cb02da24c44b9897112ee230435e80b11296182c1618209093e1484291896d12f20d0c1ce8147068a015449f83250f4309a41c185718e8a1ef43a7449f8d7a118c3be86d30f121e9c2bb849f0ca9082611b8231127e125419282690e8a1d1c36986d50e9e1cb41c1820903b503e60a680fd01860094013808302f601840018001000a03e433187a105720e1c1c78c95125e205416882cb103620741938dab15ba0c4c18a8243037e098c3a385710daa0d3c396881903b6072c40b492f871e0e1c15c82d305ae0b346de892f125a24ac1898315064e090c0df82630e8e15c436a834f0e5a24a40ed81cb124d))) (q (q (ReplayFast.packedGroup 6 0xe341c28345021205f407c80c300520094041817b00c2000c0008023109e225c4c98563122605b24c9c36d06d20d941af838d07120d144cc4897901a226444188730d720c84096870d0e1e1b7436987490e9e0e0c15f8293112a0bb4331866b0cce224c44b861b0a621a72489c9931225266e24d829d10f5264e26680810006001c0008005004602ec08e842b083a264c1e88bd111ea2f224ccc17b010225b452a886910b224bc35c8321025a214c38786d30e9e0e0c15f8933037a062c02b84d30cc20a1c13c8bce9267228c0338866909f08d41b6836906ca0d7c0848029004a020c0bd806100060004002884f0e6a158c49947358e6a2262499c0c302fa05b449989129327326c02c4933899a030421580810006001c0008005023a150c20e818d87a201645e48bd1031a0ec2489c0230d6d213e0bd896d10b224bc49f8337857636aa11ac10902fa030c0148025004e020c0308003000a008c64a81710af615f42bf85630aca0cdc087884f06760e74489884100ce20d411a85dc92270cec1ce823f0462178a458c25b1bc617d42ff866b0cce1a74458484f82f6213c41b884d108220ec35c806708c620d441c81a505620adc488c5fb04b1213e42786b9078a2262427c17b078a2954394877f8e5609642fd81a3056d0cde061806102fa05c42b2855f0ab215fc2bc8541021203e40128027010a05ec001800700020cdc3bf8805109a211c42286b90a3e0dec09788430e1a1c3c36e86d30f061e242bb8491097213b442486630cd6199430f883b10960cc434e477f8046009401480c302120cdc4278061192a05f43bf817091eb063c1d848df8932103444f485382f621a4497896d025a0d4c1498ac6909f01840be81710ac615fc2be857b06620e7411883c514a91c0e427806710a50cde061806102fa05c42b2855f0ab2150408480f9004a009c042817b0006001c0008005066e22cc3818837100a21244238845064e237a459c6b90d7a22ca474c2e70499237e28f812d097206d23d4c6db0f251c0e0028001000e000c040810900c2030c64a817d02e215fc381877f8ab2047219bc0c300c205f40b885650abe15642bf85790a8205ec3bf8837100a21344238845064e04b435c851f0e1a1c3c1bd86dd0da6210c3c18789092213b4331866b0cca20ec42583370f4f186434e477f80c205f40b885590afe3254040870302391cd635c87288e57067c158472990e621b423188828e0705f42a1823706660e722a1c0571c2904260be814b01f2030c0148027010602140bd80610006001c00080050046042415c838705a60b5c16682db192a05c42bd857d0ab2157c2b280f70e06150c08780b30e521cac23189a9134e0dec4d2472b936226cc1bd89ae8e5326744cc837b1335150e013870301f200a4012808302f6000c000811d05ba292c4ca88d7064e150c09647038d721af44e3467586a62faa2a1c003000a1c3c38886d30daa1d3c3a383830a86098c14b8e0a8a87267c1a989928a2f1b543d4443d825e06d62bb870f0f7a1e22084c17d018603d436f84b50af6160c2c584d109aa135c265816d02e20d141af836506d20db40da8111016210f422e81090d721af450e41098a2e146408489ed0ae227da28bc9ef0ae227e222eca1913d627d435e8570887b281c35e8a01140628141bdc519021106d61a281b5135626fc4d088d706421af415f82ff958e04b20dac0bf07120d140da88e911ea244c48888fd0d720afc0de818b11be0c7c0e0838303b61d3c105c7bd0e5506d61c481b5025a1c3c38887130da61b5436b87890efe1cbc0de818b0416149422e81df139e274435e84908417273450089dd0382076a0dac389070a0ddc190832f065628045018a0714122724292849f031618140da828b05fe1a72084c543087903e60bd80850106009c0128029029a03e40848061018603f41c38c950416205416c882f000a000c168881b0596207435e8463020e1c0c36486f1019e12e42478add1042200c1cc8397071e0ae4040837b02d618143058609104e20c429c84cd0d3a051c33a867704ae1144187848303de0e9402d4463868e15c21bdc17b010a020c01380250052053407c810900c2030c07e8387192a082c40a82d9105e0b4440d882110060e3c15c8003000e008c192831d102e2b7408383e50e06208c36486f1019e12e41bd88270c16148424f437b872a0e1c03084cd0542317440c42a183960684112420b872e0e3c15c80fd0186000c003800500460b4c16b82cd05b622d4498892d125624ec26a80f7016624dc30584bd02d60c9418e8927020e0f9438189330d921484378849f019d05ae35e82690e8a1b4c3a787a707060a8432a410981f2053407e8029004a009c041808502f6000c0038001000a008c460816b100620540bf8463070a0e24084820b028a14e429e853f104e208c41881bd0316205c1968bcc841704242318389070a05340128023000a0004003800302f602140418027005203f407c88c102d6200c0bf8815016e209c41688170416208c5e6832d06f620c429f814686f702041058023000a000400380250052000c0bd80850106009c07e814d01f223040b5881508c60e24084882d00b5082e0a68025004600140008007000605ec0428083004e00a407e80f9118205ac401881508c60e24084882d102e02dc41383451042) (ReplayFast.packedGroup 6 0x24bc49f8139064e04b4269870f12661b4c16181118e9e0e0a066c10900aa03e40148025010605ec0018001000a04441a28385071a0334410806310b606761b5835d06c6225c39a40cd81f202040018001000a100c0668c3d07522f1a068c2990dea019443b40cd88060974088838d0716042407c8025004e02040038001000a008c05d84cd05da10ac2768bdb17c20a1c13b847d08e219845ef859317c615842ad80cd0c9e266c5f240cd8522092439d86c90de21c6c06880cd0936018c5f2819d055e2f72276c42b0176133462683be85db042405d840302220e2402a80f9004a020c00180070002001401184ed17b62f840c5846102f624bc3818bf900c60bb2276c0bb010231341d48cc88807008c08480f900c2000c0038001000a02e461e8c43178e168c201842b09da3764319857b078913b62158023092313341e24403804603e40018005021202e461e8001178e001c62185a3004a13b41d88dd90862100c24883c489db0004001810901f202e40408bc7000e31346214295819621da09cc38d07120d140bd892f127e0c9c096870f0da61d3c1c182bb058625b4499865f055e06ea088c10900aa03e40148025010605ec0308003000e0004002811110422034031815902b6019442d888d046213b40ed885103162abc09c41db84620cac096870d0e1e1c4c36e86d30dae1f1c3a7872f03b606fc112819f0bb621cc44c86b91be60a541c144ed817229e461e8a7d18862f1c2d1839d052707dc0cb41118212015407c80250102000c0038001000a008c088829309d918ce215841c8527030c04080bb0526290c5238bdb050609dc1ce8bdf046206ac5ee82b10532150640e806310ad0a4e2a08293155d150609c8c9100bd13b653c8a7d178e350c02b4491988e15ec263816d188a237c62442ed80ca217a149cab103160e9402f413983162ab46a14111817229e461e8a7d178e015c11b81f70739042602a80f9018600a404080610006001c00080050046060407a86df0af6162426884d509ae132c09c8111071204241498119022e0bf41ad82ed09220ebc2d181bc8923193c6048c11053a27ec4fb863313f90bb602c82bf87a21072149c1c1039b0d7408b416d889611342fe851082130e240de80c301020422088c02301861b7c26a84d10b16060407a805501f202040038001000a044405f8d4300ae05b40038001000a07345f682358b360eba0e6c007000206ac0c783af17fa16a4607416d830203d436f84d1017e07346a941118dbe1354268858b030203d404081108273030c040816d02720e241b08117037a1b7c26a84d1030203d4084c6a50752042209cc6df09a2162c0c080f5027202fc6a180570bb6060407a86df09a202fc26584d70b1615ec08c81170cfa0cc435a862f0526193412782348527381411ac1d1062105b606186df09aa13440c080f501020704118836b1aa605b405f81cd8662045a0e0c1c100ce01944a241c192de018c4ed416d818604e636f84d509a2162c0c080f5022302fc6a1805702132f6c5f0818f075d015607c80c3005200940138083010a05ec0308003000e0004002802302fa042402a82b9070e32540b885410ab2157c2b185650222043c09c883d109a211c422883b0d720d34335816d059e0b2442488370c660c7435081b997d20e0a0b6c84d0d7221141bd88430cd60d3441c863b08c61a8441b87c705aa02dc36e88490c9e31fc3c384b9074a15dc28d883e82730e541c3806105a20b2c16c88b30272068411281d303d606e209cc17b127e25b423188588223030c030817d070e05c42b2855f0ab215e42a08399071e05ec0888805109a211c42286b90a3e0dec09788430e1a1c3c36e86d30f061e242bb8491097213b442486630cca1e9c4254111818601840be838702e215942b18559192a0ae404082d105960b64459811105a20e541c3811d0542150a088c17b10d224bc49f896d064e0d4c4298d7080ab030c0308023046a0d941b48055034e008202ac293046a0db41b2835f071a0e141a2810902fa030c0148025010602140bd80610006001c0008005004601542b1816d0222070444c888310e61cd444986b90cd6151c09c81cd0b2612d417688950c6a0afc45886a10f8e1b743a687a50706195418f86051bf22142176c4cf0992223c1bd8890839b151c35c84291116146c35187c70dba1d9c1f441398a7214f409e813907562f420e0c42b083a0f641f983c080ab08d41b48109005200940118a5500aa15ec2be83c480ab0094084823506d20014001817b01060d7c42c836512da0db443486b908c624fc0148a5500460a4c1c6817d0296030c0408061000e00040b6811105da131c26984cd14a2193c29883dd0e9204d402a8c5918fe1c0c0e6818f1bb231cc6448c8f038210346b44749899a131c42c8bf50316112c60d8703039a308460384990382218a176c86912da020417683c51266184c21886350a61184e327864b0bf212aa298c53118b22f5c0c5805a8a6302dc09a8c1111ea2fd2176c6610cbe187c3098651089e12aa149c23506da0da41b2835f071a0d14084817d01f200a40128027010605ec0018001109e20f4402884d107620e441a86b90642019c09688410e1a1c3c2b1842b0dba1b4c3a4874f07060afc149884905da134c33586670b26211c298884a909f08d41b6836506be)) (q (ReplayFast.packedGroup 6 0x5ec40d81cd040208c46408263103a01bc41784d3041101be066817f00aa0094041817b0006001435e82c308c608d440f806f066a1b841ce86cb0d861bcc41880cf0652182425c816a84c708c40cf81ba846b0b0c35e817f08c6207c19a839d0d821b0c419883106a618d419481b90a9908260bf86c50cc20e740de85a1067e065a0e6c81b018605ec030818d0d6e12d426384d3099a20a441788270d7a0b0c305837b093e20ac29083a91045067635086930f8e1f243dc416d87ca208a09bc481017903460bf80c302f603d436f8c6d016202cc25a857b0b06162426b84cb01a2018c0ac8137046208240e6816d033a0aec16189fa839b0d8c3bf419d82da06740e686bd1436032c4fd4209866a0d746a941cd8ae2117418e89fb0c161e820cec9f10196280a0b6c9e5019627b209bc17b038227744ef89d513c6182c16186bd093e0dec29089e113b20f440848135046a1022084c16d0a19034606186df0996135c0bf80f5016602c4636812112e625c4460894b12ee182c09b82c30d7a08241bd8d5312ea0d140898959063a1e82066c05501f200a40128027010605ec0018001019a0ae40688109107a24c446b82d305b605644ca819d137d042615c82d105ae0b644368821101a073444a40d1819a0ae402a80f901860094013808302f6000c0008005004603440848815100a018c0ac8065106a210409682ff064e20dc16482d51072032c2ed8845098e156c30984b0825b1ae42ed884c82130ae40bd84d505a60b3416d810902b2019435b812c83b70e3c1c3830f062a17fc12b412d932e27140ce88d8821322d4495893b125a0c9c35e812d0e1e1c4436986d50e9e1d1c1c1829704c503460668399072e0e541c382b900aa03e4012808302f6018400180070002001416882cb05ae0b64068810903b6099c5e88bc90b4606b40cb82250396046c144849484cf0b5c16582d107320e5c0bd808100c2015c02c82671bce072c628811b092a0e9c144c0650c660cda133c395070e08940d68df083b705ec2a081db00c60d3c401881b033a20ba0edc819100e215443381cd82b2067619386bd05fd04be03380651031042616b82cb05a20e541c382b902f602040308c3d178e06b46f38c3f188208941038541100e215414c829f064e35c2068c0cd05ae0b4405c40cd80aa03e40618029004a009c042817b0006000401180cd01a220f449888d70dbe056c25a84d109ae26e44df85250d7a10f2068c0cd00aa03e40618025004e05ec04080610006001c0008005004631b440a880500c605640ad8065106a21040688109025e29045e88bc9147a168c0ca81930c660ce4117811b02730d741ce412f800a000400380030046030c6368815100a2104084842b00b204bc1c5838d06ba0d8c08d88390aaa14bc0658593098e2112097c057045e016413381168213030c53c8c3d14fa310c53d85a3032a064c319822f0672211c1ce851f06d60d741b1812f109a20ec41c870d0cd6032c36e88450f8e131c2ad84b10c5e1a82068c0c318da201406881090176133421588150186046401081a5077e155441c8471019612ac42241099486291c5ed8be1148a168c0ca81930c660a0c13b822f108e0e745ef851f06d60d741b1812f109a20ec41c870d0cd60a7436e87c70d4103460618c6d09d9033602a80f900520094041817b010201840018001000a042406680d110422034031815902b6019442d888d051204e45208a3f179228f40e683850339073611881db039a0e7442881e7066608940cf87288513203405c8139039a0e141c6836b06ba0d8c44b41cd83b6381c42841398462015c08b835d0541034606680550102018400180070002001409c80d107160e34378828917a22f240c781cd0c6604620e6c055019a034408480c30052009401181cd03190a261c2805703160a2417e8116880715542c940d18272042402a80c30052009404080030002001401186f10e06100c02b8a41147a063406882310739034601180250052030c02a81090e0606341008139000a1bc400080030102100c02b8bc9004e09c45e7872b01a206845e5471b899a121a0c6c18d05d9100e11b84028e071bc409c80cd00aa02040308003000e00040028703046e015c5e481ab179616a45ea47038806015c5208bd1179228f40c7839d0662046c319c42b0aaa18ec319859307a21bd626683b08807062c19c84028de3042402a8029004a008c378802308c11bc6061818d05da124405d46c98afe16041ce4491885612422a1c21f03750cde407886f110a0cdc43b44959006207440f83371035099e1ee81d70006001c00282dd0666100c6f38a8715fe099c1ce8a9707ea2a42133ca8f07ea2a520c6c06700ca125209cc109019a015407c80250106000c0038001000a008c13381cd071a0e2c05c808100c2046408b854306c204e42158555083a13d40c684cd0b2504e609c86b910d1099e08480cd00aa03e401280830006001c00080050046099c230c23108c118ee296852f0761099e05c80810232045c2a18333046e100c1338a41147a0e72201ca8114fe0e72133c061046e020402c83a90666379c13343a98862155415f426782f624bc49f8327025a1c4436a874704ce090c188867d10d21ae40dd81a310a5099e13182670586181449986c509a61982176c82500c6217a09cc34502f6) (ReplayFast.packedGroup 6 0x62612f81888c4f255403287f88c4314141ed46158f2a1ed2309c4e9079d182e250829d13fd019e0328067128d17a613b80be8b1707043fe4571805e08a402382fe8a9b18543108596878710e4120809c87830f042c483c2857f10a415f4431886214bc2c945438c4614dc34e45418d860b5430d865c829305fc0a44531865e1a52290c59b075913b6263855b0856164a25ec5c904cd12e60bd80490a5204ca25bc1770656011c09944b58d76148c3068696893f17cc239844e852b0b1c2618577052a039224ac0150789124605385250469118e3c886ec88c308b4213808a88bb14141ec443d89020eba1bdc5a10e390a86295837b0541100e3c88714877f17bc2cb43a98b3e165a1d3c3a7124a243408288d2874f0e9c4b58101142d0e9e08180ff13110e6617581c6871b01ec1ed437b8e2a1b643e1869686a7168c1d8434f8b460eba1a2c1790a560294150423582f208d219bc38301ce1d44196c7ab0df50c6e3a8838280ab1b1c02a42ff82f203a404782c38df61eac37442b98f221bfa150c32f026505ae304816a853f16642e642978aee0a5637d87ab0f150a2636b86ea84cf166c1d8423581d2073409942098b42065201bc2870b4202e401b8194831b12040c641db8db61bba0dbc1bd003206da0e6c70f0f7a1be20dac6d70f2d067631685950c4d06362cf83b082db08b421385e882d70ca434b415b8f7a1eea0acc7850eb504e63008596825b1b6c380410980361b7a07cc60104b503de2ff830b04b503d6185811681a31c843ba40cd89c6110a059c6c70d821772042c08506460c7c472408591ba0cb4485406f836a04ca02ac6c10bbd009e0148025004e020c042817b00c2000c003800500460154066806f057202cc0688815107a018c0328835108204b407a88430d6e12d426384d3108a2124065837b1072211c16488370c16127c29083a9107d03d6215839902fe030c29c84cd0b26156c07a40d181a2018406180f881a30b2c059812f0a820bb406880630196216c43184c70d6d0346059812f05da0b2c2a082d905a20e3c15c817b1042206c41786bd08c62b740688827097a182c0b58325102e1adc263882906f6127c4158521022605b2068c12f09220bb2059c395071e0ae40bf80c302f60b4c16b82cd05b6034409c806502b226544d089bf01961af44dd8463099626ac07b80b3137212f4305816b064a04244c5415985b60b3416b82d302fe030c26a80f701661adc1ca838f057227144cb89a313861af425e860b08c605ac4d683250212263209cc2db059a0b5c1698395071e0ae40bf80c3126224ac496893b09aa1af407b846301662b7449b84bd0c1605ac19289270213072c0ed813517f607fa068c0d11262018c4c740d181a2135435b40d181a2018c032899081a324a4033893480df033402a8029004a009c04280610006001c0008005004601bc0688815107a018c03288351082030c35b84c701eb21140658839034a0082068c17f018605ec07a86df18da02c405984b50af6160c2c584d7099624c44ca89b9137e26ec03180650c161af416180cb06f6263c4db849f134226f4291852106c627044da834307a20e74084822f0bb6084c09a8191056e0ac45f985f50c9101be0668055018600a40128027010602140308003000e0004002802301a201bc410806310b603e60d0802080df008c0028001000e000c0428083004e00940148055019a034407c80c300de082409c84c708c2018c0618061039904e6032815b02b205ec040818d0272163c1e2413984620cec0bf80c3073a0dac1ae8363033a22cc09c86b7114e221443b88a30c6a08d444e84bd04ce228429985530b2610c414a889a82730cec0bf8231073a0dac1ae8363033a22cc144842b02720a5c14f887b115a22bc44388a9115612f45288266853f032c43c837b10f90a5e19d817f0a7202dc08f8144833b198430f865f0c0a186c35b862f114a229c442889d0d7606720c6c0c30d6e06320e6c863019607342a0420988c20822133c6b90a3219ac2bb82670d4108d619d817f0a7202dc11a81450c26154c08f419d8646199c291819c852b14842bb8df304cf2f643c34235867605fc29c80b7028a31fc1d28530841305ec0408061031a1adc2bd85830b16131c26984cd105220bc41386bd06f620ac13381cd105e20a440e8639041208d2133c827067605fc6a1881704ce044c40f83a9063e12da133c17f028e2ae402d423582fe193c1b7811319b6333c0c78632841308241d486b10a61082619d817f028e04241e8805b03161ac466741cd8346008209cc17f052d01be01180050002001c00180850106009c012802900aa0334068817b00de05640328235039a12d42c584c709a613341338263046205fc104887b115a22a415d86bd0c16118c0b58887063604e2104c23102fe032c43f82090a860e72144c89f04c60a520e6c2890d6e073214bc5330805082616186bd06360d0c1c188810e9e1824369874504d10736118817f04c621dc15d82970412228c35e8463110a0cd41ce86c3039a229214bc36b06ba229c63e888485131adc437426790e2032c131886a846b018c061817b00c2063442a86b7096a131c26984cd10c6219c43086bd0586182c1bd849f10ca14841d4885c839b0ca455f406f804600140008007000602140418027004a00a402a80cd01a2)))) (q (q (ReplayFast.packedGroup 6 0x22be2d083be846307440e9885d046122b61b5836103a9228626984cf069d20561b1835b03a91e261eb85a306a60f641d684cd0aaa14b4215839c8aff154c40a423183d215fc4508231032d0c0e2718788839f0c0c0e748a983a607440c98197114a0cc44544231866208c2455c1d303a222a61ae823184620c6229ec53d0291229e29c8148914b065c1688192914706cc0ca48a183d215fc16881968e031c043b2489f8a6a0e72433c28310cd22760c983390329226e325865111331324330489785b206f244ac4e30c7d224e0ea833303a1223e107823b03a1223610c81d0902b131c218463f879e383422242cf859e2054330863f1ac90bde17b81d2911714bc204488785962202442c1d51102074243cc219110621e41af801f02e1220e2b185650bc9220611b8333063120060bf818115111216241837b09091fd61888116834b060c400817d0fd601a43fa887d018a189c06183970716069415b487f82fe060405d487d830605f40c0889f0fa60194414487b8c02113229dc5cd0b9e0cf429d869c90f308640ea4877898a21c62ad839c90df1a9c324486d86be156408a816e828b0cfc0a2486b859e1982254c4a90bf21132105c2d90cc104c6295815b1bde082c34a813105d60772434c3f307ad219e09f80b8839b0734072486589ae1982431c50307b1218610c883090bf10141d6485d83a20d740e9485b8a5e14d422747bb80ba016411c809c8eab02fc05d82d30dbd015602a87ba8e8701543a1413d80aa04f2319c0550ea910c602a843089db0154276459380aa18ca1cec0550b250c6602a839c862f0c5c1c2831883cb07940e8485980320f12421c843130d215e080890a90ab1804228485386b21a42408c8c9018a2042404c8bd018e2022428cbd90d21213e48b897b01fe282a426c5070231212e45b8941020624f2424c30d03a5211e3008258908b11c41d84843942a03fc491484189ca110a41fc5170dc120f657983cc907704d402e4839829a043456880d2906f25844a780c9103d1b0e332896a8b1f0fd41eb457f83d2064a0d7c62f0d4102ce0d7819280fb07bc20440558d8601542c7857f016601f420e48178bde35923e5c30d0c591e0e3c183ca8d8f1f2c2f346c3902e1b1c36188370b96167441c85a700262b0a41cc013159920de40b83fb106e003453148378b4e003452d4817902e2bbc2d38af0906b17c46b248338c2a19ba418c1ef03a120be2ce8596904f056c3624825861a07521e8c3d10a15207618381d48e3f16bc38f47cb836a1f2a377c6ef07d1206e1fd83d690330b9c36d48178b36375240ac2cf0cbd050e0a18147067602f2407c52d0a211f1e2ff87c6901b17f4283844e900f064c0ca81d704ba070a402caa9154e0e723fec15b02211f2661d800316b51f1e13b82588e971d2c0cb47bd8a0e1e423ddc339045e0e723dbca5f14ba0e723dac21f15351ebe2f886230d0d1eae22a8c6a8f53075c0e341b983721a423d3c2d103751e9639287410e691e0e3c187648f43001c5b3479f8b56169468947998f32001c0018c508f332dac0088b3c8387071c0e1824a8f2f11b422747958b4a33ca3c9c00f18c11e462fe84508f1b024c02b4743826a1c7408c80bb017e0be4182817d0e851e2e185871c8f130f3c70684428f0f004c0028019171d04f608c817f027a164a3a3c4e50e8d1e1670683ce8f071b440e2477f858e1b623b5c07101aa05c2384c70907051da626d83ce8ecf004c0028b768dbb16b436e4763840e07123adc3dd08a60d4a329c6530c1d1d5617c875484ff09fc0d682088eb309841244757886a02723aac30507391d4e26b80bc8ea30a0c0cb453f8ce2165a1a1c53f068605223a7c60f0dda1ce23a6c36502e11d2e12e824a8e932d4c0038ca08e8f0f3c70687148e8b00645d0474385a60e7239fc2e50db51cde2f883a88e6b0b9412581c70e6709740eb81968e5f17fc18582588e57139470787148e5317c46f2471d826a047238bc7030ec91c5627284448e1f04d405f45718bce05de0da86ea80df05dc0374491884a15c214ac17905290a860bb82a085db12fc248412f825e0bb2386c1771c0514c635d853082d71af40b546a385961caa32cc6bd0cb1195e35e8656826305dc098413382ee04ca350c6b90d411a4635c86a28cab1af432a417b8d761a42047c17b011d022e0bd808a81d305e407440e582f20392073c17901cd1a4e35d86928d2f1aec34b468f8d761a3a34ac6bb0d29179e35f85e68e171d6439947098f221c5a381c74b0e851c063a5870a8dff1e1438446fb8f321daa379c7990e6d1bc63cc872e8ddf1ef43b446ed8f5e1e7a2bbc7930aed1bae3c685768dc31e2c2bb46c58f1215da2a1c7870aed0e0e3aa838282eb1d4c1c1408d82f602320aec17502b90afe2aa82be896b1b0c2a14329865212d2230c17b08c105b635f816c8d830b446fc409f8306027a04ec183013905160bf81448137060c04d414382fe050a0a3c17f028d05c60be817082df05f40b740fb830203ea330c6c50cc1197e362865e8cbb1b1432e465b8d8a196a35ac6c10d691a76361869c8787060c1e143e5867e0f9236ec5ab0b4a352236dc24d0386071a36cc3830aee1ea43ab46d78e9a0e0a36ac3830eb21d5a369c24d0392070e0e1873e8d97024402d463982be047a31ac66f0f6e1d8a316c1ef03a5) (q (ReplayFast.packedGroup 6 0x394105814f107e1af41c1406f83061fec09989cb008e08a40c0888902fa258c361852b027220fc26182c700de0284386814f039901be09c883f0c0e283c30489e903022224163806f03061fec09989cb008e08a430281250d8616341cb83930b0e0a3c2468185074a077c50284c10e6104e6302858d072e1982037c6050b1a0e5c505878103061fec21181331396011c1148605024a0604444817d12c61b0c2c683970726161c304860709860b1c4f48a0f00de0284147848d030a0e7c339406f8a561aec386815700dd04ce302812503061fec0c0888902fa258c361858d072e0e4c19388430d7614ac091837d045608b44d98a110cc2170441f8a0b0c12130c211804913d2062c14780a1026601bc3888151065a0392091c3271086060c3fd817d12c6048c50885c11416108c02481390512022c0318065133504e60c187fb064e210c0918a110b82282c02485bb024a0604444858d072e0e4c2c3871309720d1405080a713d20a345078139090d048e35d81830ff60604444817d12c61b0c2c6839702e6048c3c0c661107d0c9e09281830ff6060444483930b0e16fc2e4869d0b8a284450580490a520c9c389813301421e0405289e88f030e5c1c98dff05190c9e0c187fb084e08b4094c1b50bcd0496361837706f20cac0948327024a0cbc4e589e9142a16fc508878103061fec21381811112163417f84bf0986283c4b6883e8f03272c4f481830ff6060444483970736008c016882d13651df634b8423104d1a3e0bf81830fbe24143618229045a238c2df891e88bf16041c583bf0d6905de2de89688157109c0bb816c81131b0c45d880b128218140c1817d02e605fc0c087db117e253c2a483a70d721a3c30c861b0182240c4778519097e0b040558aa109d2139c54a845f13121e043be8a3d025a1b1404480e88d1f05f40bf88bf06b2152442b89690a3a260c34748bb92821814361817d02fe040c082894f074e19ac2a3834d11762344191817b130721443dc48bb82fa06040bf88030c32186c06088c7117625e60558aa084cb05f40bf86c31282253c1d388cb06961c24302817305be262c17486190c36246c47882c1015604444bc8264923f05f40bf891f01fe260a4d2c3bf132d253e2c0838b102e1ad241fc6c3107e284a421c6c302fa05fc42148f38b1a0e5c1c985870142029c052828d090e279a41fc17d02fe20fa2e1c6c302fa05fc4f9894f020223ca29fc5c30a7d268e2ed86848d8705f40bf811b0d862ad24d0c41907b5267e11685e68ae308b421385708eff130c3bf498987f60f62361c5a7156519a636186690cce2622361c6c312c5264e09681db132526761ac8355074e175c4eb499b941a17644eb48538aa2214a491c023005a098c4d944619246109c11686d90706049c0958463057211840a680e4924708b44914123845a130c163832f0246248e0ab815502a20e0c23182b91245048e197852b084e08b426182c70db215dc0a9814f03b6118409182948f9b05f44b1817f06b20d441d3899513e5130615c846309821092162c58d02fa0b141608939129a187c10546938b1a0e5c0be87cd0f8a1a84317865d0c0a186434946418b1a0e5c320865e933305f40bf8347069a255c4ca83a6932f16341cb865e932b16341cb86430cbd1a4e3498986884b00bc212899381d2048c04749918c621a824c7c61f123526360be817f020a040c33488d0930b060c0be87e5045a2592484c17d02fe259c080890890af05f40bf8856903f060c0be87e5084e10844b285d512b9202e0be817f0302202c080881e9247118409180e49243060c0b9817f0302241449189210fbe204c48f82df05c61aec163822d084e1b543ce85e6907f248407f8984905703fc29589868e1305f40bf8181105603fc40946578d7a0b1c261883f0cad057606282bd0e1205724c5c17d02fe19ac333884292d305f40bf866510af215c4b44977855a17ec12b85fb055a1a9c3258df705aa13242cb861d0cc12266353864b113237da0a2c53302890bc6178825892e30bbc12c40fb85a602d426880fa92df002c00983e892db0b5430f8660813f08e404f447b89a2120a23ac47508f60e724b5c3f307b1258610e81d4929717dc34447a38fa6139c3d1494587b210a41ed49418be21a6434348458b46211249fc73d0eea092c221825d08a602fa454c5650d690f561fa83d4910f1674454487786b6065c44382088f2310a42fe885b0bfa1e4443b844e894b11a4252844a927b21a42aa83d89277169c530493795f216a456a49358b4e16bc56c493384f20822498c5ab154924be24d8dd2925b16ac56d492b8b5e29b20dbc58d030616440c083bd036e00fa494c2dd022d249e0c1817f00ad24960c1817f00b1244e2fc85969217242c526471f872e0e4c1cd838b0e3e2b7a486c5af15e906de1cb839b036d07361b88373039a04ca485c5af14b10bce2ff82f30d0523d62ca8339067a174a472c1fb032d1f4e27384448c73057c31c8149822e14cc0a444b38fd603143e942c3858e130c07382c3011912be259857b095d098e16582628cab0b1c32a48df8aca05c246cc4e70885235e0fc81f30631234e0f881f7063112d619e84b4897b1a64341419d897a0672460c41907ad110624c8440916f10dc04e48b587f607ec02d48b383d2074a118c1e9046122c62ec81eb03a1) (ReplayFast.packedGroup 6 0xc7c18e88e311e21714053863d0b2d049e0bf8067120a1b0c0be86bf0d72288448f83a70ce216dc2cb4125830205fc0338813057a0b0447d88f1132a029a088c0ff02fe019c48286c302fa232c1a581830fbe04442b38125024e0e9c0958139011a1b940988bd9035d04e60c0817f1026060c01287de82630444092817f00ce241442183230d7605f4465834b0302204c2c6839702e61b9c231815b070605ec16386050cba20fa095c06702fe05f446581830fbe019448c806311da1b0c09383a70222049407f89050bb2214c363891e824f05fc0be80671196060c3ef812b1232049c03185db11d9049e033817f10860444291891b02fa1b0c293884f0ace241419186bb01fe232c1a581811026060c3ef8173024d04ae0bf806710860444291891b02fa1b0c293884f0ace241419186bb01fe232c1a581811026060c3ef817300ca049e0ae88fb132a20fc163817505120234011802f1922243a092c84302fa05fc03388cb03061f7c48286c30b020e2c33182eb0cce1a3404583a712321ad4032881714ea2b8410e807e822305fc033890510860c8c35d80ff02fa232c1a581811026060c3ef86c302e6044433383a701162464032854f02ba1dfc47d8995107d022e3318581071605f40bf86c31086019c4828667074e1ad42c683970116205c3308920822305fc033890506461aec07f817d11960d2c0c088130d8616341cb81730d2a1ee43e187c517b21b5415e82c7058223ec41f88f1132a0e9c2a886a10f1e18bc25f898f0cb903fe0bf8067120a05f4465834b0302204c0c187df0d8616340b985750ade108c2138421109e247c48c85c10b7a210c042808b0d2a1f1436a82bd058e23ec167883e81171b0c0be817f0cce01be2ea83a680cf1b0c0be806f0e1203fc088812500ce0dcc1718999107e130c0458843105614c43df832d024e028c07441278d8601bc07f817d03061fb43848111024a019c1a48947068e049c4ab408b8d8601bc38480ff022204940338999107e130c0be817f069a0e9c1a48947068e255c17081830fda0c840b985d7123e109c095884b0b9225ec024852902621e6c231876d0f1e022c1f3840f0bb625f2098c18302fa1fb4213899e8257109c02381dd0e62118c0478127804600b41318938824b060c0be86c300de03fc3f6817f0d7e1aec48f89870b7a16fc4bd805f0092287a088c18302fa1b0c03780ff0fda089c1168947123e175c08841238bee1a1a088c18302fa1b0c03780ff0fda08b448f817f0452212c2e0897b009216fc41588430b760c84384839707261a14334853114d21f0c31681fb08062b8c25c834505ca165c050894d15d617d4147406782fa1b0c03780ff06421c240b9817f0726161c03385690ada12ec25f84c3130225fc41f8641058a0e9c36a86930cc6262c30c869c80cf05f4361806f01fe1c240bf8067057a0b1c1608957107e25344ca83a7014e210c415898b0a621ee45ec81110a962604322899682231a843178996814f16341c985870a82186c4a5869c80cf060c0be86c300de03fc3f683210e1216340b9817f0b2205d436a811107061bc437d81b50f8a0ae42608975014e048c03386d90a52049c292884f01d204e44bf40678d8601bc07f817d03061fb419085670bce247c09288430d2a19a42ea85d700ce25f2092c18302fa1b0c03780ff0fda0c840bf85bf0b7a212c4bd804712de077a091c17300de0c8408880a702ea06d4144818302fa1b0c07f87ed02fe022c02380491096213c2e0899f123d029e0c1817d0d8601bc07f87ed064205fc2118427109e247c2de85c11086212c023813080df1b0c1cb818302fa05cc0bf838b0302258c44487fb024a029c0ab883f0d7a130c09185991282117c1d383590aa21184508806f141a17644eb88170b2e089c03185f502ea057437985c3041a0664159406f82e61b0c0be896303061fec0c0888902ae20fc35e84c3014e04940bf81230b32250422f83a706b21184508855100de1084032812b0452272c2df88430a561e3c3e18696825705d436c82890256022a091c1811112055c41f84c30d7a029c09281830ff605f44b186c302e6048c508822d084e11840a9814f06aa0d4416189d71246170a091c17d12c61b0c0bf899d02ae20fc35e80a700de04940c187fb02e605fc0e686d502461f144e5804714ca017c2de88430a561a5a0e6c1811112055c41f84c30d7a01bc09281830ff605f44b186c302e605fc11482271396275c19385c10bae210c50583a70a561a5c2118551104d055e2c683970cc203962cc89a4814f01bc09281830ff60604444817d12c61b0c0b9817f06fe0af416382c10b8620fc4f48995074e1544072861b0c3e210c507852b097e029c34b82a10f86011c024878f1396213c21385c1142103960c08889058e20fc15e85c30b1a21aa037c18111121634302806f057a0b1c2e1886b107d01be1c985870c0a01bc50a869d030222242c680e50142029c507848d090e04ce2cd8ddc81cb060c3fd8133139608a4092818111121b0c0b980e50ae615b426184b7107e100c3e6838281cb060c3fd81331396011c114818111121b0c2c6817d02fe16442488a0501ca15bc294852505fe213c507813980463192072c1830ff6060444481331396011c1148605024a05f44b186c30b1a05cc25b82350e22100c016832d1366))) (q (q (ReplayFast.packedGroup 6 0x11c11a80a512920bb42cb861712bd021e0be81830fca05cc4b28985084e022a042c17d030600943f2402f8d86019c405818302fe1f6c012802e80df18c432a402f82fa05fc361802d0b32250422f83a700ce22fc2a481830fb61814041880b058e130c35e8173005e01bc483808506f208a446e85c10b7e23fc3be8856810b05fc0b9880b03061f6c0be88bf0a9201bc4838359010e108c060817711fd01be1168427010d00be0bf86c3005a2504033880b0a3a146426f84dd10ae240c5818623093e23bc0548aa0805b05fc03386c301120404405806f0a361464481802f0d86019c0378089020205fc28d88ff0a32240c0c187db005a241c213822d0106202c16384c3010a053407381290df900be0bf802f11fd02160c1817f0fb6109c11682c7098616342c3808d0dd2118c196879b01d205b405085b5091a0e9447e402f830605fc3ed858d0b22008c0178c6511f901be0c1817f00ce1b0c04481010fb600b448385490106202c26186bd02e616c4055402d830605fc03386c3011204043ed85490106202c16384c30d7a05f40b980ff005a235403785770dd61e3c0ed812d0df61f0c07288dd0452023c47f85bd014e215c04286650db20e9c1aa85d711cd039607f817f10160b1c261839707260e6c2df885702d623bc0c5828f014203a401181bc811f060c0bf87db0b1a1644114804b011e0fa4011802f073e0f1c47e40a781fe05fc2e085bd010a1a5442b406f80ce1b0c044810102fe060c3ed808310160b1c35e817d0846108447f89010b8223742ea8229074e0d6405380c0805b1b0c033810101fe060c0bf87db0a92020c40582c709861af40be817301ca108c21088ff120216f442b802d0cca01ba016c10102fe060c3ed81731016152407f80e5084623fc2de88570b820214016822b01821a540a787bf065a039a07fc17f0a3a146c42b85bd11fd0396016822b010f021c2bb81db011903060c1817f0fb605cc2b7842311fe17042de808510ae1b543e28694811305f40c187e50d8605fc04489850452089c42589430b82256c21185d701810226033817d02fe22fc28f81830fca020c361880b058e1af40b98089074e029c0608423084e10844ad896512ba17042de85d91096215c4a1832b0d2a0d5c3fe40c18d86019c0be817f074e029c2a388bf0a3e020c40584c30d7a16342c0839702e60e4c2c3838b03021e3c3e1853110ae1a744a586890bfe17f4479829501860ad42568836814f0e4c2c386630d3a25a2045c9930aed0226033817d02fe22fc28f80830d86202c16384c30d7a022c0be817f117e060c3f2858d02e6164440f857703b604b44c984250111022e0be86c300ce202c041856b0a8a25742ea896502fa05fc45f81830fca0b1c261858d0b22267c3cd879d0982264c044ca4b12b1020e03386c30b1a0e5c0be80830202040c4b3866101061b0c0338103020205f407289668107019c361858d072e020c0448660810705f40bf8909020a233a033c6c30b1a0e5c0c1817f00ce24143ef80a7045208b4471891f0b76020c41f8661077e197a041c067014e1b0c0bf890503061f7c116891f01061a3c421822911c6170448b8527084616ec11588db044e23b41be838102fa232c0c0881302e60e2c261808b01ce030c062815111f61e3c35187c302d604ac478408b80ce029c347884302fe060c3ef822911c61b0c482822d123e170448b852708460de41c0817d119605cc37c832d02b61b8434a854f01162462043c14d02aa0a5c073408382fe060c3ef822b11b6089c476822911c60e5c1cd8023010e020c0de81bb03f6088451d40a782fa05fc03388cb0302204c0c187df120a1b0c1cb839b022203fc0a6806300ca23b448c85db01820ddc18f831d11c623c4053883f098604940738023005a20b446d412582fe019c07f817d1196060c3ef806311da019448c85db120a1b0c1d3812702aa0d2c42886f6818305f40bf86c300ce044407f88cb03061f7c03188ed00ca24642ed83a70d72049c0aa814d120a0d2c0c088130b1a0e5c0b980c1026220fc09286d706362f6419686a101ce18bc25f865d0c32246a098c4c3058e0cda060c12702fe019c0be88cb03061f7c07f86c302aa0444482834b0302204c1cb81730736008c01688db018220fc35e82c70dae0c6c5ec851702621a4409c83a6824f05fc033817d11961b0c08889050696060440981730726161c09340ff822205fc03389050d8605f4465834b0302204c0b983930b0e03fc093c66305be1a74302859908be0e9c35c8265107e130c163831b0a2e049a07fc17f00ce060440981830fbe009407f41398ce220bc0de4131830205fc033881311b6030441f82c709860e4c2c3869d0c0a049e32a85a50cb103060c0817f00ce204c2c6820b1282186c30c88f1123603044bc40ff822203fc0bf8067120a05f4465834b03061f7c2c6839702e602342318127026220fc32e81250a8225044788a21063a0e0a098c17f0306019c3ef80ff011a118c088890502fa232c1a5818110260e5c0b9838b0d7a0b1c16183830186031418f831d11f6238c47882b50b8a04ae1288596824f05fc0c180670fbe03fc04686e517b2118c482817d11960d2c0c088130d8618bc093883f05860314063815111f624743508647074d049e088817f00ce24140be88cb069605cc09281270706) (ReplayFast.packedGroup 6 0x4322a8c4e305ce37822a6c68b0ba504a61c5858707260c4c094454985d61c9a2a3c299053a35622a2c1e70ea1150e46c85238eea148c3bd454183d20dea29fc1e9032d14c627483cc8a5716b46e04525846207a449345238e421c0c39a451f9a2616846d6451d8e721bb4329451b8b5236d228cc121020d145e2d48d728a2b16a464344018b52361a167c401059d144e2d48d888a0716a46b542479b96091a270c5a91b51137e284898889bb33c4261c5a91a2513061e6870102190e061c0824c897f14241ec44bb8b66183a25cc5a91b4512de2d28d84892316a45ff448b829a2fda244c5a919e1118e22c844282df0d7c0b744618b4e335222fc5a7196910f62d38ce2876b1c541da83ce884f15ec0b8442589321c52210c2e70391103e2728e0f080f115442044038b4e35421f4c5a71add0f9e2d38d0486ef05341bb43c788aa11021d3c5a717e10e0e2d48dbe8703043437f874086ff169c634437d837606421bcc5a71ab90dde25080d286eb004c0088c4a86e7169c68543718a120f6a1b1c5a71a350d662d785a71a790d5e17487a286ab136c6e843518122015a1a6c1b3069709f40c8434985ca071a1a3c5a717290d162d38bb2866f0c240e9432d8b4e32f2195c5a716b50c9e2d38b628647169c5d543218b4e315a18fc5af063b169c679431b89321d1a17fc5a716e10bb6002800f16850b8e2ca897085c315e42c184aa85bf0c64364858d09550b3e203839c858f04d405d42c58b0a14d43dd42c386c21792160c59505f6096c1b181d4857b0bbc19c81d28573015c3ab805c85670b5433042a185a6132c36f4297866203e2116c33b067208b41c8833b0672027402b4295898a1232144c2ad034d099619c833103a5094610c81a6835f16540d7423586c601520a0c40702820172116c05d086a015a115c35b063104ae1f7812a84530f6c4a28870844f15e42bd848c844316142c4848c841b0da40b8420b830205fc05c41df846602720eec4a30739076e08b8510839b086444941bd837a30dc2d28c34837b16ac2d38c38837307f40fa8318836b13941728dd0835f1a9c325417b89ca0f320bcc5950c9a192c265855d095505de26d898882eb0ab412b416d89a202e20b5c52d0a6a0f620aec4e5079d056e20883ef07ad055e28188630f220f6a0aac30704b1054e2458583091105460eb883a829f2174189413985220302098c1ed05ed04b610085e482570fe41ce41298a1e00b2093c25f05d2139c6e84111822216bc2d48c34824b078c10881d0822330bc2d38c30820b1ae433a410382f2195a07fc5a110ed01be214806e81d30fcc49e40e78b3e10f2072c1eb110d03062fb8df6815717dc43740a984321792017c59d005d029e267896c814b1674472408f86da22a2046c36d11bd022e269820a81130b6c43240878b36217a042c5a30759020e2d38c2c80df16142c4842b075a0eac2cf848680cf14542bc851280bf08bc112402f83f6064a016c17d02fe1b0c033802d0206041403783a7011200bc2b3856b0a8a231402f88d106461a543e081b502fe060c0be87d50baa267c466405f82fa05fc361806f074e019c01681050206022401784e10ad6159c041818110060b1c0c187d50d7a05cc04286710a7e165c46185c51096017c02583e703a61dbc52782e1010d02161c98587010902261c985870cc62634042c94f0d3900be0be817f0d8601bc1d3808300ce00b40818181020a200c26181830faa1af40b9808506e20d2445c808b005e234434a87c30f1e109c2eb88cc805f020c35e86c300ce00b4081810502fa06040bf8803098602141b8806f074e022c046870b05c20dd40c187d502e600bc37581b5011e230c05280891095029602581dc811f00bc0be817f011d022e0be817f0726161c28e851b0a32234446188c70a7e153434e408582fa05fc361808300ce00b40818181020a200c26181830faa1af4042879d0116212c18f8229011a15bc28e851b11a2230c047c5bd0bce2332046c7c502fa05cc0bf85770d2a00bc468408b82fe060c0be87d502e6022c2bb8423084e230c2e088cc811705f40bf808a810b020c3618067005a040c0be818102fe041440182c703061f5435e8173010e212c042808b8a3a146c46885c911850216361817f02fa019c016810502e6020c35e810303061f540c08803058e021c42584c3010a2344044c5bf0ae22332043c31f04521b52042c0830d86019c016810302fa06040bf810510060b1c26181830faa1af40b983230d2a1b543e1822d04521e3c466884b08461704461406f81061b0c033802d020605f40c0817f020a200c16384c303061f5435e81730cd6151c1a6806f11a2147419186950f861f143c786d50846109c11488c3119a1704425406f805a0d3403385470cd6020c361810302fa06040bf810510060b1c0c187d50d7a05cc037851b118616f42e488cd109608b418f81b880df1b0c033802d02060414017834d0a8e19ac041817d030205fc40184c30d7a05cc2a18bd9132100be0bf818302fa1f542118427118616f4466402d80ce05f40bf86c3005a16644a0802f0202117c1d3854703061f9428f86050106202c26186bd02e60214211878f0f5a01ba042c0670d8600bc080817d02fe00b42cc894108be0e9c2a381830fca147c041880b058e130c35e895b010a021c2e0884b0656)) (q (ReplayFast.packedGroup 6 0x7042c587f100d21f9a2c5c18302fa162a286c50d07f61b62286c39f0b22161c1e4840903de171c2cb83c90dca16040be817f0726161c1c586e70a1a17f418881da8a1b16040be817f0b0e1434285867f022d1b9e2c6858102fa0e4c2c8838b005a04f418746e58b1a16040be83930b22161c1c585ff0c02142c016813d06291b8655b85af15811b660098ac48daf03bc23c80ba8dab11dc23e839c8da70d8418a46c7835a09ac36381948d93133c3a946c78b2a095a361c4d101bd0a5e156829708891afe26584d108991af62fd864b08b60ace26482b282eb17ec0ba4537898a14dc1ce46bb8c9a1ad235cc2330bc51a8e2ce819284d31efc54682688d43168c0c94337802e05c204dc43901350b8e0f081b10325093e1278681016e0472115c2c904550af62f6853a846b0b2419b82351bf50a9615e82e284370a941368256828f02e405e8539028d084610d82108d2f0bec10a81d48d031804227416b82d61a0222dc5fb055a194222bc4571a7634fc22c8c6088af115c3d58c6688af116c22b8d568d2b045c1b2825a8d27180412b409b8482026a348c1e1041e074207fc5f504f2095c07f82588d1f17cc226859f0ad91a3602c842f00ea1eea1a0c5cf0b960d0429b869c8d03131411446758a5a13142a9839c8adb15b41d7466b826a0162334c35f062119762d38d2a8caf0c44317c35f023115fe2bf83f109da0f6a2b6c3b10afe113a1a6c34d1a55109605b805c869b169c69341b3875e0eb4262889e8123001c2d485af01222e82067c2e71ba102460488299001a16a42d78c170022033c0cc8015069a35ac2128111040e1b4c16e8c870366337a212c5af0b52066408882070da60b9c6d8434d83d20494459885d124e321c66f834d0ad902462d78425000e0044009800d0532033c67c8bef19962db462981350c5e1b6c36981d7040e015c0488c2a8c5f0b74173871d0a12345a212c5af000e0044009800d0532033c061843b073e2fbc6658ac116da314c0928015084a04d416e82f50602093418c874101e2375c05c80bb0502114c0b584430906136c2bd8171023116ee14382088a9701ec08f4491826a0ae2082c54b020911162fc817482db04d40b6870e884b04d40ea871d022e086c27f8170878f04d408b42f785a60a2a118c5ad183506ce284871c82ef05dc2d382f7000e06cc0678019003a2eac5c18231166d0bde0d982f7000e006451b80e4836705dc2d380070022003417b80cf02ee16bc6a88ad918d230045bd84250ef61c0c01780a503f606cc0d8825d0506092c18c82e510ba34aa17bc1770b4e124417b40cf82ee169c22280190cae111400e8007002216ec0bb8499166e2d2c5c1814d05ca033c1e385ab0c5d195e222801d000e004400685bb02ee126400c8b1b166e2d2c459814d0a820b745dd80cf078d18be5dd88af177916ee22284918026001c00c8b70888b05dc2d3849102ee126407e85af0c5e34ac1728011000e31a45bd80151862053406783c7088a357426d837b0b7600da067c7730eea1dec3d887050e06034c067824a8c5f05dc2d78ad901ca12460bb85a705ef05dc2d7801319e508c60a6849082ef001c0bb82f7046213043178b810922053400e8b308c5f006417b44c180322e72248c2e509ca1242244c01916290bde0bb8489000e0bdc6a28d2716f213941728015185e0534248c4c107422fda244c489001a12442edc1e9124e0392248c491182d122600984dc82ef003400980070912176c00e823100322cc45c08b15029a0b943178ba70e5205dc5d1462f85ca053400384e70916043422a86ff0c5e2e8a244c231000e004c006848905ee349c5ff8cf116f20054617814d05ca1ca46a5817788aa05da17bc007046216a46a48d6b17420a6417282f68a3f081c36944898462001c244851f002616a46178d2719e2353c0a682e509ce122c08684550dfe352c317c5a10f49147e2d4862e891336c46a48d6b17420ba414c82f7802a1b4c1038c348463001c0088013001a122433482310a3e195c17b451f846200340098011000e122433480150a3e195e36e865c846300340098011000e08c4244c01d00322db458a8a31168a07a442e81d1041e068415c8191027e09f418c4231800e0044009800d0cd208c42fb848905ed18c62f285b59162177a244c82f09110bde57c86311a26321c17b885d03a20d34108c211063108c60068013000e19a400a851f022208c422a848b0cad08c62d4823119e216846a5451f802600346d885b5186a147c22a848a8cd32de42d48ba08ccf34b42d28d2a8ccb368c2d28da68cbb16a46a646598d321a0232bc5a91a9d19561f18bfe8ca7169468a46458bee20ba320cd490b4a353231ec5a91b5d18c668981e9182d18be00a8b788b6b2be42da8d128a3300545d0431b8b5235ea122c40d063505de0bb8bf681c316ac5be40cf819e038412e82450a3202e2311c0191749186e29184068c33097c0da46098dbe160c0a34607882a0f6a2f3c68b0c21176e00c8b6c89170ba4273848a8bb316ac2d38c228b8b16ac2d38d788b8716946b545bb87ca0f622dbc5a51b0108c66788ad504622ffa2dac231182d16ce0ca8197035a234a2d8cc890aef16946434575853a24ba2b9c1fb06f515c611e809c8a3b14743ac456f8b4a35622b6c2f5063115ae286802c8ad316a46e14567829a) (ReplayFast.packedGroup 6 0x12ac01b858b005703242c0858d095600640e28397071620041588069076624da014c027147a0404026402582fa0604015802500522082026c38b072e0e4c1cd87b7038a03242c685810956296424c812e808b009c03e81c5072e0e4c1cd838b03b6011402683a500ca28f408087b709322962032c04d143e009c1cf81c5030605f40b9817f0726161c52c8499093a124c2508a5d14ce11bc032869d01461f5446188d10846149c05640a3804e0e7c0c1817d02e6060405188230f9e108c29480ad8dde1b12032ce09004d013624781c501920e5c0be817f071601340018a2300322964526849914ba21ec52982b1053222f40568952809b05fc0c0860a808b009c0e2858d030605f40bf8591001201141d2804d036e0f1400c862702022a2c0328a828c4f071443f858b9526126454c41b7819216341cb859107162164158404d891e06140e2880110f6162c0db4045830605f40bf804d0faa0114461404d830605f402680430fd1076e0ed83bc891b169c54941db806e002401380c90b1a16042c884ab078a04040e0412f830a07140648397030605f40bf838b030223243f58829004a028c51186270032294c1588a4d0532255203ec12f001601f4530412f959601f62d381da806f060c0be817f0fd6010c4644027806e009c03e8019126d01f60038a30806f00dc09783fb004e003449d4037825e009c2c38591006e1022032c299117a010c3f14027804e00040324027825e295c246892700fa009a246ca5707f604ba01fc6c1007d04be36c848d0db204bc004800b151e200455e46d9801a1b62372c59d0ef11b66097818302fe004400980590c4f28f44008a488c1702ec51e458b89322a4a097c12f0b16001c01b85c794460064485458b801a04be0e280c9072e060c0bf838b15ca04bc1588ad30532016452b850d0fee010c47b450d830605fc02680450fb104be0c1817f00b200640978a56891b249452b4065945e00640324037924a00dc49341c581920e5c1c9839b0716071455243b98bee19321aac58d0b0e356a015c18302fa06043f3802b0f9d07fe0f586a283b729640058ac0836f2b244008a988093238402487ee834b166c2e940c9803e032449b412f800228ba094c17d02fe0462080c17f030211c405d40e387e61482031cdc900c5032600f8934818b045c08c82dd06a9018e2c08128804f009c0318dc90ef2076a031c59503fd009e031801d004d01a60be818100d221cc41080cb112101a603489f7018e2542034c0c9018a25ca016c50b0231009e031801f004e24c45554027836e009c4008063003e00b42c685810962164420e801900d2038c2d58a3881c7200400185ab153d01a65188a7115f62a4c57b80e3093621f2016c58d00c6009c00f8581096206dc40081d70b0e21ec016848d0b4601a456f8af51bfe04bc2e34069836e009c4008063003216ac51c8003153d00b603181b7126609e40d18692804f018c00f81db03ae16342c08591083a12c40348201020200b401385ab1555009e03180190b5628e453b8b010932009c0d2402d8b1a1604258838b072e0ad40c1817d15ce29c457d8adf15ea2a9457b829d0936189c016406980c60064286858d0b220f142c084b107160e5c15a806914d628945378a7714e60a7425083b913ed01a62c5840d146601a457e458b8b02164420e858d0962162c1c58397056a01a45748aa70c162c122c5c38b072e0ad45168a290c1628e2286cafb0b4a2be20e2c5a7100901a62c685810b220ee420e83c500d100b636d81c505ba1c940168dc70ed10b7e1ee883c80cb162c569406380c6006c372806503b60b7c080850c85bf0e5c1c582b115aa0e4c1cd86d905be030449640658dca019456781b703ae0e5c0be817f07260e6c1c58801150a1ba42e3811702320b7426d883d07ba24940048a4c8dcb16bc55286e50b8e1b9c374c5ff03fd1b9e5598adf03ae2b9c14c873e8dcb16bc552806515be06dc0eb817d02fe04bc573829912521b6a097c17d02fe2004549811702320b7426d883d07ba24940048a58820317f40ff406380c601964868ad680c71c7c2c08591083a0e2c02f81b700c624ac538406383ae060c0be817f00c6103456a8763040e1c946e380650fc21f5c09783cd09b60404372412f87ba24940268a5880cb1d8c3928dc7040e10340be817f030204bc03288b90dce0f341ee8049124a2962373c4db0146010c5498a5910021b9a372c1191565018e0eb86e900c61b943c1406380c60f7449280490779018e0be817f11d6018c46246e983061fcc372c207126a2b52370c5fd105d171e2c083930b0e0e2c2e3450d8b020e4c2c3838b0a191b660be817f07260e2c42687f48b8f0c54288802c8ad717fc41741ff905e06da0edc58102fa05fc1c9858707160c440ed802c836f06dc1cd8393124a07fa0dbc03707360e4c0ff84050ad606dc517458b8b5e2bb22b5c03707360e4c0ff8405000a2af2286c30f0ad500de009803703d61b8400c803703d6001c0098a2a80fb16442c3807c877b29842d38a5884170a1c10540378a1a00dc003800d144501a60c1817d00d100de28680370779070600c839707260e6c1c581c0877b00440068a3c806f0e6c1c981ff077a05fc01b43bd87360e4c0ff8801073e16340c185910302082c36083bd007d14360fd850c83832a142d78a9280d3))))) (q (q (q (ReplayFast.packedGroup 6 0x164408381a682f3030c1a480bd08aa11042d3877b0e061a3c31580070b3a07ec01780a50356097413b8365171605dc1258b6305ba04d408b81650571022635280b9054e02240bc439f84ee05d21a4c01f000e0d221b2c6cd0c510d261958b568187030c2ce8007122619d2187c5a5174908561ad8365022d041e1d98369022d030e0038345173d02f634782150c56001c05e839f061e0dec143827f0d8a007c5ac80c3004a2e22061c62b000e030c0838b61026a1a92083c0c30c56075c0a682e506921c9437f810702421a92362c62b061e0a1c347827f000e009400f86a5026a1b145c38b5702ee2d7a362c025000e1b14363c5a717151b16003832b02ee0c9a1cfc0bd000e0e7c00e8b388c53060c141807c873f1a3c3158007073d0ede2d38b36873f09fc143801f003a00943528b25166a2cb409a8177164d02f63158007003e007405e86c5167102f631580bd073e0c3c2d084730be618a21cfc62b050e0c3e0038ba30b4e2eea05ec62b003a007c3478215000e123405e825d04ee0a1c5c68b5d014e02ec090813516ca053417281070e0a1cf412540bd891a219c0df839f0d9202f405c83c108e604d45b28ba316ba19845dd814d070e18341db8c95171a0c3c17289588d8b168414384730be618a424680bc8d730b9c0e1468f800e00343198b14842b001c00682150d1e2c52348c5ab163d1a3e003800d042a18ca346c1ad054e069a319c5a71635085610a863303d2074233ac65f0cdf16ac2d38bbc8cbf2e942d28ba08c67001c5c08007042f169c5c14215800e08540f48b83042a07a40038216842b001c315821506972e0c10bc5a7170108563488215042e0ae409f807d03420d2a315c011000e2d2c2d38b4486d7167440d83fb03f622d420c83c30b9d084e1098011001a001c584421384262d0c0008bd0842700240018b12833f067c1b5860d042601f419983b3034206420cfc36b0c1a084c03e827104b20dac306821300fa09c42ca862b033e0952315c60d042601f413881948c4f169c673460d85461b1a194c5890e590c262ff830883730cc40dc42698aaa10a404f40af8c1a0ca405782688c430784456807c8c170d6c0cb81950596032a2f7cbff0bcf169c600446188c2334a2e3c59d032e174c12e85e6844b0e141c8822486130c242c9c2590b26096a2d9c5f9089e113427784a3013d06de2388ded0b2a0f640db83ae8a7b053424c87a28897158c31043a5823e046419a853c836f0e940db844a85b717d42cf862901ce02f412b82db01ae00e2037c989103615541fd80e30b3601bc13384cd0c76027a2c9c2c903aa074c40a80548b230a9c15781728b1b0b5c0dd458b875a0ebc21482288b0f046423a811c8b0304d43878019054115fe1c88395051505ae2ca850502d611422b6c09500b114de27887968287050c05d42a1854202ea0b5c5950a0a05ac22744cb899602ea294c1350d19149e2aa82bf07560ec42158595083a113427780ac80cb0f642fc885b00c907162ff80f7038a0552286c233116d13ce21b8035013913b606d874c89af0c4c18b835d03a112ce23583b108d612ca26ac5a9197d12ce2ca844e895b17cc239844c893b090435c4497802e0232249cd9905ce358a246c2db09ae1b7a23ac35f02e100e601c8c6c886303540464063886a018a211c08b0cbe17bc2cc862a877b17e4253845087670cc41ae807c873b372c3bb86150496110c306866c814721a42cd896b0146038a064c3f501910e6e23284d50d7e16541d741db88de076a0e4c007001a2c32096c66f03921a7c0964397996232dc24b8cb287271c9437f810a87170e441ca828c86ab0b4c675431988e208aa167c119066a0c4215ac5590abe215211fc30704b508d62068894845708ac22640ff82b613cc04f4025804a03fa115c0250ad908460128210836700940d94229804a1b52105c0250a6d05ae012816a83bb009411441db804a1a3a0e2c0250469070601286748373009411541b7804a15fa0c1c0250b65060601282ce82af00940ab412b804a04aa0bfc025037105f6012847482e70094469412f804a235a072c02501c904a601288848203009445540cb804a2202064c0250f1101560128054818f009431940c5804a10c2056c02509d9028e0128592813f00941ce407d804a0c62034c4551c21019601285f907b62514228841503b9018e029809e809b07cc11f86a0808b169c6b040438b3e0efa01bc40d079500ae12e8e128053166c6e4402789c60f32012c025004e1014492402580fa00941de8029001200040e08a268053009c0e280c90b1a16041cb818302fa05fc1c581810202200401482b5095a00da014c801004e04042d18063000200ac0144037806e0114063880900861f42015c18102fe02ec22980b904ba20040138101038a03241cb838b05220ac400c8a35145a09243a08dd7088228c2014c18102fe02e405d845304ba082c4008027020200040e280c90b1a16040be8129022e136c16e8029095600dc28680450056031c1aa8874808b060c0bf88f900861fe201bc1c5030605f40bf81810196204402184b2805328d46e88a2c804b01f40228025005200242e34029804a009c1a784530b4605f40bf8181005200dc51b8a270202200451a8a2d0b4a28e403180b904ba031201bc027006e04042468a9c806f0714064858d0b02) (q (ReplayFast.packedGroup 6 0x86e2fd821a85b30b642114159870e05623b4c4f10d0214e42c3476380062da23abc2810071146600285188ea716bc2d4859b0ef216b46d7455d8b5215723a6c00f000a2d1a39fc57102fe1e3403e47318a02059c08c463986161cbc0af8639067603d2389c01516891a262d787130b5e1a22396cdc9174909262d7851081bb04d428387bd109a1c7406e82488293052408f4035810e101401a805886d30c34412871d078e14041b483368e4f0f1c280874c8e3f1c3c05c840508f51c562d485af1b011c4e014863c8d13004c28842858b5a0a122b0c1e300f9152e2d48d6e896f372425b44c98b52366a1fcc01507f110662d784e087f3006c20c40ff8a120dc4185854a81b714241b880db01fd07761f984be81ff17fc18580ff0ac21a2207fc0f706161d3408f40db8a1203dc18580db023d03066e480c1035e132407f83d907f20772388c64d161a000c5e4470d802a2db2137c26f0bda0a7a385cbef0012314a37dc5a91afd0bb600982ec830f061c125463d8b5a18f2028c0e900a11b9e34c828e8a2316a46c944ab843a0742226c44d0a2212aa365c88f0df5144600c85110b4e00145b146358bf636da313c4050d9516ce24c82348a2300145af44a78b56189a235c635079d113628e8460885b101413343bb8bf211c46f684a9089a02fc25385108457166c1dd822b08d6119404f84a7077a155c21642c1824a0a94160807c8a3b16a42d78cde895716cc66643b588b2098428e419d850e0dec240819c83670ed425581b2873f0a1c073803d026d05e62fd839f02f10cbe1c786a4814f029c197465184ee19422c8c85510f616442ab86a7101d10f621e8cdc8a2314cc28846518d26182c423464984fa228a2d9c5a71995119e23384108b2716bc6c142cf859e047a277c38907220c42263c331062112ce1ce8de8889f07ac25a442d8c9221ac32844118bf216cc27c844e87a70f4c20886e6882f10b4434423385d2092a056c23308e202b41d544138826105a119c47104660ec217dc5790af6121a177c4ef0965077e21a81de85c311941fb410185c20fd42c783d9015a07041d540cb8c02164c26382ef05f6032c08043b387e20eca105c20b0d0d0eee1fe83bb0a411c262f98d648e0b07ac709470188b2098430846c38bf20c6226bc13f09ad1936004800b00022cf22b7c25b0662095a295c52b0b5215ba295c52b1aa90fde27c864c87db0fdc1f6809e8ceb0b9c33a44c5898a002c0008b6a898b2fb40028b12850b16a46cf4183835606b403e417d835606b42d08183050a01f2028c3f3085625ac1d8863b02fa121a025c4c50d85011e02387dd00962452023c04700a21ffa37ec193032a075c12e86b88df7177c2f085610d6908c637d85af04611bee60185ab17fd1be605b88a68deb166c37a86fb0df2004c37e46fb8d9e1bea37ec5a917f91bee37a859b0b4e303237cc6f50b2a20bc2d38bee8d9f006404442db84f60b6a094c7790432165415682890d9e096c16882fb02510bc613982f081a7053424c80d28def142408f46f58dea166c0098c0e8deb16544178bf083db07b40e946f380620b3436f44c785960b4434944ab898e12aa20cc9a1118210644b0821d10da0744031807e8de3165416682d304ad0b7e02b805903ae0b7a0b7c59d1a25043e03f801b02de043c02c46ef8d36173230ec61d0c951bae4a283d907ee027a20bc417013d1ba60018b668dcf105404f46d9800a002c58846d585ca159a35ec5a91a711a560028b5484eb1e1423140fb8b4603ec1aa827d18da0eba05fc275017d1936277809e8c43096430586ce8c3b187415941078712041a197c5f90c9902be19780ae83cf079c31044fd855a1af225ac4b51c250b6e24082da81ff13f407f457185fa1a521e8c3d104d1072600981c884d314bc134420f803a21e20f2c20f03c900ee21b803b0ae112d62d18267096a174a0e0c3b503811b4e2d58d408d93005415f46c58b5e358a347c5af0b5a35b22aec5af1ad5156e2ad855d0bc9132e26284ca8ceb0a6428f46258d321892250c5a71a99126e6a685a71abd0e5e1cb849b1a9a12646ac449b893612846a3429b998a0a6c65c46598d0e155c341462986ba0152204c5830b1210222fec4fb013d16463008650854f1a9c36942a1855e0a9c03e427585421132137c26f04ea01f225dc507101a1cbc18587ae88570fcc2cd86f501c503a62cd83f310d203a41d6439387320bac1c943ad87620eb4215822888eb00bc01988b4836301f40b981b10321110665a85a719610dd61ba879319dd0fae09a8056853f1a6414f43d18af6160c1e843b58afa162425543b387d6027a1d1c5f10cb105f6074817d082621a205cc13501710e7e2d182770c16095a0a2c059028a016a1b2c387071e09b418843498bfa0c62124c55f08e908ce2ca844c831f14a41eb417984ee2442067c4e3019d056635882af1135030e2728dc71bae0ed205ec22d05150226044800700260bfc5b640898c56001c0bc8ba101122e1c1cf830e811318ac061800702f21a3c1a48ba1003e02f421d860502ee16945af8ba5026a056435280890d9905660bc80070c56030c3478349174202f422a85a5174a05dc5af813504ba09f41b2883b00ae0f741d9818f003a0ae411981a7052209243a0873902b21bb425d83a28767064c0d5801d05710d960f8818b02e6) (ReplayFast.packedGroup 6 0x28c3e087890a7a0302074c2e5000a004c05181c9172e26246e784db0e821bfc36a80c1803e1a5205dc005042d00e602d8005076e0014009801f00b602ec22680390182072434a8b91029a10342d58b9904320734092891303aa0a8416e81a71bd6225c27481af0f11030602d81e500720014005850d0b361b0c348403980b602ec22680050026079400f80390d2a2e441228b928073007c0608219111a073401c81d481a7001400580e91615030600280c1065600140748219111a073409281d503ae0b746e7873b0e721ec438c8377031206a40d382910542034c5db40e98f8a09143e840c1976a2d741228bac8177079405d81b710c2072205dc00503ca016c19380050026007c02d80e903921a545c9814d093216ac1ab8b990f1204c409282a1018100e600f80e70902167c39b83b106260f941c380390175093e12f823283cb13e41764101881a184a02dc01900b630ac0808d171a062db40f28cf905ce122400f8ca3000e00041278d0717de04d405e83d70776344468783d30756124439287a88913016c0808d171a062db46158ccb003e328c0038001049e341c5f7848907023442244c48b08a610b20f2c05b02022db4000824f03ca2fba22ec62f0e390d7e08c835f065d0bde16382f70e1d016e3f1801900b50eee24080e70e1e1d5c163405b8fc2006402d438188e210b202dc00500b61fa425b845d0fba04043e7801f16ae1f6405e83bb089a1be45d241878be611cc05f40bd826a076c05e415187ba054202dc019030d00ee01d805a830f1f6c22e87e90702003c24487cf000a1f645c08b4505ce007c5ab83ab0e4a1d040c381c68757138c37f8dc71bae12c41e680cd089a0f74229870f058e0eac169803888bb040422e41d985ce076225bc7e9091107960f281ef0c5a124426b82b8891300145ce446f8b3e11bc6ec445d800a2e9a225c1190896161a221c3f508b90f4e1ca857f0d490e0643083808203040468181010fca04046c0859b096d04e6221847d09b60f4a080c1010f36344c2cd86528267021c202813500b210dc3dd4101827204043c380190b3637743ed41018f0e04cc0808381098210ec043840504ce114c26687370912113400c83c50b0a10dc335871a89130b9427281b517ee097c0a687ea8703002c002848882030404615813980321f82080c1330fd2006408080891a0d04063f9815707ea007c68984bf07b2328c0808ccb09b605342d282e5070204e468a47f38fe2341c0068bee8fe300643a747ef8bee22623f4c0190fd11fb6009800b18191fae00f8cc08fd3028c3ec47e78016305a3f2c0131af904ce0998d030fc700640028b868fb3004c0028b8e82671f6467c81330f371b3c68341338f3604cc688479b8f36343c00f8ca3043220940ea8ccb05ba13942ba80291a291e6e074879a8fbb003c0028b448fb700145cf47d98fb200643ed47d98fb200643ee47e1800a2cc23eec50d0f9d1f6600587dd0fb11f7e28483710232158c2c347dd8026218460644c1800a13023edc00517011f660098d628faf003c0028b4e8fab16ac2d38d1e8b6f16dc6c2412d89d204b23d5c15f022d19963d586648fa3002c0028b168f83004c3e047cf8016001458a4625850218923e6c5ab0b4e37023e2c00b000a2c623e1c00f000a2d222e1c5c31ad91f060028b928f7f16ac2d38d8a853b0a745cc47b9802600145c84621880a06321ccc00b001e2f4a068c8d901a20e62096c62102591ede06187408f5f00645c047ad82ce142a197c31106620cba3d5c5ab0b4e36e23d1c5ab0b4e331a243c5850b12121a3d0c59d025e173a373c33d0dcd1e6e00c824e8ca73724329424f98a6000c5b6423f8c020c1c11f8155049e0f1c27d84ec8dd31e6c5b940bd88e202f46e6452780e60faa27cc50d0c990e6e3748c4a836f11c417781b70a4e13e42c7839a86ef0a741bb450d880a021c0f788310a1a016a2afc5830af6142a258c2e90acd12962828135094a0464225812b08b90e9625f8509074907060e084b10abe04623cec3eb00e20f1a05ec2c705a602f2259c4e309651e6e0018c5a80df03a403743198b3e17cc18c446788e2099a1ebc3f50a52163a1d9c31f09b90e6e1eb814307360eca1fbc15b00ca119c1fb441187ee11a4208479988260fb41eb474f90d210ac35b80e283b307640e14457906a115a3a5c1d71b961d2a2a3c74f04950a6e2a3829b19651be614e86f88ed318f43b44797802600345f347958b5236823c9c5a91b751e4611e82b88ec7000c5ca47118e222d040028c4e8e23003c3b1464d8e221934002800f16111d26677800b17f91a5634a87488f1f0bb43cc47899a1a00145cd476f8ede2ddc0008bfc8f071e0c009800716d11e165bf800519ed1e0e680800517091db63b3876c8f031e045948013165d1e06002800718511dfe3bf8b29001e2c8a3bfc005000630923bec77d000a002c583477d965200045e2476f800e1dba3b9cd41001a300a3b7c00d01122c3a3b6c7a119dd1da63ca8cf48df3053417484e907011bce0fa84f28c7b16b42d48d1e80571d0439282e7038e092c0eb802a8c43102c30944c58af21da223ac5fb0c41041e1c3810680a3166c02843f18b5e18f21cfc39f0b7506961f981a485df0fc417741c9839213121b5c0d70de5070622381c081ff11d41b540db81fe036a211c33b0df1))) (q (q (ReplayFast.packedGroup 6 0x10640ce8207042e16a42d787e6840f166c043842d080a188423b83410bd612520cec217033a18842cd83bf046906763a98217046e16bc10385a91b5a36040ce8c16846f16bc25c85af085a114c09c8199040e0334088851d0eea1c842a442358332002c11842238ef20fc20cec25f03b1049611a819d0446075c709812507e1088e26a85a903ca360414c8818824b053411a81250b46066413e822303260af400a87a68447168c09782230d6217942ef841b0b820eb20cec237033a157211bc14d0b460fcc21580e304ce0d0420b8017078906760a682350b5e006c092c4e1097206642d4811103ca36040928dac829b12041bd80e70b760634143819d0b920532092c2e709c60e743918124826f0e7c09b423582f20fc2115cdc71bae0f343ad80cc842f16a42d78d128337066c474413786f616ec09b82370b19083e4508660840f16a46d842058b5e36920f0c1e103db0c0403e41e58b5216bc6d841db8be218920e4c243053506fe2e285c2836f1e5c3a441af87321c2a09bc287026d062600e803882d7076c115414d89a60b6209cc087080a04d402c86f3107504ce18580f70e4e1e2a065c0cb0ef104a6174839c824b081c210410185ea07b207cc59b080a18b40f783b100ba174c29c83350d3903a620683028197086c16040a7882a0fb202dc03909ba0c7c01cc039029a016a01cc03902721e6a02dc05b00721f5468a405b8f3e00e601c818900321e0201cc039003204cc08040398072016c0948445055a032c0df829701d203e40538019003e04042d3800b001e00145a58b1b08e2160207cc0f90c020a9c2c881250c9504a60808189002604c2065c1890072016c06582ad01f206bc080844512ee04a407482dd003e05ac206870909fa1a7c35781b709b60f3c2d38761106635ea0dbc4c510aa1a042c380b70529062601c818900b5029e053887a835f00e402d80cb025203a415680f9088a006414b8601054e1644325812500261e120c4c6011b6d032e0c4803900b6032c00280190695062601c810106121712092c1db056503a615680f9052e111430080e90b2e0a9c30e845a8197032c0928250812f025c1f5413b8e5e04ec19e80f5011a0bca0b5c12907d1016e009805a824b08640e6869705461b2c03e405b80b604040028019068d044e12287a280b7040400c8005068a00141db8005001600e40b5801f12ee016c092840d0656126444a85a7177d016e2fd897702520ab4089815904b615bc18a805b0c6505ae002866e829b18d401c41138bea0ea2080c787007218d400280190cbd020e2ac817080b70fd40ad83d902261eea01cc03901060f9c02d408380b600e4041805b0072040409cc01901120dca080c019020104162f583c48203040402d80390b36244c3ea410182d6007c01c8139039206bc080805b036e000c0a6840d031232ac5518c9f112a138c1738551079e11ac10287610eca372c368824d0496071c19281048313103424c8245046a18fc22686e909b604d41af871c829b00e402d8d19194a315467d82e70a7a0534226410180b600e410c801f03aa06dc16e80030b56079420681010086062465584b3194d0626206801f0932225412281890dd1040669081011951079610c81d505ba007c68c8ca518aa14f40c4c1890899072609c81af00b600e41fa815b0b1e0f643dd84150a66143c17f83d700060c820dbcb7316de16cc5a940bb81760ec20d7c05b007206bc00083a6835f016c01c82fe82d7016c01c83628273016c01c859b1b921f5205ec42b017904c62d585a71b3d00e600c8038824f16ac5eb40bd87e6099c2298138807300e405e877d0efe049c3c040bd807202f43c187110db2049e00f814c817b00140098039024e02f40e482ed003e037409a8789030e0f4c5cb849104be075c35c81ef16fd02f601c812700b605ac05e859b122604c20b5c005001618ca093c05b024e04ce0028013068d049e2cd8133000a00e402d8127003e05340b585a70b5606a66e48bbc824f166c002800b0f8a049c6e48690831304d410781cd0776046417b852d0a16155c2aa80a882d7001400787c316a216cc59d4127964208d424c8126829b10140438621026a0f4c2798058826700e405187d102661d32098c5ab0fad040624c889481d305ac2cb40d389fe181a01cc039000a1b1c02d406588220192060c3f308cd02ee1a08417078900e602d8039000a030405d877d0efe1e0459580d3166603a43108b3881d30b946e78741085a030c2388b3481a7028c3c040c1800a0c9c02d40bb802600e402d80e901760b9408080d303b60bb43dc849f081a136c6f5814d0181034e002801301a61f043dc801f048a2d52069c0d3000a003c3108b470f860914093c01f065504960028322820300140098347024a0b94002800f0016166c0938dcf0e82371c098840504ce11c45a381011bba2d42098c005001619343e8834902022c82093cb1d07022d32092c2e5000a004c06981250f821ee45cb87b71b9d0496172859b080a099c22981251b92049c5da8ba91772373c38b8100824f049c20681b50606097c5e141279762049c5d64125824a16ac5db41258b562ebc30c8bc081a7007c06940e9800a003c005801301760b9407481250262072417684ad093e123c26d801f16aa20e41fb829c82630c642378b08824b03a41728013106a) (ReplayFast.packedGroup 6 0x33c12d4255826a04e4202852104a212520cac135042a0ac416682c9017105561788155060e09b42b0879c82a30de46a540c18182166c48985a5094103062cd89130dba357a043c0c10b36021c05141178bf60542027c13504ee013c0ca80b9032e0b5c0b982fd042a0952041c11d0106045a138c08d023d096e2018d44833f09c413c85fb09fa067c12d411b82d2046a097c1ad0b3a060c09786ee83ab1674366812f03aa064a144c6450071067e0cf836103060a2213fc50512d50866013868900b5079e2ce8195032e07e40c141d58b3a0b8a069c1cd01a60c220e6c189043222340e680a903aa22b40f3860d062505f62d0827f02fa0a8a054c189043216d405443098312223410c8631115a079c34686b486072ecc4898bbc85ff2e3c0288b4485a319ec33c867105a10bb600b8440809334d42d38d32808f011c02489d2824f003400881268177167405d42e3830604bc3a842e1848604aa115c02b09c608aa124c01304910b662d58d3685a307544d183da8597351c160c5a71aa90aae0c28188854f1b4c69c42a5801e318a14dccaf002e2dda142c713184d04ae095826380260512124c05b000e1c3210bc0270985080e09a84a50a0a112a0fbc135002a006c0c3419d80e202542fe81188337066c13680f1017104ae095824883370bc409a857100fa05fc04b412b825601440fb8027001e016a095c715049204ac00a80510b5e1f72095c0270c6a18f2087c21b0bf214140cd82f1026a215438e83bd00fa0464251809300f201ec095810e828b009c10b41258b5216bc65f4027804e16840ce402781ca009c0fb829b0249021e6ec846508860bbc1fa841307aa0b8404a8144809b013401dc02f03f6101401d8086824b098c10181250b5216bc135c0031741098e1318203004e0664052802f03f60e2c168828d06760d443d3404d83f6189c02642658066015a131c0270b5216bc0fb8009182d08f600180091629089e5d08001182d088e03e85ed0f410886183811c84172d14102c00117a5080e2ce822283ef16bc28a412d85d61c843af87b30259079631d850a83c3000c58d41bb901a141c3de8221044e082a081c10303d20744132826b0421066e3008151855605420b7c003171d056e15586b11135054617e825a81c7038c5e980111819038e006800918f102ee1f9842b0176038a0a3c15b00c9009e0c280270b5216bc0b74027804e050648983f0821b244c66141038a7e07a41528595032221740e88257059606c413140cd8582051a013c0e5004d024610881d503c20742013c0270b5e16a413b818507e205bc23a402788320a5401380cd0b5e16a46c085af0b520f2400b8090819b16bc2d480071741019e1c8838f050607dc1be4027804e0dec0fd80270b4201442d485af00ce003460b4067877e0a12027c2770b2a095c12c835b026a0bc405c80d70de206c435240278b3a066c0138383004e144c0278293053607ec052802f114a019c09a829710760fac0a083d1047a142c03e8557020e1792033c04f04060a9c1718027019a02942d685a90536019c18b8ce504ba0b9c3d284e903ca1bfc6e383df07c20e840868613141e151c2a780b502062222066c51b004f0b8c153804f04060814066859309c60b9c2d781bb19c204d449f87210ebe071c0a88026837706ec3d283a11b8e009a066c5a90b5e11540668d80840b080c15382e3009e0814052825d05361154200829305ce150c16c8dd085c70b8c14d856885c70a9c101804f05360b8c2d48d8d1b8a07ec452802f0526186c674813510760fac1ee823d00d201f426d845c85c70a6c3c942a78a2e0a9c101804f0a9607ec052825d0b5235dc271845500d218441ee854c85b310f426d8296854f0a6c18d4297826a195c38e429385060a4a101c5af0b5a014410182a71b2d080e17185a905b2014414b804f008206146ce8d7f04061ccc27185af05ce071c39182ed1b29080e27182e70496070c3a0873d1b8e1c843d98027079e1084336841f040619ca027c59d009d0bb6173839c852f0144264404f809e066e15383f0809f16bc0cd804f001a302a0cdc04f0b5e0a5c0cd82ed001a307a176cda518320f8c17682e709c6009c41e874b0ec10bb614d8db28337013c2d7829703363054006804e83370a6c22a82ed001a3074066c2e709c603341ce877b0e461c0c0cd842085db0034609404f809e014437d404f8b5e01446ca805105da013c60642ed80a2358a027c0511b22014417182e71b1e138c1ce87610e46009c02781c685c7014414d879485b3014436242c18c121a9215ec07d018e0ace0b283c6854f09dc23a42a382e6064a14ec54505c6192403e429b8c8a0fc2048ccbf0122368a14ac5af05290a5e0068c048097012c241429580a214420ddc523108101460288689042e0a541f8404d8b4610140fd802f114a173c02681ba852b38240284267885a10140fd84250149093600d81350e62094400a8229049909461ff856c849b0b1c07d870e846f21142d1819707ca37320f2c5310e2e08ca056c2ef07ea02b42c74125802e06642d485af03ca04446c08d6b0cea32fa028c3f100a2166c3614051824a039402842358ab6193a103c5df0bca10cc20e41258b5e04942cf819d877e0fc2092c051042e03e42d487e680a301442ae819d0b5e04920cec55d033a014602880a2833b)) (q (ReplayFast.packedGroup 6 0x1c403e82c3078d015e09a8057006609f40b98165020e01fa03ac06d090a1d52019c1fb006501ae2d385ab1abd00ce03583eb00661a8a035c13503f600bc3c883ea807f01ac09c806b007e008409a8015003601d403c811900ee157c23e875480f300fc010806b00ea08fc17a801b077604d4128802d02ce01c41148de705ed01de03b802100ea00fc09a81190a1615542ab85e480ef00fc0108075047e072c2934075904a0c3403c83c680d71f2c03a82c700d614d40f7883a80d700fc03a82c700d6020418082f50172008409a81ef07d61e3403e8831050201dc241855f0231025e038805880d707bc0108075017204d404b82c7058a00fc03582e309060a040e8409780ea02e4163806b007e008409a8015020208fc180808f05c6120c140807d03c6025a047c5790a5a161a03ac03f004201d400a81d301e20da4080810f047d01d60f780748103008438e83c70a5a1eb203ac3eb107620c403981de80db160c29a875480d707bc00b83eb107620c400d81de807f262401f81150c5900fe41883c703960fec41d40379a7637446984021826a00842828203071a0462010c13500ea11b42348021033a016401b8167030100de09a807508da11a4010819d00b2015c00d8015005a0f1c426811904d201fc0e5835d065d008603a846908da00b409a80dd004200dc01f80590062026405c809f067213ec1de871d02320a5c04785630396179201fc03700ea11a403581ef01ba00b401f83330cd100fe01f871c80d711a409a8119007f13ec0c04037807e016c010801701e6037403a846908da11c4016813507d620ec0e980d901020f7405c809f09f60ef438e811903820cc40a58451052e165441882010282096c088806b1bbe1d7400980371a7100fe0108135007e0994351403f81e600840c8801701ba01d4239846908da00b409a81e900ce01b427d809f0132016436480c5086604cc1e3820d01ea00fc05c402181e6008403a411786b234e2087c1e303d9008601080dd08d200b409a810f03de07f414b84fb0892111c0c080590a520f0c08b8161078e04ce1b085dc822f07d40fe81ef005a0c4403e83c701da13b405c82d50d761772087c0dd005a0fac41d849103be06041c4883109f6058c16740f3807200640ea81fb0712124206cc3eb086a20ea03ac02d01e607dc0758135058e12b406c818700ea07bc0e940f38bb601d638782c705a62034016813501e60fac0e9804f078e131c1b08389020e0ae403a85e481e700b407981fb03ed03ce38782c705a604d40798039031605cc10a8107034d03ce079880d005a1c3c19c829709e213ec26d82c705a604d401084a901aa036407783c7095a027c16e83110c520d8417b802704b6199c16f83c3085e178a079c80d005a1c3c19c829709e213ec1638135002a005c01880f300b2027c15f843300da041c07a83c706c2178a07ac4310bc501b61888082805b090c158802d01ea01b4282810f0d0101b601682b1048601b407ac12b04b501b607a826d0562090c09a881b13120fec20584db00b220ec0c7808100ea05fc00b8031022e0bf416383c708a6052c0958111072e01b43718777087e14aa07ac135017203d41fd80590062063a07ac2b1005a0b8412d40d78e1e11ec05c404f81aa04d41f581d300e20ae436f8389084d00b601680b90792035c027813d0e1e134412a40bf880a0162027c04f005a02e409a82f10ae202fc12b40d7809e00b405c81350c021a4c1788571017f0b3403e404f805a02e409a8395009e180434980d703361a92027c3c9009e08e4202813c809f00b412c82dd04ae0f24110823907ba0e5438780b909a21cbc17082b1026a0dac06b80570d4a075c117823b002a044405f82df15fe136c205804f023102fe6948d2f1a4e16cc656404f802a125c2f1402d879204d41368273009e02fc2b8807d005a08e205fc5ff04a608fa016c389009e04cc1e48135017e15ec077802d02e207d43c6402d8af6160c07a802c817f04cc05a80bf026a046406a813503361d5205fc1810aae09a41c4826d02fe12741f5404f826602d4139826d05c20ac402781350c02055435f887b0d0214dc2b880d909b613ec03e80bf013e0b5c11c801503a60ffc1e383dd00b6075c16e883d00263492099c27304da04d416381330c0211a42b8807d0472060415a84fb023104ce16383c9060e09ec00a8017026608fc129819a860f09b409a847d0a6a04f441d857102fd09ee163827304da0f2409a827b060e04f439f430784e609b409a847704a2027c3988167047e046417e855500fa024c3c6822f00fd09ee163827b060e04e4241430785620b8402782c708ee1db2171c5830af6142c2c342d782e200543aa4239826a016411c883a827b04d42ff85f5047e094c17e870f0172134424185790b0a14b429a813d0ed6016211fc1350e3a0f1c2ac850b0b0614b429782c700b203540188754844304d40e2830704420f1c2ac850b0a5a14bc163870f10760b4c13981e300fa041c40e41558c0204d42b88155047d0ac60278188821f11a409a85050406129442a810f038107de38782c705a607dc17b8ddb05470cc43ce4067852e064403341d380620faa0e8c1d103a60bd41084191827e0e3c1c28173050609940c840eb85ee04d438782c7070a0cc411680eb010509e612f86051a9e10ec07c806f1a4e) (ReplayFast.packedGroup 6 0xc62fd815a805b04ac6994021805a00fc01a83eb01b200dc01080310172015c0e983c709de0274019838700bd00ce01880350172074c1f5813500ae0364016803f006e0f1c277809d00360cba018c021006e00d406c883b07d600fc01680550a5e027c2ac83c706ca131c1c4803103a6017c04e4031805a00dc01a80211076015406c852f013e00fc2ac83c700660d94198828b058e185c6b24021806e00d441d8033004200b42c1857b02da01542af83f5009600c41e3804f058e11e42bf8053066e1242027c031078e00d4027816c8063012c01b803502da0fac019803f005a0d9419884c705160e2423c849100620b1a025c16d0096015601b803f005a1c741988296809705b4010802d006a00dc41d83eb007e0f443ce80730586131a01bc037003600cc0c4803501b220ec025852f0a02027c01b8015026a0154265802d032a01642678189077201e40334059806600b401a80d91076012c2978501013e20d401b816d05460bda02ac0370096140401a80d9006600b400d82290f3a0eec17c82f6806f00d406c883b009614bc280809f006600b401b8229058e03ac07783ba806f00d441d802100660624025821909b6016c06c852f0a02027c0b6825d005a04d441a80eb0afe014c22984910026005c01b82dd0105012e09a811900ae012c09c805480af00d406c883b07d61c3c05c816d0a6a074c04f816702c602741ca86de80ab04d408c803500960154163804f85a6013a02ac71d060a0be409a8119006a0fac019802d00aa01f41458241053d015601a883b0a6a00841ca82810922120c2bd8336809704d408c803500e20faa01ac03f005a00d41c2804b0e3a0c1414b404b806a012c2ac85550aae0f1c1ae80550b82178a02ac035009615641e382dd0aa6155c2bd857d09b600cc01f8135042a0e1c010802d00b2015402b80b900be00c43dd405f802a042202bc45303ae09746ed8621016a187c06f864f00be00540c4805703121db202fc18900b601b402bc68f0256071c6e887230392091a02ac13500a9012e09a804b0b061614296852f00ab0b1c02c8031026a1d5400d87ba8097012c01a838500c60c141e3816506da04e402985f10979014e1c3838500660084016828b01ad012e0198035070e00b409a898907f6206c27a84ff00b214a42178031013e0b1c05c84791bb500d601f802d026a0154025808306660c443ef803500a604d405f804b026a01540168021007e00cc0c481d701060b741998311043200d41ee825b00ae136c2c3857b0af204642b281f50746120c3a1403580be01540108033031200b409a804b01060ccc01f831104320b7402d805904721eec03e8031006a0b1c05c8453011e097414084830af6161c26d806d802600da02fc055004200cc0c4802d026a012c0418333007e0c4410c82dd03ae16142be85890b0e136c33b850904b6015c1ee8059087210dc04c85cb0a421d542cc848280af0f3441e875f1a4624fc694404b80aa005c0258057045a01b202bc04b02c6005c019805500b600840c4813500f6015c0768281058e04e416284830b121eec1fd807700c5015e019818900f6012c01f805500be00b409a828b00fa1b5c11c823b02c6005c09a8057013e0b1406a82c680c700fc010802d00c501ee025806d81aa02e2031c50b052d012e01f80330312015402f802d026a0f1c08c8333062213dc280804b017205b4076809f00fa08e411d805788521782025c135023200b41e38333007e0c4427b8055004205fc07682c905020b1c09c804a80ab006c02b8339002a00cc01f802d026a018c1e3832f0e62015412883bb04520bda02ac13500c6046401f8015005a0f1c19784f7004200cc0c4805700aa01b403cc6890ecd015600a8589012a1d5402c848308520a0402a807e80db04d40318119007e005401683c7065e13dc398867d006606240ca8057013e132c0bf82d50c9e019a031c015026a018c036809680c7059c0108057026a018c16b809f04a202542418059050210a421980550bc101de34480758026045a031c063006600b402b8339026a132c0bf883505aa0bdc23b803301560624033868900260a9a033c1890ed1018e0b38021005a015c19c803f052e142c03d881a80af005401f802d026a1c3c05c816d00ae11fc00d86a5091a0e3c2cc81db06220f1c04081670f31015e00d8015004204d40fe805700da1c7a02bc70f007e00b409a8059012a015c11480710e620c441e34057826a0164387802102da120c2968071023100ce01f8021005a04d4019801500ae1c7408c816502be0cbc126806303e205cc3a1827d017205b42758209090601c429a805880c7015c38e8135006604640b2803f002a00b40af832f05f20934010883b0f1a0dec036807d04fa035a02bc033002a008409a80570af607ec41d801b04ce01d202bc033002a04d402b85830a5a006c3aa405780c620ec01980770126015c03380210a16027c0b6827d018e0acc0b94063806601dc0498067002a0084297859d00c6142c14988a5057901de09a8d0880af00cc00a8021026a16142c48251012a016400d84290eaa015c24180b909d616ea033c033026a019c27f807707de15b203bc06709ea01dc04f828302d9019e019801d007e00b409a811900ce01ec1b84077806613d404f88c1006605b4284802104fa0f4402b809300e6)))) (q (q (ReplayFast.packedGroup 6 0xdc03d803e813307bc0f58be6812f004c04b40959802008466a407b81820d6404a80c10b4e0044003800d0026025c0438b7b1802191463481e900f5025e3b6801500b5025606085a7010e0d640068c010206032c1ba40938b2e17e4043406d812601b401780d280db01b40c4409381ca024c1fc805a8127004c08b83f90145023e02180878dba126a041c6af046900c61c380308103147c095407f8b5e01aa03ec675025501be043806e8073007401c8175055a067a030c06100b501ee45980210322053a03cc4e7096101de2d7825a80e306dc010837480db07342ce859705a202a2022c0451a9d0196072859d19a6198c69382eb00e234cc3d288071b8e01dc12e82870d8208cc0a8873d0f6601e4336868b00da35140d280651a72351c22a854280db01b42984065850e167429d85d308660194320407799a601dc03cc4e71a8e01a441740779a4e334c175859d032e075c0e387230c2a01c469981c30db60aec0528bff0f4a1bfc0c2810b0cda02bc2a18d47046e01ce0068d3880e3194413b8d47032e139c0eb839301a2048422985e880db198c1ee806d1a4e113c2ed86551a7101b61ee82eb00da34e41f18bff014a097413b8d33049604b439e406d8cc612d4233835303ae351c22980d080d317e432040678792017602b8d3900960044631404b808e096c0108cd309ca012c3168d2700ae34e40a884070eea1dec390870300ba33c42ce80a50e6a09dc699404b84b6015c69c804b008e0544034805d07ba33c42ce81fb114a0a4c111404b80ae00846698d3906c20d742f2840b02ba1d843bb84070095015e0268cf100ce015c6a340678b36244c320405d802634e402bc42d0b361014229800f18c606340a886dd1b6e35343bc85f704f234ca027c0ff19e2015c037804e80af03fc029ccf10182013a025cd4b008f205c320403f8bb633c40278381054900be01f802f00ad00fe344802f004e0eca017c02f0a1212fc0c4859d008e00fc36681d5018e1bdc1b686850b7a1ed201fc02f031219140cc84df009600fc0938130805f01cc00c8189005e012c02986cd0425014e0c4805303f2011c02e807c80b317ac3da4053831202cc0448dc900a6012c098404783e606ac0c9402f8b3a011c01081fb005e029405988a50356031c033828d003a08b202bc05700b200fc010801106fd015e02b800d00b300fc025835880af179c01fc03f00a7015c02c8053097e320c00c805580062e72029c05900a617040c481fb00ae0064025801f0f6a01540368c1300022e72036c0a706e1015600e857b081205c41d2405380b206242ce806d00aa14241b88053023a0d0c2e685d50d09015602c805500db062402b804b01fe01b46c740598312015c2ce80590c8a01c46ee81d5060a20d42ce86cd0c8a196c0cb804b01660f0433286f7003e04740b484af016202dc26c86ea80e31424332405983aa0164038850900b901c6182868506da047a02cc5bf0f69015e02b8189079201640ea805d860a1aac55d87b50b7e17ac3428501003a107202cc057031207ec02580e280af0174006807080ab01cc0c4805300e637740c4882f009620d40598047032e22940c9828d070a1a6c09780570d0a1aa42eb85d500aa0a4402c405385f20c1402940738b3a0622038c04b00ba01041e48189106a01c40ea8d930b4a365c2fb815880e3012c0c488350b3a011c0cb88a507160a346c980c70d36169402b81231b2d0176025805d181a06242ce80b3171e00840018c7880bb0174036c02103121674059862a80cf17c434c870702f9017660b85a518360074144403f80ba00fc678405d8096013e0098d38809701740258189009e00a43204063831233c202ec0290d12012c31e404f8b5e012c0c4802900d5012e37080270b36012c02785a70b5637246af404f809600fe013803e8097013c00c805d03aa11dc02587b5020a021202fc23d0415016602c823d040901760278737090e007401d81dd05f6107455d81e7084636dc00f85870cfe020a02acabb034e17940c1867b003e015447a404f803e013a02cc72d17422d145c38b9f076a2e8a027c59b07620ff41d78019078a013c0d581ad018e166c1d88db703ba15ec02ac01d0342081c33c8270809f166c1d883fd085a0ebc00c8db703ba007444e81930b820f143da857b065207540b885dd0cf60522025c1d5060a0ff4114850102361ab405b86850b92384a023c5ff1b6e090c095804706161f1c0c48021036d011e39780f7059217fc18580550b32167414786e706760ce41798659008e013c2e881810096005c3c7404b8e5e03dc164828f070a012c0c48153056e04ec3238643002a0d541e084d8809f16e402e40478e5e03dc16480550b3a1b9c2cc828f05e60ce419d8385009606240a9830b0dea013c2dc80470f561a9c15b40478432026c22b8046809f01542ce8189009e1cbc07b82c90b320a3c37382f306720e140e280db0ba2102413486a7056e18e411285e080ab1cbc07b82c901b615ac02786e700aa015c19c8835051d015e2e985cd0866222a02ac0f7061617fc39782c90ad61b9c341836703121de415b80170e5e03dc164817f003609bc116828e80a7060c0c9404f8e5e03dc16485ff06162504343869b0ad60a3a025c5ff061612ec0dd403f8b3a37243204037801a2ffa01ac003170d00ce67985a719e1) (q (ReplayFast.packedGroup 6 0x8ac04a4057808e014400585ee809b0144030404780a20134023818900ae0c7c2d3800516f5015e0c48056808f005c028804d0312018400a811100de096c0108461008e014402b406180260b2a029c6b315761554342404d80d60132021c01b0699010600984a702261f3201fc1890b460064306801f04ee065c352833f00d6033201bc02502a1004e0208013008600fc489859b010200da021c041002600fc01b8601105e0c7a020c041007900de01b82e1002500de01b804180261804021403f855a11140cf8188806f014c03b803c802700dc01e8077002600dc01f80410d7a364a020c013049100de0c48037002601dc2db4013808200dc009807b063d0106095804105b2004c095804100ee33b2020c0430bf21efa009c5af030a06242d3803f002634f201fc59b122601043df8037007d010601f80370b36244c2db403f9b6e17e401ec3f1010d00de00f8036807702240304037807a00fc01e8019007a00dc0c48041003a022401d813080bf017c0f08bd480bf00240008b4a808300f40c4859d122600dc2d5803d006e06242ce80190876176400085a7060500fe03b8188806f00f400c8041007e00dc01e805f04fe0224606405f808200fc01b8065007a022402f8071181900fe01b80ff00c900de032803d006e01f401f8d6300322e0401b85a3000631bc36181be807f00f4020806500fa00fc6068019182e168c2d2805f0d86306a01fc03f00ca00f4035c01d007500fe045803d00fa0074619806b007e01b466b802100b901b6032806d05ca1e9437f8ddd0ace13a46cc407d807a006403e408b803200f203ec089007901ae2ce8065831200f2020c041007a01942fc801900d60004187406b8032089a032c03d008720bc0c4403f807e343c03b8664807f0aac01ec03d00ca022c0368043007a019401f802700b623041248dfd00d501962d7803d807a019403e831d00161bd4489823080fb019401e85ab01821674489877280cb010c0328147010d019603280c106e9019607f8042807b010c027804317fe00f413f8072807b2ffc032800b19e200dc693800d0002002469c8b7918c60bbc2d1847102861bf401e834e80cb055c6a74043808601f40488cf100ca2ffc006809280cb010c03e809119e2025c0268d390022318c03286e11a9d025e021807d012233c40108c630022024e69c85a30125024603e8043011f0614124800b1a72015c5ff407d811e010c0368091007f1a2414c80270492001400782ff002a00fc028828500fa322a01fc037092600fa048c043042d01ae0138249035e01443f6806a811f010c01b8d27011700dc28140438b5e010c2d3807b011601fc5bd85f902d5022e2d38cf30103004c1ac407b80fe01de2fc882e808701dc03d8027008501de03b807b0102168c0008003004e3774022802b0b4e371c03485a7004e011429883dd108a31a2040c00706b101ee002831e80e30bbc2388237015a03ec0a1406d80e21b3c038806d065a01ec2d1806d0b4e00643d186c30f9101c6038844080f701b40c4845f00e316bc036c06d09aa32c2036c1890b3a32fc2d2810c80d733c40288d0680c31d8c63d405d8c5605bc63c4043806e197201fcd39010230ca01bc0370036066408885a9004e16bc28c8d12806f006c2d485af0b5a36bc00d802700c216a42d785f91b6e004c6c9402f8372182a00dc0e50312010c0728071003500a60178044803700a401b801b0e52011201bc01b008a00dc014803f00da096c226873700ba044402d824505da1d9a02ec01b008a00a439b80150ed9006e021802900361684292803f0b560efc3b94043811e00a200dc01b005200fc2268043006e00fc036825b002a005c0888047848a1102021c76d0086038200dc06d04b600dc27180470052008c0028001000601743b6844d00b633b4021801b05d233d42ba8c9c80bb00a42d0805d0a4a2f2a02ec0290a8204dc3b74047808e00a40128097022d011e121802905b6009402e8015008e0e6a02ec029004a016c005800f00b900de01f8037058100a601b8029058200fa014c02900d60c7c01f406b80d600a40a8808b0b3a149403d8cd1001a2f7203dc06d04b6139403d8455081e00341ee80990b8d022e01f85a300d601b412d81eb0e0a07fc255825d022210342d38cd50e8e057424787611b961ddc4208453069e022c04380ab0ef201141198d3480d700a403580e500b600540008b6680f70d6401f406b805201ac048801100f62ff204acdc9008902460a8806b08b200a401f806d04b602440f48849008a12ac07481108123016c04c84aa80f7039401780f917cd01ae07e806b007d00a601f800b001e00a407e806b8b4e01a604a8c6880bb00fc2d3805d010d00a6007800b02a206142268029008a00fc0368185089a096c2d380c3010e1d041278d3500bb31a40658c00805300fc036825b00ba1d1c24c8087000a004c014829a80bb01b412d803f08161034088821d0bca1a9c035803e808f00140078b3f05b62dd201fc047007e2ffc0068d3900ba166c1ee80090002002c6318b7919e2192414e844f03d6151410881ce80bb01b412d80371a8e054401f8bff001a34e400480010016318c5bc8cf10b46192410785450122165c66984e50e5605ec2478761010e02ac2fd8045025234ca01fc0371a8e01b402e403780f601a46db807b1a72) (ReplayFast.packedGroup 5 0xe45c585af00362e0c0028b4b031200445ca85a303522efc1158bab003b032402f40178032002e2d785a716f600542d785a7000a31a400580091801002e2d781110b4e006c695800518d20184008835900fe002c12d840d001e016c2d18dc9008a138c1158275006e0122005c5a70b5e0014634801106b20324007831e800b002c0028089003a00ac0058b8f002e0004606401d802e002c01585a7172a00046074017800a007c00580050312005c1c78283027e1a9200bc00503120754002801d004206241c38389004a09dc2ce8016804b00140528188803b15cc0c44017800a002c0448013000a06240cc801b0056005c2d381311b3a336465e8d7f1ace0a843f784990a461f4c6d04017802600ac00281890332006c6c88d631afa364c65d8cd70f4a169437f8d9705421fbc00e8d9900f230ca005c019000b00940a280250b5216bc0158d93004a16a42d7800b1b0200bc01285a90b5e00145d0800d182e008400b8cdf02ee0492012c03d00560094018403d806200ac1ac800b0092018401885a70142001c0348b7b02ee005c65a4031807a2ffc0278030807b00ac0394033902e00f2018c0130096351a012c00d06b1002e0158025006234e4005800716f100c6012802b022e169c012800b000e2dea017c061004b098c14a400b85c20054005802500b600ac03a4025804a09dc01e821b006217bc0c881b080170054005805b0dca00f2015c02f00320144019804717fe002c019802f003201446788033005e006402885a300c200f4021806d1a66372401540338b4e00bc00c80510b3600cc01f831f00fe1de440b8d3504be054201fc033005e006402380510b36169c18f807f008630046e487790092076402240338b3600bc00c8051030a01fc030804300da3724024802b808a08ac015825b1bae02f2017c033003e00cc0c4802f043e0752017c01300ae01340198189029a168c0ea8db7071200fc154802f06ce068c30185e50bbe1a8402c85bf0e9e014c20e403f802601340198db70312075402b814d0b461d3c02085e51576023435983610c06079408f803e80830134019874f0cca06240ea8057037a011c2d1840b06521adc042834f0b160f7413486b311060f2c2ef836f0ec2170416e8dcb1c26097413b84230232092c02085b680af0074019404d806606240a68033003e004c02b80330312168c366820f009a06cc32786b103aa062202bc03303120abc0ea404d806615ec2be83c501ce06242d186cd041e0754157821f010500ce0288057006604dc2d1804d007a372405d404d80a2096c02b804d007a010c03680490066168c032406d807a01440bc803280cb))) (q (q (ReplayFast.packedGroup 4 0x6412d400f8032003c69c80150145003e008800518c5002e00780170006002c003801b0b4a1d1200dc00b000e188a00bc013001e002c00380170032000c5cf4017801600640038017000a017200bc00b0312168c6e4801b0016006400b800f000e00740018ba6803b062411580548037002c0c485a300320efc05d4017801e002c0cc801b000e000c3d7400f8026003c0058199003606240038005190a31bc641801d00ba005c1158c8a803b00640054017800e0014005818900ba168c6e485b0801f002c00380050fe2006402e400b800e001400585a9190e003c00382170017001c0028c630016004469c400b802e136c005896b04b5005e009800b04b6001c6a3803302a20014631845904c2006c69384630e0237443b8877b0d160b7417382e50dda1c0c0228cd30c1e1d6428486370d0e17dc6a6400b8026001c6a3803302a20014631845904c2006c69381b519a6033c0144007801616bc00d85a7000a001c0018c70800f16bc2d38007001600140018c68800f002c01185a7000a00ec0c480070016008c2d380050039001e003800b0b4e00140018c8c800f062400f800b0b4e16ac0028017192e00e463b800718f6168c1158dc91931007e00980050b4e324c00bc0030017004c2d3800b002e00645d940178b4e005c00585ab177a) (ReplayFast.packedGroup 2 0xe0028003003201ac02e40038026000c013825b00ce351a001c0030792003c00b4003803a007c01c8003000a3222001c0390792003c0018ba4803f007401386e51a99007600d83c9001e1694135401b800a15da00bc00b000a00d463a401580162e1a008c19900160b84016400f801e002c095400f801e)) (q (ReplayFast.packedGroup 1 0xc013800117fe00e460d85a5182d000600680270002002c0168d390c6a009c0434001800200640024001803200e4000800900362e92002c0010029) (ReplayFast.packedGroup 0 0xe000400880630312023a000c003000200140058c0a800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25823 : (runProg 6 (evenMask 217) (s25823,get4 s25823 0) p25823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h99 h116 h118 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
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
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s25823 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4877,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1148,Z5710,Z1148,Z1148⟩,⟨(R u118 Z1966 118),(R Z6965 u116 116),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u113 Z2939 113)⟩,⟨⟨Z353,Z5000,Z353,Z353⟩,⟨Z1349,Z6180,Z1349,Z1349⟩,⟨Z2182,Z7256,Z2182,Z2182⟩,(R Z3152 u117 117)⟩,⟨⟨Z622,Z5140,Z622,Z622⟩,⟨Z1506,Z6646,Z1506,Z1506⟩,⟨Z2337,Z7512,Z2337,Z2337⟩,Z3439⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5298,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1640 32),(R Z6820 u99 99),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2476 112),(R (R Z7699 u99 99) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3715⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u99 99),Z4927,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨(R u119 Z1193 119),Z5951,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2039 48),Z7020,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2989⟩,⟨⟨Z459,Z5031,Z459,Z459⟩,⟨Z1379,Z6230,Z1379,Z1379⟩,⟨Z2209,Z7310,Z2209,Z2209⟩,Z3234⟩,⟨⟨Z671,Z5184,Z671,Z671⟩,⟨(R u32 Z1522 32),Z6730,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2359 48),Z7566,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3521⟩,⟨⟨(R u67 Z968 67),Z5353,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u2 Z1730 2),(R (R Z6850 u99 99) u116 116),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u113 Z2557 113),(R Z7758 u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3848⟩⟩,⟨⟨⟨Z247,Z4944,Z247,Z247⟩,⟨(R u96 Z1247 96),Z6036,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7190,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3031⟩,⟨⟨(R Z511 u66 66),Z5063,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1425 32),(R Z6366 u99 99),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2260 48),(R Z7367 u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z715,Z5217,Z715,Z715⟩,⟨(R u96 Z1560 96),Z6753,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2401,Z7595,Z2401,Z2401⟩,Z3560⟩,⟨⟨Z1044,Z5380,Z1044,Z1044⟩,⟨(R (R Z1867 u99 99) u116 116),Z6881,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u118 Z2776 118),(R Z7821 u116 116),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3877⟩⟩,⟨⟨⟨Z300,Z4972,Z300,Z300⟩,⟨Z1317,(R Z6078 u116 116),Z1317,Z1317⟩,⟨Z2161,Z7217,Z2161,Z2161⟩,(R Z3104 u116 116)⟩,⟨⟨Z565,Z5095,Z565,Z565⟩,⟨Z1480,Z6482,Z1480,Z1480⟩,⟨Z2310,(R Z7458 u99 99),Z2310,Z2310⟩,Z3385⟩,⟨⟨Z762,Z5262,Z762,Z762⟩,⟨(R u96 Z1602 96),Z6786,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2435 112),(R Z7622 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3666⟩,⟨⟨Z1122,Z5546,Z1122,Z1122⟩,⟨Z1929,Z6936,Z1929,Z1929⟩,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z4770⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4909,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1162,Z5715,Z1162,Z1162⟩,⟨Z1972,Z6982,Z1972,Z1972⟩,Z2959⟩,⟨⟨Z366,Z5007,Z366,Z366⟩,⟨Z1354,Z6188,Z1354,Z1354⟩,⟨Z2186,(R Z7263 u99 99),Z2186,Z2186⟩,(R Z3157 u117 117)⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5145,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1510,Z6714,Z1510,Z1510⟩,⟨Z2341,Z7523,Z2341,Z2341⟩,Z3447⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5306,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z6832,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2481 112),(R Z7712 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3759⟩⟩,⟨⟨⟨(R u2 Z154 2),Z4931,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u32 Z1215 32),Z5966,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),Z7085,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2996⟩,⟨⟨(R u2 Z473 2),Z5036,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1397,(R Z6272 u116 116),Z1397,Z1397⟩,⟨Z2231,Z7318,Z2231,Z2231⟩,(R u119 Z3251 119)⟩,⟨⟨Z679,Z5194,Z679,Z679⟩,⟨(R u32 Z1532 32),Z6734,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2363 48),Z7571,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3527⟩,⟨⟨Z989,Z5358,Z989,Z989⟩,⟨Z1752,Z6856,Z1752,Z1752⟩,⟨(R u51 (R u49 Z2579 49) 51),(R (R Z7776 u99 99) u116 116),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3860⟩⟩,⟨⟨⟨Z262,Z4949,Z262,Z262⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6046,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2115,Z7195,Z2115,Z2115⟩,(R Z3046 u115 115)⟩,⟨⟨Z522,Z5067,Z522,Z522⟩,⟨(R u96 Z1440 96),Z6374,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2274 112),Z7401,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3320⟩,⟨⟨Z723,Z5236,Z723,Z723⟩,⟨(R u32 Z1574 32),Z6757,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2405 48),(R (R Z7599 u99 99) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3589⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5454,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1871,Z6903,Z1871,Z1871⟩,(R u118 Z2780 118),Z3881⟩⟩,⟨⟨⟨Z320,Z4978,Z320,Z320⟩,⟨Z1333,Z6098,Z1333,Z1333⟩,⟨Z2166,(R Z7221 u116 116),Z2166,Z2166⟩,Z3115⟩,⟨⟨Z591,Z5105,Z591,Z591⟩,⟨Z1485,(R Z6510 u116 116),Z1485,Z1485⟩,⟨Z2315,(R Z7478 u116 116),Z2315,Z2315⟩,Z3394⟩,⟨⟨Z766,Z5266,Z766,Z766⟩,⟨(R u96 Z1606 96),Z6795,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2457 48),Z7651,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3672⟩,⟨⟨Z1127,Z5603,Z1127,Z1127⟩,⟨(R Z1950 u54 54),Z6947,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R Z2866 u54 54),Z4775⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4915,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u119 Z1178 119),Z5743,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u119 Z2006 119),Z6999,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z380,Z5015,Z380,Z380⟩,⟨Z1360,Z6196,Z1360,Z1360⟩,⟨Z2193,Z7271,Z2193,Z2193⟩,(R Z3180 u54 54)⟩,⟨⟨Z648,Z5154,Z648,Z648⟩,⟨Z1514,Z6720,Z1514,Z1514⟩,⟨Z2345,(R Z7532 u99 99),Z2345,Z2345⟩,Z3454⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5332,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1649 96),Z6840,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2485 112),(R Z7734 u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3763⟩⟩,⟨⟨⟨(R u67 Z172 67),Z4935,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u96 Z1232 96),(R Z5994 u99 99),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),(R Z7101 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u51 Z3004 51)⟩,⟨⟨Z497,Z5049,Z497,Z497⟩,⟨Z1407,Z6312,Z1407,Z1407⟩,⟨(R Z2240 u99 99),(R Z7323 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u119 Z3255 119)⟩,⟨⟨Z695,Z5198,Z695,Z695⟩,⟨(R u96 Z1546 96),(R Z6739 u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2377 112),Z7578,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3533⟩,⟨⟨Z1027,Z5367,Z1027,Z1027⟩,⟨(R (R Z1763 u66 66) u97 97),Z6862,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u51 Z2633 51),(R (R Z7786 u99 99) u116 116),(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3868⟩⟩,⟨⟨⟨Z267,Z4956,Z267,Z267⟩,⟨Z1284,Z6056,Z1284,Z1284⟩,⟨(R (R Z2135 u73 73) u97 97),Z7205,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R Z3051 u115 115)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5071,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z6404,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2281 112),Z7413,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3328⟩,⟨⟨Z737,Z5248,Z737,Z737⟩,⟨(R u32 Z1578 32),Z6763,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2411 48),(R Z7606 u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3616⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5470,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z1899,Z6907,Z1899,Z1899⟩,(R u118 (R Z2784 u117 117) 118),Z4739⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4985,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1338,(R Z6134 u99 99),Z1338,Z1338⟩,⟨Z2171,(R Z7232 u116 116),Z2171,Z2171⟩,Z3132⟩,⟨⟨Z605,Z5122,Z605,Z605⟩,⟨Z1498,(R Z6548 u116 116),Z1498,Z1498⟩,⟨Z2328,(R Z7492 u99 99),Z2328,Z2328⟩,Z3424⟩,⟨⟨Z775,Z5270,Z775,Z775⟩,⟨(R u32 Z1627 32),(R Z6800 u116 116),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2463 48),Z7666,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3697⟩,⟨⟨Z1133,Z5653,Z1133,Z1133⟩,⟨Z1955,(R Z6953 u116 116),Z1955,Z1955⟩,(R u113 Z2924 113),Z4816⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4923,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u119 Z1187 119),Z5771,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u119 Z2019 119),(R Z7006 u99 99),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2984⟩,⟨⟨Z392,Z5020,Z392,Z392⟩,⟨Z1374,Z6206,Z1374,Z1374⟩,⟨Z2204,(R Z7282 u116 116),Z2204,Z2204⟩,(R u118 Z3189 118)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5167,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1518,Z6724,Z1518,Z1518⟩,⟨(R u48 Z2349 48),Z7545,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3488⟩,⟨⟨Z936,Z5345,Z936,Z936⟩,⟨(R u96 Z1654 96),Z6846,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7740 u99 99),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3830⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4940,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u96 Z1241 96),Z6022,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),(R Z7161 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3009⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5059,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1413,Z6354,Z1413,Z1413⟩,⟨(R u48 Z2248 48),Z7346,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z704,Z5203,Z704,Z704⟩,⟨(R u96 Z1556 96),Z6745,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2387 112),(R Z7588 u99 99),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3553⟩,⟨⟨(R Z1038 u116 116),Z5375,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1828,Z6868,Z1828,Z1828⟩,⟨(R u118 Z2772 118),(R Z7806 u116 116),(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4968,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1305 u73 73) u81 81),(R Z6066 u99 99),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2146,Z7213,Z2146,Z2146⟩,Z3078⟩,⟨⟨(R u67 Z547 67),Z5080,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1457 96),(R Z6426 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2292,(R Z7447 u116 116),Z2292,Z2292⟩,Z3337⟩,⟨⟨Z741,Z5258,Z741,Z741⟩,⟨(R u32 Z1582 32),Z6772,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2431 112),Z7616,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3620⟩,⟨⟨Z1101,Z5542,Z1101,Z1101⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6916,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R u119 Z2823 119),Z4756⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4995,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1342,Z6174,Z1342,Z1342⟩,⟨Z2178,(R Z7248 u99 99),Z2178,Z2178⟩,Z3143⟩,⟨⟨Z616,Z5132,Z616,Z616⟩,⟨Z1502,(R (R Z6578 u99 99) u116 116),Z1502,Z1502⟩,⟨Z2332,(R Z7503 u99 99),Z2332,Z2332⟩,Z3433⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5275,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1633 32),(R Z6809 u99 99),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2472 112),(R Z7676 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3704⟩,⟨⟨(R u118 Z1139 118),Z5667,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1959,Z6959,Z1959,Z1959⟩,(R u113 Z2933 113),Z4843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4904,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1149,Z5711,Z1149,Z1149⟩,⟨Z1968,Z6969,Z1968,Z1968⟩,Z2942⟩,⟨⟨Z359,Z5002,Z359,Z359⟩,⟨Z1350,Z6182,Z1350,Z1350⟩,⟨Z2183,(R Z7257 u99 99),Z2183,Z2183⟩,(R Z3153 u117 117)⟩,⟨⟨Z628,Z5141,Z628,Z628⟩,⟨Z1507,Z6650,Z1507,Z1507⟩,⟨Z2338,(R Z7513 u99 99),Z2338,Z2338⟩,Z3443⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5303,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1642 32),(R Z6823 u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2477 112),(R Z7702 u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3733⟩⟩,⟨⟨⟨Z141,Z4928,Z141,Z141⟩,⟨(R u119 Z1194 119),Z5954,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2045 48),(R Z7025 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2991⟩,⟨⟨(R u2 Z470 2),Z5033,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨Z1388,Z6237,Z1388,Z1388⟩,⟨Z2218,(R Z7311 u99 99),Z2218,Z2218⟩,(R Z3235 u55 55)⟩,⟨⟨Z676,Z5185,Z676,Z676⟩,⟨(R u32 Z1523 32),Z6731,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2360 48),Z7567,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3522⟩,⟨⟨(R u67 Z970 67),Z5355,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6853 u99 99),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2558 113),(R (R Z7770 u99 99) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4945,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1254,Z6042,Z1254,Z1254⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7192,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3032⟩,⟨⟨Z512,Z5064,Z512,Z512⟩,⟨(R u32 Z1426 32),(R Z6368 u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2261 48),(R Z7368 u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z719,Z5224,Z719,Z719⟩,⟨(R u96 Z1561 96),Z6754,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2402 48),Z7596,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3561⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5390,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1868 u99 99) u116 116),Z6882,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u118 Z2777 118),(R Z7822 u116 116),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3878⟩⟩,⟨⟨⟨Z308,Z4973,Z308,Z308⟩,⟨Z1328,(R Z6080 u116 116),Z1328,Z1328⟩,⟨Z2162,(R Z7218 u99 99),Z2162,Z2162⟩,Z3105⟩,⟨⟨Z567,Z5097,Z567,Z567⟩,⟨Z1482,Z6490,Z1482,Z1482⟩,⟨Z2312,(R Z7462 u116 116),Z2312,Z2312⟩,Z3386⟩,⟨⟨Z763,Z5263,Z763,Z763⟩,⟨(R u96 Z1603 96),(R Z6787 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),(R Z7643 u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3668⟩,⟨⟨Z1124,Z5548,Z1124,Z1124⟩,⟨Z1931,Z6939,Z1931,Z1931⟩,(R u119 (R Z2838 u115 115) 119),Z4772⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4910,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R Z1170 u55 55),Z5720,(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z1977,(R Z6983 u99 99),Z1977,Z1977⟩,Z2962⟩,⟨⟨Z377,Z5012,Z377,Z377⟩,⟨Z1355,Z6190,Z1355,Z1355⟩,⟨Z2187,(R Z7264 u99 99),Z2187,Z2187⟩,Z3158⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5146,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1511,Z6715,Z1511,Z1511⟩,⟨Z2342,(R Z7525 u116 116),Z2342,Z2342⟩,Z3449⟩,⟨⟨Z920,Z5317,Z920,Z920⟩,⟨(R u96 Z1646 96),(R Z6833 u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2482 112),(R Z7721 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3760⟩⟩,⟨⟨⟨(R u2 Z156 2),Z4932,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R u32 Z1218 32),Z5974,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),(R Z7086 u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2997⟩,⟨⟨Z475,Z5042,Z475,Z475⟩,⟨Z1399,Z6286,Z1399,Z1399⟩,⟨(R Z2237 u99 99),Z7319,(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u119 Z3252 119)⟩,⟨⟨Z680,Z5195,Z680,Z680⟩,⟨(R u32 Z1533 32),Z6736,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2364 48),(R Z7572 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3528⟩,⟨⟨Z1016,Z5363,Z1016,Z1016⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6857 u116 116),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7781 u99 99),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3861⟩⟩,⟨⟨⟨Z263,Z4950,Z263,Z263⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6048,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7202,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R Z3047 u115 115)⟩,⟨⟨Z531,Z5068,Z531,Z531⟩,⟨(R u96 Z1444 96),(R Z6378 u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2275 112),(R Z7402 u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3322⟩,⟨⟨Z724,Z5237,Z724,Z724⟩,⟨(R u32 Z1575 32),(R Z6758 u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2407 48),(R Z7602 u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3613⟩,⟨⟨Z1070,Z5459,Z1070,Z1070⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6904,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u118 (R Z2781 u117 117) 118),Z3884⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4979,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1335,Z6106,Z1335,Z1335⟩,⟨Z2167,Z7224,Z2167,Z2167⟩,Z3121⟩,⟨⟨Z593,Z5107,Z593,Z593⟩,⟨Z1486,Z6530,Z1486,Z1486⟩,⟨Z2316,Z7489,Z2316,Z2316⟩,Z3395⟩,⟨⟨Z771,Z5267,Z771,Z771⟩,⟨(R u96 Z1607 96),Z6796,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2458 48),(R (R Z7654 u99 99) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3675⟩,⟨⟨(R u118 Z1128 118),Z5610,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1951,Z6948,Z1951,Z1951⟩,(R u119 (R u118 Z2869 118) 119),Z4778⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4916,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u119 Z1181 119),Z5744,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2007,(R Z7001 u99 99),Z2007,Z2007⟩,Z2976⟩,⟨⟨Z382,Z5016,Z382,Z382⟩,⟨Z1363,(R Z6198 u99 99),Z1363,Z1363⟩,⟨Z2198,(R Z7272 u116 116),Z2198,Z2198⟩,Z3181⟩,⟨⟨Z654,Z5156,Z654,Z654⟩,⟨Z1515,Z6721,Z1515,Z1515⟩,⟨Z2346,(R (R Z7533 u99 99) u116 116),Z2346,Z2346⟩,Z3455⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5340,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1650 96),Z6841,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2487 112),(R (R Z7735 u99 99) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3764⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4936,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u96 Z1235 96),Z5998,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),(R Z7128 u99 99),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3005⟩,⟨⟨Z498,Z5055,Z498,Z498⟩,⟨Z1408,(R Z6314 u99 99),Z1408,Z1408⟩,⟨(R Z2241 u99 99),Z7325,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u119 Z3257 119)⟩,⟨⟨Z697,Z5199,Z697,Z697⟩,⟨(R u96 Z1547 96),Z6740,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2378 112),(R Z7579 u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3534⟩,⟨⟨Z1029,Z5368,Z1029,Z1029⟩,⟨(R u51 Z1773 51),(R Z6863 u116 116),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u51 Z2636 51),(R Z7795 u99 99),(R u51 Z2636 51),(R u51 Z2636 51)⟩,Z3869⟩⟩,⟨⟨⟨Z289,Z4958,Z289,Z289⟩,⟨Z1287,Z6058,Z1287,Z1287⟩,⟨Z2136,(R Z7206 u99 99),Z2136,Z2136⟩,Z3054⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5072,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z6410,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2285 112),(R Z7414 u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3331⟩,⟨⟨Z738,Z5251,Z738,Z738⟩,⟨(R u32 Z1579 32),Z6765,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2428 112),Z7611,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3617⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5474,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6908 u99 99),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R u118 (R Z2785 u117 117) 118),Z4745⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4992,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1339,(R Z6146 u116 116),Z1339,Z1339⟩,⟨Z2172,Z7236,Z2172,Z2172⟩,Z3135⟩,⟨⟨Z606,Z5127,Z606,Z606⟩,⟨Z1499,Z6566,Z1499,Z1499⟩,⟨Z2329,(R Z7495 u116 116),Z2329,Z2329⟩,Z3425⟩,⟨⟨Z777,Z5271,Z777,Z777⟩,⟨(R u32 Z1628 32),Z6805,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2466 48),(R Z7667 u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3699⟩,⟨⟨(R u118 Z1134 118),Z5658,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1956 118),Z6956,(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u113 Z2927 113),Z4818⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4924,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u119 Z1189 119),Z5776,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u119 Z2023 119),(R Z7007 u99 99),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z2985⟩,⟨⟨Z403,Z5021,Z403,Z403⟩,⟨Z1375,Z6208,Z1375,Z1375⟩,⟨Z2205,Z7292,Z2205,Z2205⟩,(R u118 Z3193 118)⟩,⟨⟨(R Z668 u69 69),Z5173,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1519,(R Z6725 u116 116),Z1519,Z1519⟩,⟨(R u48 Z2350 48),(R Z7546 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3500⟩,⟨⟨(R u51 Z954 51),Z5346,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u96 Z1655 96),Z6847,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7742 u116 116),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3831⟩⟩,⟨⟨⟨Z186,Z4941,Z186,Z186⟩,⟨(R u96 Z1242 96),Z6030,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2083,(R Z7182 u116 116),Z2083,Z2083⟩,Z3018⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5060,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1414 32),Z6356,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2249 48),(R Z7353 u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z705,Z5205,Z705,Z705⟩,⟨(R u96 Z1557 96),Z6748,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2388 112),Z7590,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3555⟩,⟨⟨(R Z1040 u116 116),Z5376,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1857,(R Z6871 u116 116),Z1857,Z1857⟩,⟨(R u118 Z2773 118),(R Z7807 u116 116),(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4969,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1306 u73 73) u81 81),(R Z6068 u99 99),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2156,Z7214,Z2156,Z2156⟩,(R Z3100 u116 116)⟩,⟨⟨(R u67 Z555 67),Z5083,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u96 Z1458 96),Z6442,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2295,Z7451,Z2295,Z2295⟩,Z3339⟩,⟨⟨Z742,Z5259,Z742,Z742⟩,⟨(R u96 Z1599 96),(R Z6773 u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),Z7617,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3639⟩,⟨⟨Z1116,Z5543,Z1116,Z1116⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6932,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R u119 Z2833 119),Z4757⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4996,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1343,Z6175,Z1343,Z1343⟩,⟨Z2179,(R Z7251 u116 116),Z2179,Z2179⟩,Z3144⟩,⟨⟨Z617,Z5133,Z617,Z617⟩,⟨Z1503,(R Z6594 u99 99),Z1503,Z1503⟩,⟨Z2334,Z7504,Z2334,Z2334⟩,Z3434⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5280,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1635 32),(R Z6812 u116 116),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2473 112),(R Z7677 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3706⟩,⟨⟨(R u118 Z1140 118),Z5669,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1960 118),Z6960,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u113 Z2934 113),Z4854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4905,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1151,Z5712,Z1151,Z1151⟩,⟨(R u118 Z1969 118),(R Z6973 u99 99),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z2946⟩,⟨⟨Z360,Z5004,Z360,Z360⟩,⟨Z1351,Z6184,Z1351,Z1351⟩,⟨Z2184,(R Z7258 u99 99),Z2184,Z2184⟩,(R Z3155 u117 117)⟩,⟨⟨Z634,Z5143,Z634,Z634⟩,⟨Z1508,(R Z6666 u116 116),Z1508,Z1508⟩,⟨Z2339,(R Z7516 u116 116),Z2339,Z2339⟩,Z3445⟩,⟨⟨Z883,Z5304,Z883,Z883⟩,⟨(R u96 Z1643 96),Z6829,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2478 112),(R Z7703 u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3756⟩⟩,⟨⟨⟨(R u2 Z152 2),Z4929,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1195,Z5958,Z1195,Z1195⟩,⟨(R u48 Z2048 48),Z7039,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2994⟩,⟨⟨Z471,Z5034,Z471,Z471⟩,⟨Z1390,(R Z6258 u99 99),Z1390,Z1390⟩,⟨Z2219,Z7312,Z2219,Z2219⟩,(R Z3236 u55 55)⟩,⟨⟨Z677,Z5186,Z677,Z677⟩,⟨(R u32 Z1530 32),Z6732,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2361 48),Z7568,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3524⟩,⟨⟨(R u67 Z979 67),Z5356,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1749,(R Z6854 u99 99),Z1749,Z1749⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7773 u99 99),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3858⟩⟩,⟨⟨⟨(R u2 Z260 2),Z4946,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨Z1255,Z6043,Z1255,Z1255⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7193 u99 99),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3035⟩,⟨⟨Z518,Z5065,Z518,Z518⟩,⟨(R u32 Z1430 32),Z6370,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2269 112),Z7381,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z720,Z5225,Z720,Z720⟩,⟨Z1572,(R Z6755 u99 99),Z1572,Z1572⟩,⟨(R u48 Z2403 48),(R Z7597 u99 99),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3564⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5394,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1869 u99 99) u116 116),Z6887,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u118 Z2778 118),(R Z7841 u116 116),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3879⟩⟩,⟨⟨⟨Z309,Z4974,Z309,Z309⟩,⟨Z1330,Z6090,Z1330,Z1330⟩,⟨Z2164,Z7219,Z2164,Z2164⟩,Z3108⟩,⟨⟨Z588,Z5100,Z588,Z588⟩,⟨Z1483,Z6494,Z1483,Z1483⟩,⟨Z2313,(R Z7468 u116 116),Z2313,Z2313⟩,Z3392⟩,⟨⟨Z764,Z5264,Z764,Z764⟩,⟨(R u96 Z1604 96),Z6790,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2437 112),Z7644,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3670⟩,⟨⟨(R u118 Z1125 118),Z5588,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1946,Z6944,Z1946,Z1946⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z4773⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4911,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1173 u55 55),Z5727,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1990,(R Z6992 u99 99),Z1990,Z1990⟩,Z2965⟩,⟨⟨Z378,Z5013,Z378,Z378⟩,⟨Z1356,Z6192,Z1356,Z1356⟩,⟨Z2188,(R Z7266 u116 116),Z2188,Z2188⟩,Z3164⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5147,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1512,Z6717,Z1512,Z1512⟩,⟨Z2343,Z7530,Z2343,Z2343⟩,Z3451⟩,⟨⟨Z922,Z5319,Z922,Z922⟩,⟨(R u96 Z1647 96),Z6836,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2483 112),(R Z7722 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3761⟩⟩,⟨⟨⟨Z158,Z4933,Z158,Z158⟩,⟨(R u32 Z1221 32),Z5986,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),(R Z7089 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2998⟩,⟨⟨(R u2 Z477 2),Z5044,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨Z1401,Z6294,Z1401,Z1401⟩,⟨Z2238,Z7320,Z2238,Z2238⟩,Z3253⟩,⟨⟨Z692,Z5196,Z692,Z692⟩,⟨(R u32 Z1534 32),Z6737,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2375 112),Z7576,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3530⟩,⟨⟨Z1017,Z5365,Z1017,Z1017⟩,⟨(R (R Z1761 u66 66) u97 97),Z6860,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7784 u99 99) u116 116),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3863⟩⟩,⟨⟨⟨(R u2 Z265 2),Z4951,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6050,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2133 u73 73) u97 97),Z7203,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R Z3049 u115 115)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5069,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),(R Z6380 u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2279 112),(R Z7405 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3324⟩,⟨⟨Z735,Z5242,Z735,Z735⟩,⟨(R u32 Z1576 32),Z6761,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2409 48),(R Z7603 u99 99),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3614⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5466,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6905,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u118 (R Z2782 u117 117) 118),Z3886⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4981,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1336,Z6118,Z1336,Z1336⟩,⟨Z2169,Z7228,Z2169,Z2169⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z594,Z5110,Z594,Z594⟩,⟨Z1489,(R Z6534 u99 99),Z1489,Z1489⟩,⟨Z2318,Z7490,Z2318,Z2318⟩,Z3397⟩,⟨⟨Z772,Z5268,Z772,Z772⟩,⟨(R u96 Z1608 96),(R Z6797 u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2461 48),(R Z7658 u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3677⟩,⟨⟨Z1129,Z5611,Z1129,Z1129⟩,⟨(R u118 Z1953 118),Z6949,(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u119 (R u118 Z2870 118) 119),Z4779⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4921,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1185,Z5745,Z1185,Z1185⟩,⟨(R u119 Z2017 119),(R Z7002 u99 99),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2978⟩,⟨⟨Z383,Z5018,Z383,Z383⟩,⟨Z1370,Z6202,Z1370,Z1370⟩,⟨Z2202,Z7277,Z2202,Z2202⟩,(R Z3182 u54 54)⟩,⟨⟨Z660,Z5158,Z660,Z660⟩,⟨Z1516,(R Z6722 u99 99),Z1516,Z1516⟩,⟨Z2347,(R Z7537 u99 99),Z2347,Z2347⟩,Z3456⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5342,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1652 96),(R Z6842 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2508 113),(R Z7738 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4938,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u96 Z1236 96),Z6002,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),(R (R Z7139 u99 99) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3006⟩,⟨⟨Z501,Z5057,Z501,Z501⟩,⟨Z1409,(R Z6326 u116 116),Z1409,Z1409⟩,⟨Z2242,(R Z7326 u116 116),Z2242,Z2242⟩,Z3260⟩,⟨⟨Z702,Z5200,Z702,Z702⟩,⟨(R u96 Z1548 96),Z6741,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2385 112),(R Z7582 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3536⟩,⟨⟨Z1036,Z5373,Z1036,Z1036⟩,⟨(R u51 Z1782 51),Z6866,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨Z2645,(R Z7797 u116 116),Z2645,Z2645⟩,Z3870⟩⟩,⟨⟨⟨Z293,Z4966,Z293,Z293⟩,⟨(R (R Z1301 u73 73) u81 81),Z6060,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2144,Z7207,Z2144,Z2144⟩,Z3075⟩,⟨⟨(R u67 Z543 67),Z5077,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u96 Z1452 96),(R Z6414 u99 99),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),(R Z7417 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3333⟩,⟨⟨Z739,Z5252,Z739,Z739⟩,⟨(R u32 Z1580 32),Z6769,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2429 112),(R Z7612 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3618⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5511,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6911 u116 116),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u119 Z2821 119),Z4751⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4993,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1340,Z6158,Z1340,Z1340⟩,⟨Z2176,(R Z7239 u99 99),Z2176,Z2176⟩,Z3138⟩,⟨⟨Z612,Z5128,Z612,Z612⟩,⟨Z1500,(R Z6570 u99 99),Z1500,Z1500⟩,⟨Z2330,Z7499,Z2330,Z2330⟩,Z3427⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5272,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1629 32),Z6807,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2468 48),Z7672,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3701⟩,⟨⟨(R u118 Z1137 118),Z5665,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1957,Z6957,Z1957,Z1957⟩,(R u113 Z2928 113),Z4820⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4925,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u119 Z1190 119),Z5787,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R Z2025 u99 99),(R Z7008 u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z2987⟩,⟨⟨Z404,Z5029,Z404,Z404⟩,⟨Z1376,(R Z6210 u116 116),Z1376,Z1376⟩,⟨Z2207,Z7307,Z2207,Z2207⟩,Z3207⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5178,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1520 32),Z6728,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2351 48),Z7551,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3503⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5347,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1658 96),(R Z6848 u99 99),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7748 u116 116),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3832⟩⟩,⟨⟨⟨Z187,Z4942,Z187,Z187⟩,⟨(R u96 Z1244 96),Z6034,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2084,Z7188,Z2084,Z2084⟩,Z3026⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5061,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1419 32),Z6362,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2254 48),(R Z7356 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z706,Z5211,Z706,Z706⟩,⟨(R u96 Z1558 96),Z6750,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2389 112),(R Z7591 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3557⟩,⟨⟨(R Z1041 u116 116),Z5377,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z6872 u116 116),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u118 Z2774 118),Z7817,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4970,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1307,Z6074,Z1307,Z1307⟩,⟨Z2158,Z7215,Z2158,Z2158⟩,Z3101⟩,⟨⟨(R u67 Z556 67),Z5091,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1466,Z6454,Z1466,Z1466⟩,⟨Z2302,(R Z7453 u99 99),Z2302,Z2302⟩,Z3341⟩,⟨⟨Z749,Z5260,Z749,Z749⟩,⟨(R u96 Z1600 96),Z6776,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2433 112),(R Z7620 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3663⟩,⟨⟨(R Z1119 u54 54),Z5544,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1924,Z6933,Z1924,Z1924⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z4761⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4997,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1347,Z6176,Z1347,Z1347⟩,⟨Z2180,Z7254,Z2180,Z2180⟩,Z3147⟩,⟨⟨Z618,Z5138,Z618,Z618⟩,⟨Z1504,(R Z6606 u116 116),Z1504,Z1504⟩,⟨Z2335,Z7505,Z2335,Z2335⟩,Z3436⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5287,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1636 32),Z6816,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2474 112),(R Z7688 u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3708⟩,⟨⟨(R u118 Z1141 118),Z5671,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1962 118),Z6961,(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R u113 Z2936 113),Z4860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4907,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1160,Z5714,Z1160,Z1160⟩,⟨(R u118 Z1970 118),Z6980,(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z2958⟩,⟨⟨Z365,Z5006,Z365,Z365⟩,⟨Z1353,Z6186,Z1353,Z1353⟩,⟨Z2185,(R (R Z7259 u99 99) u116 116),Z2185,Z2185⟩,(R Z3156 u117 117)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5144,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1509,Z6713,Z1509,Z1509⟩,⟨Z2340,(R Z7522 u99 99),Z2340,Z2340⟩,Z3446⟩,⟨⟨(R u2 Z900 2),Z5305,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R u96 Z1644 96),(R Z6830 u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2480 112),(R Z7706 u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3758⟩⟩,⟨⟨⟨(R u2 Z153 2),Z4930,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u32 Z1209 32),Z5962,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2050 48),(R Z7044 u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2995⟩,⟨⟨Z472,Z5035,Z472,Z472⟩,⟨Z1395,(R Z6270 u116 116),Z1395,Z1395⟩,⟨Z2227,Z7317,Z2227,Z2227⟩,(R u119 Z3248 119)⟩,⟨⟨Z678,Z5193,Z678,Z678⟩,⟨(R u32 Z1531 32),Z6733,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2362 48),(R Z7569 u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3525⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5357,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1750,(R Z6855 u99 99),Z1750,Z1750⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z7774 u99 99),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3859⟩⟩,⟨⟨⟨Z261,Z4947,Z261,Z261⟩,⟨(R (R Z1275 u9 9) u17 17),Z6044,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2110,Z7194,Z2110,Z2110⟩,Z3044⟩,⟨⟨Z519,Z5066,Z519,Z519⟩,⟨(R u32 Z1432 32),Z6371,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2273 112),(R Z7386 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z721,Z5230,Z721,Z721⟩,⟨(R u32 Z1573 32),Z6756,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2404 48),(R Z7598 u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3566⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5416,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1870 u116 116),Z6902,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u118 Z2779 118),Z3880⟩⟩,⟨⟨⟨Z310,Z4976,Z310,Z310⟩,⟨Z1332,Z6094,Z1332,Z1332⟩,⟨Z2165,Z7220,Z2165,Z2165⟩,Z3109⟩,⟨⟨Z590,Z5104,Z590,Z590⟩,⟨Z1484,(R Z6498 u99 99),Z1484,Z1484⟩,⟨Z2314,(R Z7477 u116 116),Z2314,Z2314⟩,Z3393⟩,⟨⟨Z765,Z5265,Z765,Z765⟩,⟨(R u96 Z1605 96),Z6793,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2456 48),(R Z7646 u116 116),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3671⟩,⟨⟨Z1126,Z5601,Z1126,Z1126⟩,⟨(R Z1948 u54 54),Z6946,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R (R Z2864 u54 54) u55 55),Z4774⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4913,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1175,Z5733,Z1175,Z1175⟩,⟨Z1992,(R Z6995 u116 116),Z1992,Z1992⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z379,Z5014,Z379,Z379⟩,⟨Z1359,Z6194,Z1359,Z1359⟩,⟨Z2189,Z7270,Z2189,Z2189⟩,(R Z3179 u54 54)⟩,⟨⟨Z647,Z5152,Z647,Z647⟩,⟨Z1513,Z6718,Z1513,Z1513⟩,⟨Z2344,(R Z7531 u99 99),Z2344,Z2344⟩,Z3452⟩,⟨⟨Z924,Z5330,Z924,Z924⟩,⟨(R u96 Z1648 96),(R Z6839 u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2484 112),(R Z7733 u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3762⟩⟩,⟨⟨⟨Z159,Z4934,Z159,Z159⟩,⟨(R u96 Z1229 96),Z5990,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),(R Z7098 u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2999⟩,⟨⟨Z478,Z5046,Z478,Z478⟩,⟨Z1404,Z6296,Z1404,Z1404⟩,⟨(R Z2239 u99 99),Z7322,(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u119 Z3254 119)⟩,⟨⟨Z693,Z5197,Z693,Z693⟩,⟨(R u32 Z1535 32),Z6738,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2376 112),Z7577,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3531⟩,⟨⟨Z1018,Z5366,Z1018,Z1018⟩,⟨(R (R Z1762 u66 66) u97 97),Z6861,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7785 u99 99) u116 116),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3866⟩⟩,⟨⟨⟨(R u2 Z266 2),Z4952,(R u2 Z266 2),(R u2 Z266 2)⟩,⟨Z1281,Z6054,Z1281,Z1281⟩,⟨(R (R Z2134 u73 73) u97 97),Z7204,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R Z3050 u115 115)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5070,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z6402,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2280 112),Z7409,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3326⟩,⟨⟨Z736,Z5247,Z736,Z736⟩,⟨(R u32 Z1577 32),Z6762,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2410 48),(R Z7604 u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3615⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5467,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6906,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u118 (R Z2783 u117 117) 118),Z4734⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4983,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1337,Z6126,Z1337,Z1337⟩,⟨Z2170,(R Z7229 u99 99),Z2170,Z2170⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z595,Z5116,Z595,Z595⟩,⟨Z1497,(R Z6536 u99 99),Z1497,Z1497⟩,⟨Z2326,Z7491,Z2326,Z2326⟩,Z3399⟩,⟨⟨Z773,Z5269,Z773,Z773⟩,⟨Z1624,Z6798,Z1624,Z1624⟩,⟨(R u48 Z2462 48),(R Z7661 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3679⟩,⟨⟨(R u118 Z1131 118),Z5612,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1954,(R Z6950 u99 99),Z1954,Z1954⟩,(R u113 Z2921 113),Z4806⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4922,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1186,Z5746,Z1186,Z1186⟩,⟨Z2018,(R (R Z7003 u99 99) u116 116),Z2018,Z2018⟩,Z2982⟩,⟨⟨Z391,Z5019,Z391,Z391⟩,⟨Z1372,Z6204,Z1372,Z1372⟩,⟨Z2203,(R Z7281 u116 116),Z2203,Z2203⟩,(R Z3184 u54 54)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5160,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1517,Z6723,Z1517,Z1517⟩,⟨Z2348,(R Z7538 u99 99),Z2348,Z2348⟩,Z3465⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5344,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1653 96),Z6845,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z7739 u99 99),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4939,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u96 Z1238 96),(R Z6006 u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),(R Z7143 u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u51 Z3008 51)⟩,⟨⟨Z504,Z5058,Z504,Z504⟩,⟨Z1411,Z6350,Z1411,Z1411⟩,⟨(R u48 Z2243 48),Z7330,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3264⟩,⟨⟨Z703,Z5201,Z703,Z703⟩,⟨(R u96 Z1549 96),(R Z6742 u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2386 112),Z7586,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3540⟩,⟨⟨(R Z1037 u116 116),Z5374,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1821,Z6867,Z1821,Z1821⟩,⟨(R u118 Z2771 118),Z7802,(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3871⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4967,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1304 u73 73) u81 81),Z6062,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2145,(R Z7209 u116 116),Z2145,Z2145⟩,Z3077⟩,⟨⟨(R u67 Z546 67),Z5078,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u96 Z1456 96),Z6418,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2287 112),(R Z7444 u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3335⟩,⟨⟨Z740,Z5253,Z740,Z740⟩,⟨(R u32 Z1581 32),(R Z6770 u99 99),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2430 112),Z7615,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3619⟩,⟨⟨Z1095,Z5537,Z1095,Z1095⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6915,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R u119 Z2822 119),Z4754⟩⟩,⟨⟨⟨Z334,Z4994,Z334,Z334⟩,⟨Z1341,Z6162,Z1341,Z1341⟩,⟨Z2177,(R Z7242 u116 116),Z2177,Z2177⟩,Z3141⟩,⟨⟨Z613,Z5129,Z613,Z613⟩,⟨Z1501,(R Z6574 u99 99),Z1501,Z1501⟩,⟨Z2331,Z7502,Z2331,Z2331⟩,Z3432⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5274,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1632 32),Z6808,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2471 48),(R Z7675 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3703⟩,⟨⟨Z1138,Z5666,Z1138,Z1138⟩,⟨(R u118 Z1958 118),Z6958,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u113 Z2930 113),Z4840⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4926,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u119 Z1192 119),Z5879,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2032 48),Z7019,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2988⟩,⟨⟨Z405,Z5030,Z405,Z405⟩,⟨Z1377,Z6226,Z1377,Z1377⟩,⟨Z2208,Z7308,Z2208,Z2208⟩,Z3211⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5183,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1521 32),Z6729,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2352 48),(R Z7555 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3519⟩,⟨⟨Z967,Z5351,Z967,Z967⟩,⟨Z1712,(R Z6849 u99 99),Z1712,Z1712⟩,⟨(R u113 Z2556 113),(R Z7757 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3842⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4943,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1245 96),Z6035,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7189,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3029⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5062,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1420 32),Z6364,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2255 48),(R (R Z7364 u99 99) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z714,Z5212,Z714,Z714⟩,⟨(R u96 Z1559 96),Z6751,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2390 112),Z7594,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3559⟩,⟨⟨Z1042,Z5379,Z1042,Z1042⟩,⟨(R Z1866 u99 99),(R Z6873 u116 116),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u118 Z2775 118),(R Z7820 u116 116),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3876⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4971,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1316,Z6076,Z1316,Z1316⟩,⟨Z2159,Z7216,Z2159,Z2159⟩,(R Z3103 u116 116)⟩,⟨⟨(R Z561 u73 73),Z5092,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1476,(R Z6458 u99 99),Z1476,Z1476⟩,⟨Z2305,(R (R Z7455 u99 99) u116 116),Z2305,Z2305⟩,Z3384⟩,⟨⟨Z761,Z5261,Z761,Z761⟩,⟨(R u96 Z1601 96),(R Z6784 u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),(R Z7621 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3665⟩,⟨⟨(R Z1121 u54 54),Z5545,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1925,Z6935,Z1925,Z1925⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z4763⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4999,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1348,Z6178,Z1348,Z1348⟩,⟨Z2181,Z7255,Z2181,Z2181⟩,Z3150⟩,⟨⟨Z621,Z5139,Z621,Z621⟩,⟨Z1505,Z6626,Z1505,Z1505⟩,⟨Z2336,Z7511,Z2336,Z2336⟩,Z3437⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5293,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1638 32),Z6819,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2475 112),(R Z7691 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3710⟩,⟨⟨Z1142,Z5681,Z1142,Z1142⟩,⟨Z1963,(R Z6962 u99 99),Z1963,Z1963⟩,(R u113 Z2937 113),Z4869⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25823 ok25823)
