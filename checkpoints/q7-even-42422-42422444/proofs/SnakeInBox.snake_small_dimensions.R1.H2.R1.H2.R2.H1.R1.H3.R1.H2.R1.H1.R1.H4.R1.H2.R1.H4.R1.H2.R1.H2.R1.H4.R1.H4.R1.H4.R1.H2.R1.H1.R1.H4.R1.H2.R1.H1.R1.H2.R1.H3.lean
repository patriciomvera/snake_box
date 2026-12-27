import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s31206 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3195211) (lf 1062927584633339918) (lf 1138821)) (node (lf 101716168335497) (lf 9371657643955939688476) (lf 1062977062656868422) (lf 101716168335497)) (node (lf 128106595131529) (lf 9371864823832450269238) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 141300800766022) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43433863553039) (lf 3473791) (lf 6272640665065582018582) (lf 43433863553039)) (node (lf 7010555477762724118670) (lf 8855419025868775440412) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448785) (lf 8855401042256591503444) (lf 5436448785) (lf 5436448785)) (node (lf 131407411798191) (lf 6124994647185017716744) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 117659959279767) (lf 7379409277394614468624) (lf 882790194058133530) (lf 117659959279767)) (node (lf 3825541145) (lf 8855392005370522796062) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 10805493772) (lf 8120901705) (lf 8120901705)) (node (lf 15772377275) (lf 909805195020582924) (lf 15772377275) (lf 15772377275))) (node (node (lf 86441664369572614550765582) (lf 9297861658262689251352) (lf 882796794349125670) (lf 86441664369572614550765582)) (node (lf 17114325179) (lf 9371765739143089799212) (lf 17114325179) (lf 17114325179)) (node (lf 14967070879) (lf 1157554856941944858) (lf 14967070879) (lf 14967070879)) (node (lf 3490073) (lf 1062977062656868364) (lf 3490073) (lf 3490073)))) (node (node (node (lf 319503) (lf 3473755) (lf 7453160227091591118868) (lf 319503)) (node (lf 163831125229611) (lf 6715398554930970476572) (lf 163831125229611) (lf 163831125229611)) (node (lf 113813212455051) (lf 8855337977568157040698) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726091) (lf 1157552661676752978) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854089) (lf 927848736225869854) (lf 7748515298953851863062) (lf 26939175854089)) (node (lf 11879702701) (lf 8855193846986918133790) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 88520619204628) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279994892218925104) (lf 8707556831907562078216) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1269787) (lf 9297915697060171284496) (lf 8707908122574102265882) (lf 1269787)) (node (lf 1414164371881811994) (lf 7895990182247599030312) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 12765570287955625000986) (lf 1157536164438687758) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2089087) (lf 1062931982679457804) (lf 2089087) (lf 2089087))) (node (node (lf 1319069) (lf 7379472332187444281368) (lf 8781713119864653971494) (lf 1319069)) (node (lf 1564849) (lf 7896134299634698403884) (lf 1564849) (lf 1564849)) (node (lf 1056849) (lf 1157554857613033508) (lf 1056849) (lf 1056849)) (node (lf 3490079) (lf 7453160223793056235534) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110511187370117) (lf 3162479) (lf 7748398204264028389396) (lf 110511187370117)) (node (lf 97318390292645) (lf 9297978754052024352796) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 8855392028460266979400) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639378441399271468) (lf 74771488407560) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 46732801187861) (lf 1144026468625399884) (lf 8707809041183276679190) (lf 46732801187861)) (node (lf 31339638464533) (lf 9371729702649489375262) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530389) (lf 909815644542287880) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980418773) (lf 8560036922513145774088) (lf 16980418773) (lf 16980418773))) (node (node (lf 837756402579759242) (lf 7822239221555506102288) (lf 7748398213060121411620) (lf 837756402579759242)) (node (lf 4094124085) (lf 7896107275837910876200) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 1157532866306408468) (lf 6241869909) (lf 6241869909)) (node (lf 2105593) (lf 1062939679260966924) (lf 2105593) (lf 2105593))) (node (node (lf 810742502202318980) (lf 7822320290746845429784) (lf 7748542331546732412970) (lf 810742502202318980)) (node (lf 1613893) (lf 8043618181331607306286) (lf 1613893) (lf 1613893)) (node (lf 1712289) (lf 1157552658723962918) (lf 1712289) (lf 1712289)) (node (lf 3195179) (lf 6272631653468280750094) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13624500363) (lf 3449251) (lf 7231817313704694988822) (lf 13624500363)) (node (lf 34637770711055) (lf 8855337961075482624028) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967755) (lf 9150666036628746534988) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574767) (lf 8559928836122088685576) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237015) (lf 5829873768000938803216) (lf 6272640667264605274138) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 8855274911780210950174) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 90170758299660) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800631) (lf 1044909887320539144) (lf 8523800631) (lf 8523800631))) (node (node (lf 846764701413228692) (lf 8855391997673941401616) (lf 1044925281423130660) (lf 846764701413228692)) (node (lf 12684992669) (lf 8855401018067335692328) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 1157540563022135318) (lf 16980353181) (lf 16980353181)) (node (lf 3293453) (lf 1071950177184858124) (lf 3293453) (lf 3293453))) (node (node (lf 126456052433063) (lf 9372080980121890029592) (lf 1062957271447289924) (lf 126456052433063)) (node (lf 47834058006599) (lf 9298122879135705120814) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876165) (lf 1157552658992398378) (lf 1876165) (lf 1876165)) (node (lf 3473729) (lf 8781397854696597929998) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 10000343173) (lf 3342667) (lf 909805197973864462) (lf 10000343173)) (node (lf 128104447385737) (lf 7822176177757792567324) (lf 129750291808326) (lf 128104447385737)) (node (lf 1044949476249731208) (lf 9298086854736732602422) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108474212521) (lf 141302814277702) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96216999387275) (lf 878288798419763216) (lf 7748380190965030502422) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 9298239962830412316700) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448525) (lf 9298239993616737894484) (lf 14027448525) (lf 14027448525)) (node (lf 140203773255855) (lf 8559964864919107715080) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 48929945329673) (lf 8043492064049366286352) (lf 909811792090808346) (lf 48929945329673)) (node (lf 12416639145) (lf 9150566932148176764958) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 725164211931660302) (lf 14564384969) (lf 14564384969)) (node (lf 138554170359994) (lf 78073244532748) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 122608365592719) (lf 7379409281792660979736) (lf 1062940778772873254) (lf 122608365592719)) (node (lf 17114325167) (lf 7527172396562072010796) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 747687708901818404) (lf 17114587343) (lf 17114587343)) (node (lf 3277083) (lf 130849803452428) (lf 3277083) (lf 3277083)))) (node (node (node (lf 581671) (lf 3375457) (lf 6125057704176870785044) (lf 581671)) (node (lf 837765199746654346) (lf 7600842270470639566876) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8634004080183119200394) (lf 9298140900131284402234) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 1157554862176436328) (lf 16040943787) (lf 16040943787))) (node (node (lf 82209907429036952849072140) (lf 1080971124227833896) (lf 882787998256103446) (lf 82209907429036952849072140)) (node (lf 11879686313) (lf 7527046288075924013086) (lf 11879686313) (lf 11879686313)) (node (lf 120410953392339) (lf 88519812939784) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192074417) (lf 7231862342004387381256) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50031738740763) (lf 7379472327789397770256) (lf 1071941381629263898) (lf 50031738740763)) (node (lf 1548475) (lf 9371729708147047514152) (lf 1548475) (lf 1548475)) (node (lf 121510733439131) (lf 1157552657113350158) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138711701987074490430) (lf 765696601867108364) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 29140078370853) (lf 6715398552731947221016) (lf 7453367404769078444074) (lf 29140078370853)) (node (lf 1548449) (lf 7896161321232462676012) (lf 1548449) (lf 1548449)) (node (lf 1827033) (lf 1157518573862993958) (lf 1827033) (lf 1827033)) (node (lf 3227941) (lf 675618017350172686) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110512261177481) (lf 3342703) (lf 909808493555925012) (lf 110512261177481)) (node (lf 130304007577765) (lf 7600896313666168111132) (lf 130304007577765) (lf 130304007577765)) (node (lf 990906280989769924) (lf 9298122893429356281928) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507057823949) (lf 1071931485486940168) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516339658901) (lf 1144046259834699888) (lf 1062931983351250966) (lf 99516339658901)) (node (lf 12416622741) (lf 7379517371482252951582) (lf 12416622741) (lf 12416622741)) (node (lf 117112149942421) (lf 1044923633363648520) (lf 117112149942421) (lf 117112149942421)) (node (lf 138555109966036) (lf 765686708141637640) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 981886983952621706) (lf 8043618164838932889616) (lf 8560172045895129923620) (lf 981886983952621706)) (node (lf 4094074909) (lf 8855355982071061905448) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 1157552657516003348) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 909818389160312844) (lf 3285391) (lf 3285391))) (node (node (lf 1026919682631049348) (lf 9371864807339775852568) (lf 8560235099588448108586) (lf 1026919682631049348)) (node (lf 178126521434181) (lf 9298059828740921819182) (lf 178126521434181) (lf 178126521434181)) (node (lf 1876163) (lf 91267384262689) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 7748371179367729233934) (lf 3326251) (lf 3326251)))) (node (node (node (lf 42334217707533) (lf 3187075) (lf 8707556839604143472662) (lf 42334217707533)) (node (lf 131403519221931) (lf 9150503880653881835548) (lf 131403519221931) (lf 131403519221931)) (node (lf 131406606491791) (lf 9372081008709192351820) (lf 131406606491791) (lf 131406606491791)) (node (lf 1648386740367253550) (lf 5534689829625983565832) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 3691192343) (lf 6862891436130552741904) (lf 7748380193164053757978) (lf 3691192343)) (node (lf 12819292327) (lf 7600959365160463040542) (lf 12819292327) (lf 12819292327)) (node (lf 999917878962176150) (lf 141298653020172) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 13872528070710259286072) (lf 8707773004689676255240) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 990895282853224596) (lf 9298239956233342550032) (lf 765703200816054310) (lf 990895282853224596)) (node (lf 4228341807) (lf 9298239969427482083368) (lf 4228341807) (lf 4228341807)) (node (lf 8523604059) (lf 141297311465494) (lf 8523604059) (lf 8523604059)) (node (lf 3440913) (lf 111055641034764) (lf 3440913) (lf 3440913))) (node (node (lf 57727112241161) (lf 6641539521041959993372) (lf 1044942873609175108) (lf 57727112241161)) (node (lf 1646665) (lf 9372026949020989390894) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1157555957527330858) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 7453250295785603809294) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 13221666949) (lf 3375445) (lf 945833994992893966) (lf 13221666949)) (node (lf 8560118009301034123400) (lf 9371702679952213475356) (lf 1062977063327989864) (lf 8560118009301034123400)) (node (lf 1663051) (lf 9371900852629469298742) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 10805493830) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927828394321764490) (lf 900827138058944536) (lf 7453250300183650320406) (lf 927828394321764490)) (node (lf 3288719401) (lf 6420223629252828135454) (lf 3288719401) (lf 3288719401)) (node (lf 14027432137) (lf 9372026971011221946454) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762365821102) (lf 6051225685288554807304) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 84628054252200188107194376) (lf 6420223621556246741008) (lf 1071941381092065306) (lf 84628054252200188107194376)) (node (lf 12416622745) (lf 9372026940224896368670) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 1157516373229092878) (lf 14564368537) (lf 14564368537)) (node (lf 1711438235534458940) (lf 738672804676943884) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 8191210140627843104910) (lf 8855148807692109463576) (lf 8707773021182350671910) (lf 8191210140627843104910)) (node (lf 516129) (lf 9298059827641410191404) (lf 516129) (lf 516129)) (node (lf 778329) (lf 882795697723179044) (lf 778329) (lf 778329)) (node (lf 3391773) (lf 8781316789903305113614) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 6272640663966070390804) (lf 22541666230281)) (node (lf 1053944579064422538) (lf 8855220867485170778140) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 59928820162635) (lf 9150503904843137646664) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941613) (lf 141303082827884) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059465) (lf 1080971125167358006) (lf 1062931982679851030) (lf 114908697059465)) (node (lf 16174686377) (lf 9371720695450234617886) (lf 16174686377) (lf 16174686377)) (node (lf 119861130453186) (lf 725164211529007112) (lf 119861130453186) (lf 119861130453186)) (node (lf 9445818464107210014896) (lf 8560027915313891016712) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 102815008792731) (lf 8043555114444149587984) (lf 7453232293481722200100) (lf 102815008792731)) (node (lf 12819325083) (lf 8855256902879259574312) (lf 12819325083) (lf 12819325083)) (node (lf 14967070923) (lf 88520216461326) (lf 14967070923) (lf 14967070923)) (node (lf 1153061708313116862) (lf 945840589646282764) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 160532187643941) (lf 7379517368183718068248) (lf 8781532978078582079530) (lf 160532187643941)) (node (lf 2105529) (lf 9150666019036560490540) (lf 2105529) (lf 2105529)) (node (lf 1810649) (lf 141298384814118) (lf 1810649) (lf 1810649)) (node (lf 3162407) (lf 7231817309306648477710) (lf 3162407) (lf 3162407)))) (node (node (node (lf 900812294115631236) (lf 3457393) (lf 1071938082557181972) (lf 900812294115631236)) (node (lf 1062946280693907620) (lf 9150422815860589019164) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062970472298815684) (lf 9372026963314640552008) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9298240007368016167116) (lf 5682236760618164142088) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 99516339626117) (lf 6346364587667236257808) (lf 7231862351899992031258) (lf 99516339626117)) (node (lf 1548469) (lf 8855256897381701435422) (lf 1548469) (lf 1548469)) (node (lf 14295802005) (lf 141296371941384) (lf 14295802005) (lf 14295802005)) (node (lf 138553767657652) (lf 882780298453483528) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 51129237069845) (lf 8855337954478412857360) (lf 1044925280483328036) (lf 51129237069845)) (node (lf 8389107741) (lf 8855364989270316662824) (lf 8389107741) (lf 8389107741)) (node (lf 14832853205) (lf 738678859641421846) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 1071947978161569804) (lf 3449251) (lf 3449251))) (node (node (lf 1324087980348211239) (lf 8855392002071987912728) (lf 8707908131370195288106) (lf 1324087980348211239)) (node (lf 112713432342661) (lf 8855364992568851546158) (lf 112713432342661) (lf 112713432342661)) (node (lf 128658297356482) (lf 882798996258062378) (lf 128658297356482) (lf 128658297356482)) (node (lf 3359031) (lf 738668412133474318) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1207006484530069517) (lf 3416479) (lf 7231862349700968775702) (lf 1207006484530069517)) (node (lf 105015105904807) (lf 8855364982673246896156) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092566125297806) (lf 9150548944137946316878) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090799) (lf 666607516339306504) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985504407) (lf 7895909104260166680592) (lf 747682208457998362) (lf 100615985504407)) (node (lf 855785096552431766) (lf 7600977379558972555294) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1777753) (lf 17247551500) (lf 1777753) (lf 1777753)) (node (lf 16712016057) (lf 945830696458010632) (lf 16712016057) (lf 16712016057))) (node (node (lf 52228882915351) (lf 6715317487938654404632) (lf 8707628905994274553894) (lf 52228882915351)) (node (lf 4228309023) (lf 6715398563727063498796) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 765700457674129434) (lf 6376054815) (lf 6376054815)) (node (lf 3178773) (lf 130849266253836) (lf 3178773) (lf 3178773))) (node (node (lf 89464347826477860678582280) (lf 7526983236581629083676) (lf 1044946171204288582) (lf 89464347826477860678582280)) (node (lf 40136939708425) (lf 9371864822732938641460) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 1157536168062566468) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342661) (lf 8781415869095107444750) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 188425) (lf 3490133) (lf 6051207677487115059220) (lf 188425)) (node (lf 1342104577880981547) (lf 7895981168451274506268) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 181424653697099) (lf 9298239977124063477814) (lf 181424653697099) (lf 181424653697099)) (node (lf 9150666052579047833768) (lf 1157552661139882058) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1187857) (lf 981891931620196380) (lf 8781415873493153955862) (lf 1187857)) (node (lf 7583703085) (lf 7600815249972386922526) (lf 7583703085) (lf 7583703085)) (node (lf 14027399313) (lf 9372026973210245202010) (lf 14027399313) (lf 14027399313)) (node (lf 62129856946281) (lf 693629114103578632) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6789122479188201341064) (lf 7822176171160722800656) (lf 909811795043631130) (lf 6789122479188201341064)) (node (lf 16711622809) (lf 6715398561528040243240) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 1157532865903755278) (lf 1794139) (lf 1794139)) (node (lf 2072813) (lf 82468069883916) (lf 2072813) (lf 2072813))) (node (node (lf 270365) (lf 7895963151853741735960) (lf 8781596026274342125606) (lf 270365)) (node (lf 1056817) (lf 8043699245025388494892) (lf 1056817) (lf 1056817)) (node (lf 761937) (lf 909817295487451172) (lf 761937) (lf 761937)) (node (lf 3522845) (lf 6124994650483552600078) (lf 3522845) (lf 3522845)))) (node (node (node (lf 84122371432581) (lf 3178861) (lf 7748380189865518874644) (lf 84122371432581)) (node (lf 59926403964941) (lf 7822239228152575868956) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388872717) (lf 9150512912042392404040) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 693629111150673928) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 963880284506996808) (lf 8560199059796312801302) (lf 1220629)) (node (lf 1491124) (lf 7822203200455068467230) (lf 1491124) (lf 1491124)) (node (lf 12544200349672429731860) (lf 747686057956655112) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 974931) (lf 7231871349203642138632) (lf 974931) (lf 974931))) (node (node (lf 102815008776331) (lf 7600842263873569800208) (lf 8781397866791225835556) (lf 102815008776331)) (node (lf 12550758555) (lf 7822257249148155150376) (lf 12550758555) (lf 12550758555)) (node (lf 14698569883) (lf 747686058761961492) (lf 14698569883) (lf 14698569883)) (node (lf 1056889) (lf 747687700647411724) (lf 1056889) (lf 1056889))) (node (node (lf 125905692598437) (lf 9371765728147973521432) (lf 1044928579018211370) (lf 125905692598437)) (node (lf 9445588753034933305504) (lf 7822239238048180518958) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777873) (lf 945847192018108454) (lf 1777873) (lf 1777873)) (node (lf 3424553) (lf 8707556835206096961550) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11476787339) (lf 3252619) (lf 8781596016378737475604) (lf 11476787339)) (node (lf 1433647) (lf 7600959364060951412764) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 9298086866831360507980) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298226494919463764140) (lf 7231763262812585050120) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954848893111279748) (lf 7822104113566684741648) (lf 8560027925209495666714) (lf 954848893111279748)) (node (lf 101716973625493) (lf 7600896314765679738910) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003847) (lf 88520752545804) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511255) (lf 8781532959386884407304) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85837127663781805736280084) (lf 9371864802941729341456) (lf 7748542328248197529636) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 7896161319033439420456) (lf 16980091067) (lf 16980091067)) (node (lf 16980353237) (lf 88520752939030) (lf 16980353237) (lf 16980353237)) (node (lf 3383707) (lf 909820588183601164) (lf 3383707) (lf 3383707))) (node (node (lf 127005875364007) (lf 9371909843336049639448) (lf 1071950177722286122) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 8855392014166615818286) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 909820594022334506) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 7453232281387094294542) (lf 3350935) (lf 3350935)))) (node (node (node (lf 3154255887) (lf 3539325) (lf 8560027923010472411158) (lf 3154255887)) (node (lf 131403384971407) (lf 9371900838335818137628) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465225) (lf 9298239990318203011150) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735759) (lf 8781316786604770230280) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 100066162573463) (lf 9371648630159615164432) (lf 8560054946807259938842) (lf 100066162573463)) (node (lf 8120639543) (lf 8855364983772758523934) (lf 8120639543) (lf 8120639543)) (node (lf 5973401625) (lf 141302814277644) (lf 5973401625) (lf 5973401625)) (node (lf 16980467931) (lf 738668406630367244) (lf 16980467931) (lf 16980467931))) (node (node (lf 86440483642843358226989070) (lf 7822122132363240767512) (lf 7748515307749944885286) (lf 86440483642843358226989070)) (node (lf 8523341855) (lf 8855220876281263800364) (lf 8523341855) (lf 8523341855)) (node (lf 105785658223678075989245982) (lf 909815645750247450) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375385) (lf 1062960569982205964) (lf 3375385) (lf 3375385))) (node (node (lf 92919941079177) (lf 8043492070646436053020) (lf 1044950569250865222) (lf 92919941079177)) (node (lf 99135754527527676485877768) (lf 8855337975369133785142) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621361844068098120) (lf 1157554859760517188) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3457353) (lf 882783600209592334) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 1597573) (lf 3244363) (lf 1071934784022298638) (lf 1597573)) (node (lf 128105521160359) (lf 6715371533333206204444) (lf 1071984262045827142) (lf 128105521160359)) (node (lf 128107132035209) (lf 7896134305132256542774) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 115459526115398) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3154370575) (lf 3506559) (lf 7231871356900223533078) (lf 3154370575)) (node (lf 8781505959783715651750) (lf 9150566931048665137180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583965257) (lf 9298122900026426048596) (lf 7583965257) (lf 7583965257)) (node (lf 140203773452495) (lf 7231799291609604079624) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1253401) (lf 7526983229984559317008) (lf 7453367395972985421850) (lf 1253401)) (node (lf 8120639529) (lf 8043744273325080887326) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 17247944716) (lf 5973286937) (lf 5973286937)) (node (lf 139654890078426) (lf 945833992576417804) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 87421577519247) (lf 6198817661073102192664) (lf 909818389160575014) (lf 87421577519247)) (node (lf 12819292335) (lf 7379535393577343860780) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 1071945232335880218) (lf 14967038159) (lf 14967038159)) (node (lf 3522841) (lf 127551268519948) (lf 3522841) (lf 3522841)))) (node (node (node (lf 581647) (lf 3539291) (lf 7748308132271480815636) (lf 581647)) (node (lf 102816082665643) (lf 6862972507520915324956) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221707) (lf 8043735281518988918842) (lf 120410282221707) (lf 120410282221707)) (node (lf 15906726059) (lf 1157554860700041298) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898505) (lf 981891931754414110) (lf 8560172038198548529174) (lf 44531361898505)) (node (lf 11879702697) (lf 9297915704756752678942) (lf 11879702697) (lf 11879702697)) (node (lf 5839167571) (lf 88521021857818) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 693629117324804104) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 32437673631771) (lf 6420241635954756255760) (lf 1044919783864991770) (lf 32437673631771)) (node (lf 11584834534455803985946) (lf 8855220874082240544808) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12765570287955624935450) (lf 945844441963970574) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 69826975227967) (lf 1071939182068416524) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1319065) (lf 7527046284777389129752) (lf 1062940779444273190) (lf 1319065)) (node (lf 1564833) (lf 8855364991469339918380) (lf 1564833) (lf 1564833)) (node (lf 663585) (lf 1157555957124677668) (lf 663585) (lf 663585)) (node (lf 3522847) (lf 7748308128972945932302) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110512261111941) (lf 3211631) (lf 765693308432629780) (lf 110512261111941)) (node (lf 130304007577771) (lf 9371765730346996776988) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629963) (lf 9298113886230101524552) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057873069) (lf 945830694041518088) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1243022086335823893) (lf 954876383787122766) (lf 8781596017478249103382) (lf 1243022086335823893)) (node (lf 33538661720085) (lf 6862999530218191224862) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330785989) (lf 1157536164036034568) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980418741) (lf 8707610875103090622472) (lf 16980418741) (lf 16980418741))) (node (node (lf 981871590655615114) (lf 9297978747454954586128) (lf 8560054952304818077732) (lf 981871590655615114)) (node (lf 4094124077) (lf 8855337967672552390696) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 88520618721300) (lf 6241869901) (lf 6241869901)) (node (lf 2105585) (lf 765703198936973324) (lf 2105585) (lf 2105585))) (node (node (lf 1026919682631073957) (lf 7896107267041817853976) (lf 8560199070791429079082) (lf 1026919682631073957)) (node (lf 46734412161093) (lf 7600959373956556062766) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445732885817342951584) (lf 1157554857747251238) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3244331) (lf 7231862345302922264590) (lf 3244331) (lf 3244331)))) (node (node (node (lf 909820593553129611) (lf 3473785) (lf 693636810684973078) (lf 909820593553129611)) (node (lf 61026049777679) (lf 9298059818845317169180) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967695) (lf 9372026965513663807564) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856700463) (lf 8707502788712033533960) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 2080579607) (lf 6198808649475800924176) (lf 7231871359099246788634) (lf 2080579607)) (node (lf 12416639143) (lf 9150422816960100646942) (lf 12416639143) (lf 12416639143)) (node (lf 119311441748119) (lf 141298250317836) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975031351) (lf 1062924286098456584) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 990879889489084564) (lf 9298113855443775946768) (lf 1062939679932645412) (lf 990879889489084564)) (node (lf 16980091053) (lf 9150548923247225389096) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 1062938032812687382) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 107756837699596) (lf 3326221) (lf 3326221))) (node (node (lf 1384489) (lf 6198817663272125448220) (lf 1071964470836248644) (lf 1384489)) (node (lf 5302198343) (lf 9371909855430677545006) (lf 5302198343) (lf 5302198343)) (node (lf 1876133) (lf 1062942981353209898) (lf 1876133) (lf 1876133)) (node (lf 3506497) (lf 747675611388231694) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 11074084997) (lf 3490125) (lf 8560235084195285319694) (lf 11074084997)) (node (lf 128104984289417) (lf 7895963154052764991516) (lf 130849803452486) (lf 128104984289417)) (node (lf 1044953874296242312) (lf 7896161326730020814902) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136905372803273) (lf 141303082745926) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938927759) (lf 918841536031588368) (lf 747680009434742806) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 9372026939125384740892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448521) (lf 9372026969911710318676) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762366017742) (lf 8707538817509052563464) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 48932092846101) (lf 8855148803294062952464) (lf 945840589646643226) (lf 48932092846101)) (node (lf 12416639129) (lf 9298140884738121613342) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 1157509776159227918) (lf 16711885015) (lf 16711885015)) (node (lf 139653681987770) (lf 81368558239756) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 7010483411371519295630) (lf 7600770210677578252312) (lf 1071947978161831974) (lf 7010483411371519295630)) (node (lf 17114325151) (lf 8043681230626878980140) (lf 17114325151) (lf 17114325151)) (node (lf 14966972575) (lf 1157516374705487908) (lf 14966972575) (lf 14966972575)) (node (lf 3293467) (lf 5534689832924518449166) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1122313) (lf 3408225) (lf 738671707447132180) (lf 1122313)) (node (lf 1053944579064430763) (lf 7822203199355556839452) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8634058123378647646346) (lf 9371927876426256826426) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925323) (lf 1157555961688080488) (lf 1925323) (lf 1925323))) (node (node (lf 82209907429036952849072136) (lf 963877534318641198) (lf 909809593067552790) (lf 82209907429036952849072136)) (node (lf 11879686289) (lf 8043555122140730982430) (lf 11879686289) (lf 11879686289)) (node (lf 981902380739748034) (lf 141296371073032) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 132507057856721) (lf 738665110377365512) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1270064574955225115) (lf 7527046280379342618640) (lf 6272640672762163413028) (lf 1270064574955225115)) (node (lf 12685107371) (lf 7379517376979811090472) (lf 12685107371) (lf 12685107371)) (node (lf 14832853147) (lf 1157554856136638478) (lf 14832853147) (lf 14832853147)) (node (lf 17114718431) (lf 882790193923571724) (lf 17114718431) (lf 17114718431))) (node (node (lf 1315079681447624741) (lf 7379481339386699038744) (lf 7748515309948968140842) (lf 1315079681447624741)) (node (lf 2105533) (lf 9298113870836938735660) (lf 2105533) (lf 2105533)) (node (lf 1827025) (lf 882796797234806822) (lf 1827025) (lf 1827025)) (node (lf 3260709) (lf 6051225688587089690638) (lf 3260709) (lf 3260709)))) (node (node (node (lf 110512261243017) (lf 3375473) (lf 945837291111759892) (lf 110512261243017)) (node (lf 130304812884133) (lf 7822257242551085383708) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027697860) (lf 9371909869724328706120) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057627309) (lf 74774709633032) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108525703317) (lf 5756068777307456864272) (lf 1071939182606008342) (lf 117108525703317)) (node (lf 1515701) (lf 7600878300367170224158) (lf 1515701) (lf 1515701)) (node (lf 14295916693) (lf 1157552656710696968) (lf 14295916693) (lf 14295916693)) (node (lf 138555109966004) (lf 7748398197666958622728) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 1286173) (lf 7527172381168909221904) (lf 882795694837497892) (lf 1286173)) (node (lf 8389107765) (lf 9371864816135868874792) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 1157554856539291668) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 945847186716147724) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 7896134288639582126104) (lf 8707809052178392956970) (lf 1368103)) (node (lf 178126521466949) (lf 7600977388355065577518) (lf 178126521466949) (lf 178126521466949)) (node (lf 1925351) (lf 91270270599206) (lf 1925351) (lf 1925351)) (node (lf 3506477) (lf 8560027918612425900046) (lf 3506477) (lf 3506477)))) (node (node (node (lf 42334217805837) (lf 3219847) (lf 693636813906198550) (lf 42334217805837)) (node (lf 97318524477583) (lf 9371864809538799108124) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065200842) (lf 7896161339924160348238) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1648379043718479918) (lf 6051198663690790535176) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 47832447000599) (lf 7379400270195359711248) (lf 8560036932408750424090) (lf 47832447000599)) (node (lf 12819292311) (lf 7896107270340352737310) (lf 12819292311) (lf 12819292311)) (node (lf 118761685926038) (lf 107762944606220) (lf 118761685926038) (lf 118761685926038)) (node (lf 113643749955258445145505848) (lf 909801899438981128) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1302559) (lf 9372026932528314974224) (lf 7453250308979743342630) (lf 1302559)) (node (lf 4228341791) (lf 9372026945722454507560) (lf 4228341791) (lf 4228341791)) (node (lf 6376087583) (lf 738678859909857306) (lf 6376087583) (lf 6376087583)) (node (lf 3457297) (lf 115454224416780) (lf 3457297) (lf 3457297))) (node (node (lf 57727649128485) (lf 6715326497336932417564) (lf 8781713136357328388164) (lf 57727649128485)) (node (lf 44535120453701) (lf 9372062977818008420398) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 141298653642794) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 7748398200965493506062) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 13221798021) (lf 3391829) (lf 1044913186795225102) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 6420241642551826022428) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 50033081294923) (lf 8855401025763917086774) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052579048063176) (lf 17247944774) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 927837190414786698) (lf 981891931351760920) (lf 7748398205363540017174) (lf 927837190414786698)) (node (lf 3288719377) (lf 6715371534432717832222) (lf 3288719377) (lf 3288719377)) (node (lf 16174948557) (lf 9298276023513268551766) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762097385646) (lf 6125012661583527231496) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84122774184073) (lf 7379454313390888255504) (lf 84670314758170) (lf 84122774184073)) (node (lf 16711622837) (lf 6420241649148895789096) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 765700456868823054) (lf 16711885001) (lf 16711885001)) (node (lf 1711438235534327868) (lf 747680004065902604) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 8191210140627843072142) (lf 9297870665461944008728) (lf 909818392113397798) (lf 8191210140627843072142)) (node (lf 466993) (lf 9371846803936382615596) (lf 466993) (lf 466993)) (node (lf 778321) (lf 1157532867380150308) (lf 778321) (lf 778321)) (node (lf 3440925) (lf 666610818095415310) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 7231871355800711905300) (lf 40133852274697)) (node (lf 1417261) (lf 9297942725255005323292) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 9298077857433082495048) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 141303217045614) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 792721505079378056) (lf 1144021519950659638) (lf 1071939182068809750) (lf 792721505079378056)) (node (lf 16174686353) (lf 6862972508620426952734) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 738678858701897736) (lf 1744981) (lf 1744981)) (node (lf 9445818464107209818288) (lf 8781388844198808289288) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 102814874558603) (lf 9371720687753653223440) (lf 7748380198661611896868) (lf 102814874558603)) (node (lf 1564859) (lf 9150404808059149271080) (lf 1564859) (lf 1564859)) (node (lf 14967070875) (lf 141296774594574) (lf 14967070875) (lf 14967070875)) (node (lf 2105473) (lf 1044919782924828684) (lf 2105473) (lf 2105473))) (node (node (lf 160532187676709) (lf 7600878297068635340824) (lf 882798993372381226) (lf 160532187676709)) (node (lf 1450145) (lf 9298239971626505338924) (lf 1450145) (lf 1450145)) (node (lf 1810641) (lf 909818394999078950) (lf 1810641) (lf 1810641)) (node (lf 3211559) (lf 693632412638461966) (lf 3211559) (lf 3211559)))) (node (node (node (lf 900812294652502148) (lf 3482023) (lf 81371779874836) (lf 900812294652502148)) (node (lf 1062952877965025450) (lf 9297996768450533867548) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1695823) (lf 9298276015816687157320) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167084) (lf 6051171642093026263048) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117108525670533) (lf 6420151563962208682000) (lf 738675005982015514) (lf 117108525670533)) (node (lf 12148056213) (lf 9297978755151535980574) (lf 12148056213) (lf 12148056213)) (node (lf 8117540287063797563540) (lf 88520215609356) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135043460841767092) (lf 7748515291257270468616) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 33537051025421) (lf 9298059812248247402512) (lf 1062939679261245476) (lf 33537051025421)) (node (lf 12685107381) (lf 9150512894450206359592) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 747686058896179222) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 91267384262668) (lf 3482023) (lf 3482023))) (node (node (lf 100617059377319) (lf 8043744270026546003992) (lf 1044928579958013994) (lf 100617059377319)) (node (lf 117111478853765) (lf 9150512897748741242926) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 1157532867782803498) (lf 15906709733) (lf 15906709733)) (node (lf 3522871) (lf 6272640660667535507470) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1207006484530167821) (lf 3441021) (lf 738672806958759958) (lf 1207006484530167821)) (node (lf 96218744414351) (lf 7896161312436369653788) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978771065200782) (lf 9298122896727891165262) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 140203907735783) (lf 7453151213295266594824) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118208171548823) (lf 8043483056850111528976) (lf 7231889373497756303386) (lf 118208171548823)) (node (lf 3825655861) (lf 8855355976573503766558) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 111061479538700) (lf 5973401685) (lf 5973401685)) (node (lf 1153058409375531192) (lf 1044909888260341768) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 34636696870927) (lf 6862891440528599253016) (lf 765703204037279782) (lf 34636696870927)) (node (lf 8523341879) (lf 7527055302971760164908) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 1157518573057687578) (lf 8523604047) (lf 8523604047)) (node (lf 3277077) (lf 7919419404) (lf 3277077) (lf 3277077))) (node (node (lf 89464347826477860678565896) (lf 7600770212876601507868) (lf 1062960569982206022) (lf 89464347826477860678565896)) (node (lf 57729259986953) (lf 9372026952319524274228) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 1157540566109143108) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211591) (lf 765690009897746446) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 319497) (lf 3539285) (lf 6124994653782087483412) (lf 319497)) (node (lf 1342104577880981547) (lf 8043555121041219354652) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 181425459003467) (lf 9372026953419035902006) (lf 181425459003467) (lf 181425459003467)) (node (lf 9150666052578913616040) (lf 1157554860163170378) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9346855575561) (lf 878297595452440606) (lf 765694407944257558) (lf 9346855575561)) (node (lf 3288670225) (lf 7822176178857304195102) (lf 3288670225) (lf 3288670225)) (node (lf 16174948497) (lf 9372063014101892137072) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991999184944) (lf 7453178234893030866952) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7969822190145161576596) (lf 7895963147455695224848) (lf 8560235090792355086362) (lf 7969822190145161576596)) (node (lf 1531963) (lf 7379481348182792060968) (lf 1531963) (lf 1531963)) (node (lf 51133398278171) (lf 88520216068110) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072797) (lf 909809593067159564) (lf 2072797) (lf 2072797))) (node (node (lf 270361) (lf 8855193843688383250456) (lf 945847189132427302) (lf 270361)) (node (lf 96718788214909369626001440) (lf 8855355984270085161004) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729169) (lf 1157536165915082788) (lf 729169) (lf 729169)) (node (lf 3359007) (lf 6272568603073497448462) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92918464454789) (lf 3244397) (lf 8560036929110215540756) (lf 92918464454789)) (node (lf 59926403915789) (lf 7896026204447548293148) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 9298086864632337252424) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639378441600868428) (lf 738665108095467528) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 29139004497941) (lf 981894683016511560) (lf 8707773012386257649686) (lf 29139004497941)) (node (lf 1523892) (lf 8043564129339985739806) (lf 1523892) (lf 1523892)) (node (lf 12544200349672429617172) (lf 765700456466169864) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16980582613) (lf 747672309632122888) (lf 16980582613) (lf 16980582613))) (node (node (lf 120407194820747) (lf 7822203192758487072784) (lf 747687706016137252) (lf 120407194820747)) (node (lf 1532075) (lf 8043618178033072422952) (lf 1532075) (lf 1532075)) (node (lf 14698504347) (lf 1157516373631746068) (lf 14698504347) (lf 14698504347)) (node (lf 1056881) (lf 765702099425329164) (lf 1056881) (lf 1056881))) (node (node (lf 99517145063557) (lf 7379535382582227583000) (lf 1062942977796128810) (lf 99517145063557)) (node (lf 1614019) (lf 7896026214343152943150) (lf 1614019) (lf 1614019)) (node (lf 2105561) (lf 945847189870624806) (lf 2105561) (lf 2105561)) (node (lf 3457321) (lf 8781343811501069385742) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13624270987) (lf 3342711) (lf 1044916485330108436) (lf 13624270987)) (node (lf 25841409253391) (lf 7822320292945868685340) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197523471) (lf 8855401037858544992332) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007367613317292) (lf 639585918575034376) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087519273109) (lf 7895891089861657165840) (lf 8707601877799440515098) (lf 954862087519273109)) (node (lf 12148056213) (lf 7822257243650597011486) (lf 12148056213) (lf 12148056213)) (node (lf 47834326425623) (lf 141297310679052) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511223) (lf 882780301674709000) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736280076) (lf 7822347307946563190800) (lf 909817292601770020) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 8855392010868080934952) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 141297311072278) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 945849385739436044) (lf 3178765) (lf 3178765))) (node (node (lf 100067236446375) (lf 9298140881439586730008) (lf 909834881834991684) (lf 100067236446375)) (node (lf 8412634141899923931268) (lf 9298113871936450363438) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941733) (lf 1157536166317735978) (lf 1941733) (lf 1941733)) (node (lf 3375425) (lf 7748380186566983991310) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5301739535) (lf 3359103) (lf 8707601875600417259542) (lf 5301739535)) (node (lf 105015105872015) (lf 8855401011470265925660) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965263) (lf 9372026966613175435342) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735727) (lf 666607519560531976) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117658348617879) (lf 6198817656675055681552) (lf 8707628899397204787226) (lf 117658348617879)) (node (lf 3825639465) (lf 9371873817837565493278) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 141303082745868) (lf 5973385289) (lf 5973385289)) (node (lf 16980467899) (lf 747675606019325964) (lf 16980467899) (lf 16980467899))) (node (node (lf 86441664234464075638292494) (lf 7895909108658213191704) (lf 8560172046994641551398) (lf 86441664234464075638292494)) (node (lf 12819325111) (lf 9150368781461153497132) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 1157540563290570778) (lf 14967070935) (lf 14967070935)) (node (lf 3408153) (lf 111058593857548) (lf 3408153) (lf 3408153))) (node (node (lf 128104447402149) (lf 8855148809891132719132) (lf 1062964968028782662) (lf 128104447402149)) (node (lf 99135754527527676485861384) (lf 9150485880549023481910) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621357445551554600) (lf 1157555959272161348) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3490121) (lf 909805195021041678) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 1597579) (lf 3260747) (lf 78073244991502) (lf 1597579)) (node (lf 128104447402121) (lf 7379454319987958022172) (lf 127551268520006) (lf 128104447402121)) (node (lf 1044953874766045380) (lf 8855364996966898057270) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 136904835915945) (lf 141301337702470) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5301854223) (lf 3539327) (lf 747680006213517334) (lf 5301854223)) (node (lf 8781442908838841073806) (lf 9298140883638609985564) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436416017) (lf 9371909876321398472788) (lf 5436416017) (lf 5436416017)) (node (lf 140203773452463) (lf 675614715594063880) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13745439023113) (lf 7600770206279531741200) (lf 7748515301152875118618) (lf 13745439023113)) (node (lf 8120639513) (lf 9298122870339612098590) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 725160913396727822) (lf 8120901657) (lf 8120901657)) (node (lf 139654890078394) (lf 1062927584632881164) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 105014031999119) (lf 6420178589958019465240) (lf 945847186716409894) (lf 105014031999119)) (node (lf 12819292319) (lf 7527109346167288709164) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 1157555956453589018) (lf 17114587351) (lf 17114587351)) (node (lf 3162395) (lf 1071986461069115404) (lf 3162395) (lf 3162395)))) (node (node (node (lf 319511) (lf 3162463) (lf 675621315885056020) (lf 319511)) (node (lf 96218878664843) (lf 7379481341585722294300) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410416439435) (lf 8855419042361449857082) (lf 120410416439435) (lf 120410416439435)) (node (lf 1958123) (lf 1157555960211685458) (lf 1958123) (lf 1958123))) (node (node (lf 44531361882121) (lf 1080971123556745246) (lf 8707745990788493377558) (lf 44531361882121)) (node (lf 11879702673) (lf 6420241643651337650206) (lf 11879702673) (lf 11879702673)) (node (lf 6107603027) (lf 93469293944874) (lf 6107603027) (lf 6107603027)) (node (lf 132507192107217) (lf 6125057697579801018376) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 50029859676187) (lf 6641602564839673528336) (lf 8781713113267584204826) (lf 50029859676187)) (node (lf 12685107371) (lf 9150368779262130241576) (lf 12685107371) (lf 12685107371)) (node (lf 12765561280206010400794) (lf 1157540562485264398) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 14093889002893308837950) (lf 82471291109388) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1319057) (lf 7895981166252251250712) (lf 1071947978699030566) (lf 1319057)) (node (lf 2105535) (lf 9298086849239174463532) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 141298250989604) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178789) (lf 8707538820807587446798) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92919001391241) (lf 3285391) (lf 882786895523250196) (lf 92919001391241)) (node (lf 103915460059301) (lf 7379535384781250838556) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323589) (lf 8855401035659521736776) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 1044909887320064008) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1243039678521868309) (lf 981897981551394894) (lf 8707908120375079010326) (lf 1243039678521868309)) (node (lf 11363464596172608667668) (lf 8043591150937750011934) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14832804051) (lf 1157540562082611208) (lf 14832804051) (lf 14832804051)) (node (lf 16980287669) (lf 8781397851398063046664) (lf 16980287669) (lf 16980287669))) (node (node (lf 981886983952629915) (lf 9371765723749927010320) (lf 882795691616272420) (lf 981886983952629915)) (node (lf 4094124061) (lf 9298059825442386935848) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 909815645347594260) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 882796790993436684) (lf 3187075) (lf 3187075))) (node (node (lf 1026915284316102788) (lf 8855337958876459368472) (lf 8707773023381373927466) (lf 1026915284316102788)) (node (lf 1459212463857270853) (lf 8855337970971087274030) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1892581) (lf 1071947981584711718) (lf 1892581) (lf 1892581)) (node (lf 3260715) (lf 738668408912248846) (lf 3260715) (lf 3260715)))) (node (node (node (lf 24740957921293) (lf 3506553) (lf 7453178242589612261398) (lf 24740957921293)) (node (lf 91277957943850287122137102) (lf 7600977378459460927516) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606491851) (lf 9298276018015710412876) (lf 131406606491851) (lf 131406606491851)) (node (lf 69826438094895) (lf 8781289765007005958152) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 30238650343447) (lf 6346382602065745772560) (lf 747682205236772890) (lf 30238650343447)) (node (lf 12416639127) (lf 9297996769550045495326) (lf 12416639127) (lf 12416639127)) (node (lf 122609976631447) (lf 91270269943820) (lf 122609976631447) (lf 122609976631447)) (node (lf 13798732086666477617206) (lf 1071931485487415304) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 8117414157133615939732) (lf 9371900831738748370960) (lf 1071946879187402788) (lf 8117414157133615939732)) (node (lf 16980091037) (lf 9298122875837170237480) (lf 16980091037) (lf 16980091037)) (node (lf 6376087639) (lf 1071945232067444758) (lf 6376087639) (lf 6376087639)) (node (lf 3375377) (lf 1062957271447273484) (lf 3375377) (lf 3375377))) (node (node (lf 22542605918217) (lf 6346391615862070296604) (lf 107760058941508) (lf 22542605918217)) (node (lf 5839069255) (lf 9150666020136072118318) (lf 5839069255) (lf 5839069255)) (node (lf 15369543845) (lf 1157554858015686698) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 7231889366900686536718) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 13221568645) (lf 3359055) (lf 8707809036785230168078) (lf 13221568645)) (node (lf 6789194545579406164104) (lf 8043537106642709839900) (lf 8707908148962381332554) (lf 6789194545579406164104)) (node (lf 1044953874766045320) (lf 8855392018564662329398) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 136905372803241) (lf 130852689133638) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113811198697611) (lf 1135014318145765392) (lf 7231889371298733047830) (lf 113811198697611)) (node (lf 1450033) (lf 9372080982320913285148) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 9150666042126304673878) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762366017710) (lf 8781325793804024987656) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84628054252200188107210772) (lf 9371657637358869921808) (lf 1044919782925189146) (lf 84628054252200188107210772)) (node (lf 16711622839) (lf 9371927861033094037534) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 738678859104550926) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 81371779465228) (lf 2072701) (lf 2072701))) (node (node (lf 8191075032088930599054) (lf 7895918115857467949080) (lf 91267384524838) (lf 8191075032088930599054)) (node (lf 516153) (lf 8855337969871575646252) (lf 516153) (lf 516153)) (node (lf 17114587295) (lf 765702107411333156) (lf 17114587295) (lf 17114587295)) (node (lf 3326235) (lf 6124985643284297842702) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1677860873) (lf 3440993) (lf 8560027921910960783380) (lf 1677860873)) (node (lf 1053937981860438154) (lf 7895990175650529263644) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8634058124478159274122) (lf 9372026955618059157562) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925291) (lf 141302814392424) (lf 1925291) (lf 1925291))) (node (node (lf 82209907429036952849055752) (lf 1080971124630487086) (lf 945838390623387670) (lf 82209907429036952849055752)) (node (lf 16174686381) (lf 8855211861385427648542) (lf 16174686381) (lf 16174686381)) (node (lf 117661972979906) (lf 725157614459142152) (lf 117661972979906) (lf 117661972979906)) (node (lf 132507057856689) (lf 7453223270889304653832) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1270064576834273307) (lf 7600833256674315042832) (lf 7231871364596804927524) (lf 1270064576834273307)) (node (lf 12685107355) (lf 7822239234749645635624) (lf 12685107355) (lf 12685107355)) (node (lf 14967070931) (lf 1071945231530573838) (lf 14967070931) (lf 14967070931)) (node (lf 17114718399) (lf 84667093172236) (lf 17114718399) (lf 17114718399))) (node (node (lf 1315079681447624741) (lf 7600842268271616311320) (lf 8560172049193664806954) (lf 1315079681447624741)) (node (lf 1515697) (lf 8855401020266358947884) (lf 1515697) (lf 1515697)) (node (lf 2105567) (lf 1157532867514368038) (lf 2105567) (lf 2105567)) (node (lf 3309861) (lf 6125012664882062114830) (lf 3309861) (lf 3309861)))) (node (node (node (lf 756688309946753156) (lf 3408241) (lf 1044916484390305812) (lf 756688309946753156)) (node (lf 846773498580123812) (lf 8043618171436002656284) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1062970472298815690) (lf 9150666034429723279432) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 130307497500845) (lf 5460875831733246869512) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108257235077) (lf 5829855753602429288464) (lf 6125057707475405668378) (lf 117108257235077)) (node (lf 12685058213) (lf 7822239229252087496734) (lf 12685058213) (lf 12685058213)) (node (lf 14564368581) (lf 1157554855733985288) (lf 14564368581) (lf 14564368581)) (node (lf 138555109834932) (lf 8560054936911655288840) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 15944730714125) (lf 7600959357463881646096) (lf 909817289648947236) (lf 15944730714125)) (node (lf 4094009373) (lf 7822347321140702724136) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 141297177247764) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 1044926379994693644) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 8855364980474223640600) (lf 8781596028473365381162) (lf 30239724216359)) (node (lf 117111747322053) (lf 7822347324439237607470) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 91268123115558) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 8707601871202370748430) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1206988891270283277) (lf 3375485) (lf 6125057705276382412822) (lf 1206988891270283277)) (node (lf 131403519221927) (lf 7822347314543632957468) (lf 131403519221927) (lf 131403519221927)) (node (lf 999913480378728590) (lf 8855392031758801862734) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 13503584177088541343790) (lf 6124985639985762959368) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 3691241495) (lf 7600761199080276983824) (lf 8707610884998695272474) (lf 3691241495)) (node (lf 12282290327) (lf 8043681222930297585694) (lf 12282290327) (lf 12282290327)) (node (lf 122060287959190) (lf 141300398063628) (lf 122060287959190) (lf 122060287959190)) (node (lf 13872528070709319761976) (lf 8560235080896750436360) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 17044242358287) (lf 5829873772398985314328) (lf 7748398214159633039398) (lf 17044242358287)) (node (lf 8523341883) (lf 9372062974519473537064) (lf 8523341883) (lf 8523341883)) (node (lf 6376054863) (lf 1157515274522755098) (lf 6376054863) (lf 6376054863)) (node (lf 3490065) (lf 127550328717324) (lf 3490065) (lf 3490065))) (node (node (lf 57728185999397) (lf 6862900449926877265948) (lf 1062957272118689860) (lf 57728185999397)) (node (lf 48933166964805) (lf 9371765743541136310324) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857454854310) (lf 107762944622660) (lf 130857454854310) (lf 130857454854310)) (node (lf 3227973) (lf 8560054940210190172174) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 882795696851320965) (lf 3424597) (lf 1062927585304739854) (lf 882795696851320965)) (node (lf 1400875) (lf 7379472334386467536924) (lf 1400875) (lf 1400875)) (node (lf 1486237360290627659) (lf 9371927874227233570870) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9150666052579048063144) (lf 1157540566511796298) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 927837191354318991) (lf 878288799225069596) (lf 8560054944608236683286) (lf 927837191354318991)) (node (lf 7583703087) (lf 6862945487022662680606) (lf 7583703087) (lf 7583703087)) (node (lf 14027432081) (lf 9372062999808240975958) (lf 14027432081) (lf 14027432081)) (node (lf 9372022478413690945710) (lf 6272586614173472079880) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 119307280507029) (lf 7527028265980833103888) (lf 7748542322750639390746) (lf 119307280507029)) (node (lf 12416524441) (lf 7527046293573482151976) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 1157518572252381198) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025498287898684) (lf 765694402843820044) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1318945) (lf 9371657641756916432920) (lf 8560235097389424853030) (lf 1318945)) (node (lf 1056825) (lf 7600977387255553949740) (lf 1056825) (lf 1056825)) (node (lf 778273) (lf 90170758578212) (lf 778273) (lf 778273)) (node (lf 3473693) (lf 5682272792713718054926) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 747678906701889556) (lf 40134926016521)) (node (lf 24741897609229) (lf 6862999529118679597084) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 9371864833728054919240) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 639585914816921608) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 936845490254913678) (lf 981891933633462330) (lf 82471291502614) (lf 936845490254913678)) (node (lf 8855234388183685070992) (lf 7379481342685233922078) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 46734814781461) (lf 1157515273314795528) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445818464106941382832) (lf 738665113598590984) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120407060603019) (lf 7379481334988652527632) (lf 8560036937906308562980) (lf 120407060603019)) (node (lf 12819325099) (lf 9297978760649094119464) (lf 12819325099) (lf 12819325099)) (node (lf 14698569931) (lf 725164212334313492) (lf 14698569931) (lf 14698569931)) (node (lf 1056895) (lf 1062934181702746124) (lf 1056895) (lf 1056895))) (node (node (lf 99517413531813) (lf 8855256894083166552088) (lf 909820588183830570) (lf 99517413531813)) (node (lf 2105521) (lf 9372026947921477763116) (lf 2105521) (lf 2105521)) (node (lf 2105565) (lf 1157536166049300518) (lf 2105565) (lf 2105565)) (node (lf 3227943) (lf 7453178238191565750286) (lf 3227943) (lf 3227943)))) (node (node (node (lf 900812294652559497) (lf 3506545) (lf 7748542319452104507412) (lf 900812294652559497)) (node (lf 1062952877763674276) (lf 9371783744745506291740) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197556295) (lf 9372062992111659581512) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855504637150434525356) (lf 6124958618387998687240) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136348821) (lf 7379382255796850196496) (lf 7453223280784909303834) (lf 117110136348821)) (node (lf 1482917) (lf 7379535385880762466334) (lf 1482917) (lf 1482917)) (node (lf 1761367) (lf 141296773742604) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 8560172030501967134728) (lf 8523817079) (lf 8523817079))) (node (node (lf 51129237069837) (lf 7600977371862391160848) (lf 1071946878650204196) (lf 51129237069837)) (node (lf 12685107373) (lf 9298086847040151207976) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 765700457405693974) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 882798990016725004) (lf 3514795) (lf 3514795))) (node (node (lf 127005338443943) (lf 8855401009271242670104) (lf 8781713122063677227050) (lf 127005338443943)) (node (lf 125908377247941) (lf 9298086850338686091310) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908965) (lf 93469293461546) (lf 1908965) (lf 1908965)) (node (lf 3359035) (lf 7231871352502177021966) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1171471) (lf 3473789) (lf 7453223278585886048278) (lf 1171471)) (node (lf 131403384971431) (lf 8043735265026314502172) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770998050958) (lf 9371909873022863589454) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507192058063) (lf 7748299118475156291592) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 118209782161559) (lf 8855139796094808195088) (lf 765696603746287642) (lf 118209782161559)) (node (lf 3825655849) (lf 7822347315643144585246) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 141300800765964) (lf 5973401673) (lf 5973401673)) (node (lf 17114833131) (lf 1062924286769856520) (lf 17114833131) (lf 17114833131))) (node (node (lf 52228882915343) (lf 7379400274593406222360) (lf 882796791127900198) (lf 52228882915343)) (node (lf 4228243487) (lf 7600842279266732589100) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 882794047985975322) (lf 6375989279) (lf 6375989279)) (node (lf 3293461) (lf 945866977925742604) (lf 3293461) (lf 3293461))) (node (node (lf 97318121824421) (lf 7822131141761518780444) (lf 1071967769371164742) (lf 97318121824421)) (node (lf 57729259970569) (lf 8043618185729653817398) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 1044942876494856260) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227975) (lf 882783596988366862) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 581641) (lf 3359067) (lf 6272568606372032331796) (lf 581641)) (node (lf 163830319906859) (lf 8855211860285916020764) (lf 163830319906859) (lf 163830319906859)) (node (lf 181425459019851) (lf 9372062982216054931510) (lf 181425459019851) (lf 181425459019851)) (node (lf 16040960235) (lf 1157555959674814538) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854093) (lf 878304192522305566) (lf 882787995034877974) (lf 26939175854093)) (node (lf 7583703081) (lf 7895963155152276619294) (lf 7583703081) (lf 7583703081)) (node (lf 8855378520966094717072) (lf 9372081028500401651824) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 111225898279995991998988336) (lf 7748326140072920563720) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7969822190145161576584) (lf 8043537100045640073232) (lf 8707809043382299934746) (lf 7969822190145161576584)) (node (lf 33539064422427) (lf 7600842277067709333544) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398212635) (lf 141296774201358) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072765) (lf 945838390622994444) (lf 2072765) (lf 2072765))) (node (node (lf 270353) (lf 9297915701458217795608) (lf 8707908129171172032550) (lf 270353)) (node (lf 1564861) (lf 9150503889449974857772) (lf 1564861) (lf 1564861)) (node (lf 1056857) (lf 1157540563961659428) (lf 1056857) (lf 1056857)) (node (lf 3408159) (lf 7231799294908138962958) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110510650499205) (lf 3309933) (lf 747678909923115028) (lf 110510650499205)) (node (lf 59927477723149) (lf 8043600157037493141532) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114897932) (lf 9371873840927309676616) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639378441600868396) (lf 747672307484426248) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 46731190542357) (lf 1080973874818842696) (lf 909809596020375574) (lf 46731190542357)) (node (lf 1523894) (lf 8855220868584682405918) (lf 1523894) (lf 1523894)) (node (lf 119311307530437) (lf 882794046778015752) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980582581) (lf 7453232278088559411208) (lf 16980582581) (lf 16980582581))) (node (node (lf 120409073901723) (lf 8855220860888101011472) (lf 7231889378995314442276) (lf 120409073901723)) (node (lf 1532059) (lf 7527172394363048755240) (lf 1532059) (lf 1532059)) (node (lf 8191345281055680184474) (lf 765700457271476244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105599) (lf 90164651393036) (lf 2105599) (lf 2105599))) (node (node (lf 99517413499013) (lf 8043618169236979400728) (lf 1071950177185087530) (lf 99517413499013)) (node (lf 1663171) (lf 8855256906177794457646) (lf 1663171) (lf 1663171)) (node (lf 1777825) (lf 1157540564095877158) (lf 1777825) (lf 1777825)) (node (lf 3522857) (lf 693632415859687438) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11476885643) (lf 3408249) (lf 6051225692985136201750) (lf 11476885643)) (node (lf 61026049810471) (lf 7896107269240841109532) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 9150548943038434689100) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 7453124191697502322696) (lf 1957999) (lf 1957999))) (node (node (lf 954862087250813060) (lf 8855121781696298680336) (lf 8781388854094412939290) (lf 954862087250813060)) (node (lf 1499191) (lf 7896044219945569435678) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 88521021014028) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440148023) (lf 909801896486158344) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663781805736230924) (lf 9298086833846011674640) (lf 8707809048879858073636) (lf 85837127663781805736230924)) (node (lf 12685058205) (lf 9298113868637915480104) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 909815645481811990) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 1044928579017981964) (lf 3244301) (lf 3244301))) (node (node (lf 126455515512999) (lf 9298239960631389061144) (lf 945863679390826564) (lf 126455515512999)) (node (lf 8412670170696942895236) (lf 8855401021365870575662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 1157540564364312618) (lf 15906676933) (lf 15906676933)) (node (lf 3408193) (lf 8560036925811680657422) (lf 3408193) (lf 3408193)))) (node (node (node (lf 25840603766799) (lf 3383707) (lf 8781388851895389683734) (lf 25840603766799)) (node (lf 131404458746023) (lf 9298122869240100470812) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465169) (lf 9372062995410194464846) (lf 5436465169) (lf 5436465169)) (node (lf 140203773485263) (lf 5682272789415183171592) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 963870386419859607) (lf 6346391609265000529936) (lf 8781415875692177211418) (lf 963870386419859607)) (node (lf 3825639449) (lf 7896161313535881281566) (lf 3825639449) (lf 3825639449)) (node (lf 8120901717) (lf 130852689133580) (lf 8120901717) (lf 8120901717)) (node (lf 16980336827) (lf 765690004797243404) (lf 16980336827) (lf 16980336827))) (node (node (lf 86441664369572614550798358) (lf 8043483061248158040088) (lf 8707745999584586399782) (lf 86441664369572614550798358)) (node (lf 12819325103) (lf 9297942734051098345516) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 1044923634571608090) (lf 14967070927) (lf 14967070927)) (node (lf 3424537) (lf 1044950569250865164) (lf 3424537) (lf 3424537))) (node (node (lf 97318121824393) (lf 9150296715071022415900) (lf 1071972167417741382) (lf 97318121824393)) (node (lf 128107132035269) (lf 9298059833138968330294) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803303) (lf 141300398473284) (lf 136905372803303) (lf 136905372803303)) (node (lf 3539273) (lf 945833992576876558) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 13020250244) (lf 3293515) (lf 7748542316153569624078) (lf 13020250244)) (node (lf 101716168319113) (lf 7600815248872875294748) (lf 1071986461069115462) (lf 101716168319113)) (node (lf 972891882211803272) (lf 9150512902146787754038) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 128108608430249) (lf 127554154201158) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43433863667727) (lf 878285499884830736) (lf 7453232285785140805654) (lf 43433863667727)) (node (lf 8781505959783715651726) (lf 9371927859933582409756) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7583965201) (lf 8855419056655101018196) (lf 7583965201) (lf 7583965201)) (node (lf 131407143362735) (lf 7748308125674411048968) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 31337759285257) (lf 7822131135164449013776) (lf 8707745992987516633114) (lf 31337759285257)) (node (lf 12416639157) (lf 8855419026968287068190) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 725162012908371982) (lf 14564384981) (lf 14564384981)) (node (lf 139654889947322) (lf 1071934784021839884) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 122606218043535) (lf 6862900447727854010392) (lf 1044926379994955814) (lf 122606218043535)) (node (lf 17114325175) (lf 8043618180232095678508) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 141297579900954) (lf 14967038111) (lf 14967038111)) (node (lf 3244315) (lf 129750291808268) (lf 3244315) (lf 3244315)))) (node (node (node (lf 581655) (lf 3318163) (lf 8707556838504631844884) (lf 581655)) (node (lf 102815948431499) (lf 7527055294175667142684) (lf 102815948431499) (lf 102815948431499)) (node (lf 8634058124478226456770) (lf 9150566947541339553850) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 141301337997394) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907356971112272592904) (lf 963877533915988008) (lf 8781532967083465801750) (lf 82209907356971112272592904)) (node (lf 16174686383) (lf 6862963501421172195358) (lf 16174686383) (lf 16174686383)) (node (lf 1522266157846528083) (lf 17247944737) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 132507192107185) (lf 6272631650169745866760) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 50031738724379) (lf 6862963493724590800912) (lf 1062934182374506522) (lf 50031738724379)) (node (lf 12685107355) (lf 9297942731852075089960) (lf 12685107355) (lf 12685107355)) (node (lf 14832853203) (lf 1044923633766301710) (lf 14832853203) (lf 14832853203)) (node (lf 14093889002892771967038) (lf 738675003700232204) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 1351717) (lf 8043555118842196099096) (lf 882798990151155754) (lf 1351717)) (node (lf 1548465) (lf 9371873825534146887724) (lf 1548465) (lf 1548465)) (node (lf 1827037) (lf 765703206922960934) (lf 1827037) (lf 1827037)) (node (lf 3195173) (lf 8781325797102559870990) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110511187435657) (lf 3309935) (lf 882786898744475668) (lf 110511187435657)) (node (lf 130303739125925) (lf 7527109337371195686940) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 9150548940839411433544) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091621) (lf 1062924286097981448) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1243039680132513813) (lf 1135039060579942512) (lf 1044917584841736214) (lf 1243039680132513813)) (node (lf 12416622757) (lf 8855247890182446678046) (lf 12416622757) (lf 12416622757)) (node (lf 14295916741) (lf 1044909887320236040) (lf 14295916741) (lf 14295916741)) (node (lf 15369674933) (lf 747672312853348360) (lf 15369674933) (lf 15369674933))) (node (node (lf 981886983818403978) (lf 7527109330774125920272) (lf 7748515306650433257508) (lf 981886983818403978)) (node (lf 8389107771) (lf 9371846801737359360040) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 1157540562887917588) (lf 6241869853) (lf 6241869853)) (node (lf 3252619) (lf 91264163037196) (lf 3252619) (lf 3252619))) (node (node (lf 1026919682362613892) (lf 9298059816646293913624) (lf 909820591136653354) (lf 1026919682362613892)) (node (lf 178125984563269) (lf 9150485876150976970798) (lf 178125984563269) (lf 178125984563269)) (node (lf 1925349) (lf 1157555957258895398) (lf 1925349) (lf 1925349)) (node (lf 3309867) (lf 7453223274187839537166) (lf 3309867) (lf 3309867)))) (node (node (node (lf 42333143965709) (lf 3539321) (lf 7748326147769501958166) (lf 42333143965709)) (node (lf 97318524510375) (lf 8043699236229295472668) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532717199) (lf 9372062994310682837068) (lf 131405532717199) (lf 131405532717199)) (node (lf 1648386740367253582) (lf 639585921796259848) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 47830836387863) (lf 6420169578360718196752) (lf 7453232287984164061210) (lf 47830836387863)) (node (lf 101717107859607) (lf 9371783745845017919518) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060287959250) (lf 141298384551948) (lf 122060287959250) (lf 122060287959250)) (node (lf 2039929) (lf 74774710108168) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853224602) (lf 9298122862643030704144) (lf 7231889380094826070054) (lf 990895282853224602)) (node (lf 4228341815) (lf 9371909852132142661672) (lf 4228341815) (lf 4228341815)) (node (lf 6376087631) (lf 1157555956185153558) (lf 6376087631) (lf 6376087631)) (node (lf 3408145) (lf 107760058925068) (lf 3408145) (lf 3408145))) (node (node (lf 57727112241189) (lf 6420178592157042720796) (lf 909834884787814468) (lf 57727112241189)) (node (lf 1468220762757857351) (lf 9298239972726016966702) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16040927463) (lf 1071950180607967274) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 765690006676520974) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 11074183301) (lf 3293523) (lf 8781596013080202592270) (lf 11074183301)) (node (lf 8560118009301034123428) (lf 9297915703657241051164) (lf 1062960570653573194) (lf 8560118009301034123428)) (node (lf 8560262142083443753096) (lf 9298113876334496874550) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789159081) (lf 141303216980038) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 783713206245908618) (lf 878288798956634136) (lf 765694404723032086) (lf 783713206245908618)) (node (lf 3288719405) (lf 6346436652957855711262) (lf 3288719405) (lf 3288719405)) (node (lf 14027448465) (lf 9298239994716249522262) (lf 14027448465) (lf 14027448465)) (node (lf 8855513644349823500462) (lf 675614718815289352) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84628054252200188107210760) (lf 6346436645261274316816) (lf 1062934181703106586) (lf 84628054252200188107210760)) (node (lf 12416622761) (lf 9298239963929923944478) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 747686058359308302) (lf 16711885013) (lf 16711885013)) (node (lf 1711438235534458972) (lf 693636807732150284) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 8191210140627843104918) (lf 8043492068447412797464) (lf 7748542329347709157414) (lf 8191210140627843104918)) (node (lf 516145) (lf 9150485875051465343020) (lf 516145) (lf 516145)) (node (lf 778333) (lf 1157518573728776228) (lf 778333) (lf 778333)) (node (lf 3375389) (lf 666610814874189838) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4899086345) (lf 3473761) (lf 738671710668357652) (lf 4899086345)) (node (lf 1053944578930204810) (lf 8043564128240474112028) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1679437) (lf 8855355999663247949896) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 1157555961956515948) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015049) (lf 963877534855512118) (lf 1044917583901933590) (lf 97316511015049)) (node (lf 11879653521) (lf 9150359766565317345310) (lf 11879653521) (lf 11879653521)) (node (lf 119860996235458) (lf 725162012505718792) (lf 119860996235458) (lf 119860996235458)) (node (lf 9445818464107210014928) (lf 7748371176069194350600) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1270064576834289691) (lf 7822194185559232315408) (lf 747687702794911780) (lf 1270064576834289691)) (node (lf 12819325099) (lf 7896026211044618059816) (lf 12819325099) (lf 12819325099)) (node (lf 122610245066907) (lf 1157555955648282638) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114587327) (lf 909811792090447884) (lf 17114587327) (lf 17114587327))) (node (node (lf 160531650773029) (lf 8855220865286147522584) (lf 8707746001783609655338) (lf 160531650773029)) (node (lf 1515681) (lf 9298122878036193493036) (lf 1515681) (lf 1515681)) (node (lf 1826977) (lf 91270270205990) (lf 1826977) (lf 1826977)) (node (lf 3326245) (lf 6272586617472006963214) (lf 3326245) (lf 3326245)))) (node (node (node (lf 900803498022609028) (lf 3441009) (lf 1062930883168223252) (lf 900803498022609028)) (node (lf 8707709976289488486564) (lf 8855274910680699322396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472097464516) (lf 9298239987019668127816) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127393965) (lf 5534662808028219293704) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136316053) (lf 6198790635077291409424) (lf 6272631660065350516762) (lf 117110136316053)) (node (lf 12685058197) (lf 8043600158137004769310) (lf 12685058197) (lf 12685058197)) (node (lf 14832804037) (lf 1157555955245629448) (lf 14832804037) (lf 14832804037)) (node (lf 136354744402100) (lf 765686711362863112) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 33537051025429) (lf 7822320286348798918672) (lf 945846087204782116) (lf 33537051025429)) (node (lf 8389107757) (lf 7896134297435675148328) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 725164212468531222) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 1062940778772611084) (lf 3416479) (lf 3416479))) (node (node (lf 3154452519) (lf 7896161310237346398232) (lf 945849388155682858) (lf 3154452519)) (node (lf 125907840344261) (lf 7896134300734210031662) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 141298385207334) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 8781388847497343172622) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1207006483456327693) (lf 3391869) (lf 6272631657866327261206) (lf 1207006483456327693)) (node (lf 131403519221903) (lf 7896134290838605381660) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416656526) (lf 8855401038958056620110) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1648386740299874350) (lf 6272559592575707807752) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 47832447049751) (lf 7822122127965194256400) (lf 8781397861293667696666) (lf 47832447049751)) (node (lf 105015642742935) (lf 8855337962174994251806) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060220809366) (lf 10805100556) (lf 122060220809366) (lf 122060220809366)) (node (lf 16712016089) (lf 8707809033486695284744) (lf 16712016089) (lf 16712016089))) (node (node (lf 34636696870935) (lf 6346382606463792283672) (lf 8560054953404329705510) (lf 34636696870935)) (node (lf 4228309039) (lf 9372080988917983051816) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 747686059164614682) (lf 8523604055) (lf 8523604055)) (node (lf 3522833) (lf 129749620408332) (lf 3522833) (lf 3522833))) (node (node (lf 57727112224777) (lf 7379409283991684235292) (lf 945866977925742662) (lf 57727112224777)) (node (lf 57729259987013) (lf 8043618184630142189620) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 141300398080068) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 8707628892800135020558) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 122889) (lf 3473749) (lf 1071934784559497230) (lf 122889)) (node (lf 32438747504683) (lf 7527046286976412385308) (lf 32438747504683) (lf 32438747504683)) (node (lf 1486237360290627659) (lf 9150666024534118629430) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8855486620552901755048) (lf 1044946175029739594) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 927837191354310794) (lf 878304192388087836) (lf 8707628897198181531670) (lf 927837191354310794)) (node (lf 3288702993) (lf 7379454321087469649950) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 9372081014206750490710) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 7231817306008113594376) (lf 1974385) (lf 1974385))) (node (node (lf 119307280507017) (lf 7600815242275805528080) (lf 8560199061995336056858) (lf 119307280507017)) (node (lf 16711622825) (lf 8855211866882985787432) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 882794047180668942) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025498287898684) (lf 882787994900283404) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 270367) (lf 6715371531134182948888) (lf 8707809049979369701414) (lf 270367)) (node (lf 401441) (lf 7896125292435443646508) (lf 401441) (lf 401441)) (node (lf 761945) (lf 141298250596388) (lf 761945) (lf 761945)) (node (lf 3490077) (lf 6051207674188580175886) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134926082057) (lf 3211625) (lf 7453232284685629177876) (lf 40134926082057)) (node (lf 59926403964965) (lf 8043591149838238384156) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710733) (lf 8855365006862502707272) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 675614712372756488) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 936845490254913672) (lf 954873085252239432) (lf 7748542320551616135190) (lf 936845490254913672)) (node (lf 12550856885) (lf 7600842271570151194654) (lf 12550856885) (lf 12550856885)) (node (lf 48933972254741) (lf 747672307484598280) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818463007429755056) (lf 6272640657369000624136) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120409073885339) (lf 7527055287578597376016) (lf 8707610890496253411364) (lf 120409073885339)) (node (lf 12819325083) (lf 9371765736944066543656) (lf 12819325083) (lf 12819325083)) (node (lf 120410684874907) (lf 1157509776561881108) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056893) (lf 84670314397708) (lf 1056893) (lf 1056893))) (node (node (lf 95119098552453) (lf 9297978751853001097240) (lf 945849385739665450) (lf 95119098552453)) (node (lf 2105505) (lf 9372080991117006307372) (lf 2105505) (lf 2105505)) (node (lf 1810593) (lf 945847186716147745) (lf 1810593) (lf 1810593)) (node (lf 3309863) (lf 7748326143371455447054) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10403045515) (lf 3539313) (lf 909808496508747796) (lf 10403045515)) (node (lf 1062952877965025444) (lf 7527172387765978988572) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 43435743043599) (lf 8855365009061525962828) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007368015970476) (lf 6272532570977943535624) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 810733705035423876) (lf 7600743184681767469072) (lf 7748371185964799000602) (lf 810733705035423876)) (node (lf 1482901) (lf 7527109338470707314718) (lf 1482901) (lf 1482901)) (node (lf 65427317907539) (lf 141297176444940) (lf 65427317907539) (lf 65427317907539)) (node (lf 8121147447) (lf 8707745983091911983112) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537050976269) (lf 8043699229632225706000) (lf 90167872897060) (lf 33537050976269)) (node (lf 12685107357) (lf 9371873823335123632168) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 882794047717539862) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 93463186325516) (lf 3547567) (lf 3547567))) (node (node (lf 127005875314855) (lf 9298122867041077215256) (lf 1062942978467528746) (lf 127005875314855)) (node (lf 117111747289221) (lf 7896161322331974303790) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 141298653249578) (lf 15638241477) (lf 15638241477)) (node (lf 3506491) (lf 747675608167006222) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2080514063) (lf 3506557) (lf 7748371183765775745046) (lf 2080514063)) (node (lf 131404458746027) (lf 8855392004271011168284) (lf 131404458746027) (lf 131404458746027)) (node (lf 1712209) (lf 9150666037728258162766) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 8559955857719852957704) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782210711) (lf 9297861653864642740240) (lf 7748398207562563272730) (lf 118209782210711)) (node (lf 3825655833) (lf 8043708244528061857822) (lf 3825655833) (lf 3825655833)) (node (lf 8120901719) (lf 141301337702412) (lf 8120901719) (lf 8120901719)) (node (lf 17114833083) (lf 675618010907656204) (lf 17114833083) (lf 17114833083))) (node (node (lf 52231030431771) (lf 7600761203478323494936) (lf 7453367402570055188518) (lf 52231030431771)) (node (lf 8523341871) (lf 8043564137036567134252) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 88521021374490) (lf 8523603999) (lf 8523603999)) (node (lf 3326229) (lf 1044946171204288524) (lf 3326229) (lf 3326229))) (node (node (lf 101716168335525) (lf 7895918118056491204636) (lf 111058593857606) (lf 101716168335525)) (node (lf 99135164195684672269221896) (lf 7896107283534492270646) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500509225) (lf 1157552660737228868) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293511) (lf 7748515294555805351950) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 188431) (lf 3391835) (lf 675621312663830548) (lf 188431)) (node (lf 163831125213227) (lf 9371720694350722990108) (lf 163831125213227) (lf 163831125213227)) (node (lf 120410416455883) (lf 9372080996614564446262) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941739) (lf 141300801126474) (lf 1941739) (lf 1941739))) (node (node (lf 44531361898509) (lf 918841536971112478) (lf 7453367393773962166294) (lf 44531361898509)) (node (lf 7583703057) (lf 8043537107742221467678) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 88520216551438) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991730552880) (lf 8559982879317617229832) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7969822190145161560200) (lf 8855193839290336739344) (lf 8781596019677272358938) (lf 7969822190145161560200)) (node (lf 34638576050203) (lf 7822203205952626606120) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 909815644944941070) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980484317) (lf 1044917583901540364) (lf 16980484317) (lf 16980484317))) (node (node (lf 1319071) (lf 6862963498122637312024) (lf 1044926380934758438) (lf 1319071)) (node (lf 1564857) (lf 9371864818334892130348) (lf 1564857) (lf 1564857)) (node (lf 729121) (lf 1157552658589745188) (lf 729121) (lf 729121)) (node (lf 3473695) (lf 675618014128947214) (lf 3473695) (lf 3473695)))) (node (node (node (lf 92919001325701) (lf 3342701) (lf 765693305211404308) (lf 92919001325701)) (node (lf 90673421238059478307602444) (lf 8855256896282189807644) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323595) (lf 7896161336625625464904) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639371844329504812) (lf 882780298318807048) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 46732801155093) (lf 1117004870861127756) (lf 8560235088593331830806) (lf 46732801155093)) (node (lf 1482805) (lf 9297942726354516951070) (lf 1482805) (lf 1482805)) (node (lf 14564368595) (lf 88519813414920) (lf 14564368595) (lf 14564368595)) (node (lf 16711852213) (lf 7748380183268449107976) (lf 16711852213) (lf 16711852213))) (node (node (lf 120409073868939) (lf 9297942718657935556624) (lf 765702101304426532) (lf 120409073868939)) (node (lf 12550758555) (lf 7600959370658021179432) (lf 12550758555) (lf 12550758555)) (node (lf 1810525) (lf 1157518572655034388) (lf 1810525) (lf 1810525)) (node (lf 2105597) (lf 945846087204503564) (lf 2105597) (lf 2105597))) (node (node (lf 125906229436549) (lf 7600959361861928157208) (lf 93466407780394) (lf 125906229436549)) (node (lf 1728707) (lf 9150404811357684154414) (lf 1728707) (lf 1728707)) (node (lf 2105553) (lf 1044926379994693665) (lf 2105553) (lf 2105553)) (node (lf 3162411) (lf 6125057700878335901710) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13624369291) (lf 3424633) (lf 6272586621870053474326) (lf 13624369291)) (node (lf 61026049810447) (lf 8043681221830785957916) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929432590) (lf 9298122895628379537484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 7748272096877392019464) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 954862087519248516) (lf 9297843639466133225488) (lf 738675009203240986) (lf 954862087519248516)) (node (lf 11437260579666835849238) (lf 8043618172535514284062) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 65427317907479) (lf 141297579147276) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523800663) (lf 945830694041993224) (lf 8523800663) (lf 8523800663))) (node (node (lf 103914386186389) (lf 7896161305839299887120) (lf 8781596025174830497828) (lf 103914386186389)) (node (lf 16980091061) (lf 9371900844932887904296) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 1157536164975558678) (lf 14832738461) (lf 14832738461)) (node (lf 3260685) (lf 1062942977795899404) (lf 3260685) (lf 3260685))) (node (node (lf 126456052383911) (lf 9372026936926361485336) (lf 1044942872669372484) (lf 126456052383911)) (node (lf 8412670172895966150788) (lf 9150548926545760272430) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 1044928582843695146) (lf 15906676901) (lf 15906676901)) (node (lf 3440961) (lf 8707610878401625505806) (lf 3440961) (lf 3440961)))) (node (node (node (lf 43432789811215) (lf 3408255) (lf 738672810179985430) (lf 43432789811215)) (node (lf 131403384938639) (lf 9371909845535072895004) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965261) (lf 9372081009808703979598) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485231) (lf 6051207670890045292552) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117659959230615) (lf 6862900443329807499280) (lf 765696606967513114) (lf 117659959230615)) (node (lf 8120639541) (lf 8043735266125826129950) (lf 8120639541) (lf 8120639541)) (node (lf 5973385241) (lf 141303216979980) (lf 5973385241) (lf 5973385241)) (node (lf 17114554555) (lf 78070023307276) (lf 17114554555) (lf 17114554555))) (node (node (lf 86441664369572614550798350) (lf 8855139800492854706200) (lf 8781532975879558823974) (lf 86441664369572614550798350)) (node (lf 12819325087) (lf 9371729710346070769708) (lf 12819325087) (lf 12819325087)) (node (lf 17114587355) (lf 1062938033081122842) (lf 17114587355) (lf 17114587355)) (node (lf 3473689) (lf 1062964968028782604) (lf 3473689) (lf 3473689))) (node (node (lf 128104984289447) (lf 9297870667660967264284) (lf 115456640434246) (lf 128104984289447)) (node (lf 114912455598217) (lf 9371846809433940754486) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 111061479538758) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162443) (lf 1044913185855422478) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p31206 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaea931c511023934fe16980d69a7b34f469f83b8a42f106490b821ea4c30b5415c411d834604720c5c19f06fe062a92fc5e50ba149761de862f08591ca639a856f0e51496e26584aea4b318b492c47d590fa1f5292cc33b0461495e31285d0a4971cd4394524390e21e42914c39b10a2214c3f0463d8e6e1cec31e52198bc6174290ac84b101b21f440648698f7e20e643488389b0b485c20d4745843a1efc3a288390c8136063a288390c7531fe3a1873f0e7a31fc3308c789af716fc2da8007001a11426b6c3b50756004c12b47f7904e1fda3e4c2d30992490a3e1c7430e821f0a3a6c74d0f911e963a687f0818f031c312873f0e7a1c1419d831b0e0614643a18021005235b42e285e71a3a375c70487a504b21a4422984671c021074403874b0f8e087c11992230ca6365c11b8e0a8f4b1d0439f82210f7e1d143d292230d96365c15f92489adb00a406386250e7e1cf4382833b06361c0c28c81cb0e860ed41d2868b0d1a114c12c828108ce38046eb8d4d883a337e90b822099a316fc2d6853508d92dc61f483ef07e637f4668800d07b52d261df83ef07e637f46688b13801a001a401c7430e8217d42fb8c168f8717d42fb8c8c8ee3216440140c78e7e1cf45b8870316e21cfc39e8b13018e1c1418d833b0ee237a42ed8e2f0baa178c7158da32452079c11b87478f8606bc3a387a8962f1d343d747718ee2176c6ee81cb242a0e941da82830e860ec471185d50bc638841078d9d0d32079c59147718b6a16b429e85d50bb6178c35c83ab076a093c0e583a5050638c43a1873d0ee2367c6f0823704ba2dfc5be8b790cbe2dcc20f8b748ee30ec41da81cb041e1a643b881e71b491dc63a1873f0e7a2c8c5b48b6b162e199431c8b51083e2d22063c0c70b6a16b4589853d077a2dc42e847498bc21742063cb1316e21cfc39e85c50e0a0c6c19d87491c4a377490c87bf0e8a1dc46bd87410e7e1b2436582d709660afc6a380c7029a33da3a4cb710e7e1cf4382833b063617142da85ad162614f428c87430e8216ec1da83ab0d921b2c91182d7057e134c1e0924b049a194c3a48cdf1ae636146c08d6d0472495410d47498e920cec681c6b91bd51d2618d92190f8a1d243c4812d0d7235340a68d02a49737a46d1924b245208dc92ac1b324a748c43df4785829a04b4063878510d21dc2928c14d0259493e33286611809203e413880ea49b097410e524b8e861cfc7178dfb08821942924c1e703612c4e5b8873f0e7a14d4382833b1625491e71984551c2549160a680c6a487003c06f52418b8a1d0c3a085bf0b76101c30d5237898e1b22918c8690f491d6e434875aa43f1d0439f84cb0d912c4e18d85190e861cfc58985c5243e37a470e92370ca238bc920821f0f8e1d2c40392310835490611c8cfea46f38742e287430e7e10bc20d88070e961f1c10f82330ca638bc9119228a43f2c4c2e2831b0a321d0c39f921f0ca20c6c91b8519085e48643e3874b100e106c91fc0291c0148f63718beaa46f00a46eb52258dba31f290fc5c5243e488e3a0873f05aa1b2a90fc5c5243e376c91b8de4a43f17140e583a5076a0a0c12e921f24321f1c3a5880704ba0eac1da824f03960e94141841b083a11547058b7d8e861cfc9128b7c96270c6c1df85d124461754589523ba4660f1a90bc7c71b27209c4034b138bb6146458985e3242e48643e3874b100e48f491d85e11b2548f66cd81e71c3148ee20d841d0866489a6c9cd9303ce37da589c5db0bc6072c1d283b505061d0c39f873d07620eac127820f2476097490c8b23164e2ca458987c70cbe18d43a58e1b100e107291dc3b1076a072c10783ab049e1d0c6f28d8f1bc21a6458b9239847633a2911c3bf0ba2176c70e831b0a3238bc6f49223083610cc2f08dfaa447201c3a587c70bc648a25b8c73f0e7a187c315862d16e21c1c91180291c15489e22a8e0aa447488c2da85ad0a7a14642e39227246f1d0439f86c90966131c6e98433246b106c1e592338ffe1fa643487e8a44f488c2da85ad0a7a14642e387410e7e489c918841b0ffe1d143f486c90966131c1e58dfaa46310dc67f52278a32489a917c3cd088d489e12e8029244e08743e3874b100e106c21b8cf0a44f08e467852258e861cfc31b863917cd488e2da85ad0a7a072c1d283b50506171c6ed8e1d04ba487e70d8ddb0e861d0439f85bf0b6a0ed41d586c90d96131c22382d51b36093c11b8b7316fb2df43198b7896e318b4315861f0b8e1d0439f831b16e2376c70e8e1b24321efc3a287a50d960afc16a92231b352dc62e3831b0e82487c912873f0d960b5416b8b710e8e1d743e192272452363c69f8ce9245b08ec21b922b829a01ca914d219043e08dc6d152279bca48647174b7187560ed412781cb074a0a0c9138de51c5e38c46d0825d16e208d467d52278f52171c39f87410d960afc36492271bd6488c6d252278fda1ea425986b9244e488c6ee84c716f6374a913c4b31b3a131c6c98b7b88660f2a5b8c7410e7a2dec5bf86db16e148963a0873f1b0235cc6c282210f7e1d143d286cb057e0b546b69223846e06ca910c7410e7e1b2a90fc5c70e7e1d0415b86ca8fe721ac3f94d859b0a09746b9521d90b21f0a90dc0250052356a3d9c86b0f65486612e8220a42f37840f38d8ea42b389412e8dbca4270ed41d881d3041d) (q (ReplayFast.packedGroup 6 0x17cc59b8599199a103c10986350c6617945c08c01036a0f3436945998e7a1d0c60d8741183a11fc2f98b370092010c4a2859918024b8639e874318361cfc60f8633069622cc2da83b7076a0eac67d806700d2290c5c081672596094a2ccc73d0e86306c3a08c1d08fe17cc59b8049128a010c1a588b30b7e16d41db83ab08a211341e683cf0b324b845c0806514864b9e0b392e580be001a970c73d0e86306c3a08c1d0be62cdc1a5873f076a0eac12b8ccb836a1b4a2ccc73f0e7a307c3a0834b0e86306c1da83ab19f618d43698d41170111fe1a5873d0e86306c39f8c1f0b7e16d423f863318024b74665859908a14b7639e874318361cfc60f863517020d2c3a08c1d076a0eac18182ff166e2fb46a0c1b504ad332e3a0873f1a82332c96ac5d50d91350639e8741183a304427e873f183e1ccc37688630ea61eec3a18c1b08fe18cc600863517020d2c2df85b5076a0eac6a0845104ae0f3c0d381f30da606d459b447f8e7a1d0460e834b199a4b7471484010e86306c6a0847f109e1d443dc8e0b25aa14144dc804b166e00a40f852dd86060c1459b804b13714b561a58ccd1c52100439e87431836350423f884f0ea2217c3a08c1d0e661bb223fc34b0e7a1d0c60d87330b7e16d4350847f259f11446004d41853a0a7c59b8049128916661a5873d0e86306c39f8c1f079a30043198ccd080238a21a5c5db0c3e1cf43a08c1d0e861cfc2dd85b50ca216641a584fd0a0214146088bff13720f3426980cf0d950d2e96a86310e7a1d0460e874318361cfc60f87330b7e0edc1da834b1486153c1a88d410e2e0e4c181830510de2cdc4dc874f109a1a84241848717fe251402580b686974b3c05c874325aa18c439e8741183a306c39992dd0dda217442f88650e9e1d443aa886f109e1e041a589b90336044401592e3128a4b7e14f84870d410d2e39f873d183e1ccc06580c918222fb42a4834b0e2d4b7618282ff137203245f652cf8e7a16d41db83ab25a24b54318873d0e8230743a18c1b0e7e307c39985bb076e0ec42a783510e2e3504437839306060c143a78b371372213408f86a10096120c5ff4d4186a2153c376871710ba1d2e438886e8b331d0c39f92d50c621cf43a08c1d1836307c39985b5076e0eac3a58b3706060a746a080b9259e1bb442e885f0e9e1d44437884f0d42166438b835125a14b3e96e81a71a8202e43a1873f0c3e1944329873d0e82307445985bf0b760edc1d884fd0a0214146088bff13720f3408f8041000e101415e8227259d4b766a080b90e7a1d0c60d874b166e0a743a08c1d06064b5431887330b760edc1d892df0dda166c28286a11372213c08f875100561ee40f94d418e7a1d0460e874b166e0c0c24f873f25aa307c39992dd1a824b7c97086eca5c716fc1db83b5016d4b86399873f0e7a307c3a08c1d25aa127c3a58b3706064b746a08c110e86306c14e861f0ca218c42df85bb0b3614043508bff109e0f343a887b903e600ac20352df8e7a1d0c60d829d0e82307418192d50c621ccc2df83b7076a217c43187510ea6213c3dd86a103e6121c01580b712894b7627e85490dda12e4418885c9a831d2c3a1873f0c3e1944329823325aa1cf46088d410996352296dc7ef0795350639e8c110e8210bc39f87430c360fa41e68d4125b30afc3654d41878a487c6a043c5878a1fbe3f887a5962e06ca3a5c7430e7e187c328842f0ca608cc96a873d11661d040f186c90d96174425984c7057e06d43d285e90e964ae46c5474b83561eb43a587ef079636b40148dee8f4b367c6fb87a503554b5e3d687af904e1fba3d2c7af0f4a0f2a96ac61f0e7a1d0460e874318361cfc2df85bb0bde17c45ff85db0ca21b241e68404a5a7218443947838eae1e0a968c16914854b3e3a0873f0e8616fc2da83b507560934329865b0b9618843098449079a1b22349cde519f608d46d046918d26172c34852cd86720af2965c05d000d4b2619e82bca58f3794717825d1b854b162f192228293015c0a452c39c464b0635c8e30a57f1cfc39e86250e094af619e8140a577060c0a152b98e7e1cf43818539018d4ade02b8006a56b1d0c39f86230ca14ace39e85890b8504e61bf813903214ac615481b504194abe39c84f70aca1692956c3a50b5a0642099c133000d4aae39a854125531694392887b10514a9e0d08166a54b12b429e52a38bca071a4c2c08100fe2612676c2a104a533ae6758ced07714a861e685570891181e30386090ba11ade3a186b6935b262c03e89aca53f1f741cd529d8d3219aa94dc0ef13654a6620f844c95d32ba4040807f15692ba6574807d17854a5e10682130bd2078294ac3bb07b94a2e392928b07354a4e0da8212a5231d5c41a528f8ea2217a58ccb3706ee2c62946c1a10abe059a418c8711025202e3aa88310b491f2e0d0855b02cd10f61a7823f8a9a18e411f843d0f9620cc405528b8fb621ee43e887aa513107c29e52878a261bca3c3c8590f0d4a162eb83dca507187c32c5281866649fe17482bca4fb178c0e4527b8c3e1952670cce319c20ee293cc2a906b606d41265277834604742dd83b8a4eb0574162879324e721843e752718c5a1742937c5e90ba149b62e985d0a4d70d6c15483b88233068c08c4d3b9a7234ec1dc52699b4e36a41dc42d985b207dc0e35267877e131c257526585ae) (ReplayFast.packedGroup 6 0x186e05a896a89af1cf43a0874319360bfc399885d0dd21bb43bd885313be0afc2dd83b7076222cc96b811f09ae0106020803f0195135e39f87410d9a0edc1d885bb023e20ac39e8743193a153c0cc88c919361ccc2d680070c3617842638d471a960f3462880cb008a25ac24285a509ae139c6484d4b8e7a1d0c464803d07b6019c023896a8c37488421085e30bb600f430d8b371a954b5e39f8741057e16fc2da86cd0f7a2ede2688bb708a122ce2f7873d0e821d0c64d82ff0e7e32741a8854f076a0ec466b8cdb1166044c0d38cab042607bc5b5485385fe066428280bb02191eee42987ba97e3066c5f852378e821cfc91b52d58736043c3ef877d90c21df2969c7df07354b462f786eca59f066c08880ad25971df44308768a43f16fc2da87bd243e176c95ac5e1088d20663aa88188fa71d5c3e9527584be371a3e8c87d0fa1342e318871688431d0c39e85bf0b6a0edc1da83ab0892108c02d805f0842326405a8167255a31ec4b58a8b162201fc0928d0a8f0320cc3c04df387de37f426c8df2a4830a543504e2380b6001a6b6c7430e7a17ac13f868c9a83382470c84551c5530761a8815c968f1d0460e40cb8e861cf406585f1168d032e3a1873d01963142665c3b507624a4a634c7430e7e319e2ed865298c71e6c4144c358b6a0edc1d592e701b11dae3be886110591d4e3a9876a983b1cfc2ed86c8982b212c3cdc87d0f3530469698814980300441ef47bd8f7a1cfc3a08bff85ae1b325f8c1110da605725f6c1f912891ef6265803d258a0b5c3de861b166e4b0a5c0ce0b1c4613647184b378e861cfc39e8b37170232725dbc2d70f7906ae0d58b9fa5ae0f225a3c5f716d5032e2f98b4681931d0439f80cb01921b325c0c637176d2d2e2f186ca966f1d0c39e86330c722ed2521c7430e8216fc2dd83b50762083420385e90c2527260d483c692b310041ed48c1879606a696b81b080931d0c3a085e9040a185201ec03d258a214439e88c10e7e31a43a18c630b6a0edc1da83ab04ae2e7c31a8693009225642a68a4314d5012696288510e861cf4631873f18d20eac1da8257173e18d4349803d118216fc1db80b500870164003403d80864b14428873d0e7e31a43a18c630e8216d41db83b50756012412b8b9f0c6a33ec666800902d229ac0328959007600f423f41318eae1dba024c02b07620ed4962873d00922d2c106800110a21cfc634874318c616fc2da83b70756095c05b8b9f12b218d43498cfb00ca026c5358d2b02ce09cc1148131011d012601592c510a21cf439f8c690e86318c2df85bb076e0ed41d883ab04ae02dc5cf89590c6a00c46d08cfb139206a4032811f17e203445354043a58a21441da83ab04ae4b14428873d11821d04633873f18d21d0c63185b5076e0ed41d883ab173e18d471485f10be630d45a582130092010c4ac854d14d61a4c521d2cb02cd25162f181c69167066493a48638b7e0edc1da8049016d217e2ec87430e8217a40fd861490a31d0c39f83b50756195c2ed92b5258a0932427c3c70ff34b5c0d747bd8e821cfc2ed86ca8da71e44438877a8cb71d4c42846578cb6171c32b461b876a18661d582568a9b18d40328cfa88ff186c2e2861887bb214c3fc43d38026003410943c3876a0ec410782110697002c00342998eae1ef209ac3c30e7a1d0c60d8741183a0f4c5ff85f10a02120c1a5873f183e22cc39985bb0b6a0edc1d883ab07ba1754365847f17020a6431a834f0d422134427874f0ea221bc42f87170dda153c2a2854d060a290c60a8c01137203540b2811f026a35ea23fc3dd0baa1d0439f874307a61b2c30d834b076a0eac6a043dd8e7a1d0c60d8741183a0f4c5ff85f106961cfc60f85bf0b6a38a43198c0108a20f0c268873d0e86306c3a08c1d07a62ffc2f88d490e7e307c1a58e290c66300431a8b81116616fc2dd85b5076e0ed41d883ab04ae094c226816900c2290c1ee89b91af6047a1eec1a70e7a1d0c60d8741183a0f4c5ff85f10a021ccc18280bb0dda2fb443181b50ea62cdc3dd829d006e07ca1e1c73d0e86306c3a08c1d07a62ffc2f8834b0e7e307c45983c307ba35b45c086d30c6a38a21eec5e107b90f0e39e8c110b6a16fc1a5873d0e7e307c3a18c1b07a62ffc9678633078637e21e9c7410e7e16fc2dd847f00560f4c4a292d5081d25163a0873f0bc21b222ccc6631c5d0f4e66583d30e7a1664600847f005616fc1db83b5016e4b844a24ccb88fe00ac2dd85bf080d166623f802b0e861d042df85bb0b32332c1e6840f2482175430a4ccb8e7a1d0c60d8741183a166459b85f3060611fc015834b0e7e307c39985bf0b7616d41db83b1182213f42a486ed10ba1d3c40992e3128a00c44dc811f017212ec1e084508da71754968459988fe00ac1a5873d0e821cfc2df85bb0b6a0edc1da83b10756166497485ef081e084c1e683cf18221b4c16d8ccb1a954ba62cc834b0b7e16d4714860925a24b761e68450a5a31d0439f86c88b330d2c2df85b508a21cf439f8c1f25ba11fc0158741183a1ccc2dd85b5076e0ec41d583c1079a304427e85490b3217bc376885d0e9e204c25d80b91997047c4dc80bd25a1166639f873d183e0f343a083cf0e86306c23f802b0c6a2e041da83b11996084a23fc34b0e7a1d0460e874318361cfc60f85bf0b760ed41d8847f0bde))) (q (q (ReplayFast.packedGroup 6 0x5643c987970ea21d543e7887701421c5c0d3863104ae028a060c047008203843a1873d0b7616d42d683b707620e94090818f1622049464c853d0182277c90f811a819b011c02080e10e7e1cf43a18c9d06a2153c3a08c9b0e6616ec2da85ad076e0ec41d284fd02f604840c78b11024a326429e849f0e2621cc3a88815097202e405e80cc82f71cf43a08743193613f439f8c9d008e010407083510a9e06642df85bb0b6a0edc1d8817b13be046c05c81590f261d4440a84bb078211243de417b89fa066418280bd02221b4c0ac413b8012001a023c73d0e86011c09d853b193104ee02080e10e7a1d0c2dd85ad027615942768c9082bb0934329413b808e0484208873f0e7a1d0c64e83510a9e1ccc291881d0eb221b438940cd8236277a023c73f0e7a011c3158702808f0104070873f0e7a1d0c64e83510a9e06642dd83b70762011c06689df023602e40ac87970eaa21dc02240cd8e7a1d0c3a080470e7e030464580bd17fe34da023c73d0e860e942d6804101c20edc0c78b1102e20334645813b13be02f4023413b8e861cf40668c8b074a16b402080e1076e063c58881710b760ec408d80b9008d033639e8743008203841db85bb076203044ef811b0e7a1d0c06089df019a04ec21187bc82771cf43a188c9000d030639e8743074a16b402080e1076e063c58885bb01ce324425484e8808f1cfc39e8743193a0d442a781990e82326c39985bf076e0ed427e871310de21cc43b874f0ea21d543bd882b102a1e5c2d284bb183a10e401e841f18f611f423c896b18a202dc431804700562dac4ef83030221012e1d583b5049a1d0c39f803d0cae2cdc349404586a2153c399871280831cfc39e8743193a0d442a7873300821d3c4378d0b01824b14020874f0f221d0c39e88c90b7e16d41da83b107560e9412b8451089a2ed409d815d19c208dc67480611af601140258c8b079a31420aec13b0e7a1d0c1d583b5258a095c5da85b50b7e030422688c9076e019411c823b12d6363c05b80611af504ee39e874300821d3c437873f193a0d442a787330e2d030696287430e7a0ed41d5803d10a2095c5da8b37014f01ac67d40a3889a2cdc01e40a185fe0b12022c73d0e8616fc1da83b7016e25ac43788130f221cfc64e83510a9e06643a08c9b0e6616d427e87170c62011460e84bb00ce0f04228803c808b1d0c39e85bb076e0ec405c80bd0089012e39e87430b7e0ed41db80b712d61cfc64e83510a9e06642dd83b102ba32ac05c8033008b047c4ef40418e7e1cf43a18c9d06a206643a08c9b0e6616fc2dd83b7076a1dec42e804117e601144ef8505060a043c086802b017a02dc645896b006200cc5b58c510096069c0da8bb500ca0284968840e81430a5c1e083cd007a120411f404b8e660ed41d892d10425011639e874300822fcc2dd83b70762011416b811a808b217439e87410e86326c39985bf076e0ed40508c9109ee012c4b580b71166044c022804716d611fc1818cf91a921bac0a6817a80971cf43a087431936028464884f700822fcc42e882b0f3a1cfc64e854f03321ccc05380c1071a0c0c17c8b6b026a012c0788113162215c42d281810146027c65540c190ba1cf43a1804117e61d0464d80a1192213dc05387dd0e7e32741a881990e660e6c37486dd026a03c4588836b056e30b2025c3b7076216ec08f802b0e7a1d043a18c9b09ee20ac3b3873f193a153c0cc88c90e66012c01f8c51090a169495780ab0ae2326403a8b11255a04ec00340a78e861cf446485bb076e0ec41c9829b052e0a4c5b58bb517d249e411280a7023e00fc00340a78e7a1d043a18c9b0e66044c05386ec81431cf43a1804117e621743ee873f193a0d440cc874119361ccc2df83b7076a03cc07a8b11026a0be41b8839b0142044c06780b7191625ac27e829b052e1bb45b58bb5014f17bc66540a18e7a1d0c0208bf30f3a06643a08c9b0b7e16ec1db83b50762047c05080a712d6011405a88b308fe01d46a48cf9029a05e2053c7430e7a232414d829705262dac5da8be9007e49e4112800681431d0c39e8047009625ac14d8b6a80831f743ce877b0e7e1cf43a18c9d06a206643a08c9b0e6616fc1db83b505fe214c4ef80410b2213dc27e85011922322c62880c101e603d4588813506e20e6c0c08075016a25ac05380a081831d0c39e88c90b760edc1d8811b019a1ef42688421000d029e3a1873d0b760ec41c7829b013a2dac0c0804b162203cc08e40a18e7a1d0c3a08c9b0082140462884f7192216443bd885313be0bfc3ee879d0e7e32741a881990e66336c07980f5162204d41b8839b03020a6c0508b6b009632aa020c73d0e861d0464d877b10a6277c17f82bf10ba1d9c0cc88c90e6616ec1db83b10dda135c05c80c1023e322c0158041000e186c459896b1a8e029c0564d478e861cf42408485007a31441e68420814f00ac3a1873d076a0eac1d2829b052e0a4c5b58bb517d2012c1128c51049a12145f680a700ea0a02459c045008e032a30dc3b707621cf43a1874119361dec42989df0b76135c05c811b05fe1cfc64e873310ba1ba43ee879d06a206642df83b5029a05ec64880f301ea2c4409a837102f20e6c03a809d0c3505ee415879d0e7e1cf43a18c9d0a9e06643a08c9b0e6616fc1db83b50dba04d40788b110ae216940bd8075013e) (ReplayFast.packedGroup 6 0x16662f5847fa47e36d2022c04b10c603042e585c50e861cfc39e83b70b7e16d41da83ab074a1e8c1438d2f1a42017c05a8cd502ce11fc3298d2b047201143818423008e22cc5cd40458e861cf40228b7d0cca19845d1447f8756218c2e585c50e861cfc39e83b504a624cc32840a787de0f1a025c8630182172c2e287430e7e1cf42df85b5082223e432987cf00ae11344ac80c70e0a1c0c18d8519009600f420d8807104e1f1c10f8221014e19943308c56814f33fc11c8e2e809716d41d583b702ce17142e587430e7e194c43180c112d6012c12c8d4d08aa33c421b8e0a809717142e587430e7e194c4b5841110c603042cc804b014e35345be865f19f601ac51840a78e8619943308c7f14e218e4053404b8b8a172c3a1873f0ca616fc2da844d10c600041db83b508fe2cdc02580b71b86277e0fc81c48b331d0c10f87c7104e201c20e85990cbe19945bc496b99fe10dc71745998e7a010459b859916fd256602b85c50b961d0c39f865310c6030439e85eb0d22096406387050e06339c6e1831b0a3210dc6c282208f9f23e4208886301820ed41d2885d050e34bc2e285cb0e861cfc3298d2b082216fc2da87cf089a335412e8239086e2dca4aac69908aa31da47cc863076a0eac47c824c929b361410f49038cca198c02048f98b8a488a437c93712aa021c48148638e7a172c39f885386761c123e7c5bf0b6a17142e587430e7e194c22685ad19aa34846888d2b0bd610dc2388d2f1a3a115446447c980fe020455d47bd8e861cf457d8af90cc22ada060c5cb0b8a1d0c39f87bd0f9e379432884410182018c09fc5cb0e7e1cf4382813f0e0503063a185c50e7e172c3e78de50ca21ef42208ddb10a637a41da83ab0ca609342178ce90e7a0edc2da85ad07620e9402b8d7302ce375c22a8419100a21143c480c10e060c6c28c853d24a21f2469e48538e86171439f85cb0f9e379432887bd08820ed41d883ab074a17ac42e886324d11f3e1da83b107560e9442985eb24d21f3c431885c8f9f0ed41d283b10756214c2f587cf24d1214e1da83ab0b961cfc39e83b70b6a0e946f4885300b6017c143816711f221bc499c4230e0521be68a83b5076e16fc05a83ab0c62094c3a180471bae116c4648b7d0cc221bc63f48f980b616fc2d6847290a737a41da83ab0c62094c67485bf0b6a16b46ed844d086e214c23588c9807a1d0c39f8c571167197c5ca863518b121be31c8ba290bb172c2df85ad08da1e8a3fecc3d0cc230da3dec7bd1ba6172c2e287430e7e16fc2da83b5075633a43fe8ddb089210d43288de504a62172431c057018d21766f08dd30e861cfc2df85bb1bae10141f78c33171218d461748539bd211546eb47fd8f7a172c1db85bf076a016c02f80b51a2a214c3d187fd1bd2116c6eb48538b961cfc428c73d1027109438147fd9a2a0edc9568de11ba6172c2df85bb076a0e943d182871bae10141f787dd95d225323decdd3076a0ec41d583a50bce17a41418de91bae49a467487bd1bb61f3e02f80c68f7b1d0c2df85b50b5a104422a843508d6112462b803d0cc22f2a3d1c7430e7a0ed41d286910d1617ac1404797833202f418081108d831b042e8479381a60d840b447918e760a742fa86a08edf0aac05a476d8cd610646c988468ed715fc39847598b0a139a3abcbbf247a2f7a205c2eb057a0dfc07c4409881216e420547558922154c2e1469f8e761a7a3a8c499016905a60d081688e9f088c67647178556094a38ac3b9058e0932375c3510e291b4e2c6838b0e61186e00685d712b114062ee83da89fb14242c1848b0b8513de2d28c630301137e1df925a89af0c1428284818b4a1dac086447f8b7e16d41da83ab04a61134023443984e608c2181c30303e510863b787e70ff90e3e42a838d90661db2054c29f090e02a217cc2371b3d08fe2df85b5089211443108c6882f7178491b40cd8a9e0d4438b8159019321dc4198796814302845438a5502522802050c0a115ce049461540c18e7e1cf430f8704814b1d5c3d140478e861cfc01e8657166e011a051d2290d41028609381231619011e39e83b5075633ec1298045808a23e40358932808b019c0348a1e8083011439e874300822a2c1d585b5076e05a439f87410b7e011c5db86cc808f1cf43a1804115160eac2da83b702d2011c0648045119216fc06a8c35168e1132023c7410e7e034406986cc808b1cf43a183b70b6a0eac0208a8b0f7a05a2020c73d0e8616fc1db83b507620eac1d2804101c2011405b927712d6277c023803d00ce32ac08287bd19ad011e2df80470b6a112422685dd0c621cf43a0874319360ed41d283ab07620104070804524ee277c1828505076e02dc4b5873f193a0d442a781990e6616ec2d692370e2e21bc3a7882b10ba1ba42748c9109ba137c67b8cc5014a1692022c0470082038439f873d0e8632741a8854f0e82326c39985bf0b7616d42d6802b019a322c05089df0a0a0c14022803d089a112431884c70e2e21bc3a7885d0dd213a464884dd09c23812022c1990e7e1cf43a18c9d0a9e0d4401580cd19160304022815b076a0eac0358bb501464b1412b40a3885e2142022c7970eaa21dc39e87430e7e011464e40a18182011c02080e10e7e1cf43a18c9d06a2153c0cc874119361ccc2df85bb0b6a0edc1da83b10756046c06780b917e6)) (q (ReplayFast.packedGroup 6 0x4e602580750b7616b41da83a5044617a42f584e710c60a1c09c88f912b21e8c12f815d08b6384c21281d701820f0a0aec04b044617ac09c87a310c6256412f85e911f20ed41d28075050e16b42df84730b9617143a187410e7e16ec1d58bd117a61d5c34c85f3081a2e0458e81f902b904e602582230bd616b403a85bb09ce0ed41d28863050e04e40eb8afa827301142e585cd0b5a16fc02580750bd611cc0b58807085217a452a8139143e001a0b5c5eb0bd21d0c3a0873d18de31d4638816b1c6638ac36d85f31806075c5a74a559c12116c71547a38f4638ca50fc5bf0b760f4420249338e821cf463a8c71180624cc36d8e3087871d041e148438e861d04421495992b237aa49ec53b0e0524ce3a1873f18de31cc31a8ba091f3382471684d91c41201e49e89331c1d088e2e5873f0e7a088c6e78b230e090f0e4038a87164a17c458d42238b7616b4273804b00ea0ed41d2822305020f0c4598a1f0e821cf45f186d517bd22ce459825b04c637a2459d2751b510f0e02585bb0b5a139c2f388f9078622cc50fc0211b6213646de49599bba13646eb48b3827229521e1c0450b9a0f0a09cc741027222ca49ec45908b63802429c73f0e7a214a111c0450b96088c3e1c33b045d088e1da804b00ea0e9449e828904464afa3d1ce0f09b2389209cc7410f461f0c09c493d808a4962499c4571c39012e2e5873f0e7a214c02548b38f46311c2f98b40900f1d0c3a08a1e8ffb38cc2708d668dbb1b745b68e128dbb2d8c590454d98fa2f4c3308c7682d71d0c39e854d179d012e0258d151bd605ac35c8ddc82d71ff439e85cb0e7e05ac6eb8deb0bd637a42f48de10e0614d44598ddb01822d1c22a81d903aa2ccc36e47fd82d637ac6eb85eb1bd217a46f0873d0b961cfc3818705008a16ec2d6853b027a14e44598ddd09ce025c26c81d90ff905ae39e85cb0e7e1c141da83b107560e9459192688097201c2f485eb02d6012a401c7410e7a010464a85f118951ff60228741012e07544ac87fd0cbe300c36d8c708ffb1d0c3a08c8d0db6304a0b5c5bb0b5a1ff427385eb0bd21d04060885d02d624cc49e81d903aa032c40186e3162124f657d82ed03ae24f45b18b6d9c0a13746ad493d819624f433087a296c713642708d608f471d0c3d14afb8b9a011400385c50e821cfc2dd85b5076a0ec415c81db03762bea499c5e90d7238820b5c73d0b961cfc38287030bd60cf43fe85cd10ba17a406085ad0b6a14f42e28743076a0eac7168e1302d6107c3288b711c621a646278c2f0c72094c5c6416b8e7a172c39f8705067a361c3fe8e1306361c0c28c85bb0b5a139c5a3825904421f1c413878b025e009c0b589331ad12d4e17681008ffb1cf42e5873f0e0a0cf42f585e90e06146418d85bf0b5a14d423580c10ffa2d1c12c81d903aa2d2459980ca969338646a08d4c968f17340228007076e16b41da83b1074a025c049818f05da0ae40ed81bb00764a5a3fec5bf0b5a1cf42e5873f0e0614d423585190e0a0c6c02287431c3e38b49238e331c262d243fe8d4c80971cf42e5873f0e0616fc2d68d331a5234bc2398d1d0096348429a86b91a49012e39e85cb0e7e1c1418d87430e8211540258d2b0d32010436a8c76900f172c39e873f0e0a1c0c28c8b3716a60c6c19e80c71b9e36c44038b471b69201e22a8d4d009610749638807104e1f1c10f8237258a362a5a9cb231b8d2cde39e85cb0e7e1c1419e80c7166e373a5a3c5350d7236f259bc5e70e7a172c39f8705067a031c6e080450b9a17143a080c10786032c36582b716671b844014b23867a031a590ce2709b635a23d1cb610f863112065c7410e7a010406587a30bea3152588c6db16c61f0c6234afba52e002400684d30d9124f63a1874112792a1e2f985f5178d295670480291b81287e5f28b230bee2f124b5c183020125663a0873d008232542f98b66927b2f7c59085f317b924ce02285cd076e16fc1da80fb000e024401c80b690071d0c3a0893310062fe42f98bfa92671d0c3a08b31166617c459548f98bce0302421cb5116a617c459f47a38e821cf40658b6c884b1d0439e84248eaf1d0c3a08bd317a217c45e146dd8e821cf40658c7c8a9b31d43308c6e884b1d5c21286db0db22eea212c73d0e821d5c09a86dd17c5059e0c18096827f21ac42141398be22d8a060c0450b9a16fc2dd840516261032025c5cb0b8a1d0c39f86510ca610bc1199216808f489c71740458b9617143a1873f0e7a0edc2df85b50b5a0ed41d583a510c6030402280750f460a1c3828703027e04e40258425084602d40b3865104a6011c2a6873f0b961cf4381804b0a6a1e8c42ece250d7238ca025c0450096008c700454d84be214442e8bd117aa24e42a68a2890bb197c49e807f157921465bc865f16e91e8e022886300ea217439f85cb10a21e8a409c73d0e05012e09f804500ea218c2088062808b0114025881300ae016c45980c71b6922ce2df85ad0bd611aa409c0450096172c39f873d10263482025c8630b7e16b4208804b00ae11ac43180c10b9617143a1873f0e7a17ac47c8653018e1c143818ce71b860c6c28c8599886e08e44a6404b8b7e16b442e8470808b218c06085cb0b8a1d0c3a0873f0096011402b805b19ea23e43298e1b0472166470e80c71b6a17a470c8e1f0d321f3e02086d51761) (ReplayFast.packedGroup 6 0x383a911c03f0e861cf41da83a505060a04233868a8fdf1fbc1e352218c3e38c290fc03f1c63176c2e84dd78e8e087a6e7cd9308352f963a588248a9b2f943a187410e7a15326dec05d067208c268ec45908aa3472688c25f04ba3442428c7430e7a2142440c65b110136c60fc81dc97d7187c3a44be592061d0c3a0873d17ca197c5f54da98c3e48626c2ce191c020fbc6f84b7f8a321c0a428cba710a22dfa5d3c9030e861cf45d18661174d35ee1f7884e9ae7176c1de8621027135a62ef85d09acf18842144d618d121cc26adc30d0de5352e15280b48727067441588290ea61df40558393022135260b192a706ba03726a3c55b06ae4a9a69ec01307b5346668b8d190b8534de29c84ae9a2b006c76f4d0b803600947424cff88aa106267cc07319ef1d8c4044cf18a1a047a674c71319cf1d2c94f4ce188660f2c66dc41b19af12cc28c84ae99ab02040554ccb85a60aea662c4b3095932ae2f385d0993714e42584c9985aa0aea64ac2a904a532461df92b699170d6c15083b898ff1b143844c7d89ce03ea63dc43708663d1263ac2cd066d31a62f48c6898e74a3c3764c6f87e23a7a634c1fb03b9052e0a5807298c708e40384c019802202262bc74d10912fe62008bf898ab0f2c25984ae98a31c2438283870ed5312e0e98b24988b1ea490e821e987b149c29685c2987348c45ff4c35898e12b2173c5e904060b9c0ef4c2d8ec201ca615c6250e91307634c85fa982717a413681ff83fe0772603c7630fe1300e91d841898031d3410e4bff83ca06ba5fdc25f04392fe6006893c97e700747404bed88aa0f9a5f1c7a107351f5e3d087d697bf494c10e4bdd8776175c2e84bd3a46610625e7c51908352f2e16d8a86978f0fd474c4bc383f207025dfc11300990cde19482ba865b0cb419b83b897771d345dbc31b043d2ed63a58712976307d40ee4ba1813601c25bec23716c52de616b886096eb136426e907296db10cc25a83ca96c707bc0d74b47843e06cc422c31b10892cde3b087c6966709fc0ee4b2583c2077c12c81e30e8e087238dc71b0e112c8618d89ad85da0af24c2c2ed2591256610e81e304b207723a4c3bb0e9121f608980d890e30b54430486b847210dc3204861867a0aea42cc4370831211615f82ba90771a7441bc65b10551c561ad8714906b0db495543b780be0eda26bc19b09ad1b4e39e86d2819b06640664833930a26b2413c23f12b11e5e27f87968dd71cdc37547fb8e7649023f3c30f24d51bb639c86ec82b706640ad415983320562392c7350e491c9e39a87268dd31ce437447118e6e1c42056c19d01591a6e39d869a8d431cec350411183360442086c19b0219043e0cd810e8e271cdc389470f8e6e1c3a34ec73b0d391e663f387988fb320cc3fd47a190661e823c6c7d90f191dde3ec87768ec71f643b1478b904e1e2a3bac8270ee91d864138760902b218440a481f90e2207a40ec87d10391e2642287888ee721143b9482f90b220ea3aec8590eb920b643588368b4b20d42d2482b905e1692414c82d0b49209641585a48fc720a42d24579904a15e21cdc7e307351f863f0839a963b1d0c01f873d0d1505f60cb817c82ff065c0bf4179832e05e2055c19d015506060cb81808f23120c3c8476b8e7a1daa588c741250d1dbe0d2876e8ea306943a84501877614023a7c3550e9d02a60ce80a895f71cec96f4a8780162fb252ac3bb1801290e18792b0943f1244950493d87764a1216cc00f05b124ce4818c7e816f069405b40b3834a02ca0b2c1a102c90f6e1dd83da816b069405a41638342058a0b0c1a102c110a61de84288327067c0c9418f833e063a35ac7430d691ace3a186b28d631d0c35846af8e861aba1efc3bb07bd12b61df84ac89570efc25543d987760f62257c3bf095d12c61df84b0884f0ef4213442d877a10b208fc1a3023d046e0d1811a88570ef421547318e7a1cc2379c7410de506360cf818c8323067c0c8461b8776186a47cc3612519218e030925c90a708fc6eb47df83e20e6c3ef87b990c21ee2421c70d0e11204e34b84530d1d1f961cd85a525221f923edc39b06421f543ed47cd8fb60e6a23ac39b0fce1f920a4c1830291059e02b816688df098c12f9168851711d42d5846e850b0a141d0828a8f7b217c01f87430e8218540248a428eaf21f43e646db8e7e204a36cce1f09b238522fbc011000d10e602c8438876f0ef4216813d012d08fe316885282d709cc0f04139807e174209ac73f0e7a24f2060c5d50ba1012e36382b8808b06d4365403f8182012c03a80450b9a172c2e287430e7e16fc2d683b507620eac0b581390bd207540eb8473000e0ae40dd8213007e0034431824d0ca608fc21488070bee16b42df807508e60edc2dd92ad01f213b449986d9026a38ca36cc3b700ea4ab43de81351b0e05b46b445f78b961cfc39e8425867a1c120b5c0c10b8a0ed41d885e70bd6488c10741358e821cf40b59225026905ae36c86e3180d030609c85ad0b7e012c03a85eb08e617a443185cb0e7e1cf406087050e0605ac18d8519100e088c6f08e2b04be2d2209cc16b0096218c59b88b30272172c39f873d100e1c1438192b9063614646d48d4d1b690f0e70786991c1503062f480c084471d0c42182230bee17cc61b42238e861d0463b85f5187105ae09c85cb02bb1cfc39e85350e05)))) (q (q (q (ReplayFast.packedGroup 6 0x37ba1e1c23f1bb6115442942239b3611546cb41ed8bc60eac1da8d73047e093c02085bf0b5a11ac0ae804b0e861cfc2da81ed174a31e434c863718b2111c2eb83c283db178c1d583b51ae608fc12780410b7e16b4235815d009616d40f686391192111c1e785d704460f0e17c8de083db1cf439f85c70e0a0c6c38185190bc60eac1da8d73047e093c02085bf0b5a11ac0ae804b0e8616d45d38ba30d3218cc46484470bae2d246f041eb8bc217542028d411b0a1a645c6415d9ae601042e38e1b047e011c6f2923f1ae600fc12c81dd258d012e6b98e2f008238743a187410e7e16fc2da83b5075617842f18dfb088e10cc01e8e330daa3194630823f0c6a093c5ce4041847e01046b983b507560f0a020c1eb008208fc681404183d64a1c0f58d732582010411b804b0bc63692025c6b903d501060ae804110ba16b42dd815d0b8e139c02581eb007e1d0c39e868b08ce07b426c80231a6507b639e85c7007e1d0c34584670e7e2eb40f68633172e107c38141ed9ae6008c695404b808205742e3803f0e861cf40f686d900961a3236cc73f0b7616b427387a3175d012e39f81ed042a07ac0ae85c70b7616b491184e7175e1b7425182ed00962eaa17ccd7305f238a20f6c2151ae6178c34941eb808205742e3803f0e861cf4712868b1c0a119c0118d24826b20bc31f40418082171c36d4041826a146436c815d0b8e1cfc39e8705047e0c6c6b987430e7e1ccc1da83ab0dbe1ae46c38deb194e17542f18e2d049e369434c823700822ecc10f87c70f7e1e2c918812f025a06bc1bc857706a207ac0f6928a8dbf35cc3a18741076a0eac6ee8e270baa178c710824f1b3a1a6411b87ce826b171c09a46d99ae6057496143cd84a62ac21e1c5e3049d06ae030822e82f70184118415d8b8e0572065c259247d011602280cb02f6363a065c23f1ae601141e187410e7e37e436484b307921fc458b92c50e821cfc36582bf1ae6368434981b2808b06ac11f83c30bde35cc3a187410e7e16fc2dd85b5076a0eac06583cd0a9a111c6e98405086630bc6188b890be6093c0228b3c8a9b08fc0bd8d031bb90f3606585ef0e821cfc2df85bb0b5a1534202817b0d920f3427388270db218d431b8c5e8db31d0c39f8827191e18e462d454d819606ac11f83c30a9a0eec0bd8ddd0d7249d22a6cd730b7e16d42238dd308661b62065c3c30bde35cc3a1873f0b7e16ec2da80cb0a9a05ec22384050db218dc31c8c4e8db31d0c39f8c2f0c6a30ca2a6c0cb046e4b146d286b91b39032e0d5823f078617bc01f85bf0b7616b40658405077605ec2e8862508d6217434c80410a9a08743e0882d027e17e494e86d5248d15366b983b50756094c5d340cb8db21d041e1823f0e7e1b2c065854d1c251b661e1823f0e821cfc36580cb0a9a06ac6b987430b7e16b41da83ab0db21b845c6824f0dbe197422a846b186d1b7e3a188bd007e174436f8c2f1a7a10cc3128dfa8dc30f0c11f87410e7e1b2c0658d73076a0eac34c85f30dc22e4492d8b448dc315343a0873f0d9608fc6b983b5075618cc36f8b8924b62cf236fcd73007e16fc2da8447077648e42e846d99ae61d041da83ab04a62e3a2a6cd730e861d0439f85bf0b7616d42d686df0daa311c6268c5309ce18cc0bd84471861032e6b9873d076a0eac065925b172506ae11f83c30bde35cc3a187410e7e16fc2dd83b50756386c6ed8e1f0d7238540bd92c50d961b246f88405049e366c15f84b3046e06ac5c685f3171d0f4e31c821c87870f4c2df85ad007e1b641df85d10c4a11ac5b883c309aa12c43808539057a031c2a68e0f1b8e0bb43fe454d847e0fa41da83a50a9a0a0c0e980cb1702088a1e9c5bf0bde35cc2da8e0107e611346fe43c38b7e16b401f86d9077e1744312846b16e20fa42f787430e8216ec1e18c8d18ee13b492383d31c1e38ac1f9880287a71d043a18041047e0ed41d2854d0dc20a0a1e1c5bf0b5a00fc36c83bf0ba2189423583e90bde35cc2da83c307de0fcc401822307a61a64226926a87a735cc2df85b51bf611341e948039ae616fc2da84551bf6497466746d996e20fa46b987430e821cfc2df85bb0b5a139c62e862508d61b646468c93100631c432f8e2f1c3a18cc45f46d98b7e16b423589550db1317639f873d0b6a16b49144b818dbe491a45fc5ad0b76139c5b88d73007e1d0c3a085bf0b6a2e0422388bf18c231742e88df30c4a0f0a5c0c5ad0b76139c5b883e9007e1d0c3a085bf07761744312846b12aa200c6388c8d0cbe21724aacd731702255470292878d72384a4aac7430e82255442e525d801a305e22683da8dc30bb43708c16a473189471948b3916634ba6c7cd732585338e36a8724976b2ed441246938d2648e46c7823919c548e611b92389bfb0fa46c2925d19852dc62f880411ae616fc2da86d51c260fbc6fe83bb089a2dc2942c00b03f2014a93bc00b13bd49d601f92711bd549ae1f48d7307de0fcc6fc8ccd24bb00341ed43d387a60f6a92dc1b5049d0f4e1da83b107a548fe39f873d247d337e66f8418a4830bb407c523f8e061c1428c831b1a99489e0098006a43f0f1c3f487be9ae71cf439f861f0e061c146b985b50b5a489c30f83bf243d48f61df8e30a46f0afc15c52298e0a1c0c913c33d0a79489630e85d09803300420c46d98db23802715ce2b07de) (ReplayFast.packedGroup 6 0x13b23c6c78d10112cf624b86b4964b002c0fc8754964717ac13f81e08eab07141ad81c6851307ec2f481de848b177c3118245074e0e74115822f000201640e481c505120d7c0fd8754963b49dc0fc844f8b8a077a225c44f0b66112a555c00b17852a9e1f883c6942b16246b049eb8402076a4efc611042526362be8583096125c602c82730c5217ac45fc8bf0871255629a84b0926708c41aa822c925308140ee443d8a1210f2481c459083923262a98448917f0774116837b117b0c2442f48b38462217c1164193870a03dc2c38192835718bc0d5485f85520d5401f485d83ba076c2e5837b0461214e6a88caf0ffb06940d187fc90a333944038cd8904f35bc0a68d388ffb002c3fe4807833e068c9204803833e068419c81408ffb07e402647f9834a067c3e747e7801e06840d18d3e8f9f09cc04747bd834a067c0d189cb11b601fc4c647a3803a00a475e47958b9617143aac6590ca6124c35a46af892e1aba3a1c5070e83160c09c473f8a6a10aa39ec43308311cce02d87158c5610aa370c50b0de51b7e31285e70181167e2cb859d0b3e0db467442f386ce0bcc94f46dd812a024c2c380f7070a015c0c746db8882359a36cc5170632047a349c69300ce01ac4944693942a01a447546718a2e046a321c6430ce21aca31bc6b70d6617fc31280c08c6b08e46318b37043918662ec81c28b8717342e486148b7f14d425745bb8bce1a8c34745b58aaa156c25745ad8aa6155c257454d8d46195227ec61f24d900f601e8c8a88ff00f461e432d807a0cb221ec03d0ea910c601e84fc878700f438a43b9807a1f9a09cc03d0b8500fe1dc803d807e18ac1de803d027106a60d483c8876b15dc1bc92a887630de439343ab8cbe198460043a58aee0de43f242f993ee03944bd423f93d6039c4b842238786285a0f6c239242d059e4f28aab024e2a9a0aec4a90a79056e554892b019701fc03e8c00818f18b419f822e8093056c05487530f29011e1a387e4807f00fc023862525723172023c047007e031c0e5823f0b7e16b41da83a508d60a0c0b3921a808f00fc23f85bf0b5a11b40248047019600a442940cb847e072c1da83a5050235cc3a1873f0c3200a45e88bd51c1618d431b404788fe34744038d2e808b0eec913403f847e11fc01f87430e7a16fc2d683b507620eac1d2804508a611ac23686251ada1a340659268808b00f402280471b82057411181ed1ae600f40228e29047e11fc2df85b5076a0eac2238df70866094c5ca41ed844605746b9803d008a38a411f87430e7e16fc2da83b5075607b41278ba5174618cc2268b94844700f40228e0908fe1d0c39e8d4108ae1a4413f8d2883db00f411f8d73076a0eac00981ed04a6277a0f6c013007a35cc2df85bb0b6a103460b415d807a011411f8de1258a0be2023c23f08fe0ed41d883ab074a011c93492c51ae6370c01e8743007e1d0430983e90c2a078c1da83b11b16083411b840102ba36b2023c0470093189458e4047847e0eac1da8d7310be093c01e87bd0e8600fc3a0861508fe15340f680470092088c11b8c4b10a1012601e80491c1e007466741ed807a1d0c01f874110be1ef42a6847f047e0eac1da8d73049e18540f1873f086238bc6d1823717462e940d7863303d910c623f803d00921ef42a68d730862333400e8e0a886300f43de83c110be1d043a1803f0c2a078c21887a90d2610f46cb469390be00f40248743007e1d0430a81e3003a32d421ec237035d10c639f873d243a1dc420c841d086e10c428c843d06361c1a21ec221043e0a3c4998237087918e654e8b4f00fe246a31bcc010c662f4230cc2151a2222ca23fc03d08fe011470c8e010092007466143cf8c5a36f2020cc2902462a1201ec73d0e7e171c38286190b8e00f402083cf1a4235b45918db4879f186402083cf0e7a171c01f8743007a01d43468d731c36376c1da83a50502178c6cd8237003e2c941768d5e879f085419f83ce8c33171c39e803f0e8600f434584530d1a096491f873f0e0a0cf41e7c73d0e7e171c3818743007e00f434580410b6a16b41da83b107560e94063853d047e49a46b68cd087870494554421b90721ffa0aec433109d00f60ae803d03720f3a01ec5e3008235cc2df85b5256a35cc020803d1c3638742ea8e190d320f0c67a8d730082386c21d85e11be100f62ea803c83db10646c987ac809748c40d8403d808205746b9803f0e8616fc2da83b5076217842f18447041e0f3c11f804b1bca38bc6d08df90d2633ec5928435242600f45b986611735012e2f185e103da368c0258dfa83db086c34c81ec8437178c2f08d9f009637da0f6c3b50762178c2df80410b6a35cc2f08447079e0eac1d281ed0785012e2f185bf008216d46b985e1088e10cc3a0873f04361b3415f804b007a05740f185c70e7a06c43d687a91b2620bc30c865f16fe105230cc3c3046618fa10dc15d0bc6078c259823f0436368c6f482370ff22dea10dc5e10bc60f3c25984330b7e01042da8d73088e086c1e143cf876a35cc30c43c39ae61d0c11f86931735086e2df80410b6a35cc2f08447086600f432f8bd316f507b6219843719d507ae947882882bb05742f18d730082012c2e387430e7e1cf42df85bb076a0eac11f824f0e061c1428c831b03da240c11183c3046e086c3e38d9303d6115420d84330bc2)) (q (ReplayFast.packedGroup 6 0x164c3dd847505360a7c54f860f160d1eee0cf82fd0d7e2b122c9c19f10f21aec44c4343833e228c0d0836d06071d5c0504297833e099409181a51212228c1a2897d03420a5c54f803105360c041a180a10b262c1c2438757161217cc18180ad18e61da2181c301053600c40cf81a107520ecc032814d02ce044412b877f034e1eec1814593834a067c48481950b820ecc35986790c862bdc04a8abb08fa1f241b48c9f0fc10d0e4be8301034a067c0918909053600c41a281950b820ecc39a836d068611d41cd814d110a0e340568593090e1c9c583865d0d650a5e0cf8265024625f414b830505fa2c24562819f0246228c3ab86bd0e0d1d5e2de85af075e0e8c1b3cd2b0de50a5e1328123033e228c0d0829706d20d9c1b68abb159e02840e987cd0eae19fc384475787660e8c3ab47cd8b5e0e8c37a8d8b1b361cc23abc2830cf718b438446438b820ecc33d86b2852f099409181a5033e24240d085c107661d5c14b8293053e059c55d8b070c861acc33d870a8eaf0994091819f0eae2b144be81a5121206543e6834525a61df423a887911e61b144c78afe8eaf065413281230f9a0d14969877d12fa02ec3ab8110931f02f4016811091e709941a28123033e263c44cc7131615183e2e083b30c1e1ada433c033090a2146088814d01591f360cf873b0e722c1c3068b088eaf09940cf812312fa06940168908858b18ac2e8426592fa0ebc0d2819f032a06841d981a313f223cc1b58d87150a099435e86bb146e036c53a834105fa02fc27f8ca1068628343068a81053e4b4c3be927302220b140158033034e277c52f434380620a6c428811084cb0ea40d08d87150a067c4fc836b12fa17041d98a83060a14146c786b71502338c37a826506860d0450d8a3705aa095a132c1a1034a23cc243829f0a0a0c1439c819508ea1f341cd88670f361d5c1c686ed189617c42f98a5f04ca06840d288f3033e27e42de85c102ea02ac36bc02b081909962d783a30e6219740d08a0d034a23cc14f819f13f222641d786d7147a366c5178c5900fa099407081cb05e1366e1d783b30d0a074c90c820e99c706840d288f3076617044be8a83060a14146c786b715020a7c39c819f13f20dac0ca870b014218b431285771b2e0c7423a888519c5365e6f38ddf0d32378a6c7c1a115061ce41d4819f13f20dac0d288f3113206542e083b30bde1b7c2ea86ed0d66219c540829f08ea0d0c1a08a1b146e362c38585cb0c5a496c30a4d8b8b5e0e8c6954d878e1a1c1c38685af07461cc4571c6250e111ba60ca86e894a306940cf88ff053e2b824c3c19f03422b8c0928a5092e7067c0d081a312e604944c346e9901621943744d8581520534086498f8246153c585497d833e06840d1898f024625f2306c5c10766183435b47e181561d4c3f044718b5e170402c806108e135ce6bc8d6d99ba10dc6bf47d78c5a14d43eb88629ac30e246afc6850e61350615082568e37154c38d45558aaa059269fc327057534f611a81ae9a730c440678cc78a22047a65bcd39198e079c65b4d3983ca07bc6df4d3384e60772698c25f0cd534be2aa92a69a571b7c39840f781ee161c0c74d29855602da692c4cd099e04e2690c62904f208c268ed255043d3466215848908592d8e30f87190e1117ee1fa81ef16c617ec688c82d0f4d19d633a848d0d69340e00092ba9a030aec18382bc917b0dec0e488bd12891d0e24485ad09621d0c2574cfb8c4e10b23d5c235248a06cc3b987aa942b18b438c85db0e121c1493883890d0a1daa3ebca150e150c8e1b583230fae05fa63ec5bd0b5e067c0d18c7c99eb08ec0d74ce985aa2512668c055009e002c1074ccf8d7234c2666c1a5033e0242661c5bd034a17040d1804d00aa00342024cb585aa1b423c7c15902fa1e6c3c74ab58b7a16bc2e085b71a3212d469148518efa4b4a076c3510e2503a60d2819f196a240465380e9159203b44288a9703a62ad4000808f00f2334a65ac0ed01c633644038ca690a306940d181e30062015465440ed994e072c2de85af100e214468084ed0346270c2708cee81d3067c0d182dd01f233640cf81a301da03a44c44ca799ca00a46774c93856e03e2646c3f507de32fa645c30f060e077a0aec5510af6057263bc327007d31c602b8183029205042aa816884ab013402984990edd094612883a704a931962e98caa98c30a7c243869e98bf0ef433c848d08d531761828505021e13be96580aa89d713bc2d484ea98b714242734c5980fa0dd40c04c53877a122c236444787760ef42ae8719088d313618482a303a60842625c3050dd1311e01080171d7530f662382bd0317062c1bf819109ca30f2623c3850326064461ec581096130ce2e58c3183c2077c15c82bd06fa0a8c18782d1007d092e1258249007d30be219876c98530e1c2c28730966717ac5994c178bd2185a5e9c62708ce10a25e8c2ef03c11dde3bb87f0978707e400585d90bd231a40e392771767077c1c183070079113e0058bb306220c2c22781c6976701343a8928497570e2c2c68190837706ec0ee4ba7845a00045d2c1dd0b8a07125d1c24708a12e76317838306f605ea5cdc389142910f62bd843c972f1a6431f4b93886a0f1a5c8c25904592e3e314822c971b10d45c0cbd307952dfe2af816896e3156c0b442078016081c0e34b498a0e) (ReplayFast.packedGroup 6 0x2aa1a1c1a1033e22542de83af0b820ecc1b343038342067c0d1896d032a17042db810f0efa20a42a1854113e24b744fa41f3834206940cf88e10bd61a1434189e7012a27cc04081679a3600a468740a18b5e0e8c39880a10b961c2a054c1a1033e22540d1896d0a0a1d5c4fe40a182e60684020816f025206940cf812711c205c44fd8487053e1cec44a81a312da065405489ff0a8a0d1c3898877101613fc28289f513fa1afc3ab89e901420bf42cf40a982e60684020816f025206940cf812711c205c44fd8487053e1cec44a81a312da065405486bd0d8a1b0c4fe89f50ba249c418285050a821bd4414880b01424a3c1b686ed073617bc18e8d96815316dc1d48173034201040b78129034a067c09388e102e227ec14f873b034625b40ca85c107660e8c4f4834105fa05d4050870b06da18ac316839b08ea0e3444287270cc2279c14380750152113412989f100d2059a0b9c0410342067c2d783a30ad202840b9873083d71b0c92b417382de01040948127033e06842b480a10ace27cc341867d112a159418189f682e305bc0cf80410252049c0d0889502e105be0d2819f0b820ecc0b7889d11fe05cc243848515c218dc56a4173833e05bc0208973034227b40b989870a0a07cc2a3819503d602842b4880b10ca1b5462541eb8b5e0e8c39881f3008225cc0b989870a0a067c0d0816f13da151c0ca83431016219418285c1076607ac35b85ef0dd907ae0cf816f03e601044b98173130e14140d089ed0a8e06541a185a50f0604c418281a511fe16f42e08a5103d6219c1a486d715a90d9e015821324be103a1a4c783026221421a1c041033e05bc44e85650ace2b7456c81750cfa1a0c181c5bd0b5e139c38482978d8212ba0f5c16f033e227436f41778b820ecc33c86b282e707cc0cf816f113a01040d081eb02ee05cc2b4830283e7067c0b7889d034217041d9873b0e6a2b840508d8b0d6d05de0cf816f0342227402089730b7a0ebc27f850315b62b543ab80a1052e1bcc0bb8a51033e2b840f581a511fe16bc1d485c107660e8c2f78611152a00c418080ad0ed20e343dc885503e207cc34f81cb034e1974330865f15662b64141846b04ae06aa14bc19f034a23fc0d089ed0b8216dc03392dd15ad05de2e083b302ed07ae0cf81a511fe17041d98487090a2b8456a81778c161ada0b9c041033e06840b789ed0a8e065440585a510ee1e0c020819f034205bc4f6854712e6067c0d288ff034227b40768ae50d761af456d8ac305fa263a0b7c04112e606940cf81950342068c092856b11d205bc050873502ee293c24382970e1618ac0b989870d761af45258a3501b6150427f80bf104a3514418851f097105ce2db816f0e1618ac2e385cb034a0684020812511d205dc5278487033e028439a856b12e617041828505069207ac2f88a4506860684020812502ee293c0cf816f01421b540b941eb832a385c376851d03d50d2637381a5034223a45278487032a17042db85ef0c261bb4432880b0687150c2a08a47245e292a14bc16f0e0d0996312870a82ef06840208125112e05c62e083b3029d05be0d08041024a225c2e083b302de053c527416f8342010409288970b7a16bc1d783a302de05d40b88367130d05c60d281a1024a23a4511807d090e1cec2b58973032a14140b887e30f36038c62c41718342225c2de81a5033e17042a285410a36294c52586df0dea05c434180951a4e348c2f884c7080a29120bac5af07461cc20b7c0410b5e0e8c0b7873082e701044b98505060a06940d0812511d2121c39d856b0dd105be0d281a1024a23a444b856b12e6197433f86850d12292403f817102de1d5c4c3416f8a0a05ba0b8c1a1112e15142a08a530d82292a0b7c1a5034223a4243829f0e7616f40ca85c11016169442a81310d3e02ac2f785f100561034522404184ca22d42e083b3008230940a7c6b30dbe1ada086c577076101060d18265137a0a5c6138505060a0d0c45a81a1149a06944a4819f15be0ebc0ca83a907660a7c2438175008205bc0868349069a053c0a98bef170e4b3c361802b00622cec0da8a430426093c2f4927082df22d40d189bd034a25240cf8adf03420de40b9816f06ea0dc40508c5d17822fd46c5802b0062313459d410d82e2121c14f87e5073605440aa838d0f0202a40b6810c82e30a7c0b84175853e1414182835109ae05c60bb817502e20e6c1c687811b09135e1a8854f090e0a7c28283050fca16940b9816f026202a40a684d6852f0d0c13288b5034626f40d081a51292067c56f8597052e0c0417e8b3b17de18343ab8c250142121c2bb81a3137a0684526819f15be065435f86bd184601042a584ff17690d0e13288b5033e2b7c0d085c107661cec39a8737184a028402086f50d661adc33980c0852f09942ce8597052e068c4de81a1149a06944a4819f15be06541cd929f0f021d2c2c98b3b00621e5c1a18c228b2709942ce8597052e06944a4860d0b26121c612459d916a067c56f81a106f20c0a2cbc1a104ca29340cf8adf06920d445f786bd0081164e0d189bd034229340cf8adf032a0e6c94f87810e960d0c611854b09fe02f43f2817102190d0e35d80410a9e1c4a14bc1a512920a6c14f8b3b0c1a3092132c1a5033e06544be826502460d1448482970b3a165c27f85030a0a2bfc5768b090686))) (q (q (ReplayFast.packedGroup 6 0x35e404e805b021102762178714805b067c0d08145008235fc0508d7102e217042db809d089a02841d483b304a602740cf81a1028a01046bf80a11ae201242e085b708a2042c05481290212087c3df8839034600b44cf41298346267c00683d1196200cc5c1410b9ae2068c4d38109021608743df8839025200341e88cb100662e2a094c1a3134e00b6094802d196104a602d81a50346333402784670c7e10046c186991af9042603b8d08815301242b5836b0822067c0d08145008235fc0508d71015234240bf879d103e04243a2810b80b606940cf8259011d04262a28522815301040cf81a1028a02846b880491afe01f410e87bf107219043158842813f08240e2409d8082067c0d08145014235c40248d7f194606541d483b3034633741298a1713462e645c285470ad60dac1a280a91af21ccc2918d091046207c04e809f0f3211d4412810b02b102a66518195019605fc3ce879f0f36490c3a98159015211f405f87e3043a04243df80ab10720a7c31f40a9883230043ff8293107218fc0168487015502860b780490152067c0d08145008202846b9823319ba04a40328a670ad6291c6bf823d042a0c8c316870b00fe08bc1158a650d1211c2094c19f034205140208d7f0152069466e823d014235cc10a80490b5e17044a389570ad60c8c094807508d904a6024819f0342051402080a11ae602a40d289570ad6222c4a38d7f19ba08ec6b5823d042a16bc191862d0e1604a4437416f833e06840a280411afe02846bc8d730092337433d870d0c8220f43b08d93083201c422981a5033e01fc6848059012104a66b09218815302842e085b7089902860cf81a1028a010443180a10c5e05ec2d785c1015235bc1398472815300a46bb40a18c5e0184215842f035608cc0bd8863077a067c0d0814500821a1c13a8d771ade17442f185e10baa35ac6ba8d7d03ce35ea024c041033e06840a280a90142012409486f502de05d40b988630d1205ea0b9c3bd02ea1bd46bf8d710dbe05c42de83af0de635c41de81a5033e0ea41d98173243217ac34286831ade0254684825304b62a920b9cd7d075e06940cf83a9076635ac12788fd155e17c42f98a8f041e33742f580670e92213c6ba416f82520124050819f034205140208d7f0b8235cc0b78d830d3235f40b98d8a82df067c0d0814500820124094816f1ae235cc37a8d7f02ee08cc115822f0d0a001490c8cdd047635aa0bbc19f03420514020804902521bd42db83a9033e17041d9844d113e2aa412b92191aee17ac0148d6e82df35fc10a81711ae605ba0b9c447113d05c611c8cdc82df067c1d485c10b6e0ecc22682531551053e22c825f180104a65718175009302840548041033e06840a282650e1618ac3168049029e2b9a024c19f034205140208d7f014209946c186991afa0ea4385862d0c561c1c05481a507660e8c1a281290a8e053c486816f050e01d40248065079905be6b8819f07520ecc560825d042e35bc5588c69049d053e6c1865f1ae235e40d2819f02de241466e8d73029d05be2d785c108d5053e03283aa825335fc6c18d711af21c340cf8b0d0cbe10743ff883910d6337205fc259034a067c22980be814302a40cf81a1028a01046bf8129029e1c8405082590c862be43448d8302e61c343368709108e2124315862d1b261d346bc8d7107a61062050c14f0252067c0508ab702ee2af2050c14f025202a4020819f034205140d1816f0c4a02840f58991114a2be4587868302e107ae0cf85c107661adc33c88a10dbd05be0a78129015201040cf81a1028a0ea42e083b30d662b840b9870d0e1218b40b78d7082e735fc6c1819f034a17041d986b312161c843338841107218ec0338cdc829f04a4020819f0342051438587070c561c340a7416f842e094c556414f9af235fc6b984191b021ffa094c0a90082067c0d081450b8216dc1d9814f02de099438586b30c5604a4583416f88a606940cf85c1076605bc35986b70c86025468481a5033e05cc04088890dbd05ce44d86de82df114c0d2819f12162c3c37a816f157a02fe04a80be82df067c58781a51216229458381a313221c846bf81a104b205bc6c1868502e307ac3608ac701b602ec69a416f88a619a442088390c7610bc0338413084e3cba0a7c041033e06840a285c10b6e0ecc38680a10d662c1c384862b025335e4209844d15e502a60cf81a10b820ecc44a80a9029e27ea054c19f034205140208d7f0b8216dc05489ff0c6627c4384862b089902a60cf81a1028a01046bf80a91b061a646be81a511c2121c14f8895034625b44fc89ed194606546c58a0106da15a409489e90d7a1b144fe89f50a0a1b5441a412986820bf43ed40a9834206940cf88e10082051405089ff04ca02a4342868313ce02544f980bf81023422054c6250342067c44a81a312da07ac36089e913ea036c05f8d3481431c34571404181420994050865d02e60684020816f025206940cf812711c205c44fd84870e7622540ca80a903e60c0c6308855101615142a089ff13ea1bd43604303808205bc0948127014205cc0d0819f02e227ec2f781f3015206840d2819f11c2121c39d8895034625b42de83af0de618944fe83050be217cc4f789e306860c0c1a485450a8227fc36089f4869302a40d081a5033e2384243829f0e7606544158753003e) (ReplayFast.packedGroup 6 0x29961718a4f05711e562ee85d10bd21e5252fc5e3038506ee13381ba949f0b9418880f8910b0b3415d41bb83ea06ea3e7c08f0f9e024a3e9c49b0d6915863e9888482cb156c0b242418ac24a9a0ddc241149e172c2e381ba94a70bb40ed4a51867201741144a4f8482099c5d34a4d8a360aea524c383054e00fa523c6d10d92144c18986f28b27172c2c946338a0e18ca521d2790c2d10f621e9294947b10d420d4a379a324acc2164a35860e0c34365443d87be10f42574a2f8ba60b124a2c2db1289288e15f897d8bb625f2068c0d116fd07ce2a581f282eb06740ba409d8e760272051c73b01450ed639a83b4858b0ef4162469580c21a522cbc62b0b2d113e1d6844e924f17644934899877e49c23e1c62d0f85093e23d824e860b174c182474580be22621e9c05f0e890f361e683d2943709d42f581dc84d309a401f4a0d8b5214f2500c7190e0527fe28c812a8377070c0dd81c48deb0f3437a49fd877a17a431580c093f317a410281de823b04742d892a693df002c0e349ed80b208ba37ac0590de9249e001892693d30ef471149e38e324a0a4efc0211f3d26f632886730e0525f6315897c933f2c943fe81f924ee09044cf48998c5622623a2c62b0e8919b615f866c934f0afc3d5499f8a0a00fa493c5e9124d264638c8650931f147c20e498d8e322d8c382879507421daa4c3c6a30c2d25f638c894892e70e2c39849498da21b2c2d2894891ff12cc47f49258e3224945b149718e321b424acc4351e9d253621a82351299255e21a8f209293143c26949478e621c0a323c647035d24c60d781cf043922f612e88bc925f1ae48ad40a5a49606040528884846318b4118492798d207ec0e38bb303892496381890d87021cc22aec55d08a1242e36886c912130c4c37048ff857e1b42479c6b9216923a68f985d323e11ce625a851f246905fe39c817e91cb0d5c0b048bf90d218fa45ec237043922d62ed91968eef10d43bb48a58e7a48cc5bd48a38bb63f7a450cd111839227e12f8220913b176c8dd48958bb6225244dc45923f9226629d842a912f176c8c848958baa4802445c6b921e1222635c90de90d708ec433c43b029a1f5c1e548658d861c12431d0030d323ffa42ec1350795214622c876c90931ae482b48478d72410a421c5d523711abe35886af05660ac402848418fc648b241dc437245a20de67b841a906b1ae485448318d72479a414c5e30baa4362411d233014d207e2ed881e9007176c401481f8baa4312401c5d523391fe62ea91428fcb0fbc8e14777a48a1ddc1e547e38ec21eb23f0c5e30bc243423efc23900e51f6e11c821e8faf301c03947a584761e923e7c58b031d1f3621d823b00e51f2614887de8f77079c69e479f87ca0f223cec51908551e0e3c188788f33256469e429983e20a6442b47938876029a3c0c01d004e3a0a3abc02720d91d1629d842c8e8700a400e8ebe8e832e4494e473f846e3472390c2370f5a1f1c4ac81ae8e2b008c0148fd48d2b171c2e2846706da09e421686ff0d291bd62e385c504e622fc0b546eb87de3ac2374c04f009a0fa40f1884e8c8f191c31f46d78b4e16cc23546c18232013209ac1350fd91af600e80271d0d1aee35c91e48d130a9401f46858d72481233fc699046e18fa33ec6b922ad19de35c8ff88a2b0b8c0f041198232046c28a80508ce3141c269466d83c606c21d2c1970749199e0d986410c8f20bc3d44643870600f231bc1370c6d18ee1bd803e8c6f0d5c0b24633885a34643a0461386fa0782307c5c70b8a1a2c32387028c1b3ed47dd84551f65182e4c6846c8c03147c20d45f384ea07722f8c2ed057116ee18d82ba8b4b15442ab842a882b10cc20a459f89c612b22cec33b0575165e29a859387a21d0c216458986720aea2b4c1e707de06a22b3c42f079515961f881e50351151606b926301bd150e41787ec874b1cd41d241f389fe07ca0bac73b02e905fe0cd817e81470674051409d833a0272291c37b18ed0ed60cb83b48a3b1f5c0bd444f83f2113a28dc5e311790bce1a082f2860b179c182424f852a093a282c27110b9033639b80cc82e3188c0b840a1890e0282076c54f01d9135e2f18cb488e3178400884d12529111e0118c46881f18742dd43d392e22c8a1e8c62b0e7d0f3602c87f8876308e410e43ab80b21f3a1cdc54f0dd503de1c280f686c30d845bf436d80b234821b5c58918bd0d9e3fe8bc28693017440140c780ba031a1a1c3190ce105ee317817a8647156c3c943058d461852136c5eb04da0782181c2a105010bf615886010ce9099614a869e849f198c34f423d8d061cc20f9c0bd022212ec418877a83d704c4055417f8a0a0c1496a40a3853e121c05141778a8a1c3a0bac487106e2bea0b9c61d1c6105c6123822a82df179c5ee402d96c600b2094c61d0d46179c346410b8c3a3192084c46719f502ee1d983a3050217ac14340a98b820ecc1d186770d6a17a414140a1853e1a7204ec29f090e20ea024c2d50eae1b2a020c7d5064100b60168041033e06840a280a11ae235fc0d283a90b8216dc1d98cdd04a608e4024844d1ae624aa024c19f03420514020802d01420ecc1d482531afe35c466e8239034a249c49888e5068a151c024856b03462344208862b0a46208c3cc8159017602f44928c7f125d00b6020819f03420514024802d1ada)) (q (ReplayFast.packedGroup 6 0x1bcc573820e811b0964229808d00d61a1c20e8d4d000e1744404831b0e9a0aec10e81bf046a362249cc8070346067c07d84d50a32069404780950002114c20e8801003a1fcc65c83e707d21a4a49ac8071716201c0b3492d8bba1962482c42f24691a4e0d281a3009d03a607481a503421a4c52b894b00ca2e22480c5bd034a17040d18b85080d1ef62f48bdc8d030ebc0d283b303463342317c5bd075e17041d98405081a1794317406b8b5e06940cf85c108da1a040474069834a067c3de8069120201ac47e8087124524060d2819f0342239c04388e080d3067c0d0806900fe019c4f247bd8e02019c4824701834a0684496806b11d906d61d783a907660e8c6548cef07e233aa041c7bd010606d42de85af100e2c2c27680010e0212c23f3c7e717ee039c56447e781d6039457547bd836a16bc0cf81a10b6e1ef429e805725791ef60da8083170616bc1d483b3161600141298413170d06d604188071706069c0da8853003a35620dacb830fce020c40381b50b7a16bc27685c108da1ff40138cbf1a3638446a18e03020a13743de41b58b7a020c40385af09da17042368b83096206d4380482796123572380c3bf01062e0c2f18ce905aa0aec57687010ba106d61df88070ffa16f41d485c107660e8c009840704a6104c1438c69104e24040da4827978624d46f644138bd62e8a0dacd07003232b2041c08318fa06d46ac80251b5d06d60418c7d00522eca041c303174a24e45c187e715f2179c1d78083000208cc0d2819f07520ecc1d181a3174e0bc407d84d517a2369c6d78d3b1ade33944138b99009a013c0da83e905760c6c10f87c10f8e1fcc3b0878b07ce01cc209925097330ebc1d98b9897a316f41d786f3000200a45e88bdf803632fa5e8c5bd034a17040d1804f080a131c5734bc3926a37d41f98cbc978300846d94ba5867a14e40164af995f22e2e01080231b5d2be60d2819f0b5e170423583b307460a0c04a816692732e0c9308b8301062be449c83af0746068c0cf80fb05e12be600283a907662e9249cc2330b5e06942e083b3074611ac14186dd127200a42d785c108d636cc6d38b8b1b8924e62d785c108d637546ff8b8b1c19020e2de85af034a067c0d18af901062f040478ccd0d021a1c07d893909cd2f065d88daf1767009c6a94bb1805200946ac4b99842233a249cc3bf17310c0e6ff80291b65020e0418d1f004637fa041cbb10b5e170423683a30606059c0418457004236ba041c233010624e403c8c0092732ecc482c19f034228a403e89f2810706940cf8939010624125d8c3a3075e0ea45c8c3b324d200a46ea4af98b5e17042358ccd15f237540118d1295f316bc2e0846b199a0ecc1d18283046606940d08bb115f22e2c7068dc51a5a33f422b825b17812e2e57c83b307460a0c0d281a117162e446878cd304ba2f06514806712712e461d983a3050606940d08b91145224e45d9c067194d2be657c8d1b029e38325d8cdb30042347a5d3d26117052e961298ba38c3a35a25cccb8307520ecc6b4825297230ebc1d483b30746097c13192689717115422c8d1a970f187c4924b85809a08142024b8387520ecc12649498042007c6a9464d875e0ecc2f3862f841e330a12bc1a503420534039875f0f1204ac03b808511d907562f481d5198501260248949078217042db8ba307520ecc12b864d0c9e18bc03083bd0b5e0e8c19d925924e2357c3824b7f9a36007c6ac4949878219162e085b7089108f66678d2280930f042d783a90b8216dc1d983a304a61124322864d0c9e012420f82c5047a1c0a024c3a90766094c327864d0c8a16dc2e083c1089209340248001085a06f43f383c10a6a2522024c3bd000e108c024870296f700dc46c4b3b9a1e006c6564b0d802e008465c4901834a067c4804ae988ce0a0a49acc8d19920fc470347dd88b60fc43ee490195d21f7449a808712011f760d2819f0fb92c2e2d781a5033e1704047809104fe11aa584cd651aaa053c6834b0784ba2f7c5ff4af995f234b46878aff84ba11546004af988ae053c600825b1b891ba60d281a30dd11bee37d86ca95ef33c407c4af3858e0ae2576c1d705712b9e16a85e30d9d2b9621a923495c7143408d4ae180262a0442f81c895bf12c425785070b0613b256ec05b012d2b6e37986e115b3143c25641df83be0a8c0f04ad78c3e314256ac1fd04d60772567c5590e052b1e398876b0b0a12c2286c50d0a2212b2067c511019d2b161558ba4958714242024abd855e02da440cfd91fc211547eb41b9836a06e4368409f8bb2027a34fc5070ab204e20c6c38501fe06322cac0ff031d0fe61de92e4872f0f841fc43918b460e5c1c885950cbe1a7c440872695770a943484ab78bbe0712557caaf0e25173e2e285cb0ca1157e1de85cf0b920eec32986590abe124c224468987061a22559c49508912ac6155824c955f01044364a4d85aa2932556c3571a5d035615b84b1095e03540a2814700ae064a54fc35d16e1131626284ae8c770c1c31d4a958b9a30c2547c26b1761190e18387c30c86496245fc7190c3e2d8c382857f0aa214f213ec27d17a11f2e45f821c81af035c3e580dc950b092c3a740cf819e046a13bc62d0e1509a613b826895070ba4176818e9503004c9514633a32245dc21d8f488b4b16943194a678bbe194a52fc2d514bd) (ReplayFast.packedGroup 6 0x67c046801d011e354c0ea8cae820f00b466c809b085e355c0be85af0b8201d4054c473005a356466c809b1aae10ec6b185db0c420ef42e885eb0052354a04dc02d0136357431580a8819708d410e40a9805a02fc0168cd9013635740d2819f07520ecc03a805b1ab202a41d58d55011e024412c827f08a63594083801d034e08d4126821d0f821f1c3df813f0ec21ebc41c866b00e601c4243829f01561d9c1c6874b10aa032c6b180ed0c81032e34b802d0136357431885db0d42195405384411aad02a601680a8813700b404d80a9811a354a04dc09b082206d4041819f0b8216dc06586250bd602a43a484491551032e20881b5010617042db83b301961134224861f0e320eec3ca40cb805a359404d8411036a020c2d785c11ab211ac22a8b94815302a404d8411036a020c0168d55034a067c0d085c10b6e18942f5827f0e92023c04a844900ae114c50b8d4f0246485a054c09b082206d4041802d1aaa06940cf85c10b6e341c4138625015217ac3a4844902b502a60168d07082206d40418d55034a067c1d983a31aa60a0412d892301962a9204dc02d19b206d46aa8411010606940cf85c10b6e08d411c8d511ac6178c30f871914ce19642248749013602a417e8095017d06d6016806b017f02fc683419586363472083c02d1ab2023400e81068137004c2f281c50136020a0bec02d086a10ec6ae8d671ac5041e4298d52817f00b40118d588137091c55b408d805a2ec2035c1a5033e0eac1d783a3005a0bc4021c33b057900b6403802d017e006c6d7402d817e201c03585bd0b5e067c0d18daf197e03ec27383bf005a003402180211a3500b605f810719de00b428c8ded0b7a16bc0d1819f01f6139c1df806b069235dc2e0862d0a6a026c046860b1bfe00040048d1b086a1f0c6a1823304ad041e19d806a81d3132c25640bf804631f4403806b074600a4687808d0676147204dc5bd034a17040d18693009a181c202408d80d616bc0d2819f0b820164666808f04f211aa035c807194e03a403585bd0b5e06940cf83b30746068c04680fb100e026c05f8ccd011e2e6c141864d0c4a1c0c27383bf052d02fe035802d100e026c0cf81a301f20adc07483af034a0ecc00080050d26013410786070c22182437d409b813632e40148cbe8137006c00e8dae811b02fc0468cad100e006c687408d817e03a40df808300d603841d781a5033e06540d083a907660e8c0d18807050208340468ca524d232ec6c681e50136247447188cf11f624444878547069a04942b5828f04c21e3c0be810717c502361d980e9017e201c1d18281036a06fc041806b005a0c6c0468d8900523652046c1a5033e068411a821f0f8e1d840468cb904b6248c5528a1300ce032a046c2350b5e06940cf85c1013602345d088fd010e11b438040bf817e03a41d781a50766068c0068693009a1004403820e836b06fc68f8807178102fe07481bf010601ac016831b034a17042db83b3074611244038281017e06d403484530d0e088c6ec8db3198208f46cc4223886a088a343c1a51ba236ac65e8d91047b096c046422387660ebc10681a5044636246598d8d04b6026c49b4223875e06941d483b3074607049348cbb03ca026c48a41c1846a485a0dac3b3075e08342db85c10892020c6568d0d1a1e344c68f8d17046a079421a8b14817f0ecc1d18807050216dc2e081bf089203a4041806b005a0c6c0d2819f034206d46868d131a3e345c11a894d086a1ba44958b730446485c0008143017d06d60df83b30746201c14085b70b82112404185af08da01a20b3c4b510d503a640381bf010601ac016819f034603a407c800b056e49f2074c23d0b8216f40cf81bf0382101c1d180830b5e0ebc0d285b70766068c07d84e7077e001c2f18a5f089208440748303036a0a0c235808f00d2059a0e0c1bf010601ac01683af033e0ecc0d1800101f20adc0e481c10bb20842340cd43029a33ba181c5e724ad08f60df8083002617940e4806b005a067c0d18c92837f201c0df830300d608f4315819f0346000407d83bd0b7a16bc0d285c10d26013430384e724ce1012317cb2716aa021c5514303961a2cea11ec06b005a067c0d180f9056e03ec40383bd0b7a16bc003862b085608f427384af09be0f5c2de83af0b8216dc36f86f315861a0422880150e322d2a11ec06b0c5610b40df85af0b8211ca0dfc1a5033e0ecc1d1805b011e02442338807050501ae0d2819f07660e8c403806b126a016c0478ae90121023604d8235124501a60d2819f034201a4437808d16e60194513408d80fa0204578406b900e16bc0cf81a10b6e01ac29e92bd00ae02346dc86b91b950236010823c80d7201c181806b07460ebc1d48807172101ae49c8cef127224d41df88070a3206940cf83b3074602340478091000e0964141845300d61a1c20e8d4d0ba2202418d874d057608740df82351b290236046819f1272068c49a80f905ba03ec25483bf100e14640d283b3074600044a5809504b20a0c3128bdf0b7a06942e081a30d26013430381e3080a18bc0e883df0f6e10bc6e7494b83460efc40385bd0b5e0ebc0d285c1076611ac312801b129632fa49cc029011b201c672819f100e36bc0d1893501f612a41df85190b7a0ebc0d283b3074624e4141808d199a0004312801d1972252e349804d0c0e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x300a47ec26b03b5234621d82390c8106ae19d82bb03560af2260c4c10b3d04ce2f086d10776004415d80df06b204cc12048b38c062c42450c43b154d06ae183817b03562e7401e486f856e3142432c00f1289123e047848f012d217e42f83ef18dd217e5e3910c90a7018412b484f887608ec333482b8866255a413c4d5198a0f22191c51918a9031e02e8d370a72031c19f8323028d202e1f881e51391201e21d823b0fdd1ff61fa81ef139103666a480d88fbb178426947b78b8e0adc432432d89620cb425747998576340401e460980ba4b2414b85888a07094c6d4824c8903066c2a580bd09010a663c880350bea0a62052c577010e1994052424f849e021c1ba860888bf11ec331824f242a117a277c3330e160e1c15e439d86e215d40c0403380660bdc281810e850f0e741d38286873333b4150839d050d0e56284813887270dec0df438f98c20e3c23f402d805a4982088c393072a0e6427781108ed31da43a9877d10560e540874795862e00fa3c7c57308f2202a3b3c1990a9e2f941cd46ed85662aea17fc2ff0dd90fee2fa83fa8e031bbc09c46fb8a3a3c9c867823921b51bae07282f7021d13de2ba84f681e303c42c6818e8dd3340c95b46db892a34a234fc69f0db6266407789968db703940738b2e8d3f2a744c180eb152511fe243847e8d271a4c34391bb04763d5a349d1531e7a08e489f4689a37246ec34c91bc8d0f08dc11a8f6e8d03122494c465583c2077c64582bd0c9b0d4c1be803e8c8b17a417685d5041e0ebc2e84643847610dc34c86468c7707bc4508b7c8c23115412e8d4c891f123c55e460b8bce174c4c34609982a0602303ce891cfe079c74045c189521b422ded02903d240b22dbc1e71d720fbc75d45af83ce39b22d2ceab0dd63aa22cbd09d215e0fd4742459383ca39a22c3d08521161364844456b846e30022a3c74b0ecd06365cf81b282b306340c840c981920562291c2a90ca5147628e823b046a43ea28ecf35046e3ca228dc6170de5144601a80ac89d316c437944dd8ca21326156824c8957471421a91ae88ff0a7c0554473802213241d5443d8fe22c5c3f6921d046a1e62024c0fb0202144402444318b02161c258420183fa080401f4413898e0eaa202c3bf09f90876007821c87a3141c27343c38d723fca1d5c3ab09590ee600185d087670d4c01f402d805a29321d7c02d15290eae016843c875300b43444269805a09a21d1c02d0d3d0d260168a48865b00b42d242fd805a28da17cc02d0b250a5e0168642850700b45424281805a18ea130c02d15c1096e016892684af00b42cb424b805a349211ec02d0a45088e016824a843b00b428d420f805a30ca0eac02d116506fe016885e807b00b401e41b5805a11fa0d2c02d0659068e0168430834300b41e1419f805a4aca0bec02d077104e60168138807f00b401f410987de0f24919841c80d30ab459e406780b60422024c30b023d00b6034802700d2007c01680490776019c68d800d256d050e2ee922482470be451d409b8bba110436d800107b500b6034802d004e3842016c069004e16f401685af09da026c4aa8122820f00344f440e388ae106204dc1070092131c2de802d0b5e13b4034819f0b6e068c29e809b1c22380c6bb8dff09ba147c4e980e31605041e2de802d0b5e13b408384ab01363844091c6b91c05041e2de802d0b5e13b42db80bb895a14f2054c62d0e91023622086210ca1019e0348027037d012603380a9033e0684024805f0286107c0d2809102f9012603385c10b6e1144046809b00d206fc0918067009216f40d285c10346027c0058405009d023604d81071b2a023403480a9036a078c05d81bf803232fa05dc0bb198506d60918cef00d2019c21781a5034602340da8dd51a7a08d43d6884f0ec200641f48073197e013c0048680836b00b40d2819f07562dfa04fc00b013d041e083806881531914033c12300d2007c033874500d202a4083c0271aed02a605480670e8a041c000805b036a06fc0ea85bd075216dc0d184d3041b0b5c06b41d580d200b42de85af033e06840d180d91a0a05344bc89f501ce13a453941bf8342068c2598ab501b234120dac62b005a14d4213853515bd041e034806707a2041c0138e02820f01a401386b91c2102a60548068817717a451740838bfa1bca035c5db13c5019e0be806b020e06940418069003200940d18dd919e633046d987fd1b3208d403380e30175041e046817d161601a400c8027020e1ff465f410782fa01ac0418069003206d46548cbb196610d411a8106836b00040d281a31202013a0bec069003e009c68d415b80b62f4a05dc0bb11a1019e0d2819f03422aa44f2806711f9048e03480271bd9041e034819f0346268c0718aa8817f08d46228d3c817706840d1896f00ce268a054c02719dd026e0138068811b01a401280271b5d01a60168069011a02fa034c02d00d2357404d8d57086a3362046c06900d600b42f08d5d013610bc0418cd9086e278c6b14069805a02fc03485e1058a016c0464069805a041c02d8d0700c2000466c809b1aae10ec6b185db0c420ef421783a90766174405d80a900d209340d381230826214c4808d650fba3562091c02d1292341a054c10700b616bc2e080a8820f00b466c809b1aae10ec6b185db0c420ef40838d070ba202360168d59034a) (ReplayFast.packedGroup 6 0xe9446243b3915622bc0e688a6874b0eec2cb84a111850dde45c88b7094222ea1a7c3bb000601342048a2f0d3e03ac1a78891111e224c443812510bd0d3e1dd84090fce00dc1fa85b71d810d3630f85db0e32194c364897106260d3435682810afe1c141998a56869b16a4379428192de2d8c39783b280cb187c2ed87190ca61b2403285fd09f901964b887190bb61b2418980650de508fe11f828115ea01f45e6428180fe020455c423f92b61acc49d41519066235c466808711a5048e7d08fa71f323e7c3088f9a81d7048c11f80ef01d625b2073c5490976304438740658bb61c64364850b0a26145c27885a900d605444b785530c3e1c14032849f0ca610bc4b882bf0c620adc16b84d7067a0ccc2ca863706ee14f452b80fd08820a3415882a70566015407386b90501039e02a80e702462724408834d0d7239ec823905b0ffa40ba0a8c06b0c3e176c38c865309261b244b881510aa615fc09c86ef131a1742140ce8f20fe431c3fe90a882a301ac30f85db0e32194c249831316c60e041a9803f0d5a1a9c49285a9138101962ed861f00ca1742097d077211242b4850880b1d0d019630f85db0e32194c36485fd00ca1c244c6870480cb299c4b883530636176c38c86c90c3e194c2fe806509aa01ac24986970dce0c4c3188a790a32154c37f8637095a0adc19e833b066600fc35382a705660d3c4ab80fd06ee025414083a52046430c85f909320ce3e8c44f825f0f821f1c416813f0f1617e46988669025e04b427a84790dc605441da428189aa255c2ed87190d9225c4189863105020e961d286f289b302f44f143a589e2144c07343778aa615f4944434f8a2e0d0c080858102710a062568957012a03f47d190232186424c12f89a9177202f451040e781ce03bc075898b131225b4041899281cf08fc140857101ce13644d889b3136e1cd4147c4790ecd0a065658ac915a6020e2b684790e6e1d9a032c61f0bb61c6432986c912e20c4c03280832441043681c904120b2412c308905480cb01ac30f85db0e32194c24986c912e21bbc03283a706a61ad438286730ba101964b885db0e321b2430f865314ce29e42e885db0e321b2428585130a2e1bbc278806b0aa6187c329849312e20c4c318898d0e0a18dc032803f0cea0a0432686b506fe19740868c83190a2ea45eb8c3f139e29cc6358c0b15fa0d44147854f06ed0436408810d069a29f453f8a5d12f628645168a6f147627dc1a7828f06ef11e417b83a4869b066405e89c313b2275c4e587350e1e1e3c43b4065851a0ac415382b3139220441bb8c49175e275c5b2896714fa0c0401b8065069a02f45f843778e6e1c3c439887510f220543a984b90a2225ec50c8a0b145a066c1a7830108ea0ddc53f4511817a270c4d288db1332019424285109393320c4e48c8517522d645eb89cf14e61cdc1a7830106ee339c1cd4a798626187c4b78b6307020d4c01f86ad0d4e1bcc2d4892494cf0b5c4b848118a96152453e410d8972204440c887b10ee1c3c582810d192d263630f85db0e32194c37f8673131924462a489108673187c38c83390afe1e6615b870486730adc5b141e9806e07a476a81e71d710c9e404874d0ffe48c411b8b46852f010c0afc2970b39017602e83391b7a1e64117414185da015c0c18a6502820af4198803f11fa09ac157808e8283057c193814094af0b2c526c2d1007d1c1e29c8d3710c20cf496486c518fe1c1c1c38625158d255e2c0859481b70b5c15d80e90996137c06d8957155929263158535084d28e677c82391f9928de005802c819f0c440674a2f877e422435c908a944f0cd401f43db94861bca182c44b0c160c142488513080d01a638c85e107b601ac034865094031c6463348a5914a08dc21983e30fdd26e600084138bc2104a4cac25f17f6315c94e40c7877e017406380068ac307940f7903a89b326e4077899485c3407c26c902481a31b8c1b982f701d603442b082e081a31b8c06849e5890a20924f1c0e701d62b322cbc3e10b2d274e51c8a730dc629e226cc4d92045013e000804e939306740cc88ee8c2717341bd8612910f0eec1fa88870b6e3b52443c035006e221a4e0c72b0de60eb435a40a586ea02921fac1e90b4a0fd41f8915092cb0a440188cd483d33aa48a481e9225916be73b85af1cd525067228e3f07de39022b7c56d0ade2d5a18cc51706321bca483cb1906e60dbc59448d9a25a44d41f7912e8e531adc5bd894e8d6f00d401889c08d67259448388d912820ddc07280a481a30dcc394407986ba0342017c02f052601e4055449b89360acc35b85e70d65268e1768654932f16144b749878c56109a4b8c5db12e106fe0df8cca9307143c35f8d5b057125be30f8a008cab195415c41e1a4c2356c57341df83be0784645864c859f0b3c19b4957895204dc06d494d80b6095a4a5c049095906fe16981bf0571170637e85c09293171436741698916126404841498dd205241ab8168928b0b5c15c49398eaa094a49bc2d30be124d635c8e4a92570efc181492785e207d401f421187420ba410849239ffa247635c9004922b427400f8ff488030b8c5794205840a1002488c713182212e2140c3530501243e2be84890271096e2ec825b24dd06fe1bd81c9038e0c240df44018bd207741dd8401001a186c0288495000e02246a54901886a)) (q (ReplayFast.packedGroup 6 0xe2c1898299069e1bcc27885a90b7216c45238319085e0d6c11982bf0c621c24087808d02f614ec126927915620e8414680550ed619742f580e701060ed402383f5014205344a08037006a0fea050ccb701420fec4bb897b12f212142b683b31301028601b81b3128230b43d64047806225d44758a6114b229745318a5b144a29140cd83010e76121c2b6854906d2011a018c09d0e6e0e6c018828f11a902764e380bd188500c643988750efa196c05089c5188200c43cb4083869a020c4898b4516822d0c59f854f0139020e04183f7090a1cdc1cd876710ea196c0508b610ada2d42041c91b122e020c49040e780aa07a40dc83211226217c07341b9876a0f1405e83fb0372217c25a87ef21ad0f163948e971d22217c1e241e980aa0d3420181e90e220dac1a38a4a83d326040f48a62880721b443a87d50cb6100c050879111d5100e4bf840303d3217c0f4434d940e28144718a091416283c2b68479033a025a087c361095a0d3c1ad861f0c6214f409092c9079e0e1c437817d007e19742f5844915620a3417883c100aa038408780e7033a0c845038a051412282c1a68a0e86430fdc0668351073621b443a87d50cb60c8405080bd13350c8659c8b1f06d20c821fbcb5d16ca2d545b4854b0139039e47188cf1232248405e80e6821f0ed4207819b021e0f7439d828f11da23ac47b88ef11e215b4203428f817a257c4ad8963129e15b414743dd91ea02f44b0410f860200c408787790ef61dfc3ea874b07ba196c0508403090a0fdc20f8a7107c229ea20fc39b017a3222201cc21178a100c530440f87f606e60dc86b7006a271c4e189c5137e152404ec56d01390fee46d88cb11ae235404188de83730fec4ea89dd12fe27444e689c50e6e15241cd856d0e9606e21fdc4870d3a212c42a87d50fb20fec4dd89ab12ea100e1b4834506410e2e14c85db0e3225c436489090626187c328800308061c2420f84ad0ba20e2c3418c512591100e14c85db0e321b244b883130de616a400183810e621a0c0b9429992e2176c38c86c90626019430f865112121bcc2d885a912de291c201831900060a6412482a90556015425682d70a7a02342118015000d101e23c83b288071c6430f8424826f04dc47c42998e32187c382897100ca0d6c2ed86c906260ccc01f423f853e0a62072c23f16b22cb454d80ef01c908fe0f9872510fe220c3a587a106d62d9459a8aa30c5e2d54077839c83e72d9c5b78b5716d62844279873708f61d9a072cb5f15362c7c0528b4c810f0c040f989e315fa0394605407d812a100c0918151047e01f405e8087080d100e04a80eb081e100c25dc60d110205347838f011dfe184477e446d81d6103e20789cb2536262a207c4d9017a31aa03ec151047e02f44f988ed00fa28a2203c9e700fe239a201c151017a08fa043c151047e021c04080bd11c10f6e72a8ec508b63aea1dac5af0ac216f21d9c4f3012d0e9627d876686d7152438740978e6e15241b5400392e201941ad85db0e321b24189861f077a0eec1df809700060e2c1d282ad0ca21bcc1d7c5b10b7211221d2c313007e0e044b786f30b6228321c5c61f0e121c142bf84e90a790cd615686b480071c644b885db0d920c4c032835b00060ab401f833306690dae412874b0e1d0cd600187190d46187c62882bc8373067427a89e480071c644b885db0d920c4c032800501e20eec1de85cd0c3e194400181b90446185c24884490aa61c6c1c0896e81e30d6c30f8243007e0cd4382834f0461000e38c861f0bb6194436486ef012e0eec1de85cd00ca25c400180f106d6185c201844906ef169c2a9892486d7019493c8970860b03bc12740f18c3e19442e68a430776124420340038e32187c2ed865107760ef41ad8ab124f20c14015865d0e32187c2ed85ef000600142e6835b0c62093493c83a1051a0a8430b804d0d1a103c245872b18a6067c03a808f0f9e14fc1b580f101c21c3c43688750fa2196c34d88b1115222b419fc2f5039a0dbc16f409787760ef44b8806506b6176c38c86c90626187c04b8651067e112419e871a86d7231c1c7888c869f0e2401e433f8e32187c2ed86c912e20c4c032835b012e19442e685b909220d3c382833f07b50d3e30f8651092216e42e68313069e05f428d429985ea073414c434f86260e2437983cf1485025e30f8719055a069401f87090e0a1cb4397852b012e16e435586f2812f1c0435a40658bb61c6430f806b0ca6124c03283bd0776025c38d8448869b1cdc2a4870f0ada11e45f24097812e01ac03283bd077e0ce41c5858d0c3e176c38c86530d9225c41898353007e1a9c4b943398c3e1c64382896f0aa6160409e853c812f176c38c86c900d6187c329849300ca0efc1a689710672025c15b87090e0a15fc1c387310d4e295a19cc61f0e32040407d85170f320e1c6ad83390d461cc21a6c50b025e1d644b7412f8aa615ec09c409792e2176c38c86c9062601ac30f865300ca025c1a6812e812f025c24983bd0776232204bc00512de2d8c1b583530702025c04882a5007d0d361df84ea825f01941de806b0c3e176c38c865309260d342368065077e0eec00183bd00d6187c2ed87190ca6124c2178971057e1b2416b84d725920af419983af0686295c35682b1054e0acc026855f089210242a9834f004a04bc1bb83b30b2e) (ReplayFast.packedGroup 6 0x6e4298810d17f21122086c97105ae019438c861f0bb619440dc80030062025c36486ef027214c40da8519010625c4189835b053202d40778095063617442f4810b085e08cc19d82e1021a1ae400b8f9283731c6430f85db0ca21b2401886ef0006025c0418971062601941ad8299016a04e407780950ba217a4085886f0c060394019842f04660a041248243044e11245fc8471020206e40f482e103ca009c81542e19ce639e4737814f1c99089e4b787190c3e176c32886c900621bbc0018097010625c4189806506b60a6405a85d10bd2042c437860301ca00cc17e800105ae014408081b9004a07a601390348373406c2c9901882ef05dc1b5839b14e906260cc87370ece0ecc27a8c4081df042c369858112dd02d624a82ab1a5202d409c803f17f211240c48adc814b25c42ed87190d920c4c03282990c3e00c400185d1021621bc30186510dde025c04180e5006618c412680a50272158c0dc40a58c621c6430f85db0ca21b2401886ef0006025c041897100ca039401985d10c060c4c2f4810b10de0a6412685ef08ee16ac21f892501e21bfc04a81e9191e2f9c60c8b0f193a03bc37180a483d30a740f986a110aa1f640f480818cc60204113838f1fc20b6c0f28fce849b30ec6048bd512ba08fc63c41b98062176c38c86c90006187c2e886030ca21bbc04b808301ca00cc2f781b9189e25a46478c8917ce13ec23c8035053602041cb8421015506e638c89710c3e176c3648031000617442f4810b10de180c32886ef012e020c07280330bde18c414e847b02ea21543ec81f30372023449e847101e2000404881e9044f198c0408f9083e7254c4b38943127e0f840e68663231506e614e817510aa1f64425880d08f606e40f4cbdb17c22f242798035072d06e623d8663010211742088448833f1c242bf870482eb11ec35040e58c3e176c30285d0812f042c0dc40838912243c0cf896e8067176c38c86c900621bbc2f7861f0ca2000c4b8806506b60c4c31880830ba2042c301886f03720394382896f053204dc097857b08ee125427680e1012e03cc1bf803f051a00cc0ba8b5d16de2d1459a8a0f133a1cd427d82f716aa15cc240417586d60e6c504403390e621d43be865b0d422d0c4cd891f00662cc2072c5ef0c621b4c1a785850eb204e42768d3708ee125407088f9012f025c2c780e5109a1d2c3878b550aea2a8a072c0e50aea245c57d8b5081cb2a843fd8a90812f025c5038b3f122e2d445a68b550a9e13ec0ba409781ca025c5b48b27049e2a8a072ca9b163e093c5ad409783e60dac04b886d09f61e6c54b8b1b18b2244a041c0310006176c38c86c90c3e020c30185d08107176c38c86c900621bbc30f865112e2182c43781b9010610fc0f481390a6225bc36982d702020d0a041c71912e2187c2ed86c9062600c4305886f0bde1944032863101e2020c23b849501ca0d3c0f98227169e2a745a08b5916ca15d41704227844e15b42b88a98844f089c1d98b5516d22d14593862f07c2117a113cb2d15362c7c5a6830516b507ce0cb819d11f503960418477044e00c430585db01e21c644b8861f0d920c4c43785ef0ca201943188705053204dc48383010ade0394126873703e61b8c5018b2b074a2cb20f9c1f316bd0c065a78b6716822d645b28b61072215cc170c4fb012d020e018860b0bb603c404187190c3e19440dc8448849b2dbc3718b3481071c644b8861f0bb61b24018860b10de19440328bf908e21b6c04142278062182c2ed80f10e32187c32881b912e21b24189886f00ca24942d58281055611245fc847101071b6434f80828373187c1bb40f18e32187c2ed86510da612b419c408383d200c42ed860b182e1c6430f865100ca1b244b883130c6203f4126870512de0c6c28c8553026e12b414c8083012a048c11380f0810701d431c81b90ade0544317808309f21cdc23b876706990a661be803c8107020c2388448849b12b44b885db0e321b241898065069e025407e81e90062182c60b861f0ca210bc1ad82330c6206e414c803f07021cbc384871b0a7a0f3c12682db06c2020c7d08fa71f362bfc7cf42998e3200c42ed8c1712e21b241898065069e025407e81b903d2182c30f8651000618c41d082431a561dac2d385ab16c6112418d893d08e201e496480831f42048c7ca851f1f4507a601885db0c16305c38c86c90dde187c328842f12e2019418982bf0c62023421f844312aa0f4c09c88f90a6225bc140842d0da60d3c12482ab0002016c06c80fb10de1a7c0dc80831f163e5c7d18f9d096a2302041c1510c7213e4170834d010602f41318b1e83733e642c3863882f739f471b814d1cd1043e154929281cf29c463c87970f060e6a050cef30d723bb2023c8eb14c2296452e8a6301ce296a018c38b12e2176c38c86c90626019414c834f0de613c42d48a4712120c6430f865100060d6c31884ad05ae135c2e88361008e0e0437f82b7067a0cec0be87310b2a2ac432e85eb00aa020c1da80a1006225d44758a6114b229745318a5b0336039e243856d0765028607e80a1006e039c075860681cf00dc05e810f0bea039c6408eb516ea3aba087ce45029a3a7a073c5f503ce321c58081251d25028604a83fb02a200d472a8e6103ce394a023c7190c3e176c328806512e20b5c1b080030ba2135c3648909095a))) (q (q (ReplayFast.packedGroup 6 0x5de22c899482eb09c401f41578d7247a20a8c4b3000504f636586d10a1e356a09bcf03046a3f22099c61d0272134c22286a50ca104c60f781b0825f22fc00141238612249a088c39f0421043e2688132821b0df414140fd8bca0982079c5e30ff102f62ea80bc80ff0de403f40f1861e043a017c485005d03be2a9868081d70b6c10e408d8bba0232073c48b15850396192888481a30c241c940cd8bd224a2064c5eb04f902f62f482030de2185205dc3bb0bed02d62778946815b1254226409d947208d411b8f04812f08d411d8fee810f03e42764083887618d2040c5830b0a1a2a03fc577030101f62848499027101d67eb825d1fcd00c604884690061019628586c8808f0acc3e9403786a203b42a780c8806706d4258403188c604e2001c71912e2176c364831300ca0d6c0018031055a00fc199861f0bb61c64382872d006617f42e8403587120df438240338d6a16e43794031800625c438c861f0062042c43782bd0e3225c430f85db0d920c4c01880030ba217a4085886f0c06194437780970106019407280330bde0d6c3188299016a020405c8361019a01d436983810dfe34ac01f8563051a04041a18055008e00dc0a8807d0cb600d407888dc80fb21d4410817713b607a44c0899313ae150425081250a4100d63a9865b015603c401a89c4806f011c04a819b006e01f403f824d02ee21d432d80f101ce31b203fc3db00fe03c407981cd01a101fe42a884d071a1d2c055896502ee01fc55f407d87ba03c4426874b02ee07cc12640478b4616842cd807d07f60a3c01b804711dd01f6242848708fa30da03ac0cd12e2176c38c86c90626019404080b90c3e19441b0835b00621bbc001809701060a6405a831b0ba217a4085886f0c06039401985ef0c6225bc28c811100aa01d423b859b027203bc2998531012a03f422483c1067601f4043815107f6048c23e846c810f03f42d180b9006e011c4e9808702f5011e2d180bd008e120c23c80e6806f1ca401b80bd008d01d696483330c620c4c14c80b906c202ec14e809d00ea04340a8851906360d6c01f8243025e16ac2988449015a0f040758105010d04be09c843f254902ee05d829b05220f74469411186861b64028800101260404086c58106fe04f40c840bb81e602ec068c111146102ee17a81cd017629ec5388a8b12fe199406840bb817621cc3dc81f10e5202f44ea89dd139a15b40c440f3936a303405e8a3e819b25c42ed87190d920c4c03280810172187c328836106b600c43778003012e020c14c80b5063617442f4810b10de180c07280330bde18c4052896f0a3204bc2bd8477087e139c2768d3701c20ccc01f828d048602b4079818b00ea027406680bb10da1f44088810d136a02f4606410d85ea04340e682de82232f6405e89ae821b0dbc1b98be8819b29c45448a8b14c223d453b8a3112fe15242b984fb033a00d43b489648177107c1cd89dc813b1cec0dc80f103322154426874b073609340f4809d044e02f42a5878f13c102b605c8095019a066405d80bd0a96044412684bb03ca054439d81750db2212c42a885700561f441c68131021a0bd40cc82df039a11d449f8157015904c65fe8c1f09f61e3a088c1990e6e0d441cd886d10ea21e443d865b01e2044423a82f5183630145de8573249e1c9a088c10d18360de4568410d86de0dc41b98ac0817707a41cd886d10ea1e6c32d80f101750336066810d14c623dc5448a33047e2902052c5851219020600180310216187c052808112de16144924081814a176c38c86c912e20c4c032835b0c3e194401886ef0006025c0418299016a17442f4810b10de180c07280330bde18c4097857b0dfe04dc23b84e709da127c69b80e10222069412681e90a96020407982270972206c40b81310cb603c44b48be712ca2772113c4ff09f6271a040c095010107a66218c89181e258c11f8bda810306642a581e5053a05d442a8819097213ec5e4808112a507965878c4f12d22f9c64e837500fe13ec39a84f6834b0384318854f073621b443988750f361f4440a865b034a03c405d84b90b2213ec4a88bc518b22bba05dcc6d1602303405d8960834b038431880f306fe00fc14686a1034a2f6419f8c0c834b12e427f84fb1389044607081a501e60dfc0c5803f00ea0a340dc8a7115122a2c53088f514ee25fc2b984fb006a152408841b98d42212c42a884d10f60e343a581e506d606e412641e591de1ca405541b9951a29041b985730cbe1c9a0d2c095019a043412688f715120204519410d8e1e0dac2c78a7714da28ac12789f4819b21b443a879b0cb60334078c29d0d4103365388a3f13f623d405dc07f073902962ed87190d9225c4189806506b6187c32880310dde000c04b8083053202d4085886f0bde18c4052810d08ee16ac21f89250dfe04dc06680bb13a60dac43a865b254a069414686a1151628fc3718a7a81771c6430f85db0ca21b2401886ef0006025c0418971062601941ad8299016a042c086843f0b56249405286310175033638c861f0bb6194436480310dde000c04b808312e20c4c032835b016a042c0788095124a17442f4842f046618c40f281b90177033409080ba83cb46948c98fe3029e12b48b983cf0a7906e604a8029200a47dc905826308b228a2086c5db0e321b2430f865100621bbc00180970272) (ReplayFast.packedGroup 6 0x88215bc7192442176c09e83bf056e04ba1fdd0cd21ae43641df83fb2442495c44c90db21ba433c219869904ba1bec3e540d181a21ae4203433f8052444a068c0d105e3438c014910081a3048c06890e521d2101487683bf219a175436f927121de438422a82f081a30d5c09183b301a20cfa216c23b03650cfe19f837b8052442a002d271000a057a19fc5d51132103c21f8433046e0d3419f834b0e1a23fa068c5d30c3e10140018719025e0dec51a8329007e1ab4500865101a2287c30b4425864e336c1a5435786ae101e889802921e10d5e0918407219a105c1df90e306ae488487644178d7243a2203c6b9080e44142158424880f101c1d9842d082e065411b843f8052443a216d22100060efc259910b223648dc2b4442b877e4882203c407220a1014212d10721a2010c21190f2880f101c1d94421846e2bfa203c4070842105a211c237032b0ae415e82bf0329108602182b9057a0afc18d86fb1a39105e021840f805243d2203c40509fa442c15c82bd06660afc0018a5709661afc35685650b86082c74e43b38052434a1abc43300860ae487082bf046e0cfa178c3270e790b7e200822314bd0b2e94082de8533295c15d40dd8bc2003408984d107be21f406e835d2519037e00885e105ae499426880df06ae4a3452a415d82260bc2091c1230d724462091c15d222a12c4091829904c3178c16a926105761bf409e41bf83f6100416a810d94be0aec0868c688353003c0df41238246435488483b304c244540ae8c35220612b4259910913f20ae415e9117057e0b2c1f781a903c6076c326802311fa3ed21d9c40722110576091910902ba098617682608533442409185e9134609860139064841f07e458e829903b5057615c82bd0246103c1078261076617ac88a80a5082e057420fc6c50e05105e25784158dfa242a207c1230bd21952203c01d1d35048e09190e687ff016414b412380524422088c2d50bc6498409e811105da048c1ac82ba87f70ffc86a90d307f64374207840687f720a43f083ff21aa434c1f785db21b6171c34c8f2707f60dfc22d82330df63eac19d89ec87ff434c1ff83e11d21103e29a806700463eaa1ffc8290fc2176c86d843307fe008c86e8fab1e4e1e4c3f6877110b2106c2298519080e12c425784c50a0e00a401390cd20ba2c8c13f84e50dba02c409c44079112435a201c52709890ffe2ed90db0fc210cc414869907fe100c20c87ff10721bec31f4403a1a6008c7d586f5005243321ffc45521a50fee21d869906fe0f1c11986fb0fd6018409f874087ef43441fac00d08250f8600e90d287bb08d468e4053859208040068007007e076c188805287b74b249408023003a3ef475183d38592295a1e7c42b1a3215721e2c4a90ce10e562bd839482b3391c76b84351dd103ee0ac80fa809312b40ac8048824f10dc11c81af0f5a375c3b08d9300e6049c20d43b58bd605ca1d9c1df05710d96310892c84830d94120419b8c4e109c230819a8137123424b809a874b0ff41ec407580b601842378074816f04e42858ad880770abc24a803b016d0e86806869920150d0e1a186c8873b1a647b6437986f23dfc11a915c86f308e41bc8f3e873718b433d80a50e050e5e915904a846309446a0823087271f1c3b0922a872315ec2c18426871f11141ff800d0a010e3626380028717130c29384ae871304e40da84e50961098e404826285f3017c29b82f88703418400f8fb086d710ec1b5437f887604d21bec2bd06a60ae21bcc23b046e3d6a09ac135078d0dde221843f02710dd635c8f0c86e710ec11c814d06dd0dc609c84510af6109a1b7c7d7078d0dae90f83b0813b1ae48d54097813a3bf404b8fc086c325bc22841f583ea07dc01f434f85da083a1a6c2370866199c1a682bf107e2eec15d434d886619021a5c3cb25b61fb415f921d176e0aea19fc1b325b61eb42598d93179e12ba0ccc1990a9e2ed219cc2a90f290c8620a8089086a105a18cc6b91ef50c4e192835b04550c3605787ce835b08dc0d64309846e375a182cf1710563c6a152c5830121046613082e3051a17141708db103f2002c152830505a60b341d48118860b2aac180c74f05750bf61aa803e85ef122422442f580c20cb2170c5c906950a966d881f900a5022617082a5011109f625785d505761bf413e42e18bb63dbc0148f4f0b8a268c79085db0b8a4a0400f8f0515aa0b7e52b81f2854b176c00e8f6e8113176c72340538002014c0268089054a1d4216dc02100523bfa087c2d7021d01e6000833d10c21d1429d8079028d0b260fe88fc83ab0754197843881ab12bc15e82bb028e035454f42b380be095a14ec2430455065e0cb819902550a6e1f18418852308d45a3428f851e200c0148894851f0a3c0138894851f207c146c2ed04c10a0e11a821e850316d40b1427d85721b341868ada81b7137c07480db0af6143427642638fe23382130c5c50ca9093e1b1864f1a810936259856683230e840c842498c3a174c2a640f181e20ae211fc5c70676089e115817d0575087622c825f1a99084611c87ca840710dc0a687de83e70cdc15c82e3007d07c6167803f05920b9415c41e9803a00a475241e58d723f420e6c6b9227506e600e8eae834b18842e8419d8c561d220cdc4650271064615787ce83131ae48c041818d7246ca0bdc2371329)) (q (ReplayFast.packedGroup 6 0x14189810500ca1ae4878802720d60bb41ed85f080cb0014032865d054f072c2f641058b96435c01490e9054e43dc19d89ad02090a9e165802720ce0bb40ca8233046e447450082a70562294a189c15901a2442a178c4d10005036687485eb223d0346091800501b2057c03283a505e20a5c02c8001067603444d684130701034606890e285e30c4c2f5833f06760db417843138bda172c19d80430b3a4a040ec82e3057e2b1c11583130e1608cc01f85190366090c3d68b171b26098c51e8f3482bf057c06c43cd8996000a0afc15f00850e9614b80591f56008c869433f8bd6439206cc0d9074a01940028123067e17141e68029003a0f8416583ad15b6101c1c684c708262524364800d07ee0afc3868ea10a3a10dc333440787ee08d40ca82ed08bd0fde7958413001a38e21f0c40721c50f368798413001a007474a433f874a036403280050b96171409183cd07de0cfc212802907c243b42f5844d08aa240479a43e188061c6400184b3130612fc36582bf031a08cc0358a01092600ce0da8139132e00ca19fc3cd081e43842f5928121fa2b1c22a80db067e10cc87d43cda1f21094890800309663ccc1d9c235086a0d2a06cc3a500ca0014091910d079a43942f5911101b244041c68413221e003474c83b31e590f3606c91010826003400d8e98876707bc32143a580ca43640028123076643342f5928121a6437456383e11d220fdc22a83ef067e436c34c8f270df60dfa19fc96f00061464259810880cb00142f48065074a01941e640dd80423ef2032c065000a17a406e90e5052e0164178c0231f59037600285e700ca037401482f081531c6405442f185e2034488042f18b960cec021859d18a20afc796870d0e32213c88740d193720a5a054c33b15ae010a032c065000a17a41d2833f00520bc4032c005015217a42f380d1081a131c5fc8064881b439487a838d098e10848878bf90f7e08dc61c8e98815302a400285e9074a0f360148327a2260bc635c910a85a31c6443740dd8bd203461d990cc815300142f4812301a20c9c17885e70bd202a416890ee815303742f48455079a2e342598003015200a421290ec879b009c787432785a24332068c123000a17a406880dd064e00a48714327824600142f380d101ba17a417e80a9089a14742128f3521da10d457f42fd8806179c2e580030e3212cc25f83890b561aac05a81158b9e146448240dda202036687a8f2d082e10d411a800309660d2a068c0050bce17a42e5812321a2433486790d321ba3c9c12e8455086a2bfc3b682330df61a5c50040a9881e4382032c029003a3a4a01ac0350e0a067c3984005800a02a403240bd8bc211ca05bc5e1002211c426880dd07be124420685b1022a0362032c06501a2268c35c80bd2225019600280d100ca02da133c235036501964d18105134617843a484c7186a499c29686f900ca13b205bc0050246442c86990f517d6443c2f084c70e9202dc193423f885e2302002c005047e099c06841ff84d607fa133c6b905f908fe00281598d72444a06dc0a70fda1dc467f400581a2001406d910a820b009c83340db804e268c833400581a2001444c928106420b2c5638267047d0016215800501a2268c22280db20c2009c88040db85960eb44d18123082e036c571810502b210940118fae82b3008c7dc4105824609ac56a81dd10be1024154844b0a3a2e244d08433086a0c140ac8105204d0d3e16b84cb04f90bf64d180bd804e41aa002c44901a2048c1a79105221602f488e8433000a114c22b84551f6e447c1e68b3304fe189487b81e30d1e08dc34b8646800b10cc2ea801d1d3a033412c856b000a43da05ec12309fa187c097861308a2447c3518c13017a0bf4500445188aa000c2598b8d1e610d3e1df80c101a21144880834f08bf009c8304451824610142ea83bf01822264068834f082e1144212845d804e41a2228c02720bd08fe11f85f2889b449421290fc8893435c1df80d101820d3c222d05d004e434a21fc23707f5108687a9111117a443a20bd10f084a43d21fdc1e70e8e4932190c59d0f6e010a168c0250052418a002c0050085034616890f1082e0b4419080d121d643345f590ed21ca0fec203c3f51d250fee1dd83f30bc230ac93890ef0c764382190c2d106420e9644590e8864303442eb82d1219a048c202889921da438405b8bdc82870eec0a142d181a2048c1688321074a448c0f383bb1856488489491270c863cda1d2c6b901a20d5c006841306f50d5e00d80291d310c9e25784ad0df2242a190c2d101a2048c1908327224e175c1dd8c2b24e244a487f8237249a1efc9188bff1d46186c889842f15fd0c8606882d10d72175c091832100363a7430d910b085e0c9c88e83bb185649c488f842121ed0c9e1dd84fc8643048c20285d711322f7421f80b7081d0c1e929924c816f131c2eb84af0806146429686f9064e106c364842f074a02da168c0d121be0b441e083e107ee3a42168c6b921ad09a611981b281a30bc420386b901a1057e0af805905a103460688357024609a41fd42d180520ade0108fb284d3048c15b80050c5a0cec15d82bf060e1b0c43787b705a219ec1c38269007e146411582ad04661a3c0d984530f5a364c19042b782460adc22290e921da10948704445887e103c1bd8425846e10cc2124443908a) (ReplayFast.packedGroup 6 0x10a401484570036093222bd04908a3476c1dd85d70c360c0c7b4842f23ea08d49158b37249910fe214843f0052114205fc6b9017d114601a806508a200d435c8025217910fe01a8065085210fc01484518a3e0cfc226ca3d08931ffc40492310e9a0a4221fc029006a019421f8318888b00d4127443f8782127c2f79049096a1eac43582bf11d247cc15c83370c3e000c38c82eb05ca1b2c01f850f0d5a134c2ab8650885300a403883ff014510868f784732091105e00191ba881b187c0358a01085e1a5c3b643138c12472443082bf06250f5e1df86de87570eec58943a58a72326c1c5cb63014a25ba1bdc6971a610d3e3b0806c80e300a4010803500e2019438389228613187c38c8c5082530bac1c18387025242ea17ec455131d0b6e00685dd071e0e2c1d584bd071101c6014807081530bf420240718036008472d80a900e203a626f80e9069e499416b85c0815302a4006841300e102a60108ff505b6008403880a905ea3f9c2ce82bf1f1e3bfc7ff8777249212cc58b800304c6400217ac4252002000c25983b31dfd02a616d802100e20bd47f3859d057e010c31683bf0dbe21bc77f80a90e1a213c80042f5884a400420282fd004a3e7a16dc021006a3fea167c2b9057a0afc18d81b124a60882054c3bf021602a2127c6b923ed093635c8eea80e300a4038420d8c3e093a038c2f5049a083401a80211ff63bfc80084370476006c01286011cb63e7c3ff800d0eb648c4916807119ea3e3c04c81e3177d0936106803507760484001812f049a0cec1eb8063000d083610682cf00423fda167c20d004219da15bc6b92011093609792210e3201ac19d83290992173a0acc003049a0562106c121056e008400d80251cb63e7c0048113059e083215bc03500420b6c7fd8ffd1f1e10d439c415996c6187c2ed806b0e320ca419d84dc81bb032c7b54079825e47ea01ac079129a00a401a82a680f3056401a80dd074a01e486b4159806a0374184805f21ad00d60ac807902b2253401a80dd06f50566014805f006a0ada06ec0dd02b201e61de8079256d0566014815881bb00a406e4159881a0562207c609211d017e02f83bd00f2001a06ec40d081e1ae402f80dc881f10341de800700f20ada206c49f0749101e8a9869310cd0e9601483a487f7006c75543a5806a0e948a743f78d7241fa1d2c0350cf90c2e35c9164861300d418480211f910c2601a802103c90a9e0108fc4849f295c3538a00833b14d4933415d8012057201ac0290069059e35c8ece82bb0b3c16b9265128a035c199830b02b900d60d583a5081e00d43498309054e006c02d862b077a105c0b3819d23be0fec1fb41678036016c1de816703ce06bc3d687af049e056c21783cb096a006c02d83bd0d720b0c09d9052849f0ef402d801b02ce101c1278ee4880f016c1fd8f71081a481a0b3cf6d2402059c20344179eae46ec76487490276469c0b3903e881f0a9c1de9220874b0ef431582a701810e0631583bd07490d860878f0a867f1ae47b942a7806a0cfc35c81ab081e0ef41c0805b054e056c8df8f73240a10bc11a87bb00361eb4773876102760d82207c5e7241510361de81070276478c0b3905087ef016c1fb8f62880f3b8409d904c87ef0ef48f191a723be056c11a87bb085e006c3d68ed10ec204ec9159044867f0cfc18480350d72006c8f281071dcd0f8600d8ed0867f06ac19f43d598b6015219fc0350612016c1de801b067e1a4c35c8f73065a3b9c90487c7027610ec3b08361a456414a19fc05b00360f0424f83bd0d723dcc8df8ee7060e04ec511432d9ee646fc11a924c861300d4010891c85871ae477342c18d72482a127cee3087e3b8205fc01b1dcd028e35c91be80eb0094849403580ea02fc7b580350612028c8fc81ab236e08d401087bb1ffa1ea40ad921d249a47f2051c62b0852114c1de85e723fe47f40d591b7046a493412e87c1027e19ac337872301462c1c76f40a3846a49343df92310f8e1d842f7861b065a04ec8ee843b209606cc0a682c10586028c036403580ea3dac1de842f006a47e418481ab236e08d43dd87ad0ec248ac825813b1a2900d603a80bf0c560ef42f3830923fa10bc7b58035236e08d4926832d0f7e30e476f403586761f0c92c824f00690cb611a924d0f8e1d84915813b20950c2602d82f580423ff2142c18b0e15049629a862b1492066c3418ace80eb01d429a84b1095e141c259862b065a00044a684030826132c19f819b024a0ddc0108eff1fea3e3c4359000824b16ac395836080eb14d4257862b065a13bc4a68121187a0bd40e5865d050a01d4563870b1a8e25bc1288124817f0ef431580c1017e0c248fc83d507b706ac8db43d5877a0fec11b922123f50c4e7be8307846a0c1c0d9430990a6253418480211fcd0c260108fff1dfe08d41fd41258d26284c5bb8125154902fe31583bd01820c4c05f91fd0c560ef418491b700423ff41d2c6950ba10c261de81e7244247ec0108309046e3ff418d81af02b649943d6842f20961d849158f6a817f0b144a685bf10a602fa1c0c021200902fe0f380211dfe3f9c05f86c70b750cfe0109002864f0f54261819a8627480c8fc853500ce00847ff408186ee192404040d980b209e45c7406581a20014032832701b21ae40148105a25217ac87840d9864e00a406c406581a2)))) (q (q (q (ReplayFast.packedGroup 6 0x57629484c482b30ec483d414b80463f020a4c02303c903d61ff913e81a7295c15c40bf80560226014914e80eb0ffc038c0231f9100ae012802a809f034c0a4402b805200aa025c435014d00ae0a5804b00ea00d4383806500e20ffc015804f215e423c0f38f19049a049c84e838d2161013e05f8159009e022400d8e40811302fc0ac804f00563dc404483f51ec502260f3842501123dbc1df840300061c642598983097e1b2c1c482bf047e073a027c1e70e0e00d40328071049a1eec11a8127025a1e9c0ca8dd700361d843c587b305ba0c6c0e882bb04b20afc07a80e9009d03d61478ed0809f08d40ae814d03021eac03680f701ea12cc04c84af0dba023c29381a3009d057682282db209d056605f802b1eda00ac12691df07ea006c77040bf80e20ffc7ab807107fe00ac383803500ca02fc074903e817f46e40f3801b1d9202fc4208cf4817f46ec16d91a7082e227438c84b3130601e696c877680eb052c0b3807900e200d4856807500ca015c05d8f6b017e477203ac079005647e40f380351ed6048411a812700ea375a025c03502b20194383803502b2019403c802b02ce097443092c9057e0b7418981e703a2012c3d8415982ba079c0ac820b02ba052c015807107fe0efc0f3865d039617b47ab8643244246ea105c15d03ce05640b3c07900e20ffc8db415d829600ac03883ff2372057412e90af01d2413400d8ee11eda093410591df086e0b6c900415d805601e48fc414b80f201c401a814b02ba0ffc8da816700ca1c1c8f741678036059c01a90ab23ea3b747b487bb046a1eb43b0878b01d24124915818109c610bc1df84030712073c8f9843b07ea476a0e7d2210e321a942e74181896212b428c84b324a221143d5416780f200d48f7415d829600d403883ff236a079c0acc25d059e0b740e887b10f6a48c490e84430361052e01a802b23e101e601280788177015c05d812880f300a403883ff00f211140a580a282af015c1d5414b829623cc05c802b00e200d409480650d0a079c19f849f046a049c6eb86b9063604bc904414b86c208d40a581e71bae1ae418d926520a5052e015868480f3052c03c8035030220c40ab81e7106a02e435c8f67093e01c401a82350252375c35c80650636049c09791ec8297028c222814b067d01e603c86ba82af00ac0ab414b886a04b422687af029501e600d807902b22de40b3815d1269059e5bc803500ca147c226816702bb072c0ae415980f20dd4038803502b2019402b8129017e40720acc51f089a211a03cc01b00e200d403c806516f2056203cc0351092048401a81cb0d7205747754075863601e2015c02b0c1201d2069d2b701a61ba20a4c6e90ab6052203ac02b0e0e01d40878075039e01c401580570756175c1dd8861060604a415f801b0492009471b4249860e009474641cf80e200ac02b80750756073c00d8eca839f006c03a80710056015c1d5816682df10bc5c04159825240820a5c4a50795051e2ab84d2817f08d419e8435028d01d6014802b10c20b5c05f802b00e201d4038802b0252009478c40758252056403a8025214101d6094833d00ae10d403a8235028f113409685190ec2052c0a3415982b204a4012909c82b304a443082bf086a056425a92db004a08d42074159804a407a05fc035005600a405f4129867a218402b818318e20d7495e40bf90c20b5c43092c9209202fc18c8f74817f0afc8ed91ef236a12d411a830725b606348fa8025085e10ec1f491f3025209240be860a805701c41ff80290056175c0e7892b08e600d405f806502b20fd40f8816f04ba006c7388e41041610dc147c38d1dc5082e11a8393019505662eb83c1236a10842288158839f00a401a806500e202fc0158d150bae0eec30d91b7085e3dac11a8f6b060647f492680250f8e42b43b08113072d04b63e387ad052102a618d8309057900ae014802b025a01c40e783ff07c202a40f8842500363b8a0f8c01b1d9102a60548d0a839f00ac05f8d1481bb1c0c05287088057037401a8065025a02fc03891dd00560ffc8d3402b9ec600ac1df8071039e1b7c8f141cf846a17bc012924d041642743e390450ec2080c91591e1051e10bc20180030e32187c25f86510d560e2206ec07107fe00d4032812d017e01c40f885e701ba24ac2028693065a073c131824d1edd0cb62f7884281bb00948db90ad0226037482541cf962e1d3449840dd9ed6037421a8235039e48ac3f181ae83e300d4038812d004a0cb40f88425049a3dbc0548f1883e301947ab908f03e210d40a68113050202a434982510896285a196c071006a019405f91b723fa42b412e8113209603767b580dd086a08d41c9424d8766335c22641f1a11e044c81f412d806a04b40acc01b1db904b603883ff017e00d48da91db025a0f5c8f7415382a62442096c03500ca01c48fa802521563da40898235060e412492682bf029a1f1c15d87610f161ebc18d87cd025a47cc28c8158817f10a405f81f10052037c35d420b9da2044c84e41f1806a019403881f1004a082c01488f28417147c2268113003624d20f8c02900360094855824d02270024089840b03e2082c057804c817f00a405f416f80363b9205fc429087e115c05f832d0c4a05bc35d432d806a019428f82150d76186c217841b10121ae43a6832d2415115e21f803500ca) (ReplayFast.packedGroup 6 0x2bc0d842a7854e00520d8c10902c3007477a4109804e432c86381611d1d02a6165816d03ba171402d826b075a26b417685f114a600e418d894501520afc0f182af0362023c3d48187105e042436486fd0e6610bc1ee8f891f0e19fc7c142a785ae499409e86fd079d077602d805f04d6268c0c881dc8497092c33e42738c4a0b2c2ed87190d4e148a125c1850bd6268c1cb422d8c3e000c38c819f049507fe2f5823703fe10cc409864682df000c03584b302dd086e5cb821b19fd085e22a8858842717ac61541ff8e7a364c39041e59b2618020eac0191dcd05ae22a9098826306cc11a8f7d0262390a0acc1e5066a02320a1c5eb028500ee01d89e880eb01d48a740f180b209cc0ac81d502d6172c2f48439045a24cc19787cf055600fc17189eb01e2076a0b5c1d502b20164139816b1a6614541748191007e0c9415d835b0451075602c827305da294c0b58aed0b960c3c0ea4181a18242fc84981611d0d05b62f481fe807717ac02d846704fe00ec0ad4165859200fa0b0c3f30c7504261e88cc701fd02a637081088077024c01d81dc814b19740c2836520561c1c86980a50086214c2ce83ff229a085c7e28c3d0516058479e8459029a00844f9912f02da0bb483940a58cba0614052912f01520a9a0a8c165095d02a61b2865d030a02948978035229a40ac38390d301520dd2052c65d030a0d9489f870702a23f1461e8213229a029400f9072814b19744d689a30be22d4c18d80a50b96060410e42138e0e434c81585350b7e12cc79e819d228a0c2420341518cba0d940c2870721a644fc815894d229a0544054cf3d042614641fa9145062602a41514213a05625348a6870721a60fd48a283090625060628c838282a319740c28eab02a20064839415186ca19740c29281158e25348a6870721a640ac4d689a30be20c6c2e582bf070614640a88f3c82fb0c3c109817d056206020a8c7850b3205421c1c41f095d0dd632e818507f50d9632e8185063319f48a74313a2a610cc1318f3d0d260c620a8c15122a50c2e6c98a3c854728f43c69250842f18b4151418580e20ffc1e2807107fe010c17683b482930e7c0a4415984e60174966858914a2172c174817d1a65052e0a6843506dd05261d682e501a501d6038807500e2009c1ff8149067626b41fb41098db203fa038c071082e10fc1c99281004e41f42f882ed07a501c6038814b00520074013912b1d4e0c2c83740cd897e167a038c0cd078a04240668071081e0ed43838c3d08aa268c0118b530bd23f0c26a8fcb07de2fb43fa87710e7a10741898fcc822717a420240cd821201c4207811307160eac0c280271e2210d467f87ff10121fa43a680a720f203342f4840504b205620c2c02720e1044e0848455082201c40c2836506ea1c1c06880291e7210d467f87ff100a1d6c3f48789014e44d40899029040648ac89b823306121464928821708190dd617682bd06fa0c6c940820114a6096466f8d4d086a10cc28c83091e810d960c28109081e00a41b2801d1d490d964d185e906ca007471d436588aa10d4601801d0b490616207844100520c2c8964109821206141b0c02720e906160c281090789045e2578b490961042608b810900463f1a084c11702120d94185c2ed0815013e1df804e822f01c40c2862b0a6a16fc4aa811705f30374152c6c50be106164a68070821304241b04117806a0612084c071129a07a44d182ed0be20be461e80f91a7216fa027c04f095d01c6185807108420e5c038c109085204248a0840f228e0dd4176807122b2115415e837d25020c6c1008a5304b2337c21a8f3e80e304241ba803900e1042620783750212045a0c2c0231f7d0426084838282931ae489d80211fa1042622a841105da27e44c2806505fa147c35c8801229645843f983ef0212128c1f34117925e0dd408b86b9006a44ea08bc14900730bb402d89e9059200e40c280d2807303e4080811700720a942734441803a3aa221fc01d1d65105e0118fce881f105c1fa840e882f103c0f483ab13460bb414685e9057a131c93384151869103e1ba840f082e10a60149132882f105c210c02720ed105e03882ed077617c41be928100a5103e20783838d720e0a207c3970d720bb40118fd108170b2416541418282102a1cbc6b9072d102e176818312d6299457b43c58046009c7cb43b5804600a47df40b7a56e02da1d9c5e1252a22cc4a4437583721ae41ba430b8616457a1d5c01d004e39fa1cbc02720fd0e4e0149138871700a43ab4383805244ea1bcc51924cd0dd600e8eb486cb00a48984361803a3ab21afc35f06c200a48a64361806a0d7e898835f129a0734899435f9f7e008c897435da3261ae48c743518d723d4a19fcd9310b1084634c8210865b08d47a5432798f6256214cc83d0c7d08f611e82988643093489b43198ec648aa189c51906130e2c2584307886a48ec51e42e185aa167216ec01f2151064e1908898828b0af40c9814485b7004c2094269857e09a2167c2e305d207cc01f82a386be21ba147c62900b904460fd811083330d440cc4249897a0c9a092c1250b7d08fe10a837883230a8c0c841198bbe04620f9d28103e5082e170899e83cf15441e241e588820d920e8c3bf0769073e1df92568303187c500402b834e00aa034c61f00d10176966805d070636f20b3c0191d6d)) (q (ReplayFast.packedGroup 6 0x482c4d689850636019428f821c81931ae403d91f681470bb4021407b80f6028c0648fa305da06ac7f5813703290326051807b0183009c7fe40a3804601ec00f80a3215a26b42f8831b057e0f747b540a380f60f6a04bc2ed019209b4069407b80f6018c0118097004e017c35c8fbd1f520bb42f882bf128a3e4c25a87ab1e11025e0d583c280f7247400f807b0d7242d44d685f106360afc1ee8f7280f706ac051406380c601ec04b80231fed025e03181c10ced018e03d8097030207fc0a1820503fe03040118159001a0eec0138fa3000e261403141ff842605640118205001a1abc7f5900d046e403c1d081ff03aa3e8a0ffd01101c2138427582511759060604b818100f50706011807a8303008c00e8e5e82b3008c19d89ad004e3e8a04bc21302b201ec0c08023012e07fc1c78205001a1ae47f99017201201a411684551e1210bc18d81c083ff008c35c8ff3202a08dc01381d51f51025e10280c10c56008c00683f9040a1abc04b82510d723fcc7de901720264054784810f0d323e4c0a68a1d048223946288194830301ec011833b135a1ae40138fa882b301ec35c8023003a399a03dc07b124502162f5865480f701ec2f58213010a268c0c040858bd60212052d2810c4a09d419d8227143501ee03d85e9134605644d1801f11e501ee03d80a482f705ec09f91e0814b07fc10891fd23f247bc09f80a48423007c47989ad130a0c6c032824f0a3e087416041ff811a46dc19d89ad02b3007c856408d803e028c19d89ad11e501ee03d821303fd01ee4fe807b240a1ae48fc407b80f61c6404681fe80f7056403d81ff8d7647720c0c01f214102164d186b905b901ee02f810f0d0e021435c910b23fa47ec7b5904b17f626540a687c700f60d3a042c6871ee648249059053030205ec5fd842f08a61f1c4c3878b2226053404289fe82b306ac04dd1bf0d7246da046c08d013605620f6c43703d907f6013906e8373116c0bd41b19fda3fc41878fee835b08cc0b7418d846606320c8c8a10a8623420c3c01d1c9d053e21d8180827f176c30f845904be10341198bfb029e1f04217813f06f626420c0c25f042104d68fc80a5a3fa47ec052817a821310d48f040ff807214d412485be81830e3c38c8158815318b43de85e11372499c61a84c7071a242c38e86fd046208ba02ac5e900a9029644d8ffc81171e941314075803e006472d4055877e0302029c0a522a900e62f581ce801303c400481870362002605480090bd6268c01c91b7004e424a01cc00900762ccc0f1862504fe02a401c914f23f647bc11f81ff23b900e601d8b3303c617ac4d1827f0c4a00e41098027216e43040ff90a080730b2c0fe81b8801302a403a8009239a46dc8e58039238211547ad88590ffe48c4013835b212500e60548009236e18ac02f805b02120154165826b0072064407f808a807302a48db803900a501560838053803a3b2a004c0a900ea014c8fd91fd046e06048f782cb04d605b40d691f90d3208fc8ee834d086617ec386885d026a191c76f84b307d2078c0578ad500a201542e28009068508fe05491ef059609ac0d690ad021e3dac825812d00321d8476f922d02ae01920c0c237250218ac02f805b032a0bb416790ad0302077600c8ede80a7009c029418184d60c32045c05b13d2017c31582cb04d607740c885c5054e076a029c0a900ea05840c08053011642fc86090b721860c3c850408b815201d494089ad0be20c6c19482bf0116347411b801d1ddd014e11f8053218242dc8618f1d03df1154098c33f0259014e1dd9281135a0bb42f8831b06520afc029821f0f7e48c40984181815201d40f7805b00be18ac0b082cb04d6092c0c880ff0301092e4f482ed0072251400a41ef82c2041c11f81d50303060486141d585da06520b0c16d059502a60b080a9030f09cc59940a98152028c0b08b3303c600ec31285eb04fe02a412586b9241247dc61581ff23c905860d880a901464a04054824b0d724824165826b02da05840c381ad11e6006477380af03fa1f3c12880010d5e0ad20d6c9ad0be2294c18d82bf03c606b20c3d1f7241208dc4c2886111e60afc16b80190366414c77387ad02ae1ebc5b691e482c31ae4165826b046e18ac02f805b03ba065417681d7216a03fc0ea40a9815205842f589a30d720d920b0c0a904962ccc0f185eb134600ec312827f18560b2c13981fd05621a3c22986b902c206bc11b831282c30abc0b040a9836202a207fd28103b61f3c05782ce81170bb41648201007e076c1888a6501fe061c04583d4815302a412581ef0d7247648e382fd06cb009c84d42fd930a0d6c03287ad1b260bf21adc2cb04d60c920f7c0a9049618ac08486b923b2475c8e986990c5604248e9805f00b64a04165826b06b613ac84d81910f9e136c05780471d9e07bc5b0435b8072007476743258be219b452940a9815206c630f810925020b2c2ed80030e32260c365886f059205f447e41098bd205b416786548153092c16580a90d7206c40848313804e4322084c2cb02da042401390cb217a431c854830f8866036a157c7ad1b26009c85e873d21510426165816d0212019401390cb217a3c9422482fc8213055c08441b184d626b417685f114a60c6c16482bf03c605840d6c237188a06b2054c2cb02da09ac940824b00be016c35c80a90f9e) (ReplayFast.packedGroup 6 0x4614217815b02df008c7ed412f8bd645e4097916d0bd605768c280231fb60cec1b6412f8bd646142f39195231e3d2c3a183ef17261ebc0968a37014503ee35c919e81b31ae48bc406180c2056c233806704f203641c086ff0d22024c325849a818314b407d40798046007c84240578476070201ac0d50069006e014801b004b00ac06a8318803700ac02b802902de03548a680e92056014c79e807b077e006c0128eab029200c406086df03622b6c8a985db00061c64259807881630ef4097408981aa00ac03d40578056015c04480d5005219f2044c0d50111015e0ce802b016100c60ae8057006102c606a8029228900c602781830a5e033409c80b10061067601583f500360672012c0d500520094839419d81aa00a4755416f882203540e5835e825f17540ce4109862a070a07ec437021101ae16a806b028625f4000802c80d70b5438c8b4b000621c42ef812f06660ca407e814700d6088c19c86f102de33a207eca81062e03f208bc5e30c4a0ee401640d5946e035400d8116838310dc10d41178052045c773411b8b72046a0d6c0291a15051616382068287004c01640d5828606b40de833d1a6e14e464d80d516e2015c0a2419988c606620dec2cd1a7d06b616d82e1146e06b20d8c2630ec6080a0d6c1ad06ae00a41f0801b077e050c7208e71005a49842f182d502be0aec76e831b086a0a8c28c84b1095e12cc0de81b1027a0f2c38c87ed1dc61d7410141bd9dca30a412e896f026a3b8a0d8c5d9060506b601481f0833b189c655419984de1bb404a419385d60ccc15e41518aaa05420c0c00b041224e404f417b885e48aa0b9c72b011905be30f83b90e32000c0a3806b019206f45a5850f09a616cc2a883350ce625ba0afc00104ad051e1d7814682b307143aa871700990476358828b0939035e08e80d68287178c0d4411d823a1512099c7af1b2604ca043c5851756021a09ac3b10e9a098a099c43502630c8c51e411780361ae476f4111805200944ef40ff87820c9a070c1f90221034e39b81988193187c4c840c1806a057a03ac02700e9014e0c280528153113c03140a5830a4552051c0092265010e0d3804280130024031408d8fba04ca03dc06300f60ed47e24085876221a4468407b80c6008c010912e80c7018c0218fc5030a17ac4d183c480c7010c011801f20e60bb44d185eb128a014a021c0630e0e02a4046807b00c60efc02185eb019202944d18f9d1f363e8421280d28087018c03d808d015230f402180a301820384126842501fe021477b40ff826a3e92070c1351f41030609a8f9c8147010c0548063187a023403d85350b7e18ac08b8adf084e12cc77b80c11f39010e031807b0152023461e81310146050c02180ff1f3602165a981170952000a021c0e102b2010c04282ed162e098c7d240ff8c3e4a0456380fe82b33e6c32281b081473e840518fe882873e740518fe4826314d40d581171f3503867f380a31f3d02a605480e1004e018c03d808d1fea0bd47fd40e180c602a4046807b004e038207fc0430676064c16781d9053903867f38ff51ff60294940833b010a2b1c13b87ad1dfe146418540a981c2018c94080c90a6a2b1c4b780fe811b084c054807b02b2050c0318707187a02347cf8fa71f421154098838d1f4904c60988ef682b30674031414380c6009c1fa8074815301ec03180a91fce0fd409f40a98152018a09fc01d1cad04de1108259064904d6322828d135a2d4c08b84a90829045e4d185cb02b22d4a03dc02300f502169408ac7010903fe29a85bf0c5625540ce811715be141c2d385ab06e101ee00f806300f617ac4d180a5211e03fc84e80c9215610940e890b081ff084c03d40c98c4a00e42f589a30a6a16fc4aa80ff022e2b7c28385a70b561cac307837080f70324031807b0e0e30f409a801f026e04d409f89a305da26b45a98a6501f2172c18d84e30286087428c815985f212ba0a1d28105da0df401f864508b204d4074811f0402294c12c82a1081a46ec3448c2e827f423c212813f216104de8de824d1ee104d69408ac700860cec3168085032609dc16787ad162e076428c8d9304c608ac4818243240d03260318707187a007c06491e3011a42ca064c07b08b2018c3838c3d003e032409a8137122a19140bd91de826f005c09b82bd06360de410e413785da0fd47424135a11e02348d340c980860bb4054909c80f701ec031801f019242ac17685f1135a010c15f831b236a0f747b440c98a6a16fc31581ab12aa037425982a5022e3c648478391018308d4217834a810b010c2ce8193067618b40ec813480f7007c0318707187a01ec04291db215602361fa82ed051a2d4c53280f908e6138c08f4085833a469c7b1909d046a075203dc853052e26e48ed406380c601ec04680c9200e03047d182ed026e050c042900e8287115417689ad00860ae418d8feb057e1cfc80681ad032904de064808d1ff9030604680c9018104d6134822a8193008c046807b003e47bc85682ed1346010c2f585e9236e47f409f8134811b050c09b80c9011a018c35c81590bd6268c7d4415982b23fcc7d4901705da26b42f8845506360afc0ca873f046605bc80a415980860bb47d44143804e032209bc08d00f60ada069c1731f49032648e808d804601ec35c80c9011a007c06985eb134642d2069c01f216a))) (q (q (ReplayFast.packedGroup 6 0x3d605e805304fe07a2044c02900560354044801b01e9047e21d8719232d047600e8e3c823745cc07486b922d903c61ae811b01e245da08dc103017244c2081d183146e040a05cd1830172009c84340b98e0e048c20180e9206e0f040118f4900ce05341ff916b046a02e40ca812d2322225c3b0877500061c6403984b3097e10bc922838901920afc355813c8207007475e40b9846e069c318821501721c1c091840302c63d24319844b04a203e60a68a1681e3460c1fa87a281bb061489740cf88aa300a063c33d16c5030620082e907522b1401f40bb88020bb42f8820f057902ce16a81fb18d20c0430c407580c6178c16a81030be201d2054d26101c20ba416f40998bbe06a40354087802230aa033c01701323f6a024c2ed24c1005e044804900c6005c7eb8e5500ce0fd438a40678092018c0448fd7002e01ec0438fd910a616fc7e98efb096608d40338fdf08760d2a033c8530a6a18ac044863100ce0c22043c04900c602240548fdf1146021a054c0890092018c0748f8d0e0e3eb403d82630ec648b405d40878092018c0448fd7004e3e640c9814900f6187c0018719247a12cc0438fdd15b617b41f7808d8d960afc0c6820c810f1044024806301120efc0858881171a02ea024c0890092005c51b8e548093178c01c80490c56057c29a82b3058a02342df89550a0e037405481f903ee075c04384df023d021e043828501f102a636281c6811b01242f1807503f249dc081815f04aa033c2df4049946e01242f1803900ea049416d808d0152187c1d280030e320f3418481e712961b4c0c58704815302a47fa8eff1ff64004094843510c608e414c40a9803a398472c8e351cba399473184350472086a046c5e3009201d416d81250072044c2f481fb18d20a24173886504b20a1c1cc83490236070c30a87c70d7e04a469b801d1ca2396471a8e5d1c9a06c4731404985b6031c2f1862d011a01d402481bb0166096c01c8409023a02a412382d901e2030208ec40900ea02cc08e840307110306316825b018e06ec06084e5027e12bc1cd8309023a0e8a09fc0c7018218b412d81bb036a079c001811d88960472060c0c1096101262d484c109c6143402441299b261ebc8008ff519c23fea092c13f1fcd046e08d801d20020ec477f411b9cc60ec471a407580ea061c7cf410185b6018a068cc7503520464068403da50231d40fa8401051a17c44d6893705da294c01e820f0201042634c823908762172081c1f913dd02a60dd80a9020500ee01d8062820706ec0818171048a05d2082c06122d1040e13a8170820303e40808cf101e30c440844017803a005a073c01124ad035e4a6825b00c50346200800f05a6035a062c1a700862534004400581a2004400240bb9e8e008c77d40b780da3afa054c32b144d023605b80a9001607e40dd9277164a089401f81db05de219404640b78152082a046c6c104aa046c3b74081832626b42f8835303e9019e1e083bd0b7e057c4a689550a6a141c03385c5011a042c0408a4903361184073871f0e061c2433c86570ede0d5428182a900a2008c72a408d929a0232033c067011b008c7ef4067839e049429a83770e5625ba026c0f100c500460268029009a00ac008804d01aa19f2026c0110bd603ec2f5801100460264003804d0bd60044083801d00d901362f58011009a067407d404d8bd6004407d85eb0022019c02685eb011a0044003865d016e031408280270176422a062c51f2346043c81e883b1ea5013602680c4811b013404680c58bd6073400840bf8b9617144de408d817e004400385eb05e2000c2678719099a02340b9896f0a62019a05fc04d0022001c2f585cb08221ae47a982f10006133c38c84cd017e40f4046819f00ca0c6c19d851f24a245cc3c487c5050502fe1788003099e1c64266808d02e614cc4b740b78d72004204cc6b91fc501b635c8ec6802f005c7eb4011817e0044051804d8286001a008c5eb017e179c8c2800702ba45b40ad85cd230a008c7ed804d002202da026d1850b8a40e409490e91e9608d40a68743001a05bc15f82bb05720c6c1728dd7043e0ecc0f187c709661d843ba80c500da040c04c804c82df08d40d987ab0f5a12cc3b0817b07bd05762f580bf02b9056e0139088817f035405f412f81aa00ac8a54007800e00a406a812f0056453a097c0070d7200a406a802b22ad018606a802b227d001e00385eb0312001c0e080610bd605bc35c812f0bce17ac8cf815b085e007476389e900163d4c053913b038b1ebc096416f800e17ac03381c100c2001c2f5865d02de146428f86b9094a0414430833d10e20afc5b1913b114a468a0b7c1c1000e179c2f586b9233e0fbc0b741c1800e17ac07d4061800e17ac03080fb8d724632030c0fb000e17ac03086b922e5018600385eb00c2067635c812f80463f8a07dc0070bd60624003812f01f61ae42f5865d22e60a3c08240fb8bce17ac07d83ef0a3e1ae40b7c3071ea504be00385eb00cf1ae48c94007825e17ac003917880c301841b640078bd646140b780070bd606ac8b691850bce46540ad842f014e1fc458b82bb057e0b54051832d0365001e2f581ab22da46142f391950b9a172c18d819d014e1fb43c3921d00463f6c233806700b6001c28c87430276002c7a590390146494411a90e9043209641db419d8bd6) (ReplayFast.packedGroup 6 0xf405f880701161f9201ec9ad0652064c200803d010200fc61e826b14a503260018077030d031e0118161002d02fe0c28097225502d603b8a3700923ada030c07700c1025604a85f105da05040c18a4f06fa059204ac33124fd00ce3a980aa800701f400185df0c3e1c6416a8033002a498415d8309146a0ccc11180f4806714d44aa8997017d000e0018033079a014a019c07b129a0052001c0030065011e03b811a806702540198403019a0e242d580bf002900ce023802b012a00cc03b9167046a031c87191750c3e0efc1e6922108061c640669033071205342d580ad01e202d42f685190d560324217815a812b011c0159175004e420a019c0950056011c0198f44812b00cc0238077031100ce001803300ee006c79d40338006011c79c4003808e00ac0018403097e00cc2d580bf012a03c205fc003097e1c641df92210a6a0ddc05f8308812b104400a800309661c641df92210bda0c243558114808f4a040318113085617142f582cb074e011c04a8aed040205f2023c94d008e0aac93d85ad15650256063928100c60b2c1358a5301ca10ac2f5894d012a2b7c36b857d08d6123417b80c881df01dc09f40e9a422228477940e1a3e647c408491f4817b09ac13d803e815b1044046c169004325340784015804203a40a4801501aa178c0249261146e0b5407882eb057605cc04680ad07ae04f40f0855906b21bdc09c803f0e0e0b5493085e3027a035403b82610e3212c407b8199002e008c8b490351e8e46240d890e4815b10c4272894a811b035403e8049146e0634018401580420524074807d00ee0efc04b801503120234078916720661b7c3838adb00ca02b48be823705023d14128844b18f603e2056c5db00061c6425986cb134e3d12046c07d0042025c00a807700560622018c077234e006c8ba401580ee008404b8015017a00c400d8151225d00c603b8104802b00a400a807701d2008404b8149077e03c489590310dbe1c1c8b78adb00ca0fbc046917104c61d8c9168f42802b03a4010809702920efc00d80f1002a0194018810b15b602b41268f4d07de02362ed819300061c64259808c815b006c04b807d077e00c408585db2052236479c814b0466064c38c820d0d9500c600d8181205244dc0d88f38802b01f40118017192200c400a40218e0e008201cc0ad01aa01dc01c9081146e059a056c5eb00c609fc28a8b2300420efc95b807d01d20ba411e8ad50029008601080ad01de038459940ef815a044451b80ee831b007475c4111815a03540889085003228dc75d4111815a00e62f18038804302b42f18039004102b60568063004300840888066831701dc8b48027210102b61df86df01590626896801b2279060600d824d084a3d3a072c431031d02b6074806500fa01dc14080ad03a217ac59982510896078c072818103121a4c8248f6923e6053421d8a168313062403b80271e3642e484890bb087a1e4a0c4c361229906060c081890316009c815915303623cf20c5d0191e2206c483d418980ee07f489f418180ee06040c48263162e06bc67a8693004e3c520c4c0772376061e0139096830309342128f6f024f009c79040e580ee03948f091a723b645140938f6281cb0394013909e81cb009c838908d214a049c78b40ad80fa02b403b80bd01ca05d603b912f22d245d40a8c24d1e8d039603b801b020902b6056807700520e2c0139081210609347894077809a0176015804d01aa0ffc03d404d809a00b4000805d009a06ec20080e5007e09c41978505036e08a2037cf6f073a3dc2026c04d00bb05d4035807d02ea01bc311805d21ca45d40d580f11e8e10d40749035077e04c43b1922b067608cc50a822a80df05d48ba81ab01e23d1c21a80e9206a0ffc03391890896098c3b1862d00ba439461e922d029a44bc03780e500ee05444f8417b904610620bac02307fe019a0b9c4bf0d9e142c25641719e8e10ec8c44131886a20243f8813082d3008c03340d7886a1ebc6c9829b172501a6043806880f318ac06b4021804201e2064c5db019103ae932894501d603a4004415d841217642f3860b0c2e1aa40c0415b99f2106a0a3ca3700d904fe03e9166825301f48ba412581aa04060158184802300442f640dd8a3e080c21b883680d703ec8c240078782127c0358007244101ae063888b000612cc1a8806b01e2147c572406b8356000c259861f00d6037435c9173025a008c3d7880f00ce0f2c3cf805b085e1e74253406b8bb606a424f806a81cf002c4f4408780fa021a034c5dd0c3e1d2403485ff0191031e0738b790bb6187c38388612592182402f833d018e1c64382838701ea068415680c9028e000a07ac6590ca6124c46440e78e0e2184964861f0bba0eec07382d081df06b40138bf2817b03c400d91b4815b00a407840918bd2077a03ec08907ea01f4080807d088e005a03ec94d071a131c69b89b90bc202f4209801324ce12b420180650a3214b404881a3072a01f404983fd02d2242c07b81250e3a1bf437c80f11a8208bc07a812903d102462f0841324ce14644a684c71a6e004c0328403071a26e405e83d9015a03bc049812501e2024407ad1891e8e40d441d912e8123178420980131372253426383d908060e34056926701de024c69b8125095a024407b80f507fe04a600e8eb708463b0a092c26b0595)) (q (ReplayFast.packedGroup 6 0xc401c802f000600648ef91e11ec608e44a6870723b6440407e8b97107a03ac3b08203208900660188039005e010400c894d006200e4017800323e647c40708239087612cc5cb84af107e2c5c3a680eb04c20a44029401982661f1c41e824d00061c1c0279153008e00f477180192161013e3838435049a08e413187db172e1d8c18d9151221a080c665904c8083000c7b7894d0e0e3da42128f3d008e00f472080191e3100c601c801b005e000c01891872316462434c8f4702e2053c11c863f002e20f40998020807300bc03b8105005e01dc7ab80bf00ee00bc8df80032376469c21d844b08060b2c075870725020eb481f816321ea2b1c56d814d14d21b54535403388662142017c07d005e01040278062805f01f40208039006600bc02a8185018a01c40018057004e429202bc0271e2e427c02b90a280e30bb415e831b0be20afc04a80030e7e01e47b240558082013e0238049005e1e02023c401000601dc00581f9150e02ec08c815905a62b8a020c077008201c401780d500fa28dc0c64041807200cc0178003008201f48bd917d037200dc7a280570041010600d8032807301f40178033000647ac00e8ed9003645fc04b8027214d00ce03e8077006601c4017807701aa459c0248027211900ce019802f0072069c031807700fa46c403b8003235e25348d480571ea900e601580ee806701dc017807d235900be01c8033005e01dc0148f4d0e0e0104038803d146e3c7c00c8e44808301dc7ae8425018a3dda01cc033005e010400e8023004e005c023894d00360fbc001804f007203c407f80ce809f0f0478d8305019d00e604b82ed0072498471d404780363d4472480971e45010e0af802c808301dc7b08081061e3d6201cc2ed084500de0218066806700bc001803301aa3d3c0018049024d00ce0178033030a031401480031e9d00ce001802f00ee3d7c0c28003005e00dc0208f81006600e2020c0031ef100e60018f8480670fbc01982ed057a0c6c01c87ad0f8e04da01cc7f70f5e209c5f640378036000c07891a1233a03fc06d40338782000c06d8027060900be001807700660014017803700c606144a68065012a00e4906824d23a100e600283c1000601dc01c91d50956036c8e24039800a000c12680b4806f00bc002803300061c1c01e845c805f00140198707000601dc87d801b21d9001621d800509660f2c3f68771005e00e42088a3d01c6085c28c8015006601dc01b4039806602043838122806f3fc40139099009e43f2002c033000a12bc28c8307006d0016002870d07de0fc4017843b00ee12bc01c8641046608ec07980411d9a450c06a927722dd010637c8077077e174402a85e700e2035404f8eb6807312bc28c8033107a364c51e8037095d00160028d93006612bc28c8a3d006f34dc29a8122800b01dc3d680050cba00dc15f842d09ae01c201bc27d0da1001601783ef07e20fa40198077095e14e474a90f921fa05740588004805f10ec0198239007200bc0398761107a23442a487c707621f6c1b48347155d00be01c843b0066127c0178191010a234441e883f0ec21ebc3a68c63078e1f6c14983eb068a0da401180ab00821d92017c54b047210ec01b80ed096e21d400e8753005e0f1c1bf87ed00461d7423f8c62805f03b443a865b0ea621b440e879b0876007411c83eb07de034c017808318c61d843ad87c7107a1ffc011802707c60f943ed863f10b20da4132852502f219842bc402f847200bc3df8023107211fc31f402f805e0ec201cc23908760f2c42e87ed0eba20bc631807311a20a7c24380ed10ea1d4c011801d015500ce01c808b047210ec00e8047079621743f6875d105e318c03988d1053e121c0768023006621d2023c039008e022c00e843b0472127c25984af095a146426a807f06d60dbc1e3837f052a1fac3f687f30eba20bc1f38c6311a2008c23e80ab0a8e03b203fc01d087608e41f683eb07de02b441f885b11a218fc31e854901721d7c3b087730f121f1c1d887db052a0c7c18e89110e26053443688730e9604ac0cb8023004e1e6c947877d00fe031c37282ff02fe030a063c2f30dd6030a05cd22b02a601ca056c2390ec61d34631922b00e60ec414981550972008c0f5881a814f25340af85bf005a12cc1a5807a8117022c0018039003600740568ec301e228dc190408b811600e405f80a7017102fe4a6815f005a018a05cc08b000602d601390ba814f0934001801d004e3a2c51b907a811700e4090807985da268c2f5803d030a08d40ca4047808e1f1c03c80030046005c099894d241d011e03c8047011600e40908003014e08d401e9162814f2c8410f4079808e022c01c80970072007421d80470116000c05a87c70f5e04cc05380e900f23baa05acb210fb5025e03b89a305da02ec2f5842300e1022e02380390242000c01390c90046005c4a690bd049a06c483f80d12049011e01c80030036011c078824d234644ec11c81b104c640f43a68bb71995011e01c801b015900e60148039031601dc01c8029008e40c400e814d000645c405a80bf0f9a21ac3b184b3026216fc05c40398782000c03b80c70072474404091c5095603240bd8455012e475201cc039010325340118016807310ec06380770102022c013909502f600e40b5408b804e4242040c0c70052048403b85f1057e) (ReplayFast.packedGroup 6 0x112001c001800100ea008c00540018012000c93082d5080200040fd810c80030bb40028a37001a0e142f181c30392074c0fa8001037a063c3e785ab157900360028a370bc6070c0e481d30002123a002c401000a0ba41114005800a0d8c2f1813c800b001403b8401017a1c5c64a8253151e17140e38001011e024c2c58a828007002400180d50d72002c51b801d1d8d000e51b800301aa3afc00e800a8013022400180a300120732003c00b0046007400380368017000c012800300160024035400b801e1ae4006887100163dca006c0030131002e007800d0016035400880f121ca46242f181a901ba40d2008c00f0d72003400591f72412444c07580dd20a5003e00180d5230a012451b81dd2159003600180770135002e00180d500d60b5415d802d000249840a185e3015202cc09e86fd0c560f3a003c003001e0034005800901f6000c00985ef001600240088007001e03c4006804d002a1ae48b9913b1ea6005c8c08157021e2fac032903d01ba468a00bc1c500950056001800f00160024036800c801700340078147001a005400582c2802b002c00a802e8027005c51b8012802f000c006800f001203ec0018013000e003c00480f1001a005c0ab80650d72000c0268009233e45cc89d8dcd1b923d4c30d842f03ca006200bc003000e003c00480f1009a00548b9913b1b9a37247a9918101ae006200ac6b90019004e001800d001e004c004806c80270034007806d001a10040098ee118d231d405e40138d723bcc14482ed004e3a3a006c003001e001c0068ebf1dbe000c00480490d790036001804d001a002c078916d230a3d2c8bc8a37002a028a005c003001204640058012801b050c00181570012028c03280f1230a000c7a5804d22da08d40068157010e178406f9199207211540b78027057e422415d83370326052418d803f03da375c90b80af232e078c217806900a1004e0a281f9002e02ec59286c1017a03040ed400f8006035400d800f00ba00ac8a0400f8d72072c0098059001d004e14b81cb001f00a401d4007801e004c01080350006001c8cd801f1de1001e2f7805b077a001c2ec80e71d8e17a4162400780060134004913b1b9a37248c68f5322e63b1c09d8019207a1ebc25a83cb0876001c8d140218026003c01a86b9000600c40108ebe8063000c02683c10bde016c1de89e90276002c00480a31b7645b46db8f4b207208d400c876100be1b7c315819521d2053491587cd023e465c437897c803f0d9c0044013806a000c00f8013020e27a4005800901b1004e001801f001e004c75c8021801217a42ec82c48027000c01080030025007e001801f00623b6c76380138012004c4f440318006041c4f491810016002200fc01b003e041c0d591b2803f06ac767400f800600c400f800f006600d40104033806a3b1a018c003003e003c208803106be004408381ab006600e401e919b0036473a01ec003003e003c208803106be041c02d83bd027600cc0d58011007200ec1f78029207a3d4c8b984b5038a0f2201dd18d003646fa01cc03500060ef435c918522da3d2c09687af0f26465c45a81a4806700cc00180390036036201cc00303560272019c12f230100c6073800301aa02da010c6b91d7d003e001805b039600244f4804d001e01140058021006239d476f8e431da60fbc00280a91d3a0dcc77740318006002400582c30006002435c802f804e0124747402180063b3c35c8eca803f007c0d5800323a61ae48e4401f8006006c01080030012007c4f44021a33e1ae48ca401f8016028200cc7c70f5a34f4133828301960bec1a083690f91005e0018bcb0011005606b812c800b000c4388008800700140148002800b001403b80170209001600d8003802e000c0948017004205a2001c0170042019c0118003002e462400c807722d208dc002801f00290066010807b01aa005c00c804301e1008601080290042018400d8021802e008400cc0050822005200bc005002e00ec00a4017800a17ac08b4005802e001415e82b901220064092807d006600bc00c812501e2001415c82d500fa06140018423030245f2017c08100310016002802f02020062017c031082200bc0468018806300bc01c80f1000a006403e8185000600cc0c0803122fa07bc7a2403980520062002c07d005e010c06a80190206000c16a8a37006200cc15d8455063600148be81ed1e89001600c8003003a04740028ec28067000c03b917122ce00147a140318032000c8d0917f000a3d42017c017005e018c0b681f305d20b8c00b802f00c605b452640198032005c017816100c500be0df8016803301dc08280190036462a00cc019003601f400191891e8e45d411c801f82e2029a00cc0190a32000c03e84af0966006c8c480f11e8e45d463d8239026a2e04331885c8033006c03e8003231203c47a38599063632640ba401780fa00c401c802f0006006400b801f23be47848f18f63047205dc05f91da803f00c401c802f0032005c001801f1ee201bc7b7825f017e00cc7b4401f806200bc00c801700c60104383803d003e42ca020c0310032018c01780170072000c0208707007a007c858404184be053c09a80bf23e100660188039005e00648f18f710006481c4a6870723ea444412681b1014a414401e80d08033))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31206 : (runProg 6 (evenMask 217) (s31206,get4 s31206 0) p31206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h70 h73 h89 h99 h122 h123 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s31206 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R Z7140 u99 99),(R u65 Z20 65)⟩,⟨Z1023,Z5072,(R Z7782 u99 99),Z1023⟩,⟨Z1860,Z5679,Z1860,Z1860⟩,⟨Z2661,(R Z6572 u99 99),Z2661,Z2661⟩⟩,⟨⟨Z310,Z3884,Z7320,Z310⟩,⟨Z1195,Z5183,Z1195,Z1195⟩,⟨(R u48 Z2045 48),Z5839,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2829,Z6766,Z2829,Z2829⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4774,(R Z7444 u99 99),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1430 32),Z5294,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),(R (R Z6094 u70 70) u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u125 Z3151 125),(R Z6893 u70 70),(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨Z749,Z4919,(R Z7595 u123 123),Z749⟩,⟨(R u96 Z1602 96),Z5453,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2431 112),Z6332,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3437,(R Z7022 u70 70),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3738,Z7180,(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5103,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1901,Z5713,Z1901,Z1901⟩,⟨(R u113 Z2713 113),Z6632,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z359,Z4224,Z7355,Z359⟩,⟨(R u96 Z1229 96),Z5204,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,Z5887,Z2084,Z2084⟩,⟨Z2866,Z6788,Z2866,Z2866⟩⟩,⟨⟨Z618,Z4797,Z7474,Z618⟩,⟨(R (R Z1489 u25 25) u61 61),Z5334,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R Z2318 u61 61),Z6140,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3211,(R Z6927 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4956,Z7623,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z5482,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2468 48),Z6384,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3465,Z7060,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z182,Z3818,Z7231,Z182⟩,⟨Z1122,Z5136,Z1122,Z1122⟩,⟨Z1956,Z5770,Z1956,Z1956⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6722 u70 70) u99 99),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z478,Z4620,Z7378,Z478⟩,⟨Z1321,Z5234,Z1321,Z1321⟩,⟨Z2166,Z5998,Z2166,Z2166⟩,⟨(R u122 Z2989 122),Z6812,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨(R Z665 u73 73),Z4842,Z7505,(R Z665 u73 73)⟩,⟨(R u32 Z1520 32),Z5376,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),Z6196,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6954 u70 70),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z930 u81 81),Z5014,Z7660,(R Z930 u81 81)⟩,⟨Z1712,Z5537,Z1712,Z1712⟩,⟨(R u112 Z2485 112),Z6428,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3519,Z7083,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3861,Z7297,(R u65 Z239 65)⟩,⟨Z1165,Z5153,Z1165,Z1165⟩,⟨Z2006,Z5811,Z2006,Z2006⟩,⟨Z2796,Z6742,Z2796,Z2796⟩⟩,⟨⟨Z512,Z4751,Z7411,Z512⟩,⟨Z1385,Z5264,Z1385,Z1385⟩,⟨Z2209,(R Z6046 u70 70),Z2209,Z2209⟩,⟨(R u57 Z3012 57),(R Z6850 u99 99),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z718 u70 70),Z4885,(R Z7555 u123 123),(R Z718 u70 70)⟩,⟨(R u96 Z1559 96),Z5404,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2390 112),Z6268,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3378,(R Z6978 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5056,(R Z7736 u99 99),(R (R Z988 u67 67) u81 81)⟩,⟨Z1770,Z5575,Z1770,Z1770⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6472,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3617,Z7103,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3670,(R Z7150 u123 123),(R u65 Z63 65)⟩,⟨Z1031,Z5081,(R (R Z7789 u99 99) u123 123),Z1031⟩,⟨(R Z1867 u99 99),Z5685,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2670,(R Z6580 u99 99),Z2670,Z2670⟩⟩,⟨⟨Z329,Z3984,Z7325,Z329⟩,⟨Z1199,Z5188,Z1199,Z1199⟩,⟨(R u112 Z2058 112),Z5848,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2833,Z6773,Z2833,Z2833⟩⟩,⟨⟨Z580,Z4779,(R Z7453 u99 99),Z580⟩,⟨(R u96 Z1444 96),Z5304,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),Z6110,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u125 (R Z3156 u121 121) 125),(R (R Z6899 u70 70) u123 123),(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨Z770,Z4927,(R Z7600 u99 99),Z770⟩,⟨(R u96 Z1607 96),Z5464,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2435 112),Z6350,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3446,(R (R Z7032 u70 70) u123 123),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3758,Z7202,(R u3 (R u1 Z104 1) 3)⟩,⟨(R Z1089 u81 81),Z5107,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1920,Z5745,Z1920,Z1920⟩,⟨(R u113 Z2720 113),Z6656,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z377,Z4300,(R Z7360 u123 123),Z377⟩,⟨(R u96 Z1238 96),Z5213,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2110,(R Z5954 u70 70),Z2110,Z2110⟩,⟨Z2873,Z6796,Z2873,Z2873⟩⟩,⟨⟨Z634,Z4803,(R Z7484 u123 123),Z634⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5339,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨Z2328,Z6148,Z2328,Z2328⟩,⟨Z3236,(R Z6934 u70 70),Z3236,Z3236⟩⟩,⟨⟨Z894,Z4967,Z7644,Z894⟩,⟨(R u96 Z1650 96),Z5488,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2473 112),Z6404,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3491,(R Z7066 u123 123),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z186,Z3825,(R Z7257 u99 99),Z186⟩,⟨Z1134,Z5140,Z1134,Z1134⟩,⟨(R Z1972 u70 70),Z5777,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2772,(R Z6727 u70 70),Z2772,Z2772⟩⟩,⟨⟨Z497,Z4720,(R Z7390 u123 123),Z497⟩,⟨(R u89 Z1336 89),Z5248,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2171,Z6006,Z2171,Z2171⟩,⟨(R u122 (R Z2993 u121 121) 122),(R Z6820 u99 99),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨(R Z670 u73 73),Z4854,Z7525,(R Z670 u73 73)⟩,⟨(R u32 Z1531 32),Z5386,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2360 48),Z6212,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3324,(R Z6963 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R Z934 u81 81),Z5028,Z7667,(R Z934 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5549,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2509 113),(R Z6441 u123 123),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3525,Z7088,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z263,Z3866,Z7302,Z263⟩,⟨Z1178,Z5162,Z1178,Z1178⟩,⟨Z2023,Z5816,Z2023,Z2023⟩,⟨(R (R Z2809 u51 51) u53 53),Z6748,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u3 Z520 3),Z4757,Z7416,(R u3 Z520 3)⟩,⟨(R u89 Z1397 89),Z5269,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2238 u123 123),(R Z6056 u70 70),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3075 u58 58),Z6858,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R Z723 u70 70),Z4899,(R Z7569 u99 99),(R Z723 u70 70)⟩,⟨(R u32 Z1574 32),Z5413,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2404 48),(R Z6288 u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3394,(R (R Z7001 u70 70) u99 99),Z3394,Z3394⟩⟩,⟨⟨Z999,Z5060,(R Z7757 u123 123),Z999⟩,⟨Z1818,Z5583,Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6480,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3632,Z7110,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3707,(R Z7156 u123 123),(R u65 Z70 65)⟩,⟨Z1040,Z5087,(R Z7835 u123 123),Z1040⟩,⟨Z1871,Z5692,Z1871,Z1871⟩,⟨Z2674,(R (R Z6594 u99 99) u123 123),Z2674,Z2674⟩⟩,⟨⟨(R Z348 u67 67),Z4084,Z7335,(R Z348 u67 67)⟩,⟨(R u32 Z1206 32),Z5194,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2067 112),Z5859,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2837,Z6779,Z2837,Z2837⟩⟩,⟨⟨Z591,Z4785,(R Z7457 u99 99),Z591⟩,⟨(R u96 Z1451 96),Z5309,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),Z6120,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3180 u58 58) u61 61),(R Z6918 u70 70),(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨Z774,Z4933,Z7607,Z774⟩,⟨(R u32 Z1630 32),Z5471,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2457 48),Z6362,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3452,Z7049,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3762,Z7215,Z158⟩,⟨(R Z1094 u81 81),Z5111,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1927,Z5758,Z1927,Z1927⟩,⟨Z2734,(R Z6684 u123 123),Z2734,Z2734⟩⟩,⟨⟨Z386,Z4500,(R Z7365 u99 99),Z386⟩,⟨(R u96 Z1245 96),Z5221,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5970,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2888,Z6800,Z2888,Z2888⟩⟩,⟨⟨Z647,Z4808,Z7493,Z647⟩,⟨(R u89 Z1504 89),Z5359,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u125 Z2335 125),(R Z6162 u123 123),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨(R Z3262 u123 123),(R Z6939 u70 70),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4992,Z7648,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5503,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2477 112),(R Z6416 u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3498,Z7072,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3829,(R Z7261 u99 99),(R Z190 u67 67)⟩,⟨(R Z1144 u70 70),Z5145,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z1976 u70 70),Z5785,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2781,Z6733,Z2781,Z2781⟩⟩,⟨⟨Z502,Z4736,Z7401,Z502⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5254,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u122 Z2182 122),(R Z6024 u123 123),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z6839 u99 99),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z678,Z4864,(R Z7533 u99 99),Z678⟩,⟨(R u32 Z1535 32),Z5393,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2375 112),Z6238,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3333,(R Z6967 u70 70),Z3333,Z3333⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5038,Z7673,(R (R Z958 u17 17) u51 51)⟩,⟨Z1751,Z5562,Z1751,Z1751⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6454,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3572,(R Z7093 u123 123),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3875,Z7310,(R (R Z270 u2 2) u5 5)⟩,⟨Z1185,Z5168,Z1185,Z1185⟩,⟨Z2027,Z5825,Z2027,Z2027⟩,⟨Z2817,(R Z6755 u99 99),Z2817,Z2817⟩⟩,⟨⟨Z544,Z4762,(R Z7421 u123 123),Z544⟩,⟨(R Z1411 u123 123),Z5277,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2242,(R (R Z6068 u70 70) u99 99),Z2242,Z2242⟩,⟨(R u122 Z3093 122),(R Z6867 u123 123),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z737,Z4909,Z7573,Z737⟩,⟨(R u32 Z1578 32),Z5419,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2408 48),Z6302,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3412,(R (R Z7005 u70 70) u99 99),Z3412,Z3412⟩⟩,⟨⟨Z1014,Z5064,(R Z7770 u99 99),Z1014⟩,⟨Z1822,Z5624,Z1822,Z1822⟩,⟨Z2645,Z6540,Z2645,Z2645⟩,⟨Z3641,Z7114,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3713,Z7174,(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5096,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5703,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2679,Z6608,Z2679,Z2679⟩⟩,⟨⟨Z353,Z4172,Z7339,Z353⟩,⟨(R u32 Z1216 32),Z5200,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2074 112),Z5865,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2841,(R Z6784 u99 99),Z2841,Z2841⟩⟩,⟨⟨Z612,Z4792,(R Z7466 u123 123),Z612⟩,⟨(R u96 Z1458 96),Z5328,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2295,Z6132,Z2295,Z2295⟩,⟨(R u125 (R u122 Z3189 122) 125),(R (R Z6923 u70 70) u99 99),(R u125 (R u122 Z3189 122) 125),(R u125 (R u122 Z3189 122) 125)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4946,Z7614,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1640 32),Z5476,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2462 48),Z6370,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3458,Z7055,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z178,Z3810,Z7220,Z178⟩,⟨Z1105,Z5131,Z1105,Z1105⟩,⟨Z1937,Z5765,Z1937,Z1937⟩,⟨Z2754,(R Z6716 u70 70),Z2754,Z2754⟩⟩,⟨⟨Z459,Z4568,Z7371,Z459⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5228,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2159 u58 58),Z5978,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 (R u49 Z2907 49) 57),Z6808,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z658,Z4818,Z7497,Z658⟩,⟨(R u89 Z1509 89),Z5366,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u125 Z2340 125),Z6182,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6946 u70 70),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z922,Z5001,(R Z7654 u99 99),Z922⟩,⟨(R u96 Z1658 96),Z5525,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2481 112),Z6422,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3510,Z7077,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3854,Z7274,(R u65 Z232 65)⟩,⟨Z1148,Z5149,Z1148,Z1148⟩,⟨Z1993,Z5794,Z1993,Z1993⟩,⟨Z2785,Z6738,Z2785,Z2785⟩⟩,⟨⟨(R Z507 u73 73),Z4744,Z7405,(R Z507 u73 73)⟩,⟨Z1347,Z5260,Z1347,Z1347⟩,⟨Z2203,(R Z6038 u70 70),Z2203,Z2203⟩,⟨Z3005,Z6844,Z3005,Z3005⟩⟩,⟨⟨Z694,Z4875,Z7539,Z694⟩,⟨(R u96 Z1549 96),Z5397,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2386 112),(R Z6258 u99 99),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3341,(R Z6974 u70 70),Z3341,Z3341⟩⟩,⟨⟨Z980,Z5046,(R Z7683 u123 123),Z980⟩,⟨Z1759,Z5568,Z1759,Z1759⟩,⟨(R u113 Z2552 113),Z6462,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3613,Z7099,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z3879,Z7314,(R u3 Z306 3)⟩,⟨Z1190,Z5177,Z1190,Z1190⟩,⟨(R u48 Z2035 48),Z5833,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2821,Z6760,Z2821,Z2821⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4767,Z7428,(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1420 32),Z5288,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2249 48),(R Z6080 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u125 Z3139 125),(R Z6887 u70 70),(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩,⟨⟨Z745,Z4914,Z7590,Z745⟩,⟨(R u32 Z1582 32),Z5427,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2427,Z6318,Z2427,Z2427⟩,⟨Z3432,(R Z7011 u70 70),Z3432,Z3432⟩⟩,⟨⟨Z1018,Z5068,(R Z7776 u99 99),Z1018⟩,⟨Z1843,Z5668,Z1843,Z1843⟩,⟨(R (R Z2649 u50 50) u51 51),Z6552,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3656,(R Z7135 u123 123),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R Z7141 u99 99),(R u65 Z23 65)⟩,⟨Z1024,Z5076,(R Z7783 u99 99),Z1024⟩,⟨Z1863,Z5681,Z1863,Z1863⟩,⟨Z2662,(R Z6574 u99 99),Z2662,Z2662⟩⟩,⟨⟨(R u3 Z317 3),Z3885,Z7322,(R u3 Z317 3)⟩,⟨Z1196,Z5184,Z1196,Z1196⟩,⟨(R u48 Z2047 48),Z5841,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2830,Z6769,Z2830,Z2830⟩⟩,⟨⟨Z565,Z4775,Z7445,Z565⟩,⟨(R u32 Z1431 32),Z5298,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),(R (R Z6096 u70 70) u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u125 (R Z3152 u121 121) 125),(R Z6894 u70 70),(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨Z761,Z4921,(R Z7597 u99 99),Z761⟩,⟨(R u96 Z1603 96),Z5454,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2432 112),Z6334,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3439,(R (R Z7025 u70 70) u123 123),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3741,Z7181,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1070,Z5104,Z1070,Z1070⟩,⟨Z1906,Z5733,Z1906,Z1906⟩,⟨(R u113 Z2714 113),Z6636,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z360,Z4236,Z7356,Z360⟩,⟨(R u96 Z1232 96),Z5206,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u57 Z2086 57),Z5895,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2867,(R Z6791 u123 123),Z2867,Z2867⟩⟩,⟨⟨Z621,Z4799,(R Z7477 u123 123),Z621⟩,⟨(R Z1490 u61 61),Z5336,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R Z2319 u61 61),Z6142,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3229,(R Z6928 u70 70),Z3229,Z3229⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4957,(R Z7625 u123 123),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z5484,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2469 48),Z6388,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3467,Z7061,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z183,Z3820,(R Z7236 u123 123),Z183⟩,⟨Z1125,Z5137,Z1125,Z1125⟩,⟨Z1958,Z5772,Z1958,Z1958⟩,⟨Z2764,(R Z6724 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4624,Z7379,(R (R Z480 u2 2) u9 9)⟩,⟨Z1324,Z5236,Z1324,Z1324⟩,⟨Z2167,Z6000,Z2167,Z2167⟩,⟨(R u122 Z2990 122),Z6813,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨(R Z666 u73 73),Z4847,Z7506,(R Z666 u73 73)⟩,⟨(R u32 Z1521 32),Z5378,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),(R Z6198 u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6959 u70 70),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z931 u81 81),Z5015,Z7661,(R Z931 u81 81)⟩,⟨Z1723,Z5543,Z1723,Z1723⟩,⟨(R u112 Z2487 112),Z6432,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3521,Z7085,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3862,(R Z7298 u99 99),(R Z244 u70 70)⟩,⟨Z1167,Z5155,Z1167,Z1167⟩,⟨Z2013,Z5813,Z2013,Z2013⟩,⟨Z2797,Z6743,Z2797,Z2797⟩⟩,⟨⟨(R u3 Z517 3),Z4752,Z7413,(R u3 Z517 3)⟩,⟨(R u89 Z1388 89),Z5265,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2219,(R Z6048 u70 70),Z2219,Z2219⟩,⟨Z3018,(R Z6851 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R Z719 u70 70),Z4887,(R Z7559 u123 123),(R Z719 u70 70)⟩,⟨(R u96 Z1560 96),Z5405,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2401,Z6274,Z2401,Z2401⟩,⟨Z3380,(R (R Z6992 u70 70) u99 99),Z3380,Z3380⟩⟩,⟨⟨Z989,Z5057,(R Z7737 u99 99),Z989⟩,⟨(R u3 Z1772 3),Z5576,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6474,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3618,(R Z7105 u123 123),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3677,Z7152,(R u65 Z64 65)⟩,⟨Z1034,Z5082,(R (R Z7792 u99 99) u123 123),Z1034⟩,⟨(R Z1868 u99 99),Z5687,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2671,(R Z6584 u99 99),Z2671,Z2671⟩⟩,⟨⟨Z334,Z4016,(R Z7330 u123 123),Z334⟩,⟨Z1200,Z5189,Z1200,Z1200⟩,⟨(R u112 Z2061 112),Z5849,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2834,Z6774,Z2834,Z2834⟩⟩,⟨⟨Z581,Z4780,(R Z7454 u99 99),Z581⟩,⟨(R u96 Z1445 96),Z5305,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),Z6112,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u125 (R Z3157 u121 121) 125),(R (R Z6908 u70 70) u99 99),(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨Z771,Z4929,(R Z7601 u99 99),Z771⟩,⟨(R u96 Z1608 96),Z5468,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2436 112),Z6352,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3447,Z7037,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z141,Z3759,(R Z7206 u99 99),Z141⟩,⟨(R Z1090 u81 81),Z5108,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1922,Z5746,Z1922,Z1922⟩,⟨(R u125 (R u113 Z2724 113) 125),Z6660,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z378,Z4400,(R Z7362 u99 99),Z378⟩,⟨(R u96 Z1241 96),Z5217,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2130 u121 121),(R Z5956 u70 70),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2878,(R Z6797 u99 99),Z2878,Z2878⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4804,Z7489,(R (R Z640 u5 5) u9 9)⟩,⟨(R u125 Z1501 125),Z5353,(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨(R u125 Z2331 125),Z6152,(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨(R u125 Z3251 125),(R Z6936 u70 70),(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4969,Z7645,(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1651 96),Z5492,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2474 112),Z6410,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3493,Z7068,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z187,Z3826,(R Z7258 u99 99),Z187⟩,⟨Z1139,Z5141,Z1139,Z1139⟩,⟨(R Z1973 u70 70),Z5778,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2776,(R (R Z6729 u70 70) u123 123),Z2776,Z2776⟩⟩,⟨⟨Z498,Z4733,(R Z7393 u123 123),Z498⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5250,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u122 Z2172 122),Z6008,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 (R Z2994 u121 121) 122),Z6822,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z671,Z4859,(R Z7529 u123 123),Z671⟩,⟨(R u32 Z1532 32),Z5389,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),Z6216,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3326,(R Z6964 u70 70),Z3326,Z3326⟩⟩,⟨⟨Z936,Z5030,Z7668,Z936⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5551,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2511 113),(R Z6442 u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3533,Z7089,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z267,Z3868,(R Z7305 u123 123),Z267⟩,⟨Z1180,Z5164,Z1180,Z1180⟩,⟨(R Z2024 u99 99),Z5817,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6750,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z522,Z4758,Z7417,Z522⟩,⟨(R u89 Z1398 89),Z5271,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R (R Z2239 u99 99) u123 123),(R Z6062 u70 70),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3077,(R Z6861 u123 123),Z3077,Z3077⟩⟩,⟨⟨Z724,Z4900,Z7570,Z724⟩,⟨(R u32 Z1575 32),Z5414,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2405 48),Z6294,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3395,(R (R Z7002 u70 70) u99 99),Z3395,Z3395⟩⟩,⟨⟨Z1002,Z5061,Z7759,Z1002⟩,⟨Z1819,Z5585,Z1819,Z1819⟩,⟨(R u113 Z2614 113),(R Z6488 u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3633,Z7111,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3708,(R Z7161 u123 123),(R u65 Z71 65)⟩,⟨Z1041,Z5088,Z1041,Z1041⟩,⟨Z1873,Z5694,Z1873,Z1873⟩,⟨Z2675,(R (R Z6596 u99 99) u123 123),Z2675,Z2675⟩⟩,⟨⟨(R Z349 u67 67),Z4104,Z7336,(R Z349 u67 67)⟩,⟨(R u32 Z1209 32),Z5196,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2070 112),Z5860,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2838,Z6780,Z2838,Z2838⟩⟩,⟨⟨Z593,Z4789,(R (R Z7459 u99 99) u123 123),Z593⟩,⟨(R u96 Z1452 96),Z5313,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),Z6122,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3181 u58 58) u61 61),(R Z6919 u70 70),(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z775,Z4935,(R Z7610 u123 123),Z775⟩,⟨(R u32 Z1636 32),Z5472,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2458 48),Z6364,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3454,(R Z7051 u123 123),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z159,Z3763,Z7217,Z159⟩,⟨Z1095,Z5113,Z1095,Z1095⟩,⟨Z1930,Z5759,Z1930,Z1930⟩,⟨Z2748,(R Z6696 u123 123),Z2748,Z2748⟩⟩,⟨⟨(R Z400 u70 70),Z4512,(R Z7366 u99 99),(R Z400 u70 70)⟩,⟨(R u96 Z1247 96),Z5224,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,Z5974,Z2136,Z2136⟩,⟨Z2890,Z6802,Z2890,Z2890⟩⟩,⟨⟨Z652,Z4812,Z7494,Z652⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5360,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R u125 Z2337 125),(R Z6164 u123 123),(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3264,(R Z6940 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4994,(R Z7650 u123 123),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5504,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2478 112),Z6418,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3500,(R Z7073 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3830,(R (R Z7263 u99 99) u123 123),(R Z191 u67 67)⟩,⟨(R Z1145 u70 70),Z5146,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1977,Z5786,Z1977,Z1977⟩,⟨Z2782,Z6734,Z2782,Z2782⟩⟩,⟨⟨Z503,Z4737,(R Z7402 u99 99),Z503⟩,⟨(R u89 Z1341 89),Z5256,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2184,(R Z6030 u70 70),Z2184,Z2184⟩,⟨(R u122 Z2998 122),Z6841,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z679,Z4866,(R Z7534 u99 99),Z679⟩,⟨(R u96 Z1546 96),Z5394,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2376 112),Z6242,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3335,(R (R Z6969 u70 70) u123 123),Z3335,Z3335⟩⟩,⟨⟨Z967,Z5042,(R Z7676 u123 123),Z967⟩,⟨Z1753,Z5563,Z1753,Z1753⟩,⟨(R u113 Z2549 113),Z6456,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3579,Z7095,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3876,(R Z7311 u99 99),(R (R Z272 u2 2) u5 5)⟩,⟨Z1186,Z5172,Z1186,Z1186⟩,⟨(R Z2028 u99 99),Z5826,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2818,Z6756,Z2818,Z2818⟩⟩,⟨⟨Z545,Z4763,Z7424,Z545⟩,⟨(R u32 Z1414 32),Z5281,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2243 48),(R Z6070 u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3103 u123 123),(R Z6872 u123 123),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z738,Z4910,(R Z7576 u123 123),Z738⟩,⟨(R u32 Z1579 32),Z5422,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2409 48),Z6304,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3417,(R (R (R Z7007 u70 70) u99 99) u123 123),Z3417,Z3417⟩⟩,⟨⟨Z1015,Z5065,(R Z7771 u99 99),Z1015⟩,⟨Z1828,Z5649,Z1828,Z1828⟩,⟨Z2646,Z6544,Z2646,Z2646⟩,⟨Z3644,(R Z7116 u123 123),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3715,Z7175,(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5097,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5704,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2680,Z6612,Z2680,Z2680⟩⟩,⟨⟨Z354,Z4200,(R Z7341 u123 123),Z354⟩,⟨(R u32 Z1218 32),Z5201,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2076 112),Z5870,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2862,Z6785,Z2862,Z2862⟩⟩,⟨⟨Z614,Z4793,Z7468,Z614⟩,⟨Z1466,Z5330,Z1466,Z1466⟩,⟨Z2302,(R Z6134 u99 99),Z2302,Z2302⟩,⟨(R u125 (R u122 Z3190 122) 125),(R Z6924 u70 70),(R u125 (R u122 Z3190 122) 125),(R u125 (R u122 Z3190 122) 125)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4948,(R Z7616 u123 123),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z5477,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2465 48),Z6372,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3460,Z7056,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z179,Z3813,Z7221,Z179⟩,⟨Z1114,Z5132,Z1114,Z1114⟩,⟨Z1943,Z5766,Z1943,Z1943⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6717 u70 70),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z471,Z4572,Z7372,Z471⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5230,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2162 u58 58),Z5982,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z2984 122),(R Z6809 u99 99),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z659,Z4819,(R Z7499 u123 123),Z659⟩,⟨(R u125 (R u89 Z1510 89) 125),Z5368,(R u125 (R u89 Z1510 89) 125),(R u125 (R u89 Z1510 89) 125)⟩,⟨(R u125 Z2341 125),Z6184,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6947 u70 70),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z923,Z5002,(R Z7655 u99 99),Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5526,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2482 112),Z6423,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3512,Z7078,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3857,(R Z7281 u123 123),(R u65 Z233 65)⟩,⟨Z1160,Z5150,Z1160,Z1160⟩,⟨Z1996,Z5803,Z1996,Z1996⟩,⟨Z2786,(R Z6739 u99 99),Z2786,Z2786⟩⟩,⟨⟨(R Z508 u73 73),Z4745,Z7406,(R Z508 u73 73)⟩,⟨(R u122 Z1353 122),Z5261,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2204,(R Z6040 u70 70),Z2204,Z2204⟩,⟨Z3006,(R Z6846 u123 123),Z3006,Z3006⟩⟩,⟨⟨Z695,Z4876,(R Z7544 u123 123),Z695⟩,⟨(R u96 Z1556 96),Z5399,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2387 112),(R Z6260 u99 99),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3372,(R Z6975 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5049,(R Z7733 u99 99),(R (R Z983 u67 67) u81 81)⟩,⟨Z1761,Z5570,Z1761,Z1761⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6464,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3614,Z7100,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z3880,Z7315,(R u3 Z307 3)⟩,⟨Z1191,Z5179,Z1191,Z1191⟩,⟨(R u48 Z2038 48),Z5834,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2822,(R Z6762 u123 123),Z2822,Z2822⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4768,Z7429,(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1424 32),Z5291,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2253 48),(R Z6084 u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u125 Z3140 125),(R Z6888 u70 70),(R u125 Z3140 125),(R u125 Z3140 125)⟩⟩,⟨⟨Z746,Z4915,Z7591,Z746⟩,⟨(R u96 Z1599 96),Z5428,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2428 112),Z6324,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3433,(R (R Z7014 u70 70) u123 123),Z3433,Z3433⟩⟩,⟨⟨Z1019,Z5069,(R Z7777 u99 99),Z1019⟩,⟨Z1844,Z5669,Z1844,Z1844⟩,⟨(R (R Z2651 u50 50) u51 51),Z6556,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3658,(R Z7137 u99 99),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3666,(R (R Z7143 u99 99) u123 123),(R u65 Z30 65)⟩,⟨Z1025,Z5078,(R (R Z7785 u99 99) u123 123),Z1025⟩,⟨(R Z1865 u99 99),Z5683,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2663,(R Z6576 u99 99),Z2663,Z2663⟩⟩,⟨⟨(R u3 Z318 3),Z3886,(R Z7323 u99 99),(R u3 Z318 3)⟩,⟨Z1197,Z5185,Z1197,Z1197⟩,⟨(R u48 Z2048 48),Z5842,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2831,(R Z6770 u99 99),Z2831,Z2831⟩⟩,⟨⟨Z567,Z4776,Z7446,Z567⟩,⟨(R u32 Z1432 32),Z5301,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),Z6102,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u125 (R Z3153 u121 121) 125),(R Z6896 u70 70),(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨Z767,Z4923,(R Z7598 u99 99),Z767⟩,⟨(R u96 Z1604 96),Z5455,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2433 112),Z6336,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3441,(R Z7027 u70 70),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3750,(R Z7186 u123 123),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1071,Z5105,Z1071,Z1071⟩,⟨Z1912,Z5743,Z1912,Z1912⟩,⟨(R u125 (R u113 Z2718 113) 125),Z6640,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨Z366,Z4240,Z7357,Z366⟩,⟨(R u96 Z1235 96),Z5208,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u57 Z2089 57),Z5907,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2869,Z6793,Z2869,Z2869⟩⟩,⟨⟨Z622,Z4800,Z7479,Z622⟩,⟨(R u89 Z1497 89),Z5337,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R Z2320 u61 61),Z6144,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3234 u61 61),(R (R Z6930 u70 70) u123 123),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4960,(R Z7628 u123 123),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),Z5486,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),(R Z6396 u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3488,Z7063,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z184,Z3823,(R Z7248 u99 99),Z184⟩,⟨Z1126,Z5138,Z1126,Z1126⟩,⟨Z1962,Z5775,Z1962,Z1962⟩,⟨Z2770,(R Z6725 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4632,Z7383,(R (R Z481 u2 2) u9 9)⟩,⟨(R Z1333 u58 58),Z5242,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u122 Z2168 122),Z6004,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z2991 122),Z6814,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R Z667 u73 73),Z4848,(R Z7522 u99 99),(R Z667 u73 73)⟩,⟨(R u32 Z1522 32),Z5380,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),Z6202,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3318,(R Z6961 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R Z932 u81 81),Z5017,Z7662,(R Z932 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5547,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2506 113),Z6434,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3522,(R Z7086 u99 99),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z261,Z3863,Z7299,Z261⟩,⟨Z1173,Z5157,Z1173,Z1173⟩,⟨Z2017,Z5814,Z2017,Z2017⟩,⟨Z2807,Z6744,Z2807,Z2807⟩⟩,⟨⟨Z518,Z4753,(R Z7414 u99 99),Z518⟩,⟨(R u89 Z1389 89),Z5266,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2228,(R Z6050 u70 70),Z2228,Z2228⟩,⟨(R Z3024 u51 51),(R Z6852 u99 99),(R Z3024 u51 51),(R Z3024 u51 51)⟩⟩,⟨⟨Z720,Z4888,(R Z7562 u123 123),Z720⟩,⟨(R u96 Z1561 96),Z5406,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2402 48),Z6278,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3392,(R Z6996 u70 70),Z3392,Z3392⟩⟩,⟨⟨Z992,Z5058,(R (R Z7739 u99 99) u123 123),Z992⟩,⟨(R u3 Z1774 3),Z5581,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u113 Z2558 113),Z6476,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3619,Z7108,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3680,Z7153,(R u65 Z65 65)⟩,⟨Z1036,Z5083,Z7803,Z1036⟩,⟨(R Z1869 u99 99),Z5689,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2672,(R Z6586 u99 99),Z2672,Z2672⟩⟩,⟨⟨Z342,Z4044,Z7333,Z342⟩,⟨Z1201,Z5192,Z1201,Z1201⟩,⟨(R u112 Z2064 112),Z5857,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2835,Z6775,Z2835,Z2835⟩⟩,⟨⟨Z588,Z4783,(R Z7455 u99 99),Z588⟩,⟨(R u96 Z1446 96),Z5306,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),Z6114,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,(R (R Z6915 u70 70) u123 123),Z3158,Z3158⟩⟩,⟨⟨Z772,Z4931,(R (R Z7603 u99 99) u123 123),Z772⟩,⟨(R u32 Z1628 32),Z5469,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2437 112),Z6354,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3449,Z7040,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3760,Z7209,(R u3 Z146 3)⟩,⟨(R Z1091 u81 81),Z5109,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1923,Z5749,Z1923,Z1923⟩,⟨(R u125 (R u113 Z2725 113) 125),(R Z6668 u123 123),(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩⟩,⟨⟨Z379,Z4408,(R Z7363 u99 99),Z379⟩,⟨(R u96 Z1242 96),Z5218,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5958,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2879,Z6798,Z2879,Z2879⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4805,Z7491,(R (R Z643 u5 5) u9 9)⟩,⟨(R u125 Z1502 125),Z5356,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u125 Z2333 125),Z6154,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨(R u125 Z3252 125),(R (R Z6937 u70 70) u99 99),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4971,Z7646,(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z5495,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2475 112),Z6412,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3495,Z7069,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3827,(R Z7259 u99 99),(R Z188 u67 67)⟩,⟨(R Z1142 u70 70),Z5143,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R Z1974 u70 70),Z5783,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2779,Z6731,Z2779,Z2779⟩⟩,⟨⟨Z500,Z4734,Z7398,Z500⟩,⟨(R u89 Z1338 89),Z5251,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u122 Z2176 122),Z6012,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z6823,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z676,Z4860,(R Z7531 u99 99),Z676⟩,⟨(R u32 Z1533 32),Z5390,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2362 48),(R Z6228 u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3328,(R Z6965 u70 70),Z3328,Z3328⟩⟩,⟨⟨Z941,Z5032,Z7669,Z941⟩,⟨Z1749,Z5559,Z1749,Z1749⟩,⟨(R u113 Z2513 113),(R Z6443 u123 123),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3536,Z7090,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3873,Z7307,(R (R Z268 u2 2) u5 5)⟩,⟨Z1181,Z5165,Z1181,Z1181⟩,⟨(R Z2025 u99 99),Z5819,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R Z2811 u53 53),Z6751,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨(R u3 Z529 3),Z4760,Z7418,(R u3 Z529 3)⟩,⟨(R u89 Z1400 89),Z5272,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R (R Z2240 u99 99) u123 123),(R Z6064 u70 70),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨(R Z3078 u58 58),Z6863,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z735,Z4904,Z7571,Z735⟩,⟨(R u32 Z1576 32),Z5416,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2406 48),Z6296,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3397,(R (R Z7003 u70 70) u99 99),Z3397,Z3397⟩⟩,⟨⟨Z1004,Z5062,(R Z7761 u123 123),Z1004⟩,⟨Z1820,Z5597,Z1820,Z1820⟩,⟨(R (R Z2626 u99 99) u123 123),(R Z6534 u99 99),(R (R Z2626 u99 99) u123 123),(R (R Z2626 u99 99) u123 123)⟩,⟨Z3635,Z7112,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u70 70),Z3710,(R Z7165 u123 123),(R Z87 u70 70)⟩,⟨Z1042,Z5092,Z1042,Z1042⟩,⟨(R (R Z1892 u33 33) u53 53),Z5701,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2676,Z6604,Z2676,Z2676⟩⟩,⟨⟨(R Z351 u67 67),Z4124,Z7337,(R Z351 u67 67)⟩,⟨(R u32 Z1210 32),Z5197,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2071 112),Z5861,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2839,Z6781,Z2839,Z2839⟩⟩,⟨⟨Z595,Z4790,Z7461,Z595⟩,⟨(R u96 Z1456 96),Z5318,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2286 112),Z6124,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3182 u61 61),(R Z6920 u70 70),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z777,Z4936,Z7612,Z777⟩,⟨(R u32 Z1638 32),Z5473,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2460 48),(R Z6366 u99 99),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3455,Z7053,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z160,Z3764,(R Z7218 u99 99),Z160⟩,⟨Z1101,Z5116,Z1101,Z1101⟩,⟨Z1931,Z5760,Z1931,Z1931⟩,⟨Z2749,(R Z6713 u70 70),Z2749,Z2749⟩⟩,⟨⟨(R Z403 u70 70),Z4536,(R (R Z7368 u99 99) u123 123),(R Z403 u70 70)⟩,⟨Z1250,Z5225,Z1250,Z1250⟩,⟨Z2145,Z5976,Z2145,Z2145⟩,⟨Z2891,(R Z6804 u123 123),Z2891,Z2891⟩⟩,⟨⟨Z653,Z4816,Z7495,Z653⟩,⟨(R u125 Z1507 125),Z5361,(R u125 Z1507 125),(R u125 Z1507 125)⟩,⟨(R u125 Z2338 125),Z6174,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6941 u70 70),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z920,Z4998,(R Z7652 u99 99),Z920⟩,⟨(R u96 Z1656 96),Z5505,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2479 112),Z6420,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3501,Z7074,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3831,Z7265,(R Z192 u67 67)⟩,⟨(R Z1146 u70 70),Z5147,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1989,Z5787,Z1989,Z1989⟩,⟨Z2783,Z6735,Z2783,Z2783⟩⟩,⟨⟨Z504,Z4741,Z7403,Z504⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5258,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨Z2189,(R Z6032 u70 70),Z2189,Z2189⟩,⟨(R u57 Z3000 57),Z6842,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z680,Z4868,(R Z7535 u99 99),Z680⟩,⟨(R u96 Z1547 96),Z5395,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2378 112),Z6246,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3337,(R Z6972 u70 70),Z3337,Z3337⟩⟩,⟨⟨Z969,Z5043,Z7678,Z969⟩,⟨Z1755,Z5564,Z1755,Z1755⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z6458 u99 99),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3589,Z7097,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z300,Z3877,Z7312,Z300⟩,⟨Z1187,Z5173,Z1187,Z1187⟩,⟨(R Z2029 u99 99),Z5827,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2819,Z6757,Z2819,Z2819⟩⟩,⟨⟨Z548,Z4764,(R Z7425 u99 99),Z548⟩,⟨(R u32 Z1418 32),Z5285,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2247 48),(R Z6072 u70 70),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u125 Z3133 125),(R Z6876 u123 123),(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨Z739,Z4911,(R Z7588 u99 99),Z739⟩,⟨(R u32 Z1580 32),Z5423,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2410 48),Z6310,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3418,(R Z7009 u70 70),Z3418,Z3418⟩⟩,⟨⟨Z1016,Z5066,(R Z7772 u99 99),Z1016⟩,⟨Z1834,Z5658,Z1834,Z1834⟩,⟨Z2647,Z6546,Z2647,Z2647⟩,⟨Z3645,(R Z7128 u99 99),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3733,Z7176,(R u3 (R u1 Z92 1) 3)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5098,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5706,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2708 113),Z6616,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z356,Z4212,(R Z7353 u99 99),Z356⟩,⟨(R u32 Z1219 32),Z5202,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2079,Z5871,Z2079,Z2079⟩,⟨Z2864,Z6786,Z2864,Z2864⟩⟩,⟨⟨Z616,Z4794,Z7469,Z616⟩,⟨Z1474,Z5332,Z1474,Z1474⟩,⟨Z2304,(R Z6136 u99 99),Z2304,Z2304⟩,⟨(R u125 (R u122 Z3191 122) 125),(R Z6925 u70 70),(R u125 (R u122 Z3191 122) 125),(R u125 (R u122 Z3191 122) 125)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4950,Z7618,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z5478,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2466 48),Z6376,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3462,Z7058,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z180,Z3816,(R Z7225 u123 123),Z180⟩,⟨Z1115,Z5133,Z1115,Z1115⟩,⟨Z1950,Z5767,Z1950,Z1950⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6718 u70 70),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z472,Z4576,(R Z7375 u123 123),Z472⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5231,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2164,Z5990,Z2164,Z2164⟩,⟨(R u122 Z2985 122),Z6810,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z660,Z4822,Z7502,Z660⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5373,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨Z2343,Z6186,Z2343,Z2343⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6950 u70 70) u99 99),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z926,Z5007,(R Z7656 u99 99),Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5528,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2483 112),Z6424,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3515,(R Z7080 u123 123),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3859,Z7293,(R u65 Z237 65)⟩,⟨Z1161,Z5151,Z1161,Z1161⟩,⟨Z2001,Z5804,Z2001,Z2001⟩,⟨Z2787,Z6740,Z2787,Z2787⟩⟩,⟨⟨(R Z509 u73 73),Z4747,Z7407,(R Z509 u73 73)⟩,⟨Z1360,Z5262,Z1360,Z1360⟩,⟨Z2205,(R Z6042 u70 70),Z2205,Z2205⟩,⟨Z3009,(R Z6848 u99 99),Z3009,Z3009⟩⟩,⟨⟨Z697,Z4881,Z7547,Z697⟩,⟨(R u96 Z1557 96),Z5401,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2388 112),Z6262,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3375,(R Z6976 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5052,(R Z7734 u99 99),(R (R Z985 u67 67) u81 81)⟩,⟨Z1762,Z5573,Z1762,Z1762⟩,⟨(R u113 Z2554 113),Z6468,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3615,Z7101,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z308,Z3881,Z7316,Z308⟩,⟨Z1192,Z5181,Z1192,Z1192⟩,⟨(R u48 Z2039 48),Z5836,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2827,Z6764,Z2827,Z2827⟩⟩,⟨⟨(R Z561 u73 73),Z4769,Z7430,(R Z561 u73 73)⟩,⟨(R u32 Z1425 32),Z5292,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2254 48),(R Z6086 u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u125 Z3141 125),(R Z6889 u70 70),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z747,Z4916,Z7592,Z747⟩,⟨(R u96 Z1600 96),Z5429,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2429 112),Z6326,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3434,(R Z7016 u70 70),Z3434,Z3434⟩⟩,⟨⟨Z1021,Z5070,(R Z7778 u99 99),Z1021⟩,⟨Z1856,Z5670,Z1856,Z1856⟩,⟨Z2659,(R Z6564 u123 123),Z2659,Z2659⟩,⟨Z3660,(R Z7138 u99 99),Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3668,Z7145,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z1029,Z5080,(R Z7787 u99 99),Z1029⟩,⟨(R Z1866 u99 99),Z5684,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2664,(R Z6578 u99 99),Z2664,Z2664⟩⟩,⟨⟨Z320,Z3976,Z7324,Z320⟩,⟨Z1198,Z5186,Z1198,Z1198⟩,⟨(R u48 Z2050 48),Z5843,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2832,Z6772,Z2832,Z2832⟩⟩,⟨⟨Z579,Z4777,Z7448,Z579⟩,⟨(R u96 Z1440 96),Z5303,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),Z6106,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u125 (R Z3154 u121 121) 125),(R Z6897 u70 70),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨Z768,Z4926,(R Z7599 u99 99),Z768⟩,⟨(R u96 Z1605 96),Z5459,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2434 112),(R Z6344 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3445,(R (R Z7029 u70 70) u123 123),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3756,Z7197,(R u3 (R u1 Z103 1) 3)⟩,⟨Z1076,Z5106,Z1076,Z1076⟩,⟨Z1918,Z5744,Z1918,Z1918⟩,⟨(R u113 Z2719 113),(R Z6648 u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z375,Z4292,Z7358,Z375⟩,⟨(R u96 Z1236 96),Z5211,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z5946 u123 123),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2870,Z6794,Z2870,Z2870⟩⟩,⟨⟨Z628,Z4802,(R Z7481 u123 123),Z628⟩,⟨(R u89 Z1498 89),Z5338,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u125 Z2327 125),Z6146,(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨(R Z3235 u61 61),(R Z6932 u70 70),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z883,Z4961,(R Z7643 u99 99),Z883⟩,⟨(R u96 Z1649 96),Z5487,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2472 112),Z6402,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3489,Z7064,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z185,Z3824,(R Z7255 u123 123),Z185⟩,⟨Z1128,Z5139,Z1128,Z1128⟩,⟨Z1971,Z5776,Z1971,Z1971⟩,⟨Z2771,(R Z6726 u70 70),Z2771,Z2771⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4716,(R Z7386 u123 123),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1335 89),Z5243,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u122 Z2170 122),Z6005,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z2992 122),(R Z6816 u123 123),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z669 u73 73),Z4850,Z7524,(R Z669 u73 73)⟩,⟨(R u32 Z1523 32),Z5381,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),Z6208,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3322,(R (R Z6962 u70 70) u99 99),Z3322,Z3322⟩⟩,⟨⟨(R Z933 u81 81),Z5019,(R Z7665 u123 123),(R Z933 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5548,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2507 113),Z6436,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3524,Z7087,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z262,Z3864,Z7300,Z262⟩,⟨Z1175,Z5160,Z1175,Z1175⟩,⟨Z2019,Z5815,Z2019,Z2019⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6746 u123 123),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z519,Z4754,Z7415,Z519⟩,⟨Z1394,Z5267,Z1394,Z1394⟩,⟨(R (R Z2236 u99 99) u123 123),(R Z6052 u70 70),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3052,(R (R Z6854 u99 99) u123 123),Z3052,Z3052⟩⟩,⟨⟨(R Z721 u70 70),Z4892,Z7568,(R Z721 u70 70)⟩,⟨(R u32 Z1573 32),Z5407,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2403 48),Z6280,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3393,(R (R Z6999 u70 70) u123 123),Z3393,Z3393⟩⟩,⟨⟨Z993,Z5059,(R Z7746 u123 123),Z993⟩,⟨(R (R Z1786 u33 33) u51 51),Z5582,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2602 113),Z6478,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3620,(R Z7109 u99 99),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3704,Z7154,(R u65 Z69 65)⟩,⟨Z1037,Z5086,(R Z7810 u123 123),Z1037⟩,⟨Z1870,Z5691,Z1870,Z1870⟩,⟨Z2673,(R Z6588 u99 99),Z2673,Z2673⟩⟩,⟨⟨(R Z347 u67 67),Z4056,(R Z7334 u99 99),(R Z347 u67 67)⟩,⟨(R u32 Z1203 32),Z5193,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2065 112),Z5858,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2836,(R Z6777 u123 123),Z2836,Z2836⟩⟩,⟨⟨Z590,Z4784,(R Z7456 u99 99),Z590⟩,⟨(R u96 Z1450 96),Z5308,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),Z6118,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3179 u58 58) u61 61),(R Z6917 u70 70),(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨Z773,Z4932,Z7605,Z773⟩,⟨(R u32 Z1629 32),Z5470,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2456 48),Z6356,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3451,(R Z7044 u99 99),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3761,(R Z7213 u123 123),(R u3 Z148 3)⟩,⟨(R Z1093 u81 81),Z5110,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1924,Z5757,Z1924,Z1924⟩,⟨(R u113 Z2726 113),Z6676,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z385,Z4492,(R Z7364 u99 99),Z385⟩,⟨(R u96 Z1244 96),Z5219,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5966,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2887,Z6799,Z2887,Z2887⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4806,(R Z7492 u99 99),(R (R Z644 u5 5) u9 9)⟩,⟨(R u89 Z1503 89),Z5357,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2334,Z6156,Z2334,Z2334⟩,⟨(R u125 Z3253 125),(R Z6938 u70 70),(R u125 Z3253 125),(R u125 Z3253 125)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4975,Z7647,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z5497,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2476 112),(R Z6414 u99 99),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3496,Z7070,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3828,(R Z7260 u99 99),(R Z189 u67 67)⟩,⟨Z1143,Z5144,Z1143,Z1143⟩,⟨(R Z1975 u70 70),Z5784,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2780,Z6732,Z2780,Z2780⟩⟩,⟨⟨Z501,Z4735,Z7399,Z501⟩,⟨(R u89 Z1339 89),Z5253,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u122 Z2179 122),Z6016,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z6827 u123 123),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z677,Z4861,(R Z7532 u99 99),Z677⟩,⟨(R u32 Z1534 32),Z5391,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2364 48),Z6234,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3331,(R Z6966 u70 70),Z3331,Z3331⟩⟩,⟨⟨(R u3 Z942 3),Z5036,(R Z7671 u123 123),(R u3 Z942 3)⟩,⟨Z1750,Z5560,Z1750,Z1750⟩,⟨(R u113 Z2516 113),(R Z6444 u123 123),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3566,Z7091,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3874,Z7308,(R (R Z269 u2 2) u5 5)⟩,⟨Z1184,Z5166,Z1184,Z1184⟩,⟨(R Z2026 u99 99),Z5824,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6752,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z531,Z4761,Z7419,Z531⟩,⟨Z1403,Z5273,Z1403,Z1403⟩,⟨(R (R Z2241 u99 99) u123 123),(R (R Z6066 u70 70) u99 99),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨(R u122 Z3092 122),Z6864,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z736,Z4906,Z7572,Z736⟩,⟨(R u32 Z1577 32),Z5417,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2407 48),Z6298,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3399,(R (R Z7004 u70 70) u99 99),Z3399,Z3399⟩⟩,⟨⟨Z1005,Z5063,(R Z7769 u99 99),Z1005⟩,⟨Z1821,Z5603,Z1821,Z1821⟩,⟨Z2628,(R Z6536 u99 99),Z2628,Z2628⟩,⟨Z3639,Z7113,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3712,(R Z7168 u123 123),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1044,Z5093,Z1044,Z1044⟩,⟨(R (R Z1893 u5 5) u33 33),Z5702,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2677,Z6606,Z2677,Z2677⟩⟩,⟨⟨(R Z352 u67 67),Z4148,Z7338,(R Z352 u67 67)⟩,⟨(R u32 Z1215 32),Z5198,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),Z5862,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2840,Z6783,Z2840,Z2840⟩⟩,⟨⟨Z600,Z4791,Z7462,Z600⟩,⟨(R u96 Z1457 96),Z5323,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),Z6130,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3184 u58 58),(R Z6922 u70 70),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4940,Z7613,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1639 32),Z5475,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2461 48),(R Z6368 u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3456,Z7054,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z161,Z3794,Z7219,Z161⟩,⟨Z1102,Z5122,Z1102,Z1102⟩,⟨Z1934,Z5764,Z1934,Z1934⟩,⟨Z2750,(R Z6715 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R Z405 u70 70),Z4564,Z7370,(R Z405 u70 70)⟩,⟨(R u89 Z1281 89),Z5227,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2151,Z5977,Z2151,Z2151⟩,⟨Z2892,Z6806,Z2892,Z2892⟩⟩,⟨⟨Z654,Z4817,Z7496,Z654⟩,⟨(R u125 Z1508 125),Z5362,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨Z2339,Z6176,Z2339,Z2339⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6944 u70 70) u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z921,Z5000,(R Z7653 u99 99),Z921⟩,⟨(R u96 Z1657 96),Z5508,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2480 112),Z6421,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3505,Z7075,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3832,(R Z7270 u123 123),(R u65 Z231 65)⟩,⟨(R Z1147 u70 70),Z5148,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1990,Z5792,Z1990,Z1990⟩,⟨Z2784,Z6736,Z2784,Z2784⟩⟩,⟨⟨(R Z506 u73 73),Z4743,Z7404,(R Z506 u73 73)⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5259,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨Z2201,(R Z6036 u70 70),Z2201,Z2201⟩,⟨(R u57 Z3003 57),Z6843,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z688,Z4871,(R (R Z7537 u99 99) u123 123),Z688⟩,⟨(R u96 Z1548 96),Z5396,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2385 112),Z6254,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3339,(R (R Z6973 u70 70) u99 99),Z3339,Z3339⟩⟩,⟨⟨Z971,Z5045,(R Z7680 u123 123),Z971⟩,⟨Z1756,Z5566,Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R Z6460 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3595,(R Z7098 u99 99),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3878,Z7313,(R u3 Z305 3)⟩,⟨Z1189,Z5174,Z1189,Z1189⟩,⟨Z2030,Z5832,Z2030,Z2030⟩,⟨Z2820,Z6758,Z2820,Z2820⟩⟩,⟨⟨Z557,Z4766,Z7427,Z557⟩,⟨(R u32 Z1419 32),Z5287,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2248 48),(R Z6076 u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u125 Z3135 125),(R Z6885 u70 70),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z740,Z4913,Z7589,Z740⟩,⟨(R u32 Z1581 32),Z5426,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2411 48),(R Z6314 u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3420,(R Z7010 u70 70),Z3420,Z3420⟩⟩,⟨⟨Z1017,Z5067,(R (R Z7774 u99 99) u123 123),Z1017⟩,⟨Z1840,Z5666,Z1840,Z1840⟩,⟨Z2648,Z6548,Z2648,Z2648⟩,⟨Z3649,Z7130,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3735,(R Z7179 u99 99),(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5101,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1899,Z5707,Z1899,Z1899⟩,⟨(R u125 (R u113 Z2712 113) 125),(R Z6624 u123 123),(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩⟩,⟨⟨Z357,Z4220,Z7354,Z357⟩,⟨(R u32 Z1221 32),Z5203,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,Z5883,Z2083,Z2083⟩,⟨Z2865,Z6787,Z2865,Z2865⟩⟩,⟨⟨Z617,Z4795,Z7470,Z617⟩,⟨Z1480,Z5333,Z1480,Z1480⟩,⟨Z2313,Z6138,Z2313,Z2313⟩,⟨(R u125 Z3192 125),(R Z6926 u70 70),(R u125 Z3192 125),(R u125 Z3192 125)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4955,(R Z7621 u123 123),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),Z5480,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2467 48),Z6380,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3464,(R Z7059 u99 99),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z181,Z3817,(R Z7229 u99 99),Z181⟩,⟨Z1121,Z5134,Z1121,Z1121⟩,⟨Z1953,Z5768,Z1953,Z1953⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6721 u70 70),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z475,Z4612,Z7377,Z475⟩,⟨Z1307,Z5233,Z1307,Z1307⟩,⟨(R u122 Z2165 122),(R Z5994 u99 99),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u122 Z2988 122),Z6811,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z664,Z4824,(R Z7503 u99 99),Z664⟩,⟨(R u125 Z1512 125),Z5374,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨Z2348,Z6188,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6952 u70 70),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z929,Z5013,(R (R Z7658 u99 99) u123 123),Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5529,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2484 112),Z6425,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3517,Z7082,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3860,Z7295,(R u65 Z238 65)⟩,⟨Z1164,Z5152,Z1164,Z1164⟩,⟨Z2002,Z5805,Z2002,Z2002⟩,⟨Z2795,Z6741,Z2795,Z2795⟩⟩,⟨⟨(R Z510 u73 73),Z4749,(R Z7409 u123 123),(R Z510 u73 73)⟩,⟨(R Z1381 u25 25),Z5263,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2208,(R Z6044 u70 70),Z2208,Z2208⟩,⟨(R u57 Z3011 57),(R Z6849 u99 99),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z703,Z4883,Z7548,Z703⟩,⟨(R u96 Z1558 96),Z5402,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2389 112),Z6264,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3376,(R Z6977 u70 70),Z3376,Z3376⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5053,(R Z7735 u99 99),(R (R Z986 u67 67) u81 81)⟩,⟨Z1763,Z5574,Z1763,Z1763⟩,⟨(R u113 Z2555 113),Z6470,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3616,Z7102,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z309,Z3882,(R Z7318 u123 123),Z309⟩,⟨Z1193,Z5182,Z1193,Z1193⟩,⟨(R u48 Z2044 48),Z5837,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2828,Z6765,Z2828,Z2828⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4773,(R Z7432 u123 123),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1426 32),Z5293,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2255 48),(R Z6088 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u125 Z3147 125),(R (R Z6892 u70 70) u99 99),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z748,Z4917,Z7593,Z748⟩,⟨(R u96 Z1601 96),Z5430,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2430 112),Z6330,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3436,(R Z7017 u70 70),Z3436,Z3436⟩⟩,⟨⟨Z1022,Z5071,(R (R Z7780 u99 99) u123 123),Z1022⟩,⟨Z1857,Z5671,Z1857,Z1857⟩,⟨Z2660,(R Z6570 u99 99),Z2660,Z2660⟩,⟨Z3661,(R Z7139 u99 99),Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31206 ok31206)
