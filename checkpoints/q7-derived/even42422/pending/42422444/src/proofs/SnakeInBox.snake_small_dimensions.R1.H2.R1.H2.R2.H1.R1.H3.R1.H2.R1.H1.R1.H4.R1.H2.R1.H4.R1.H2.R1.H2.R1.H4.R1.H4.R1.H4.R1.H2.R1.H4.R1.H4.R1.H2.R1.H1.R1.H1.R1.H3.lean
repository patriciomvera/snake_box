import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s30800 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9372026932528314974224) (lf 90117) (lf 90117)) (node (lf 61026049777679) (lf 7822320307239519846454) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439695047) (lf 111059801817096) (lf 122609439695047) (lf 122609439695047)) (node (lf 1117027414004367540) (lf 9224317903835385970762) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 43431850270731) (lf 7527091320773662916632) (lf 43431850270731) (lf 43431850270731)) (node (lf 12416622757) (lf 9298239996915272777818) (lf 12416622757) (lf 12416622757)) (node (lf 119311441748167) (lf 90169483231246) (lf 119311441748167) (lf 119311441748167)) (lf 140204310388927)) (node (node (lf 12416393353) (lf 9372026939125384740892) (lf 12416393353) (lf 12416393353)) (node (lf 12819325099) (lf 93469293232150) (lf 12819325099) (lf 12819325099)) (node (lf 14832853197) (lf 945864778902454294) (lf 14832853197) (lf 14832853197)) (lf 3326247)) (node (node (lf 12282306727) (lf 9150485872852442087464) (lf 12282306727) (lf 12282306727)) (node (lf 1450145) (lf 1157533967831318578) (lf 1450145) (lf 1450145)) (node (lf 16175161517) (lf 130853024677926) (lf 16175161517) (lf 16175161517)) (lf 3514795))) (node (node (node (lf 22541129293829) (lf 7379409281792660979736) (lf 22541129293829) (lf 22541129293829)) (node (lf 8781505959783715651750) (lf 9371909859828724056118) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465225) (lf 7453124193896525578252) (lf 5436465225) (lf 5436465225)) (lf 1144050661371592886)) (node (node (lf 113811198713999) (lf 9150485864056349065240) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424633159703) (lf 945830694041690120) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385289) (lf 8781451897892126474254) (lf 5973385289) (lf 5973385289)) (lf 3219847)) (node (node (lf 10478164998020239958028) (lf 8855220868584682405918) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8389107757) (lf 801730904430362660) (lf 8389107757) (lf 8389107757)) (node (lf 8523603999) (lf 9224119724561060380708) (lf 8523603999) (lf 8523603999)) (lf 3326259)) (node (node (lf 12416524453) (lf 9150485875051465343020) (lf 12416524453) (lf 12416524453)) (node (lf 48933166964745) (lf 15973228654) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192090831) (lf 134151828045866) (lf 132507192090831) (lf 132507192090831)) (lf 3277175))) (node (node (node (lf 110512261177481) (lf 7527028270378879615000) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879653521) (lf 8043744288718243676218) (lf 11879653521) (lf 11879653521)) (node (lf 8855378520966094717072) (lf 9076545758776975998988) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1702429936701104218)) (node (node (lf 97316510998665) (lf 9372026936926361485336) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825655861) (lf 945844441829752844) (lf 3825655861) (lf 3825655861)) (node (lf 51133398278219) (lf 747687700647411734) (lf 51133398278219) (lf 51133398278219)) (lf 3178765)) (node (node (lf 270367) (lf 7379472340983537303592) (lf 270367) (lf 270367)) (node (lf 8523341883) (lf 17248337958) (lf 8523341883) (lf 8523341883)) (node (lf 1826977) (lf 115459727441956) (lf 1826977) (lf 1826977)) (lf 3227975)) (node (node (lf 128655344107691) (lf 9150485876150976970798) (lf 128655344107691) (lf 128655344107691)) (node (lf 128656686547147) (lf 1157562556476244038) (lf 128656686547147) (lf 128656686547147)) (node (lf 16175194289) (lf 7748542335944778924082) (lf 16175194289) (lf 16175194289)) (lf 3416479))) (node (node (node (lf 42333143932933) (lf 6862972505321892069400) (lf 42333143932933) (lf 42333143932933)) (node (lf 133053390684339) (lf 8855401038958056620110) (lf 133053390684339) (lf 133053390684339)) (node (lf 134704738771155) (lf 9002902897670079692812) (lf 134704738771155) (lf 134704738771155)) (lf 9372076526007534436538)) (node (node (lf 14228553884) (lf 9297915703657241051164) (lf 14228553884) (lf 14228553884)) (node (lf 1531963) (lf 9530515470) (lf 1531963) (lf 1531963)) (node (lf 16846151899) (lf 891806189405683734) (lf 16846151899) (lf 16846151899)) (lf 3440925)) (node (node (lf 10773132750418941878276) (lf 7600878305864728363048) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 516157) (lf 11409563690) (lf 516157) (lf 516157)) (node (lf 16711753897) (lf 9224317882944665042980) (lf 16711753897) (lf 16711753897)) (lf 3293523)) (node (node (lf 12684992683) (lf 9298239972726016966702) (lf 12684992683) (lf 12684992683)) (node (lf 44535523139655) (lf 1157562559563251828) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867093) (lf 134154512400466) (lf 68727597867093) (lf 68727597867093)) (lf 7600761199080276983824)))) (node (node (node (node (lf 872488965) (lf 6420169582758764707864) (lf 872488965) (lf 872488965)) (node (lf 131403519221931) (lf 9371846809433940754486) (lf 131403519221931) (lf 131403519221931)) (node (lf 122609439694991) (lf 135249057988616) (lf 122609439694991) (lf 122609439694991)) (lf 69827109511255)) (node (node (lf 25840603750411) (lf 8043600154838469885976) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702859460773) (lf 9372081028500401651824) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164807) (lf 9076536752677232869390) (lf 135804116164807) (lf 135804116164807)) (lf 9445881518900173848766)) (node (node (lf 14698143901) (lf 6715371534432717832222) (lf 14698143901) (lf 14698143901)) (node (lf 16845856947) (lf 108862456250390) (lf 16845856947) (lf 16845856947)) (node (lf 14832803997) (lf 1126008766681628694) (lf 14832803997) (lf 14832803997)) (lf 3260715)) (node (node (lf 31338833174565) (lf 9150512894450206359592) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 1157540564901183538) (lf 1630279) (lf 1630279)) (node (lf 138554573144268) (lf 8781596026274342125606) (lf 138554573144268) (lf 138554573144268)) (lf 3260783))) (node (node (node (lf 22541666230281) (lf 7895918115857467949080) (lf 22541666230281) (lf 22541666230281)) (node (lf 8781505959233624260750) (lf 9298276005921082507318) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965257) (lf 891789696731103244) (lf 7583965257) (lf 7583965257)) (lf 13872528070710259286072)) (node (node (lf 113811198828687) (lf 9371864807339775852568) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802102669479) (lf 88520081457164) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901657) (lf 111060204470286) (lf 8120901657) (lf 8120901657)) (lf 3293443)) (node (node (lf 1810589) (lf 9371765731446508404766) (lf 1810589) (lf 1810589)) (node (lf 12685107357) (lf 11006910500) (lf 12685107357) (lf 12685107357)) (node (lf 14967070879) (lf 7453250307880231714852) (lf 14967070879) (lf 14967070879)) (lf 3359035)) (node (node (lf 6789194545579406164104) (lf 7896026214343152943150) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14564270279) (lf 16510099574) (lf 14564270279) (lf 14564270279)) (node (lf 131407411798191) (lf 9224263843047671382058) (lf 131407411798191) (lf 131407411798191)) (lf 3408249))) (node (node (node (lf 5033271307) (lf 8043537104443686584344) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 8855365006862502707272) (lf 32439284441139) (lf 32439284441139)) (node (lf 1522266157712302098) (lf 97865930522636) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 140204713140467)) (node (node (lf 7674638256168252833928) (lf 6346391615862070296604) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 1107974028415385612) (lf 8120639529) (lf 8120639529)) (node (lf 67626341195859) (lf 909817289648668694) (lf 67626341195859) (lf 67626341195859)) (lf 3244303)) (node (node (lf 1319071) (lf 7379481348182792060968) (lf 1319071) (lf 1319071)) (node (lf 8523341855) (lf 1157536166049300518) (lf 8523341855) (lf 8523341855)) (node (lf 1810593) (lf 137449960325156) (lf 1810593) (lf 1810593)) (lf 3424585)) (node (node (lf 33538124898341) (lf 8043708253324154880046) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388921869) (lf 1107996569813041226) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846332147) (lf 111063962566726) (lf 16846332147) (lf 16846332147)) (lf 3383707))) (node (node (node (lf 81000833945388945089052676) (lf 7822203197156533583896) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64324987412517) (lf 8855419053356566134862) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443416787) (lf 9076897039547911536652) (lf 16443416787) (lf 16443416787)) (lf 16980598973)) (node (node (lf 47832447000599) (lf 7527055294175667142684) (lf 47832447000599) (lf 47832447000599)) (node (lf 67623924949035) (lf 1157536164438687758) (lf 67623924949035) (lf 67623924949035)) (node (lf 16846119115) (lf 909824986230177814) (lf 16846119115) (lf 16846119115)) (lf 3408159)) (node (node (lf 11544101029) (lf 9150404808059149271080) (lf 11544101029) (lf 11544101029)) (node (lf 1564861) (lf 909820594022334506) (lf 1564861) (lf 1564861)) (node (lf 16644636840) (lf 6567806593440074252326) (lf 16644636840) (lf 16644636840)) (lf 3473749)) (node (node (lf 11879686285) (lf 7379517383576880857140) (lf 11879686285) (lf 11879686285)) (node (lf 61028197556295) (lf 78074452492296) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528305913909) (lf 135255903092846) (lf 66528305913909) (lf 66528305913909)) (lf 7895918111459421437968)))) (node (node (node (node (lf 1368201) (lf 7600761203478323494936) (lf 1368201) (lf 1368201)) (node (lf 96218744414351) (lf 8855364996966898057270) (lf 96218744414351) (lf 96218744414351)) (node (lf 131406606491791) (lf 9002920909869565952008) (lf 131406606491791) (lf 131406606491791)) (lf 1684415537923154006)) (node (node (lf 9961448981879765196810) (lf 7379535382582227583000) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 31339772796951) (lf 88519813021704) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108004270019068102) (lf 8781397854696597929998) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1056889)) (node (node (lf 14631026844) (lf 7822176178857304195102) (lf 14631026844) (lf 14631026844)) (node (lf 4094124085) (lf 115459526115350) (lf 4094124085) (lf 4094124085)) (node (lf 6376087631) (lf 6272640672762163413028) (lf 6376087631) (lf 6376087631)) (lf 3440941)) (node (node (lf 92919941079177) (lf 9372026945722454507560) (lf 92919941079177) (lf 92919941079177)) (node (lf 179226167328839) (lf 1157562555134066738) (lf 179226167328839) (lf 179226167328839)) (node (lf 138554572898476) (lf 9224443984833743274022) (lf 138554572898476) (lf 138554572898476)) (lf 3375473))) (node (node (node (lf 9740205143287027277828) (lf 9297870665461944008728) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7583703081) (lf 7896107285733515526202) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 7453223273088327909388) (lf 16174948559) (lf 16174948559)) (lf 16712130745)) (node (node (lf 44531361898509) (lf 9150512885654113337368) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322663) (lf 1157516373094875148) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384921) (lf 135249460641806) (lf 14564384921) (lf 14564384921)) (lf 3416479)) (node (node (lf 34636696838159) (lf 7896107270340352737310) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091061) (lf 909817293339967524) (lf 16980091061) (lf 16980091061)) (node (lf 17114587343) (lf 97867541135396) (lf 17114587343) (lf 17114587343)) (lf 3350935)) (node (node (lf 1342097980676988938) (lf 9371765740242601426990) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 50033081278475) (lf 909835987185123398) (lf 50033081278475) (lf 50033081278475)) (node (lf 1080995317913600174) (lf 108863597101106) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3506553))) (node (node (node (lf 1155085) (lf 9371702677753190219800) (lf 1155085) (lf 1155085)) (node (lf 1378131176279400466) (lf 9372026963314640552008) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 119861130461395) (lf 111060070252556) (lf 119861130461395) (lf 119861130461395)) (lf 140204578857179)) (node (node (lf 12147990681) (lf 6346436651858344083484) (lf 12147990681) (lf 12147990681)) (node (lf 12416639129) (lf 747686058359308302) (lf 12416639129) (lf 12416639129)) (node (lf 12765696389844770185298) (lf 765703198936973334) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3227927)) (node (node (lf 1351717) (lf 7379508369780556333096) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 1157559255793827878) (lf 17114325179) (lf 17114325179)) (node (lf 2105553) (lf 9076689887159191650340) (lf 2105553) (lf 2105553)) (lf 3260747)) (node (node (lf 11068316686594672459788) (lf 9371900848231422787630) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912724082829) (lf 1157555960211685458) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880275) (lf 135253218738246) (lf 16577880275) (lf 16577880275)) (lf 3539327))) (node (node (node (lf 112711552868493) (lf 9297942723055982067736) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622771) (lf 9372062995410194464846) (lf 12416622771) (lf 12416622771)) (node (lf 1761367) (lf 765690004797308942) (lf 1761367) (lf 1761367)) (lf 69827243729007)) (node (node (lf 10256632915856673923090) (lf 7527091322972686172188) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12685107379) (lf 1157555955648282638) (lf 12685107379) (lf 12685107379)) (node (lf 6241869901) (lf 13288128534) (lf 6241869901) (lf 6241869901)) (lf 3522847)) (node (node (lf 30239724216359) (lf 7822257249148155150376) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105535) (lf 1157555957527330858) (lf 2105535) (lf 2105535)) (node (lf 1925323) (lf 9002776811174164250662) (lf 1925323) (lf 1925323)) (lf 3473755)) (node (node (lf 12684992653) (lf 8043681235024925491252) (lf 12684992653) (lf 12684992653)) (node (lf 61029271330887) (lf 7453223270889304653832) (lf 61029271330887) (lf 61029271330887)) (node (lf 7852433461) (lf 137455463252086) (lf 7852433461) (lf 7852433461)) (lf 8855220860888101011472)))) (node (node (node (node (lf 1630375) (lf 6420178589958019465240) (lf 1630375) (lf 1630375)) (node (lf 131403384971407) (lf 8855392018564662329398) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297806) (lf 6124958620587021942796) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140204444672243)) (node (node (lf 10671497359) (lf 7822320290746845429784) (lf 10671497359) (lf 10671497359)) (node (lf 30239992635415) (lf 10805641224) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 7453250295785603809294) (lf 5973401685) (lf 5973401685)) (lf 2105593)) (node (node (lf 1286173) (lf 7379472335485979164702) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 135250735710230) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 7453232293481722200100) (lf 8523604055) (lf 8523604055)) (lf 3195187)) (node (node (lf 11342766217) (lf 9371765739143089799212) (lf 11342766217) (lf 11342766217)) (node (lf 14430101703) (lf 13557309514) (lf 14430101703) (lf 14430101703)) (node (lf 62129856700463) (lf 108863060230186) (lf 62129856700463) (lf 62129856700463)) (lf 3482023))) (node (node (node (lf 13490069641) (lf 6641584554839210524696) (lf 13490069641) (lf 13490069641)) (node (lf 11879702673) (lf 7896134307331279798330) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 9224110704167666089996) (lf 14027432081) (lf 14027432081)) (lf 69827377979483)) (node (node (lf 82209907429036952849072136) (lf 8043744270026546003992) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107986675685277862) (lf 17248124940) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16711885001) (lf 9076743918260092289038) (lf 16711885001) (lf 16711885001)) (lf 3547567)) (node (node (lf 12819095695) (lf 7896134291938117009438) (lf 12819095695) (lf 12819095695)) (node (lf 9298010295745849426076) (lf 1157522971909570598) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1827037) (lf 9076599815166644076580) (lf 1827037) (lf 1827037)) (lf 3506497)) (node (node (lf 129205167038635) (lf 7822320302841473335342) (lf 129205167038635) (lf 129205167038635)) (node (lf 1486237360290619402) (lf 1157555959406379078) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 13577380161132323012656) (lf 134152364916786) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3277179))) (node (node (node (lf 42332338626565) (lf 7600833261072361553944) (lf 42332338626565) (lf 42332338626565)) (node (lf 133602945179827) (lf 9372026965513663807564) (lf 133602945179827) (lf 133602945179827)) (node (lf 1744981) (lf 135249326424076) (lf 1744981) (lf 1744981)) (lf 9372081034555501134042)) (node (node (lf 12080873624) (lf 7379454319987958022172) (lf 12080873624) (lf 12080873624)) (node (lf 16711622837) (lf 801729253887852558) (lf 16711622837) (lf 16711622837)) (node (lf 14832853195) (lf 945847186716147734) (lf 14832853195) (lf 14832853195)) (lf 3473689)) (node (node (lf 2751766533) (lf 8043591156435308150824) (lf 2751766533) (lf 2751766533)) (node (lf 12819226783) (lf 801734202965245994) (lf 12819226783) (lf 12819226783)) (node (lf 1982698) (lf 9076707901557701165092) (lf 1982698) (lf 1982698)) (lf 3490125)) (node (node (lf 103915460059301) (lf 9150566940944269787182) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432077) (lf 1157562557281550418) (lf 14027432077) (lf 14027432077)) (node (lf 16309182643) (lf 134153975529546) (lf 16309182643) (lf 16309182643)) (lf 7895891089861657165840))) (node (node (node (lf 112161729937549) (lf 7600869289869380583448) (lf 112161729937549) (lf 112161729937549)) (node (lf 134702859460787) (lf 9371927891819419615318) (lf 134702859460787) (lf 134702859460787)) (node (lf 47834326425623) (lf 1125977980355657742) (lf 47834326425623) (lf 47834326425623)) (lf 115457138711704186097745982)) (node (node (lf 1253401) (lf 7896107269240841109532) (lf 1253401) (lf 1253401)) (node (lf 16845873339) (lf 1125988427059118094) (lf 16845873339) (lf 16845873339)) (node (lf 6241820701) (lf 16375513110) (lf 6241820701) (lf 6241820701)) (lf 3211559)) (node (node (lf 161631833489447) (lf 7600959370658021179432) (lf 161631833489447) (lf 161631833489447)) (node (lf 2105533) (lf 1157562554597195818) (lf 2105533) (lf 2105533)) (node (lf 16040943787) (lf 8781451911086266007590) (lf 16040943787) (lf 16040943787)) (lf 3408225)) (node (node (lf 25841409253391) (lf 7379535399074901999670) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967755) (lf 93467615510536) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104933028021) (lf 9076870049835984470086) (lf 139104933028021) (lf 139104933028021)) (lf 9371765723749927010320))))) (node (node (node (node (node (lf 155653) (lf 9372080975723843518480) (lf 155653) (lf 155653)) (node (lf 91277957943850287122169870) (lf 7896107283534492270646) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405532717255) (lf 115457848393736) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135041812513849524) (lf 9076897093423981297774) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 25840603766799) (lf 7600878297068635340824) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 9372026973210245202010) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415315) (lf 7305649321597894688782) (lf 135804250415315) (lf 135804250415315)) (lf 9445881521099734106334)) (node (node (lf 14563877001) (lf 6346436652957855711262) (lf 14563877001) (lf 14563877001)) (node (lf 16845889723) (lf 97867339808790) (lf 16845889723) (lf 16845889723)) (node (lf 16980353243) (lf 1071965570347876374) (lf 16980353243) (lf 16980353243)) (lf 3162411)) (node (node (lf 12282355879) (lf 9298059825442386935848) (lf 12282355879) (lf 12282355879)) (node (lf 2105521) (lf 909824992068845618) (lf 2105521) (lf 2105521)) (node (lf 15772262573) (lf 134151559610406) (lf 15772262573) (lf 15772262573)) (lf 3539297))) (node (node (node (lf 40133315338245) (lf 7526983234382605828120) (lf 40133315338245) (lf 40133315338245)) (node (lf 8781442908838841073806) (lf 9298140897932261146678) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965263) (lf 747674506507763724) (lf 7583965263) (lf 7583965263)) (lf 1144050111280234678)) (node (node (lf 11745353871) (lf 9298059816646293913624) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407757334) (lf 945830697196208136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 9076599803072016171022) (lf 8120901717) (lf 8120901717)) (lf 3227907)) (node (node (lf 10478164998020239958028) (lf 9371729702649489375262) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8389107741) (lf 801730902282879012) (lf 8389107741) (lf 8389107741)) (node (lf 14967070935) (lf 6567806592340562624548) (lf 14967070935) (lf 14967070935)) (lf 3391797)) (node (node (lf 11342749833) (lf 7379508373079091216430) (lf 11342749833) (lf 11342749833)) (node (lf 1477229061658452038) (lf 17248927854) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 140203907735727) (lf 135251339690026) (lf 140203907735727) (lf 140203907735727)) (lf 3309943))) (node (node (node (lf 110512261243017) (lf 7600815246673852039192) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686377) (lf 9298122885732774887482) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 93467883945996) (lf 1728595) (lf 1728595)) (lf 1702429936701104186)) (node (node (lf 114908697043081) (lf 9372062965723380514840) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825655849) (lf 1157540562351046668) (lf 3825655849) (lf 3825655849)) (node (lf 67626206978131) (lf 765702099425329174) (lf 67626206978131) (lf 67626206978131)) (lf 3244301)) (node (node (lf 270365) (lf 7600833269868454576168) (lf 270365) (lf 270365)) (node (lf 4228309039) (lf 891803996489564198) (lf 4228309039) (lf 4228309039)) (node (lf 1810649) (lf 130852890460196) (lf 1810649) (lf 1810649)) (lf 3260743)) (node (node (lf 128655344124075) (lf 9371846805035894243374) (lf 128655344124075) (lf 128655344124075)) (node (lf 128657491853515) (lf 945866983227408458) (lf 128657491853515) (lf 128657491853515)) (node (lf 1974481) (lf 9076870038840868192306) (lf 1974481) (lf 1974481)) (lf 3441021))) (node (node (node (lf 42334217674757) (lf 7379481339386699038744) (lf 42334217674757) (lf 42334217674757)) (node (lf 133053390700723) (lf 9150548944137946316878) (lf 133053390700723) (lf 133053390700723)) (node (lf 14564368595) (lf 9076689873965052117004) (lf 14564368595) (lf 14564368595)) (lf 2072701)) (node (node (lf 17044108140563) (lf 9371702679952213475356) (lf 17044108140563) (lf 17044108140563)) (node (lf 67624059232299) (lf 17248141326) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003407855819) (lf 909820588183601174) (lf 138003407855819) (lf 138003407855819)) (lf 3473693)) (node (node (lf 99517413531813) (lf 7822239234749645635624) (lf 99517413531813) (lf 99517413531813)) (node (lf 499769) (lf 17248370730) (lf 499769) (lf 499769)) (node (lf 16644964552) (lf 9076870031144286797860) (lf 16644964552) (lf 16644964552)) (lf 3342675)) (node (node (lf 11611234445) (lf 9372026949020989390894) (lf 11611234445) (lf 11611234445)) (node (lf 44535523139599) (lf 1157562559697469558) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727597867061) (lf 135254024044626) (lf 68727597867061) (lf 68727597867061)) (lf 6346391609265000529936)))) (node (node (node (node (lf 2483101701) (lf 6715317487938654404632) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221927) (lf 9371864823832450269238) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532717199) (lf 137448081276936) (lf 131405532717199) (lf 131405532717199)) (lf 69827109511223)) (node (node (lf 43432789794827) (lf 9150404799263056248856) (lf 43432789794827) (lf 43432789794827)) (node (lf 16443154597) (lf 9372081032898448162936) (lf 16443154597) (lf 16443154597)) (node (lf 9076798002144061571270) (lf 9224110705267177717774) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105473)) (node (node (lf 14698373277) (lf 6862945487022662680606) (lf 14698373277) (lf 14698373277)) (node (lf 16845856939) (lf 141300532297750) (lf 16845856939) (lf 16845856939)) (node (lf 16980353229) (lf 1107996566926999574) (lf 16980353229) (lf 16980353229)) (lf 3309867)) (node (node (lf 22542605918217) (lf 7896161319033439420456) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468220762757857351) (lf 1157555958064201778) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 138554573144236) (lf 9076743931454231822374) (lf 138554573144236) (lf 138554573144236)) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 8043492068447412797464) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703087) (lf 9372062982216054931510) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 1071933684510277644) (lf 7583965201) (lf 7583965201)) (lf 13872528070710125068344)) (node (node (lf 927837191354318991) (lf 7822347312344609701912) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 105015642841255) (lf 738678858970333196) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564384981) (lf 115458251046926) (lf 14564384981) (lf 14564384981)) (lf 3318163)) (node (node (lf 14832345229) (lf 7379535385880762466334) (lf 14832345229) (lf 14832345229)) (node (lf 16980091067) (lf 17248321572) (lf 16980091067) (lf 16980091067)) (node (lf 14967038159) (lf 8781415881189735350308) (lf 14967038159) (lf 14967038159)) (lf 3391803)) (node (node (lf 1400875) (lf 8855256906177794457646) (lf 1400875) (lf 1400875)) (node (lf 972891882211819656) (lf 17248993398) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140203773255855) (lf 7748542331546732412970) (lf 140203773255855) (lf 140203773255855)) (lf 3424633))) (node (node (node (lf 2885804043) (lf 8855193843688383250456) (lf 2885804043) (lf 2885804043)) (node (lf 32439284424723) (lf 9371873840927309676616) (lf 32439284424723) (lf 32439284424723)) (node (lf 1522266157846519826) (lf 9076599801972504543244) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 139105067229371)) (node (node (lf 3422740499) (lf 6715326497336932417564) (lf 3422740499) (lf 3422740499)) (node (lf 8120639513) (lf 1157560353560641548) (lf 8120639513) (lf 8120639513)) (node (lf 67626341195851) (lf 1071946878649925654) (lf 67626341195851) (lf 67626341195851)) (lf 3293455)) (node (node (lf 1319069) (lf 7600842277067709333544) (lf 1319069) (lf 1319069)) (node (lf 12819325111) (lf 945847192018108454) (lf 12819325111) (lf 12819325111)) (node (lf 1777873) (lf 7453376408669798318116) (lf 1777873) (lf 1777873)) (lf 3457353)) (node (node (lf 24741897609229) (lf 9150512897748741242926) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458688525) (lf 1157560357721391178) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443662547) (lf 115462009143366) (lf 16443662547) (lf 16443662547)) (lf 3441023))) (node (node (node (lf 81000834017446539126980612) (lf 7895990173451506008088) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11363464596172608782372) (lf 9298140911126400680014) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16443449557) (lf 9224470992137856385036) (lf 16443449557) (lf 16443449557)) (lf 16980549821)) (node (node (lf 30238650327059) (lf 7600842270470639566876) (lf 30238650327059) (lf 30238650327059)) (node (lf 11585104751533025091634) (lf 945844441963970574) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9224371956933029675210) (lf 945853783786012694) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3440927)) (node (node (lf 12080971941) (lf 9371765736944066543656) (lf 12080971941) (lf 12080971941)) (node (lf 1564857) (lf 1157536166317735978) (lf 1564857) (lf 1564857)) (node (lf 136355549610152) (lf 93469628776486) (lf 136355549610152) (lf 136355549610152)) (lf 3490133)) (node (node (lf 103915460010125) (lf 9371765743541136310324) (lf 103915460010125) (lf 103915460010125)) (node (lf 43435743043599) (lf 9126985736) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389566549) (lf 137454926381166) (lf 8389566549) (lf 8389566549)) (lf 6420241635954756255760)))) (node (node (node (node (lf 1630345) (lf 7895909108658213191704) (lf 1630345) (lf 1630345)) (node (lf 131403384971431) (lf 9150512902146787754038) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125297862) (lf 9002956938666584981512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1684415537923153974)) (node (node (lf 9961593097067841052682) (lf 7600896311467144855576) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 65424767508503) (lf 747686057956655112) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568621101254) (lf 9076545759876487626766) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 1056881)) (node (node (lf 119859250970780) (lf 7895963155152276619294) (lf 119859250970780) (lf 119859250970780)) (node (lf 4094124077) (lf 141301337702422) (lf 4094124077) (lf 4094124077)) (node (lf 8523604059) (lf 6567788577942053109796) (lf 8523604059) (lf 8523604059)) (lf 3457325)) (node (node (lf 11342766245) (lf 9372062974519473537064) (lf 11342766245) (lf 11342766245)) (node (lf 118211393167559) (lf 13288874054) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 97867943788586) (lf 1957999) (lf 1957999)) (lf 3408241))) (node (node (node (lf 9740205152083120300036) (lf 9371657641756916432920) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7583703057) (lf 8043681238323460374586) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 8781388846397831544844) (lf 14027448465) (lf 14027448465)) (lf 16712114361)) (node (node (lf 26939175854089) (lf 9298086838244058185752) (lf 26939175854089) (lf 26939175854089)) (node (lf 855785096552530086) (lf 765700456734605324) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14564368585) (lf 137448483930126) (lf 14564368585) (lf 14564368585)) (lf 3449251)) (node (node (lf 52228882882575) (lf 8043681222930297585694) (lf 52228882882575) (lf 52228882882575)) (node (lf 12684992669) (lf 765703206922960934) (lf 12684992669) (lf 12684992669)) (node (lf 14966972575) (lf 7453286336677250744356) (lf 14966972575) (lf 14966972575)) (lf 3375425)) (node (node (lf 1342104577746755594) (lf 9371783754641110941742) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1486237360290627659) (lf 1157536168196784198) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1144046262788145326) (lf 111062620389426) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3187075))) (node (node (node (lf 15944059559947) (lf 6420241640352802766872) (lf 15944059559947) (lf 15944059559947)) (node (lf 1378133375302656018) (lf 9372062992111659581512) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 133055269994707) (lf 115458116829196) (lf 133055269994707) (lf 133055269994707)) (lf 140204578660539)) (node (node (lf 14295474329) (lf 6420223628153316507676) (lf 14295474329) (lf 14295474329)) (node (lf 16711622839) (lf 1157516373229092878) (lf 16711622839) (lf 16711622839)) (node (lf 12765696389844770185290) (lf 801731996492808214) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3277079)) (node (node (lf 29140078370853) (lf 7600869298665473605672) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 1107976778603741222) (lf 12819292335) (lf 12819292335)) (node (lf 1712289) (lf 9224263839749136498724) (lf 1712289) (lf 1712289)) (lf 3293515)) (node (node (lf 97318390292645) (lf 9150548926545760272430) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832738507) (lf 1157559258746617938) (lf 14832738507) (lf 14832738507)) (node (lf 16577880243) (lf 137452242026566) (lf 16577880243) (lf 16577880243)) (lf 5756068777307456864272))) (node (node (node (lf 112711552966797) (lf 9371729699350954491928) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025331) (lf 9372081009808703979598) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106587159) (lf 9529638926) (lf 48934106587159) (lf 48934106587159)) (lf 69827243728959)) (node (node (lf 10256777031044749778962) (lf 7896026204447548293148) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 138001394393267) (lf 1157559254183215118) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869853) (lf 13556596758) (lf 6241869853) (lf 6241869853)) (lf 3178789)) (node (node (lf 1324087980348211239) (lf 7896044225443127574568) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1548473) (lf 1157559256062263338) (lf 1548473) (lf 1548473)) (node (lf 1925291) (lf 9076563787469136674854) (lf 1925291) (lf 1925291)) (lf 3539291)) (node (node (lf 6936768500368374268044) (lf 9371864822732938641460) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232104501263) (lf 91268592222216) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104933028083) (lf 8781560015069509140550) (lf 139104933028083) (lf 139104933028083)) (lf 9371729694952907980816)))) (node (node (node (node (lf 108862792384648) (lf 6641539518842936737816) (lf 108862792384648) (lf 108862792384648)) (node (lf 131404458746023) (lf 9371900852629469298742) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125265038) (lf 6272532573176966791180) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144050661371822294)) (node (node (lf 11745239183) (lf 7896107267041817853976) (lf 11745239183) (lf 11745239183)) (node (lf 65424633258023) (lf 1157533965012746248) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401673) (lf 7748398200965493506062) (lf 5973401673) (lf 5973401673)) (lf 2105585)) (node (node (lf 1279055281669775372) (lf 7527046288075924013086) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 4094074909) (lf 141303753916438) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 8781397866791225835556) (lf 6376054815) (lf 6376054815)) (lf 3227955)) (node (node (lf 97318121808009) (lf 7379535393577343860780) (lf 97318121808009) (lf 97318121808009)) (node (lf 117661570236615) (lf 13557047370) (lf 117661570236615) (lf 117661570236615)) (node (lf 69826438094895) (lf 111062083518506) (lf 69826438094895) (lf 69826438094895)) (lf 3506545))) (node (node (node (lf 11342651529) (lf 6715371531134182948888) (lf 11342651529) (lf 11342651529)) (node (lf 16174686383) (lf 8043708259921224646714) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 6272640659568023879692) (lf 16174948553) (lf 16174948553)) (lf 69827377979451)) (node (node (lf 79724190736521) (lf 9150548914451132366872) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287311014) (lf 891801246301208588) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564270233) (lf 9224317870850037137422) (lf 14564270233) (lf 14564270233)) (lf 3383707)) (node (node (lf 14966579343) (lf 9371873817837565493278) (lf 14966579343) (lf 14966579343)) (node (lf 1564735) (lf 11140382753) (lf 1564735) (lf 1564735)) (node (lf 1827033) (lf 9224173767756588924964) (lf 1827033) (lf 1827033)) (lf 3522881)) (node (node (lf 102266259734699) (lf 7896107279136445759534) (lf 102266259734699) (lf 102266259734699)) (node (lf 120410416455883) (lf 1157559257941311558) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657395039200477232) (lf 135251876560946) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3309947))) (node (node (node (lf 24740957921293) (lf 7895981166252251250712) (lf 24740957921293) (lf 24740957921293)) (node (lf 133603213615283) (lf 9372062994310682837068) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327403610195) (lf 137448349712396) (lf 64327403610195) (lf 64327403610195)) (lf 9372081034555501134010)) (node (node (lf 14228357272) (lf 7600815248872875294748) (lf 14228357272) (lf 14228357272)) (node (lf 12416524441) (lf 1157522970298957838) (lf 12416524441) (lf 12416524441)) (node (lf 122610245066955) (lf 1071947978161569814) (lf 122610245066955) (lf 122610245066955)) (lf 3490073)) (node (node (lf 3557138469) (lf 9150395800859894513704) (lf 3557138469) (lf 3557138469)) (node (lf 17114325167) (lf 1157522972178006058) (lf 17114325167) (lf 17114325167)) (node (lf 958501) (lf 9224281854147646013476) (lf 958501) (lf 958501)) (lf 3195219)) (node (node (lf 95119232770189) (lf 9298140893534214635566) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832738445) (lf 1157559260625666158) (lf 14832738445) (lf 14832738445)) (node (lf 9224480056519836713138) (lf 135253487173706) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 5829873768000938803216))) (node (node (node (lf 112161730035853) (lf 7896017195049270280216) (lf 112161730035853) (lf 112161730035853)) (node (lf 12148170917) (lf 9150666042126304673878) (lf 12148170917) (lf 12148170917)) (node (lf 65426781003799) (lf 6125057700878335901710) (lf 65426781003799) (lf 65426781003799)) (lf 115457138711701987074490430)) (node (node (lf 10330573028833030774806) (lf 9150485866255372320796) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 105015911276715) (lf 1157562552718147598) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369933) (lf 16509747222) (lf 8389369933) (lf 8389369933)) (lf 3227943)) (node (node (lf 161631833538599) (lf 7822320299542938452008) (lf 161631833538599) (lf 161631833538599)) (node (lf 1515697) (lf 11946696754) (lf 1515697) (lf 1515697)) (node (lf 16846250187) (lf 108862791794726) (lf 16846250187) (lf 16846250187)) (lf 3440993)) (node (node (lf 61026049810471) (lf 8043618185729653817398) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300559) (lf 97865662087176) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905641074869) (lf 9224444002425929318470) (lf 136905641074869) (lf 136905641074869)) (lf 7600977371862391160848))))) (node (node (node (node (node (lf 155659) (lf 6198808653873847435288) (lf 155659) (lf 155659)) (node (lf 97318524510375) (lf 8043681236124437119030) (lf 97318524510375) (lf 97318524510375)) (node (lf 113813078204559) (lf 130851011411976) (lf 113813078204559) (lf 113813078204559)) (lf 1135043461982617780)) (node (node (lf 43432789811215) (lf 7822239225953552613400) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443187381) (lf 9372063002007264231514) (lf 16443187381) (lf 16443187381)) (node (lf 122609976631495) (lf 7453223274187839537166) (lf 122609976631495) (lf 122609976631495)) (lf 9445881521099733975230)) (node (node (lf 972878685320454280) (lf 6420223629252828135454) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12550824107) (lf 141299189956630) (lf 12550824107) (lf 12550824107)) (node (lf 14832853149) (lf 1098987168514752534) (lf 14832853149) (lf 14832853149)) (lf 3195179)) (node (node (lf 100067236446375) (lf 9371864816135868874792) (lf 100067236446375) (lf 100067236446375)) (node (lf 2105505) (lf 1157536166854606898) (lf 2105505) (lf 2105505)) (node (lf 16174915757) (lf 135251071254566) (lf 16174915757) (lf 16174915757)) (lf 3211631))) (node (node (node (lf 40133852209157) (lf 7600770210677578252312) (lf 40133852209157) (lf 40133852209157)) (node (lf 8781505959783715651726) (lf 9150666024534118629430) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436448841) (lf 765688905285681164) (lf 5436448841) (lf 5436448841)) (lf 2039929)) (node (node (lf 13892837519) (lf 9371846792941266337816) (lf 13892837519) (lf 13892837519)) (node (lf 101717107957927) (lf 1157559253780561928) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385241) (lf 9224173755661961019406) (lf 5973385241) (lf 5973385241)) (lf 3252619)) (node (node (lf 1286285) (lf 7379508364282998194206) (lf 1286285) (lf 1286285)) (node (lf 12685107381) (lf 11006148641) (lf 12685107381) (lf 12685107381)) (node (lf 14967070927) (lf 93469494558756) (lf 14967070927) (lf 14967070927)) (lf 3424565)) (node (node (lf 11879653513) (lf 7600878309163263246382) (lf 11879653513) (lf 11879653513)) (node (lf 1477229061658451976) (lf 17248977012) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 132507191861423) (lf 137450362978346) (lf 132507191861423) (lf 132507191861423)) (lf 3342711))) (node (node (node (lf 1006739467) (lf 7822176175558769311768) (lf 1006739467) (lf 1006739467)) (node (lf 16174686353) (lf 9371909862027747311674) (lf 16174686353) (lf 16174686353)) (node (lf 50033618231379) (lf 7453250294686092181516) (lf 50033618231379) (lf 50033618231379)) (lf 1702428837122097210)) (node (node (lf 7674638256168252850316) (lf 9372080980121890029592) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639543) (lf 1071945231396356108) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978123) (lf 801730896981164054) (lf 67626206978123) (lf 67626206978123)) (lf 3293453)) (node (node (lf 270361) (lf 6641611585233067819048) (lf 270361) (lf 270361)) (node (lf 8523341879) (lf 1157533967026012198) (lf 8523341879) (lf 8523341879)) (node (lf 1810641) (lf 134151425392676) (lf 1810641) (lf 1810641)) (lf 3293511)) (node (node (lf 1417261) (lf 9371864819434403758126) (lf 1417261) (lf 1417261)) (node (lf 128657491869899) (lf 1157540566511796298) (lf 128657491869899) (lf 128657491869899)) (node (lf 1974449) (lf 9224443991430813040690) (lf 1974449) (lf 1974449)) (lf 3506557))) (node (node (node (lf 42334217805837) (lf 7527055291976643887128) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 9298122896727891165262) (lf 1482805) (lf 1482805)) (node (lf 134705007206611) (lf 7748542315054057996300) (lf 134705007206611) (lf 134705007206611)) (lf 14020102025498824769596)) (node (node (lf 30238650343447) (lf 7379472334386467536924) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576115755) (lf 891801246435426318) (lf 34638576115755) (lf 34638576115755)) (node (lf 14698569931) (lf 1125993373518610454) (lf 14698569931) (lf 14698569931)) (lf 3490077)) (node (node (lf 98967590600869) (lf 7896026211044618059816) (lf 98967590600869) (lf 98967590600869)) (node (lf 466993) (lf 891806195512819754) (lf 466993) (lf 466993)) (node (lf 16644964520) (lf 9224443983734231646244) (lf 16644964520) (lf 16644964520)) (lf 3391829)) (node (node (lf 97318390243469) (lf 9372062977818008420398) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028331806791) (lf 76974940848136) (lf 61028331806791) (lf 61028331806791)) (node (lf 8121131093) (lf 137453047332946) (lf 8121131093) (lf 8121131093)) (lf 7526983229984559317008)))) (node (node (node (node (lf 2483134469) (lf 7379400274593406222360) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221903) (lf 7896134305132256542774) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491847) (lf 7453376393276635529224) (lf 131406606491847) (lf 131406606491847)) (lf 66528440148023)) (node (node (lf 43433863536651) (lf 9297978751853001097240) (lf 43433863536651) (lf 43433863536651)) (node (lf 9002857885867424759972) (lf 1157502079175065608) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917878962176198) (lf 6272640660667535507470) (lf 999917878962176198) (lf 999917878962176198)) (lf 1056895)) (node (node (lf 14698373279) (lf 7379454321087469649950) (lf 14698373279) (lf 14698373279)) (node (lf 9224227824150620029098) (lf 111061479538710) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 1126010965704917014) (lf 1826911) (lf 1826911)) (lf 3326251)) (node (node (lf 97318121824421) (lf 8043744278822639026216) (lf 97318121824421) (lf 97318121824421)) (node (lf 179225630408775) (lf 1157559256599134258) (lf 179225630408775) (lf 179225630408775)) (node (lf 131957100478636) (lf 9003083055948826001446) (lf 131957100478636) (lf 131957100478636)) (lf 3309935))) (node (node (node (lf 40134926016521) (lf 8855148807692109463576) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288703017) (lf 9372080996614564446262) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 6272631652368769122316) (lf 14027448525) (lf 14027448525)) (lf 16712130805)) (node (node (lf 1187857) (lf 7896134288639582126104) (lf 1187857) (lf 1187857)) (node (lf 135802505322675) (lf 1157515273583230988) (lf 135802505322675) (lf 135802505322675)) (node (lf 14564384969) (lf 130851414065166) (lf 14564384969) (lf 14564384969)) (lf 3326211)) (node (node (lf 14832345229) (lf 7600959365160463040542) (lf 14832345229) (lf 14832345229)) (node (lf 12685058221) (lf 1157533966891794468) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 9076563786369625047076) (lf 17114587351) (lf 17114587351)) (lf 3473723)) (node (node (lf 32438747504683) (lf 9150404811357684154414) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 16778535034) (lf 1663051) (lf 1663051)) (node (lf 1144046262788374734) (lf 9076707904856236048426) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3449251))) (node (node (node (lf 5033287691) (lf 9150341748868272947224) (lf 5033287691) (lf 5033287691)) (node (lf 11289668611578937106450) (lf 9150539933640156676168) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 120410953392339) (lf 9224173754562449391628) (lf 120410953392339) (lf 120410953392339)) (lf 139105067163867)) (node (node (lf 5570224147) (lf 7600770212876601507868) (lf 5570224147) (lf 5570224147)) (node (lf 12416639157) (lf 88520215674894) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694859) (lf 1107975676205760534) (lf 67626072694859) (lf 67626072694859)) (lf 3490065)) (node (node (lf 1319065) (lf 7895990182247599030312) (lf 1319065) (lf 1319065)) (node (lf 12819325103) (lf 1157540564095877158) (lf 12819325103) (lf 12819325103)) (node (lf 2105561) (lf 7748524313849688014884) (lf 2105561) (lf 2105561)) (lf 3195211)) (node (node (lf 33538124898317) (lf 9298086850338686091310) (lf 33538124898317) (lf 33538124898317)) (node (lf 1495245659191222284) (lf 1126010968322555978) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16443662515) (lf 130855172161606) (lf 16443662515) (lf 16443662515)) (lf 3473791))) (node (node (node (lf 81000834017453136196747268) (lf 8043564126041450856472) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11363716799950966136868) (lf 9371927887421373104206) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443482325) (lf 9224479999337111142412) (lf 16443482325) (lf 16443482325)) (lf 9445872513900345000124)) (node (node (lf 47830836371475) (lf 9371729701549977747484) (lf 47830836371475) (lf 47830836371475)) (node (lf 11585104751533025091626) (lf 1157540562485264398) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1810525) (lf 1071954575231434774) (lf 1810525) (lf 1810525)) (lf 3473695)) (node (node (lf 12081004709) (lf 7379535391378320605224) (lf 12081004709) (lf 12081004709)) (node (lf 1564849) (lf 945849391041364010) (lf 1564849) (lf 1564849)) (node (lf 1958123) (lf 7453250308979743342630) (lf 1958123) (lf 1958123)) (lf 3359067)) (node (node (lf 12684992677) (lf 7822320306140008218676) (lf 12684992677) (lf 12684992677)) (node (lf 52232104534031) (lf 6567779555349635563528) (lf 52232104534031) (lf 52232104534031)) (node (lf 8389566517) (lf 135256305746036) (lf 8389566517) (lf 8389566517)) (lf 7600833256674315042832)))) (node (node (node (node (lf 1368207) (lf 6198817661073102192664) (lf 1368207) (lf 1368207)) (node (lf 105015105904783) (lf 9298086854736732602422) (lf 105015105904783) (lf 105015105904783)) (node (lf 8191291231262545068174) (lf 9076897037348888281096) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1684412239320891446)) (node (node (lf 9961593105863934074890) (lf 7896044216647034552344) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 34638307680295) (lf 765700456466169864) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568553951430) (lf 6567806580245934718990) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2105599)) (node (node (lf 14631256220) (lf 8043537107742221467678) (lf 14631256220) (lf 14631256220)) (node (lf 4094124061) (lf 141303216979990) (lf 4094124061) (lf 4094124061)) (node (lf 6376087583) (lf 91270471270436) (lf 6376087583) (lf 6376087583)) (lf 3506477)) (node (node (lf 11879653543) (lf 9372080988917983051816) (lf 11879653543) (lf 11879653543)) (node (lf 13893181639) (lf 17248600134) (lf 13893181639) (lf 13893181639)) (node (lf 69826572574799) (lf 7453286339975785627690) (lf 69826572574799) (lf 69826572574799)) (lf 3441009))) (node (node (node (lf 10268844169) (lf 6346436649659320827928) (lf 10268844169) (lf 10268844169)) (node (lf 11879702701) (lf 9150485882748046737466) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 9002749775282748817420) (lf 14027432137) (lf 14027432137)) (lf 9445854497302812229816)) (node (node (lf 44531361898505) (lf 9371873814539030609944) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651925158) (lf 801729253753634828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 9224281842053018107918) (lf 16711885013) (lf 16711885013)) (lf 3482023)) (node (node (lf 10551960982613844549654) (lf 9150485867354883948574) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 16980091053) (lf 1157518573862993958) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 7748434241857140441124) (lf 17114587295) (lf 17114587295)) (lf 3408193)) (node (node (lf 1342104577880973322) (lf 7527172397661583638574) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1486230763086635018) (lf 945864784204152902) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1144045712696787118) (lf 115460666966066) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3219847))) (node (node (node (lf 42333143932939) (lf 7379472332187444281368) (lf 42333143932939) (lf 42333143932939)) (node (lf 1378133375436873746) (lf 9371873843126332932172) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 133055538430163) (lf 130851279847436) (lf 133055538430163) (lf 133055538430163)) (lf 138005018534075)) (node (node (lf 14295670937) (lf 6641584557038233780252) (lf 14295670937) (lf 14295670937)) (node (lf 12416622761) (lf 765700456868823054) (lf 12416622761) (lf 12416622761)) (node (lf 121510733439179) (lf 11140382742) (lf 121510733439179) (lf 121510733439179)) (lf 3326231)) (node (node (lf 3020234789) (lf 7822230227550390878248) (lf 3020234789) (lf 3020234789)) (node (lf 12819292319) (lf 1157560355305472038) (lf 12819292319) (lf 12819292319)) (node (lf 9445732885817342951584) (lf 7748542328248197529636) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342667)) (node (node (lf 97318390292621) (lf 9371909855430677545006) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 1108000967859552338) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846315731) (lf 115462277578826) (lf 16846315731) (lf 16846315731)) (lf 6346364587667236257808))) (node (node (node (lf 94568470151309) (lf 6715425574329711493144) (lf 94568470151309) (lf 94568470151309)) (node (lf 103915996995749) (lf 9372026969911710318676) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232641470487) (lf 945833992576483342) (lf 52232641470487) (lf 52232641470487)) (lf 69826975227999)) (node (node (lf 10256777044238889312274) (lf 9371765730346996776988) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 12685107371) (lf 1107974028549603342) (lf 12685107371) (lf 12685107371)) (node (lf 6241820749) (lf 14093533206) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 1324087980348211239) (lf 8043618178033072422952) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1548465) (lf 1107978977626996778) (lf 1548465) (lf 1548465)) (node (lf 16846282987) (lf 97867675353126) (lf 16846282987) (lf 16846282987)) (lf 3318163)) (node (node (lf 1433647) (lf 9371873829932193398836) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 7748380183268449107976) (lf 61028197523471) (lf 61028197523471)) (node (lf 134706483601589) (lf 9002920943954426413126) (lf 134706483601589) (lf 134706483601589)) (lf 7527091316375616405520)))) (node (node (node (node (lf 1122313) (lf 6715326495137909162008) (lf 1122313) (lf 1122313)) (node (lf 131404458745999) (lf 8855401025763917086774) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092016033906830) (lf 6567680478356856487948) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1144050661371822262)) (node (node (lf 13892722831) (lf 8043681219631762702360) (lf 13892722831) (lf 13892722831)) (node (lf 65424633258007) (lf 909801896485855240) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901719) (lf 8781415869095107444750) (lf 8120901719) (lf 8120901719)) (lf 3162371)) (node (node (lf 1279072873855819788) (lf 6715398556030482104350) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 8389107765) (lf 141304022384662) (lf 8389107765) (lf 8389107765)) (node (lf 8523604047) (lf 9002758795676143108132) (lf 8523604047) (lf 8523604047)) (lf 3277107)) (node (node (lf 11879653541) (lf 7822320301741961707564) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 17248632906) (lf 1646665) (lf 1646665)) (node (lf 1648379043718479918) (lf 115460130095146) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3211639))) (node (node (node (lf 13490135177) (lf 6862945483724127797272) (lf 13490135177) (lf 13490135177)) (node (lf 11879686313) (lf 9298086856935755857978) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 91268860657676) (lf 14027399313) (lf 14027399313)) (lf 68727731871803)) (node (node (lf 97316511015053) (lf 9371909843336049639448) (lf 97316511015053) (lf 97316511015053)) (node (lf 1107989974220161190) (lf 1157533965281181708) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711884953) (lf 9224443971639603740686) (lf 16711884953) (lf 16711884953)) (lf 3178761)) (node (node (lf 14966841503) (lf 9372026940224896368670) (lf 14966841503) (lf 14966841503)) (node (lf 4228341815) (lf 11141390374) (lf 4228341815) (lf 4228341815)) (node (lf 1827025) (lf 108862657576996) (lf 1827025) (lf 1827025)) (lf 3162439)) (node (node (lf 1053944579064430763) (lf 8043681231726390607918) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 129207314800843) (lf 1107994370789785670) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974511) (lf 137450899849266) (lf 1974511) (lf 1974511)) (lf 3342715))) (node (node (node (lf 42333143965709) (lf 6641611576436974796824) (lf 42333143965709) (lf 42333143965709)) (node (lf 102266796671155) (lf 9372081008709192351820) (lf 102266796671155) (lf 102266796671155)) (node (lf 1531274456747122770) (lf 7453376395475658784780) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 9372081034554964132026)) (node (node (lf 116560313417880) (lf 7895963154052764991516) (lf 116560313417880) (lf 116560313417880)) (node (lf 16711622825) (lf 9529729038) (lf 16711622825) (lf 16711622825)) (node (lf 14967070931) (lf 1125991174495322134) (lf 14967070931) (lf 14967070931)) (lf 3375389)) (node (node (lf 3020201989) (lf 9371756729744811786280) (lf 3020201989) (lf 3020201989)) (node (lf 17114325151) (lf 11408850977) (lf 17114325151) (lf 17114325151)) (node (lf 16712081609) (lf 9002956954059747770404) (lf 16712081609) (lf 16712081609)) (lf 3227987)) (node (node (lf 11611234469) (lf 9371927869829187059758) (lf 11611234469) (lf 11611234469)) (node (lf 990906280989769868) (lf 1157560360137310318) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007157) (lf 137452510462026) (lf 2007157) (lf 2007157)) (lf 6420169578360718196752))) (node (node (node (lf 1171471) (lf 6863008534118911098904) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 9372026971011221946454) (lf 134702322573477) (lf 134702322573477)) (node (lf 65427317907479) (lf 6272631653468280750094) (lf 65427317907479) (lf 65427317907479)) (lf 140204578889967)) (node (node (lf 84628054252200188107210760) (lf 9371846795140289593372) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325107) (lf 91270269943830) (lf 12819325107) (lf 12819325107)) (node (lf 8389369885) (lf 16778215446) (lf 8389369885) (lf 8389369885)) (lf 3260711)) (node (node (lf 100617059377319) (lf 7896107275837910876200) (lf 100617059377319) (lf 100617059377319)) (node (lf 1515681) (lf 17248436274) (lf 1515681) (lf 1515681)) (node (lf 16846250155) (lf 111061815083046) (lf 16846250155) (lf 16846250155)) (lf 3473761)) (node (node (lf 34637770743823) (lf 9297996782744185028662) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967751) (lf 7748434226463977652232) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135043461982863572) (lf 8781596046065551425610) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 9371864802941729341456))))) (node (node (node (node (node (lf 141838208024580) (lf 6346382606463792283672) (lf 141838208024580) (lf 141838208024580)) (node (lf 97318524510351) (lf 9150485880549023481910) (lf 97318524510351) (lf 97318524510351)) (node (lf 131406606491851) (lf 134149546344456) (lf 131406606491851) (lf 131406606491851)) (lf 2023543)) (node (node (lf 43433863553039) (lf 7896026202248525037592) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058213) (lf 9372063014101892137072) (lf 12685058213) (lf 12685058213)) (node (lf 135804653068499) (lf 7748371179367729233934) (lf 135804653068499) (lf 135804653068499)) (lf 9445881521099197104318)) (node (node (lf 12550660253) (lf 6641584558137745408030) (lf 12550660253) (lf 12550660253)) (node (lf 138001260109995) (lf 1318934) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832804045) (lf 1107994367903711254) (lf 14832804045) (lf 14832804045)) (lf 3244331)) (node (node (lf 1384489) (lf 7822347321140702724136) (lf 1384489) (lf 1384489)) (node (lf 9445588753034933305504) (lf 945853789087875122) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980222125) (lf 137450094542886) (lf 16980222125) (lf 16980222125)) (lf 3244399))) (node (node (node (lf 40134925950981) (lf 7822131139562495524888) (lf 40134925950981) (lf 40134925950981)) (node (lf 8781505959783715618958) (lf 9372026953419035902006) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965261) (lf 9395421196) (lf 7583965261) (lf 7583965261)) (lf 113643749955258445950812216)) (node (node (lf 13892968591) (lf 7600977376260437671960) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669491) (lf 725157614727577612) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901705) (lf 108861181181966) (lf 8120901705) (lf 8120901705)) (lf 3260675)) (node (node (lf 1548445) (lf 7896026205547059920926) (lf 1548445) (lf 1548445)) (node (lf 12685107373) (lf 11007172644) (lf 12685107373) (lf 12685107373)) (node (lf 17114587355) (lf 7305676355290286866468) (lf 17114587355) (lf 17114587355)) (lf 3359031)) (node (node (lf 12416524425) (lf 7822239238048180518958) (lf 12416524425) (lf 12416524425)) (node (lf 14027399367) (lf 16509747233) (lf 14027399367) (lf 14027399367)) (node (lf 140203773485263) (lf 7453376411968333201450) (lf 140203773485263) (lf 140203773485263)) (lf 3375481))) (node (node (node (lf 2885787659) (lf 7895963151853741735960) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 8855419042361449857082) (lf 1466419) (lf 1466419)) (node (lf 1522263958689046546) (lf 9224137725765430362124) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 1702429936633724986)) (node (node (lf 7674638256168252850312) (lf 6198817663272125448220) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639541) (lf 1157559254048997388) (lf 8120639541) (lf 8120639541)) (node (lf 52232909905995) (lf 11006148630) (lf 52232909905995) (lf 52232909905995)) (lf 3211535)) (node (node (lf 270353) (lf 6715398561528040243240) (lf 270353) (lf 270353)) (node (lf 8523341871) (lf 909818394999078950) (lf 8523341871) (lf 8523341871)) (node (lf 2105565) (lf 135250937036836) (lf 2105565) (lf 2105565)) (lf 3342663)) (node (node (lf 26941055131661) (lf 7896134300734210031662) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 1157555959674814538) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 9076897060438632464434) (lf 16577896691) (lf 16577896691)) (lf 3359103))) (node (node (node (lf 80999653353768227677749252) (lf 7600842268271616311320) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64325524299827) (lf 9371909873022863589454) (lf 64325524299827) (lf 64325524299827)) (node (lf 14832804051) (lf 9224281840953506480140) (lf 14832804051) (lf 14832804051)) (lf 16980599029)) (node (node (lf 47830836387863) (lf 7379481341585722294300) (lf 47830836387863) (lf 47830836387863)) (node (lf 67624193450027) (lf 1157533965415399438) (lf 67624193450027) (lf 67624193450027)) (node (lf 16846119123) (lf 11945787414) (lf 16846119123) (lf 16846119123)) (lf 3359007)) (node (node (lf 98967590600869) (lf 8043600163634562908200) (lf 98967590600869) (lf 98967590600869)) (node (lf 96718788214909369626001440) (lf 891806193365336106) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16107765928) (lf 9224480012531250675748) (lf 16107765928) (lf 16107765928)) (lf 3424597)) (node (node (lf 11879686309) (lf 9372080992216517935150) (lf 11879686309) (lf 11879686309)) (node (lf 44535523106831) (lf 7305541231908302716936) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121131061) (lf 134156391448686) (lf 8121131061) (lf 8121131061)) (lf 7600770206279531741200)))) (node (node (node (node (lf 1171593) (lf 7526974227183351070744) (lf 1171593) (lf 1171593)) (node (lf 105015105904807) (lf 8043708257722201391158) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405532684431) (lf 7748542312855034740744) (lf 131405532684431) (lf 131405532684431)) (lf 69826975031351)) (node (node (lf 43433863667727) (lf 9371765728147973521432) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 1157503178686709768) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101266) (lf 91268994875406) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1056893)) (node (node (lf 12483543196) (lf 7600815249972386922526) (lf 12483543196) (lf 12483543196)) (node (lf 1548349) (lf 141300800765974) (lf 1548349) (lf 1548349)) (node (lf 6376087639) (lf 1108000964973576214) (lf 6376087639) (lf 6376087639)) (lf 3391789)) (node (node (lf 101716168335525) (lf 9150548923247225389096) (lf 101716168335525) (lf 101716168335525)) (node (lf 179226167279687) (lf 1157560356110778418) (lf 179226167279687) (lf 179226167279687)) (node (lf 138554170245292) (lf 9076870032243798425638) (lf 138554170245292) (lf 138554170245292)) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 9150296712871999160344) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703085) (lf 7822320309438543102010) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 90169349013516) (lf 14027448521) (lf 14027448521)) (lf 16712130777)) (node (node (lf 9346855575561) (lf 8043708241229526974488) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418983) (lf 747686058225090572) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885015) (lf 134149948997646) (lf 16711885015) (lf 16711885015)) (lf 3350935)) (node (node (lf 1302559) (lf 7822320294045380313118) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 909817289648668705) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 9224137738959569895460) (lf 14967038111) (lf 14967038111)) (lf 3506491)) (node (node (lf 1342104577880981547) (lf 9297978763947629002798) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 50033081294923) (lf 17249026170) (lf 50033081294923) (lf 50033081294923)) (node (lf 1144046262788374702) (lf 9224471008630530801706) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3473785))) (node (node (node (lf 5033517067) (lf 9297915701458217795608) (lf 5033517067) (lf 5033517067)) (node (lf 1378133375436881971) (lf 9150548940839411433544) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 133605361377491) (lf 108861046964236) (lf 133605361377491) (lf 133605361377491)) (lf 139105067032763)) (node (node (lf 5570453523) (lf 7895918118056491204636) (lf 5570453523) (lf 5570453523)) (node (lf 12416639145) (lf 141296773808142) (lf 12416639145) (lf 12416639145)) (node (lf 12765570287955625001034) (lf 1125990074983677974) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3211543)) (node (node (lf 1319057) (lf 6715425583125804515368) (lf 1319057) (lf 1319057)) (node (lf 12819325087) (lf 1157555957258895398) (lf 12819325087) (lf 12819325087)) (node (lf 1777825) (lf 8781541981979301953572) (lf 1777825) (lf 1777825)) (lf 3244363)) (node (node (lf 90671650296583557193433100) (lf 9371873826633658515502) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027432139) (lf 1157562556744679498) (lf 14027432139) (lf 14027432139)) (node (lf 16846348531) (lf 134153707094086) (lf 16846348531) (lf 16846348531)) (lf 3506559))) (node (node (node (lf 95118293082253) (lf 9150368770466037219352) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716973740197) (lf 9372026966613175435342) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854716114) (lf 738668406630432782) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2089087)) (node (node (lf 47832447049751) (lf 7379517370382741323804) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916399648939) (lf 1071945231530573838) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869909) (lf 1107983372787269654) (lf 6241869909) (lf 6241869909)) (lf 3490079)) (node (node (lf 1368103) (lf 7600896320263237877800) (lf 1368103) (lf 1368103)) (node (lf 1564833) (lf 1157540564364312618) (lf 1564833) (lf 1564833)) (node (lf 2056427) (lf 7748398214159633039398) (lf 2056427) (lf 2056427)) (lf 3391835)) (node (node (lf 11611185293) (lf 7896107282434980642868) (lf 11611185293) (lf 11611185293)) (node (lf 61028197556239) (lf 90169080578056) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727329169461) (lf 137455329034356) (lf 68727329169461) (lf 68727329169461)) (lf 7527055287578597376016)))) (node (node (node (node (lf 1630351) (lf 6346391613663047041048) (lf 1630351) (lf 1630351)) (node (lf 131404458746027) (lf 9371873831031705026614) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781587041621250719886) (lf 639588114377064460) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1684415537855774774)) (node (node (lf 9961593105864873598986) (lf 7600959361861928157208) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 34638307680279) (lf 801729253485199368) (lf 34638307680279) (lf 34638307680279)) (node (lf 1777753) (lf 93468018163726) (lf 1777753) (lf 1777753)) (lf 2105597)) (node (node (lf 14631256222) (lf 9150341752166807830558) (lf 14631256222) (lf 14631256222)) (node (lf 8389107771) (lf 141303619682326) (lf 8389107771) (lf 8389107771)) (node (lf 6376054863) (lf 7305658340891777351716) (lf 6376054863) (lf 6376054863)) (lf 3359023)) (node (node (lf 12416524455) (lf 7527055302971760164908) (lf 12416524455) (lf 12416524455)) (node (lf 14430052551) (lf 13556596769) (lf 14430052551) (lf 14430052551)) (node (lf 69826572574767) (lf 9224173771055123808298) (lf 69826572574767) (lf 69826572574767)) (lf 3457393))) (node (node (node (lf 11342585993) (lf 6420223625954293252120) (lf 11342585993) (lf 11342585993)) (node (lf 11879702697) (lf 9298059835337991585850) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 9076536751577721241612) (lf 16174948557) (lf 16174948557)) (lf 2056315)) (node (node (lf 82209907429036952849072140) (lf 7896161310237346398232) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107989974287311026) (lf 10805673996) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14564368537) (lf 8781596013080202592270) (lf 14564368537) (lf 14564368537)) (lf 3514795)) (node (node (lf 10551960982613844549646) (lf 7600977379558972555294) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 16980091037) (lf 801732003941990438) (lf 16980091037) (lf 16980091037)) (node (lf 106390194915959185433296928) (lf 8781451909986754379812) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440961)) (node (node (lf 102816082665643) (lf 7600959373956556062766) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486237360156401674) (lf 1157540566243360838) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1974385) (lf 130853829984306) (lf 1974385) (lf 1974385)) (lf 3244411))) (node (node (node (lf 15944059559941) (lf 7527046284777389129752) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816619602099) (lf 9371900864724097204300) (lf 102816619602099) (lf 102816619602099)) (node (lf 133055538446547) (lf 134149814779916) (lf 133055538446547) (lf 133055538446547)) (lf 138004481663163)) (node (node (lf 14295670941) (lf 6715371533333206204444) (lf 14295670941) (lf 14295670941)) (node (lf 12416622745) (lf 1157518572252381198) (lf 12416622745) (lf 12416622745)) (node (lf 14832853203) (lf 909818389160312854) (lf 14832853203) (lf 14832853203)) (lf 3408153)) (node (node (lf 3557105701) (lf 7896017203845363302440) (lf 3557105701) (lf 3557105701)) (node (lf 17114325175) (lf 1157562554328760358) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 8781559996377811468324) (lf 1990891) (lf 1990891)) (lf 3457357)) (node (node (lf 11879686315) (lf 8855419035764380090414) (lf 11879686315) (lf 11879686315)) (node (lf 13758980237) (lf 1157560358258262098) (lf 13758980237) (lf 13758980237)) (node (lf 16846315699) (lf 130855440597066) (lf 16846315699) (lf 16846315699)) (lf 7526956208386795044880))) (node (node (node (lf 112160656195725) (lf 7379508360984463310872) (lf 112160656195725) (lf 112160656195725)) (node (lf 12685058227) (lf 9298140915524447191126) (lf 12685058227) (lf 12685058227)) (node (lf 65426781003847) (lf 1071934784021905422) (lf 65426781003847) (lf 65426781003847)) (lf 115457138711704186634616894)) (node (node (lf 10256777044239291965458) (lf 7379535384781250838556) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 138001394393259) (lf 1157560353694859278) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369941) (lf 15972810774) (lf 8389369941) (lf 8389369941)) (lf 3309861)) (node (node (lf 161631296618535) (lf 7527172394363048755240) (lf 161631296618535) (lf 161631296618535)) (node (lf 1548449) (lf 1157560355573907498) (lf 1548449) (lf 1548449)) (node (lf 16040943819) (lf 7748434242956652068902) (lf 16040943819) (lf 16040943819)) (lf 3375457)) (node (node (lf 26941189349391) (lf 9372026952319524274228) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300615) (lf 8781397851398063046664) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104933028053) (lf 9224281872839343685702) (lf 139104933028053) (lf 139104933028053)) (lf 7896026197850478526480)))) (node (node (node (node (lf 13745036271621) (lf 6862900447727854010392) (lf 13745036271621) (lf 13745036271621)) (node (lf 7010555477762724118670) (lf 9298122883533751631926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465229) (lf 78074720927756) (lf 5436465229) (lf 5436465229)) (lf 1117028513516011702)) (node (node (lf 96217938927759) (lf 8855337958876459368472) (lf 96217938927759) (lf 96217938927759)) (node (lf 65425170161687) (lf 909815644542287880) (lf 65425170161687) (lf 65425170161687)) (node (lf 5973401625) (lf 97866064740366) (lf 5973401625) (lf 5973401625)) (lf 3195139)) (node (node (lf 1279072875734892573) (lf 7379481342685233922078) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 4094009373) (lf 801730896981164065) (lf 4094009373) (lf 4094009373)) (node (lf 6375989279) (lf 9076545771971115532324) (lf 6375989279) (lf 6375989279)) (lf 3309875)) (node (node (lf 101716168319113) (lf 7896107278036934131756) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453641) (lf 14094180434) (lf 44535120453641) (lf 44535120453641)) (node (lf 1648386740299874350) (lf 130853293113386) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3252619))) (node (node (node (lf 13490266249) (lf 7379454317788934766616) (lf 13490266249) (lf 13490266249)) (node (lf 11879686289) (lf 9371873833230728282170) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 7453232280287582666764) (lf 16174948497) (lf 16174948497)) (lf 69827243499579)) (node (node (lf 114908697059469) (lf 9298140881439586730008) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515577) (lf 909815644810723340) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 9224480000436622770190) (lf 1794139) (lf 1794139)) (lf 3211529)) (node (node (lf 999903581619609742) (lf 9372080983420424912926) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4228341791) (lf 11141128230) (lf 4228341791) (lf 4228341791)) (node (lf 2105567) (lf 111061680865316) (lf 2105567) (lf 2105567)) (lf 3211591)) (node (node (lf 128654538801323) (lf 8855337970971087274030) (lf 128654538801323) (lf 128654538801323)) (node (lf 119860593524939) (lf 1157560357452955718) (lf 119860593524939) (lf 119860593524939)) (node (lf 16175194321) (lf 9002902918560800620594) (lf 16175194321) (lf 16175194321)) (lf 3391869))) (node (node (node (lf 42334217707533) (lf 6715398552731947221016) (lf 42334217707533) (lf 42334217707533)) (node (lf 133053122248883) (lf 8043744299713359953998) (lf 133053122248883) (lf 133053122248883)) (node (lf 1531287651155116117) (lf 8781541968785162420236) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 9298289549712696230074)) (node (node (lf 14228553880) (lf 9150341751067296202780) (lf 14228553880) (lf 14228553880)) (node (lf 16711622809) (lf 10805690382) (lf 16711622809) (lf 16711622809)) (node (lf 14967070923) (lf 11408850966) (lf 14967070923) (lf 14967070923)) (lf 3391773)) (node (node (lf 3557072901) (lf 7379517376979811090472) (lf 3557072901) (lf 3557072901)) (node (lf 9371806279240076607646) (lf 11409825834) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16174882985) (lf 9076743930354720194596) (lf 16174882985) (lf 16174882985)) (lf 3277139)) (node (node (lf 103915460059277) (lf 9150666020136072118318) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 1157562559160598638) (lf 1695823) (lf 1695823)) (node (lf 8389599349) (lf 130855977467986) (lf 8389599349) (lf 8389599349)) (lf 6715317483540607893520))) (node (node (node (lf 25839664226315) (lf 7379517368183718068248) (lf 25839664226315) (lf 25839664226315)) (node (lf 16443154611) (lf 9372081014206750490710) (lf 16443154611) (lf 16443154611)) (node (lf 65426780905495) (lf 6567779558648170446862) (lf 65426780905495) (lf 65426780905495)) (lf 140204578824383)) (node (node (lf 10330573028833030774792) (lf 9371864809538799108124) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 138001528610995) (lf 141298384551958) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832853205) (lf 909835981346619414) (lf 14832853205) (lf 14832853205)) (lf 3309863)) (node (node (lf 11745435815) (lf 8043681228427855724584) (lf 11745435815) (lf 11745435815)) (node (lf 2105529) (lf 891810593559330866) (lf 2105529) (lf 2105529)) (node (lf 15772246187) (lf 115459861659686) (lf 15772246187) (lf 15772246187)) (lf 3490145)) (node (node (lf 61026049810447) (lf 9371783759039157452854) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967695) (lf 108860778528776) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135043461982863540) (lf 9076743951245441122378) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 9371873810140984098832))))))
set_option maxRecDepth 524288 in
private def p30800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x259c4b2876712c519ee4b989750ece25c2222c95912aa1d9c4ab40f180420d84078811486c31a34348899281e30b8400f8021016602d40a3807d0012002c222836101e2046c47188dd11aa235c46f849d068a0a7c2f18f0b0bba23842c9866d06160892078c00b00061b7c37086b10d661cd439283670cf609ac14b80f104aa1b3e72686ce8cf725741a2894e86c30d8447288e311ba235446b88df0c16127418c88d1036e08942c9867b0f9623be31486b30f55239618d895912b6255c279849d11a7047429b86df0f821de2222c147088a234c18d811b0dbe1b8435886b30e6a1c941b3826b052e25ac1a3894691a7236c04388d2888b2514043895286c7052475f84970a76150c2a684b7097612f4258813f06760d3c1aa835906ba0d8c08480d111ca239c222868d0d22294a222c8ef09de11144f78ef1140523be4f88ef11409239e52689ed14021a4477848e5946a1a445178a3114661d9e277844486c70cec1b1896d1302257c46c83150d220b1422eced302350d8e070833b06c6239c47788fd11f223ec47b860d0d1a0b1422e816311ca0c4c0d68367039e1cd4387c7c10e1d11763108d4686c70db419d836302361b7c37086e30d621acc35a87350ef21d9c389899b02c6267427c845d03a2267c4d0869108e526764ce8a2f137206b40e7499b8352188400c8d3d1a8e2ca423f8367149e0b14501436386da0da41b1831506460c7c5178a31146a28dc4cd84f908fa058c2ee81a9051a3bac3364f1d89da1414284882b104e11162878444867b0cf47784f1b86f60dac03e8f191032021c41281971e193c660db817f043d0a7e348826d0e461ac439a87a906ce0a7c3134f178abe16ba38ac7151045111624c84450a6e117478ac7790ecb1f043b2477f8d6e1dfc29b4f13869a207c19d835306b620744198f118d1a3bc238ac4f50e293c3e29d84149e1b0e5400d47118d2e1a64418882f09ee0c842f084a308be07443b387ad0e211d66197823d02c62caa38ac1d1079a1c543c087589e170b043078f0986ce3a74783c7331e0b1f243e34f038f6a1b3a780c68b0d2a1a5c34c8833106220bc1a38eff863a0b1c77ec5e31de53bee4318087112d3be6305860f11753bc618882c104920d9c778826a9def21cc04388b49deb217c04388829023217404388789013202404388109de709b41b38ef18e461f0439a447d8d22117c3b286b10ef21ea429b847d0c4d246611e823712323b2c18c826d0e461c9435886b30e6a1c441b381fd039d3bbe3058d4696572cac59383869ddb15bc2c74eeb85fe0aac774c5d704c52ab62b0882e955708f41968163155a2aac1c34ee7847a0cb40b181f29dcb053475f854d070d3b8e2e785589dc315f42ac4edf82c63b76196828c9db70b5406c4ed9865a08f41c34ed78ade156276ac893010e2182485c90b05b6207a769c6e506ce1adc39c4b5b909e3b044c14b5996b62d641c34ed18cfe16ba599cb33166a0e1a767c2811d9b063c0b54ecb923e3b0440c4e69889639a43674ec985b63b12763c78b0e113b1625b8ebe9d8709ec06c4e27876a389c0d94ec1829a12ec0824ebf829a041275ec3eb1b951b1e36387b50e991abe35781769d7739a437c4eb98e9e1d7275bcea90e813ad60048c429d6739ac2254eb18afe1562757c5d3159230dc13d80e101b205ac25b82db02093ab62bc85589d57025c37d8ea98f3e1b2223ac57f078911ce23a84730a6d1a8639f86a10e9a0ed2753c5750ab13a96316861e9d4719f43114ea18d921a9437d81769d3f1a3428e867a9d3b1a3433d4e9b8f821b7a74cc75d0f6f1e7c3db4e9783b601d274ac5d30ab13a4e12e82630ba6175c13d8d669d23389c7164e8f9c6206c2746c6e30d6a1c4c0e84e319c621c12745c28b02d93a2637e86d38f161b4a56bc1fb04022b5a725c5d11c951d163ba87449d0f0ee4742ce2703691abe380844b0d5e1d8a741c04b03f206d2740c6af0e1939fe38586ab800e1aa635586a89c3f387c1c64e7d8d5e1c0273dc701072239e635787469cef1ed43634e479c8e05ea73ac69b0d32158c2b2839d030e0e340bb87450eea1bfa739c18702f139c62258e6f9cd60e42736c69b0d2a16b2735c73f1cd31ed43ad474f8f3e1d3a733c29b04a939962eb85589caf1a6c34b8e569423166c2cb8a109cc70a6c23b8e529cc3178c2f08e5f84a6397672884489cb71dd43b04e598f161d7a72bc1dd0b15289634d86990d2a28ac5128595142539560fd81b09ca7112c12a8e518ec21dd438f4e4f840205ea726c7b50e31392e34c869506fe0dc4159861c9c9305e4723c6f90d421c6412a424d8532093438c87b50df205e2722ce0d0e31390e14c8b1a8de71ecc3794e3f8d361a5c2c4869b0d2e15442a38e3e9c8309a412946c18f661b0271fc58b1c7b078c1ee4e3b8d321a5c23485fc9c731e2c38e4e37800e1d3c71ac79f0d4538ce01c80c69c6338340bb4e2f8c1e2792716c04f076d38ae3068a709c0f013c7034e298ea60ee2713c70b0ea71dd43a94e2587d2388e1dc8e218722387e70a874c9c3b1a6434a84890c35386e34d869513ae27742ca83b89c33383c0da4e178e1606d270ac7b50e7d1c1e3cf870694d329b42cb8a689c27123430d4e1182f6383e3828e0d8f6a1be2705c3e90721382634d8695042616ba703c3e90771381606780cb1625) (ReplayFast.packedGroup 6 0x2156098881986361a4422e467b810e021440c44f9815a0b6c76d40ad81e2008c00f8021016a051c004801d015a19ec41f890d11b23afc0998497096e12f44bd898109f21a44469467b815a03c400f8021003a3b0440a80850cf6210a408c34d070d1f1e2e485588cf73b0440880da839f0e4c1d5411d885e1f1a056c0f10046007c0598147015a01f4004800b023a19ec4108083026204cc0428863112e203406c889f039e0da41b8835b069a0d4c47141cf839e2aac42a489f846e01d4087889d869a3c623d3c73f071d19ee33d811d01e2008c00f801d0f4d224629285548f4f036c087834d1022169e2d383408cf719ec004800b0f4d219e29185548f4f02b43d38c2f033a0a1c55b8ab9070d217e29f8541070d214628383dc902310bc25987c7872a0eaa3d3c075047a058c1968b2a8cf7047406c45f78a4a10bc1b8836f0a020eec2aa83a90829169e04380851d95157e21a83950a4a11ce1dd8414888b0d6c1a6835308890d06412808310cd0a4e39a8366849b03bc44141cf846e0c7c08d86dd0dbe1b8c35d86b10d6a1f1c39a8713039e06ac10f822502fa164c2d5887f114a1a3474e829306cd04f640e808310bd04760788023015a01f4004800b003a3afc29d854b096e12ec25e84b1023a04f41b680e1049a044408782fd06960d043108c4918b20a745038a030c1228221a0c07500ee058c1dd81a900321052126c109069a043a09ec01d1d7e12dc2a6814d01e2008405680090016038476c8075027a043c1708009001630bc13280090006063413d8c49049a30f209ecebf096e038446a8ee4823b02b408e813d06a2043a09ecebf096e153429d814d01c23b6403a8111021e04f432985ab0d0d04f675f84b701c212c425e854d0a7604440878653064a1a1434386070b4e0d0430f825702790d06757813d837e0c3208ecebf097612dc2a6814d015a042411b835b1dca038476c828700ea30ba084c109010e021448f4109925a020c4db40f18046007c01080b3016a051c03e8009001605240788109057e0dac09f850d0a5214bc2998535023a041c09e88511092211c41e868d068218fc23982d3059a213441c86090622144e33b84f39e0e0d9a239c8510d1a211c3b3884510760cf406b8838827b0dec1b5814700fa0b5416782dd088a230c09e817f044e087c2bc855f0b5904f60a388111dea0cf476a411d80fa05241b5813f0a6a14bc29485390a1a0dfc1b981471db620144288849108e1a342798767023a211436e86df0d761ac43b687790a6e11cc24e84d1109a18dc31c85f7109d04260788023003e008403e801d11a20d541ac8109107e20dc0438843072a061400d41098cf623441ae835906aa0d3c1b88369067603c40a48023003e02cc05a814700fa002c09e85330212235c452889110c621fc222889d0d1a18fc2898129113e155424b88f71142182c16288bf0cee1f1c35d87330f4e0d9c31383130bba3b7c42a48f7896a12bc44c87671135227e289868d0862227c2cb867911cb1f1c35d87910b71235e2178395082a106c2bb8f16827b234409e801f01e223441ac83551dea0d7477b80231df619ec00488d7095a12e477c88e18c421ca246bcef71dea158446b88090c161ca2404c6210c3a17441cb848c8e53049462c467b91a20d741ac8355069e0dc419d80f10292008c00f80210166051c004867b107e2014428883d107620dc3468315010e046c42186dd0dbe14cc21786bb0d621ca439a8367058a0a4442682eb097218fc31d85551092140c427467b91a20d741aa834f06e20da419d80f10292008c00f80b3028e002433d88e3101214cc470480986ba0d641aa834f06762022471c80d114a224443f868d062a046c36e86df0d761ac4394873506ce0b1414888a105d618dc31f863b113a228c2fc85030cd9238647084b301b523862178555022a13fc06d4809828e3bd477d8ef71daa2024346831502361b7c358873506ce0b142b088d79162021c4374445888a2292468c0f10292008c00f8021016602d40a3807d0012002c09f85390a7e14a429785330a6a234408388d711c2214442488470d1a1d9c06b884491c30cbc1c382371df6238c2b088e104b2186c0ca82ba91c708dc76a8ef7065e3bd42b08ef9117e04943108c4b186e0a640c68c40917f098c74985cd0bae18fc31d866d117d235e0a388d710722144421883d0d1a021c19e88371076060c15982bb11bb174c13048d791ae237246fc8df06c523760a388dd046e204476a833d1dea237c470c1810565237e13085d303020aea46ec127070d234603e8149027e14d429785290a7e14e428680f1003e008405a8147001219ec468880510a22124423868d09e61d9c08e88450dba1b7c35d86b10eda1de429b8473093a134442686370c7e18e42fd883d109e0c9433648d78d1a230c2b088a491a3002c00480b3003e03c433d80ad00fa052409f853f1db201d4299814711ae08dc40488d1063e3a3408d48d78012002c1c388d5850e30ba468c853010e2162461c68d0d22230a3e5c2e904a91e0e35c87828cf703c406c45f78bee19b2222c68d06c10d8e0be82b286c321fc43b833d112103c60a4812f0046008405980b5028e01f4004800b003a0d8c15f836b06e60dec1bf82d705b60b4416f813f0a1a14e4294852f0a6614d41b080f1020e034c222867b067a)) (q (ReplayFast.packedGroup 6 0xd4c43f831581de226c1cc830f82fe006a126c68b0d2e1a6445188a101ae0cec44c4181846e052c43b844503020e1c34586970d32228c77f88a083030ca419b88a30d1e0c6c1b0411b803a002c00480b50166007c01180f1015a04240a5811b065e0c3c126854d095a12e40c08237070e0d6c1a98621062a221c45e8ef90e510c561ad83530c4203bc447888b0c121ca20c0c08300fa169c43580ef030204f2126c085026604c40a3807d062a093434586970d32035c1b1845d116222cc455833b89460cea1b1c3630d321a5431084f3110e22f477c86a489e71a6434a80ef111e1b44445435f910a03bc45b424d846e0cbc0a5838706b60d341a985611186093422e88b51126220c458860b058a035c45584a306be22bc28285230aaa10d445384f50a6e23bc3bd424d865e052c11b838706b60d341a9856111860934217829701ae13b444388bb117a225445b88b909463be41af44ed81de22143b38888862b04cc04181470b4e073c43580d710d2126418a868b0d2e1a64438886f0677178427b831f8a6e3c5422f4315885e0a5c43687670d221584437430f865e052c0a3807d063e08dc1b1881d061e153425684b9070e20a4417835b0c1a2382187c363103a0cec412845d10521584417860d062a0c3c414433b86c6207419d868b0d2a1a6434d8833105e20b428e83450c1616544728e9c86770d8c40e8237065e052c1c3833b06b60d34419881f0a3a13cc2b0882f0c16035c41384a309da0d7c415850510cd0d7e34684ef0c7e14dc1af867689e70cbc0a58237070e0d6c4198363103a20a4307856111c113b628e868d086a10ec411882d09ea165429b8e9d06bf3c143bb431f828e01f42d3831f0a76153425684b9096620a441788270d221d9c41584f3030220bc414881d0c1a13b41af44f3904e052c76c88170216207c2af83130e290d7e085835e89db10bc1ca87290d02106a18fc42f039e20a42b0882f0d22035c413876710560a5c1b887110eb2205a0c0c3950302006a18ac6950c421a92187c82f0d2210bc14b882b0ece035c41342978296144a08dc01d0016002405a80b3003e008c07880ad0212051c03e811b026204cc042831f046e0a5c24b854d095a12e425984f3049a0c3c18a831a861f08dc0a584ed110e22ec45b82c10d2217a419e829f112a0c3c40844ed846e052c077888b110a1a44163850d0bd21d9c1c3847d111213d42fb8880849b22b41b1824c852f08dc27c84ed085e158422e836302960a5c44388bb0d220cf444a8329069a0e1c34a8621117a182c352429781de222c28682970d2a223c31086d18c121a960928aca852f052c1c3835b069a223c43e8609052e2224289c505112114361638691061e0cdc1b3888d0e6a178c358872304d913b611b814b06c6220c160850d0ac222c4348833d11260ca41c3869709da22ca286c35b069a22d4788889289f321e422e84f390f603bc43a836386a60d8a22ec42f0a560e4c2468493083617442d48558863f020c0a3807d0b4e217418f8497095a12e4259886b10de21a434882c70bd21d9c23e886d09ea157c432431f885e020c0998131028e15844378691058e073c43580ef027a117418f869710e213b618e8efc863f052c18f855488bb1414284886d0ece21a218fc49d058e1a44292853110da21cc304829710c20c5411e885306320d9c4778736852f0b1c348831e823700740058009016a02cc00f802301e202b4084814700fa206c08d81f5046e3c4c1b1881d155a02b40a580f1003e02cc0a3800b0006000434882c7067a0a5c40f809706521b241c386a50d2e1b4441880f3063a178c24e829e86c708dc0be8363043e089c15d83478af23a5214bc2c70d22052c19e881f06520e1c34a86970d3620cc418882d068a182c18e859509e63a7a08dc1470b4e3b2c08d84b301bd046e0a5881b1e0215844178691085e073c414811b052e3c742aa4297858e1a4428685250a6220ac4198609068e0a5c18a881f063f0c4431f8512862b052c194834b070d0a5e1a382c70d2208f41218817105a0c642cb8f08839f10bc0e7411b9036052c7808561105e1a44163842f1052127408d88270bd211f43b384ed112220aa08dc82f103a20a4306842f029614242aa853111c104260a38ebf1d82034406984970a86152c25e84b10236020c0988109046e0c7c18d8297062a0b041638a0686370d4c46f4315852e0c5418d8691149e03bc503431f86520d34772431b9de2239c1888a070bd23bca18ac9f901de28c214bc9e901de27ba084c147021226e44dd89a3138217a4163869108fa1d9c27a89bd136a0eec09283dc82373afc25884bd01a603447608931125e249449a85e9024e0b1c34889190ece3b94499833b021624ac1888ef2815b03c4011801f004202cc0a38009015a0afc08d8297107e243446c82d705be04c44a8881913010a5e15f82d505b60b7443b8821101a2154450411b815a0dec1b582bf01e2007c01080b3028e01f4004800b003a13e408d8815100a020c0988085106e210c135845d062a0c6c18f883d107220d416682d9036e20ec11280ef0b56211c256852b07262024249426b8d221a4c426855d1095046e15f814709760b5c16882df023604c4042811d12a6262440c88da8237231c483891712120c6c348811b0dbe1b8435886b30e6a1c941b3829704d5) (ReplayFast.packedGroup 6 0x1c406440b5816a0c8634c869b0ac902d605a83198b9638ea05ac6950d361a5c020858b06fe02d44f58edf04db17642ac40b58d2a1a645158697145a178c5d240418d2a1a645158697145a1a2c0208151016a27ac0b685e3063a0b1c2c1826d14161c9427d86b30f86199205ac041016a0c842b785710ae61a5434c8a2b0d361a5c516855106f20dc413d830d13fe0ca42f08a1b10a2164418ac1630ac902d62ab80b480831a5434c8a2b0d2e28b418a804113d6178c2ab85ff17490c562b885730d361a5c2a8854707060de40f983dd0b2101062b8856d0ae6155c34c86970a9a0dfc02085fd06322f6c18a800f024a3afc06d40418d2a035406b8041111d0c662b986950d3228ac34b8a2d0bc2178c50d89eb01aa035c447831900831a5434c8a2b09520b2c0a28697145a23d427e8323023e1b7c35886d701fe00743bc869b144e1a2c2a88385070601042c18a0b00ee109c0638537013a026450b851f125101062b98040864315bc2b980510d2a1a64515869b144e1a5c516837906e205440f7899902da08bc19081d104f61c4c18686b513fe1b8c19485e11436035406b888f11ea051427e812286532f845b982e91719010618c80510d2a1a645158697145a1a6c34589990b16164419085570aca158c0208ba50bfa17fc06a80d7111e23d40a282cb095213f431581231d361ea2020c6950d3228ac34b8a2d0aa215341c283830bc2178c50d89eb01ae01d402080c7002e008a18cc6970d3615442a3838306f207cc2c585910ae20f7218ac6950d36289c2a8853f07060dc42c98225083226c42cc8a16861f047c37286b70f8a199215fc5d70612098a14fc04d07690a5e5e083e917bd09ae174824d819e394a0e7c69b0d2e15b42c4418188960596003875f0f161a9a09ec7b30d7904ce3808e79071d046e1c183710032005c10f41098532391a078c4cd089102d634c8697051617fa059c69b0d2e15cc2c440ad847a058c0d44023886a0eaa010cc4303f230f200fc023003e008405980b5028e01f4004800b003a03c40568109057e0dfc08d8133102a20fc0418085106e210c135813d108a060424b84ad0972211c42680ef0ece20ec42482cd107217a423e84f50abe210209ec42f06fe052c28484b30aaa14ac12641338236051c03e82cf026604f4042816510fe0c5444b416585ba0b3c16a82bf02ca073c14b830f06be221c43d88bb094617a414f831910b60ca418881b711290ca616e88bb059e221c1bd836b043e08940c785ab0c423bbc45e430f895a117214bc2dd059e0b541bd82bf10f2220c45888ab0d22128c2f4833d053e224c18c889d10b1073e23880ef06be220c43a888b094617a423e869109ea13b42af888082cb0b74167837f02961424259829702ca10bc22e8555110e22ec2988621117a182c0e7416582ca22b214bc4b30a120b74167837f029611c40778883111610bc2aa85310c42223c30481cf824a30dc1ca818f003504f603e82dd059e0b541bd82bf028e208440d881d105e1a4419e890b027a209c25185e9053e0c6444e8816827b0b74417807d027a12744148165872e0c3a09ec50905ba20bc167881d05aa206c03e837f06f60dcc1b582bf028e3c6c0bf8817043e0c64185829f0bba178c336883082670b3c08d867b027a0d04099808301de218c43584ad039d04ce08d867b06820b3c09e82dd05aa0dfc0a38821103620bc348833d121604cc4138165095a20a43b3810b1055059621781cf052e20a43b3882a826719ec1a0842f059e04f416e837f029614242598555039e14c441488330c42183c394411b86fe0dec1b982bf028e0b5c16d82d105be046c1948133010a0cbc4a8895f13021a4419e896d01a625ec25185e9053e0c640b28940865f0b7c16882db05ae0dfc15f84bb01a60cbc21782970676073c4ab898f1316263434884a30bd213bc18f433b81de259c4a7896312d213bc25185e908f90cbe1bd8373057e26244a98961130e1a4425185e9067a0a7c4b7831902ca250a194c2df05a20b6c16b837b06e60afc4838909122e1a4419e80d31216244425185e9053e0c644818165836e04940b581f28237046c48680831291046e08d81470976034c0b28083128e03bc0e7894c82cb10bc14b8917122224540e786910ece244a08dc11b010602144a5411b920a021c4874109815a03c4011801f004202cc05a814700fa0024005801d0212046c40a883f010604c40998085106e210c0b283290d161a5c34c8b5b109a035c19d8844865309ac06b8181095a093642380ef1076060c78641659072059434586970d322d6c77f884c82cb20e441f842f029609ac0b288450302125c29d84ad0972211c42680ef0ece0b1c2f4883b109211f41a984f709ea213c420833707760e1c20c85a90416156415d85d305650606422842f052e073c4248767108d059641f84b3107e10bc0a585090aaa14ac42380ef10760d4c0938387046a05940928c2e8237052c0a3807d1d7e3b0406880d3092e14ec2a5854d097a12c4486895112f626044be8083010a17a434882c701de1d9c4a4897908fa257c4bf84f709ea0d4c4c18977066e0eec1c38419046a16ac105812502ca0aec1598c350b9a186a084c0ad029603c4011801f016602d40a3807d0012002c00e8109023620840418131026602144318897046e0604197824d070e))) (q (q (ReplayFast.packedGroup 6 0x50c34582c6823f050c16580ff0242047a07dc6950d321a6c543830f14ea128c34b8a890bc203ec19184fd02860464345811f01b61b7c01d86b113221ea4164862a861f1a6c34a83151506139434b8a89064613f40a1868b0a9a151c23785dd061d03ee34d869506321a64543838306e20de41bf80fb1dca230416584a9062a2a0c27284e90d2e2a2419184fd02861a2c2a6853f023e1b7c35887a90c5618a42ee85e30c0e27dc2ed848f04b21ad218cc6950d360e0c1b8837906fe03ec77288c10aa20e1402180c910020c5454184e50a9a14fc27d848d063229f4073893c862b1a6c34a83150a7e14445378371070a145449e80a5027d0c561d686970d2a1a6c544832309fa050c08f86dd0dca1aec35b876d0f8a133c2218314863314fc1b88385027e1a6c34c86950a9a147400b80151182123430d86da862b1a5c34a869b15120c8c27e8699150e1a2c2a685470cca17742f0846f14e90b1e348830e858b1a6c34b859081f71a6c34a869715120c8c07d86b109fa1b7c0a1811e81f71a5434d81430d322a1c36b82c5118212a416580fa858b1a5434d82c713ee1ea434c8a870d2e0dfc1b8869101aa2c5c53a827f09460c541628041056e171c2fe431586fe1a4458b83710d2a1a6434d8a870d16189c30382b700820c6423e42c78dae1a5434d8699150e1b8c46082c7094e29441c1837f06f20dc401e8ee4858f1a5434d8699150e0b1c34b8a890bc60c52373ca7d0c1a0102371c2c7028612a407d447d8d2a1a6434d8a870a9a14fc58d848f08f91af62b685ac8d6715b42d746a58d361a541c1837102fe087c11385790b5913ee34d86950d3214fc1c28371002e04fc49e86bd0ac629f41ca80e714de021456740438d2a1a6c34b8a89008613f435241238a9a005c00780230169010e34a86990d362a1c02188c1059612a434584fb002e005435986290c56181c2ee86db02451ace34a869b008623040a280510d2e2a2435987a88dc329d406b89f68db71a6c34a854d0a7e0dfc1b8849305761ad653e80e9008113ee34a869b0086230429f838506e204fc49e86b501ce29f435e84fa8d6b1a5434c869b150e010c46082cb0952051402886970d6a2a22368c6b70ed51af634d86950aa20e141c1839900260e5c53780c714a220040158085151d048e34a86990d362a1c02188c1059612a40a280510d2e2a2458b80fb0bc2178c36b8a7513ee1ac406b86df0246240235ac0fb0dae1ace35886df02461a9609289008d231a5c34a869b15121a6454385e10bc629d406a89f68cf707fc5a745f78f921c9a2d4cbbb162e1a6c34a854d0a7e2f4c246847914f9169e165862701fe1ec43c086da8ac32d8c5d181fb1681048e1918122865f2e345a8837f06e22c5c159832e8abf1a6c34b858a80870e0c1bf837906e2010c772451d8a9a14fc1c2837f06e23afc007813e8a271ae43b9450d8f221f2437344fb8d361a642a8854d0aca158c01f83aa89f3185c38c84f38f6a1e720c8c19102d513b62238e5104a1127634c86950c39125e37e8e3904a1034e266826a81a31a6434b80d301a2181223ec60d14f9109e34c86970d2a2a2c3068a7e86c3109c1b0445d87060dfc1bc837100223b92213c28b084e117400c836488bb1a6c34c838306fe06a42b244278d361a642138562888b2e3c7218b54884f1a6c34c803f0ac90d9634d86990aa215341d5856286c71a6c34c81990ac90cbe14c8040862b1a2c3d4862a846315e470441cf856a02de14d804080df073c03786970d36164434c8315016d073e03786970d36164434a869914b629744f983610bc602dc0ee81cf02d6064c5ed8b730d2a0e0c1b8822116a207ec4e240b78d2e1a6c197859080df014405b801d046201ba1b0c69b0d321a5c2ff85570b1108c634c869514b61a5c52e85e30bc227cc52b80d701aa23fc454814309fa0c8c09184a9059603fc090c6df0f821b5a05bc6990d2a296c34b8a5d00de178c11889f280df1a5c34d859103c6014434a8a590d16154429f838306e216240e78571024223fc03787fd028e08cc21585bb0f361adc36680b700fa089420c89c5010e2952090c6950d2e2974345814309fa0c8c33287c50d6e1b9409043418d6a1e5a118c6970d36014434a869914b6297452c868b0aa20e141c185e114ae035c06a88ff1152050c27e8323024612a416586df0d621b5c3c980ff0682261411880290b761ff421180c7013a29521a0c6950d2e297434c8a5b0bc2295c1bf869b0b22035c2a88385070602b403b8015018d0cbe1c18379016607ca021c69b0d3215940218562863b1e643a540b58d361a642b140418d2a1a6451586970a9a151c29f80b50082127425184a91442286c447846f01aa17fc2e3848e808302d434b86950d3228ac516854d0a8e01042ee85e108de286a020c6950d3228ac34d8a270d2e28b43458551070a0e0c02088f5028613f4191833d0cca0d9416482cb0f7e1f144b5888f0d621adc3c986e50b76048c214842b00a228243fc80430191010634d8697008216242c586950d3228ac513868b068218ac3d487ab0f621ac435986b70f7e1e5436d831d111e051407f801d065e1fe41afc233085616ea18ec6970d2a28b434580d301a2286c4f584f7063a19921a0c2cb058e223c06889ea867b0c8c27e862b0cca1ea419dc7c10f7d0cbe2a883850706) (ReplayFast.packedGroup 6 0x1b2a3fdc47f07211fe62e98e128f2b1a5c34a85d70f291c963928b568e031c041dc87310ea91fc649380850fed1fbe5aa820117b91f0e49d80830ffd1efe34c86950f7e38ac02047bf8c12183c509460d97962f8c3068b768d471a8c00347b18f62144a3dcc4e50789182e30589a48f6717844e8460b8d321a544e7860b13951ec63048a128f430e4430a87430f171e2c3d047af8f161ee23d5c7f3010a248a371c6e314cd1dce3b98bdc8f53169c3d48bde8f4f01f41b88383044e14fc2a8841b0a9a122c389872307ea169a3c3cbc10f0e2f8a3cdc7a716a91dae3cd876b17711ea634b869514ce299431d8305147119ee33d81f904022dc233dc67b16691e9e5a2847716991e761c88e150e091e6e1f783f517651e56183865a8f272d141508b0a8f0f11dc5ec4785860a070a3bdc53f0aa201f420d8bdf17722f1c3b983eb0eb11dce5dc847717a11dae1f58bc68d731ae457d44cf899e12a434b8041099e18ec51140438d361a5c0218a810c76291a3b3c3910b3a1cdc3a0475f8b2e165428943238d361a5419147598d2e1a545328a670c72297a27ec6970d2a13f42548a450c72290a388c71107211d2e36f87408e6f1e7c3c347298d361a545ee8bcb17ae0fa426687288e6b38dc1dc472994d2272227ec6970d2a13f4520472782f61aa600386a90dfd1c965c8829916391c8e1b8837f056a1a5c5ef8b4f17ba2e2c5e8829b08ee010450f863b0c72093238ac37106fe0ad422280410d2e2f7c5a78b8b162a1b740658a1f0c76391a378c37106fe0ad422280410d2e2f8c5ee8b55171e2c6c5e580cb07d21bc431d8a148e270dc41bf82b517722f045df8b450d6e2e02388c7410e1b19c436fc79f0f0e167a36ecbdd08fe2c5236dc6db0dbe2efa36dc6dd0db51bc634d86f08b4f1a6c34a85a7138d1bc67238a1100811b9e0fa8e468dcb072c0d946e3941a182c53146e18d361a6453d860b14391b7e5db847b16151b7623b847f162518ae23c86a4888b18ac57f8445053a2ce236dcbd708f22c6a36cc74507211b363238e9908951aee3ba876108951ae61b8837f056a2bc45698af715b61ade33880b68d6b11fc35246b18e1a191c39887bc8d4b0e44348c0070e7e1ed434f463d8f6a1e9a315c44505360a8458246298536391a0e7cb7707060dc41bf83791666073c5ac462797962ecc34a854d0a7e2c3c249847f13a9183602786970d2a273c4e6863b0c723a1a2d4c6710b3d0c3e34c8695061d169e533859714c10c3e18785a70c1618244d445a78d2a1a6418780410c1a27522ccc74d0b3e14763da87848a2739ec0bd44fd94ee18ec53c44fb8576098a267c697008227ec31c89fc895318fc31e803e894f128c536863b14d5128e34b8695147628fc31c8a3c88fb013c71344738d2a00fc4ee863d136511762ca87f1010a2482213c28f02f5108e74881b286c3166c2cc8042867b1fbc3fd808f0fc90cbe34c8695007e177c5384323936e292c2cb8a488633025c0038e350d910c562ce83b50ea61e32187c9ad1c5e274a165ce0f035d041608b84570a5e04fa01dc03b02090b2621f8245018d0b162168472828710d42808554826715b42da4121826a134428986f081f7172c2348454807f00fc00780fb007d03f62e7865a817304cc0bc40b58ba2387201fc0b501720e5416380b90286164c1ca80430d2a1a5c1628803085608cc0a3869915161a2c1c2854d0a7e0dc400e803f007a04fc4ca88c5127e0b2425485b90f2e1e643d786d90c5203f43038120858f15442a683aa818b2a6c0578abc81731a5c34a8a730172031416288030d360e142a6853f06fe0dc4082813f118a24fc0428a8f15e200a42d986a5132902e6062804308461a5434b82c5100608cc0a3868b070a14fc1b8801d027e24fc04285b901721e6c3c086cc858b0e142a883831c65031634b869500861a642a6853f07060dc42c9859913ce089c22e81830032231451688090189050e2a8853f072a106a090c0e7092629fa062c4930d2e1a5421380c514fd047e5c7824d17ad03462e38558818b03a458d406f8d721bc2021c11f00261a5434c869b150e01bc4808121008603444608145023e007434584a90b4e181c2a6853f06fe0dc400882bb09261b9a021c11f0242010c1c286950d36154429f838306e2003c0088013018a2bcc19785a9027e200449e8085010629bc4f1821f082a0c142728116824715bc32e411f8242010c091811f158d048e34a869b00de240406883650d2a1a6c460855107060e1402180c909f6200208fc6950d3615441c18385008603244008121154a02bc57981230d2a1a6c2a88383070a010c0648801024215341bf8361154a047c4c880291d7e2302090c6950d3601bc480869715121a6454385e10bc61b8208fc6950d3615441c183850086032440082c506c21a5c5448699150e04844fb85e3154a2b1c0578af301f7005c1b2406f80861a5c34a869b15121a645438551070a0e0c1bf837906e2047c0648ee51002230407d806f00ba2a34014899106c22b1c2f189f70b2204860598ee681f71a5434c869b150e154402180fb0d2e2a2409085e110a229d2090c6950d321a6c543838306e20de41bf811f1dca230416584a90d2e2a24345833c823f1a5434d801d0242230434b8a8909fa0c8c34c8a870952047a090c6970d2a1a6c544832309fa)) (q (ReplayFast.packedGroup 6 0x19e634686788b771a4c2dd40ff828a03fa332c68f0cc91a1e3c086ee89531cc425446858e621c82341c7310da919ce3ba86c48cdb1e643ab46358f5a1d22305c7c10edd18263e0872a8c0b1f243b645b98f3e1b0a2d3c7b50d7d14de3be85368abf1de429b44fb8eee14da1b3c73906cd001e34e800689531ab400344a78d3e001a09ac141026904de0a0813686bf1a4c1af40238966008a056c2d5015903260a780c8818f053c063413f829204fa227c6950d11107634c8634882f1a5434343658d2a1a12197c6950d050c8634b866c8593053c164430f84aa08ac0d942c586ce14dc3c1873a852f1ccc1b3426d84aa06d4115cec70e3908a61dc82239d72112a101c477099a080c0028e70840711dc2668e228333033c73140fd883a14f420b40b384460db411440738ae602cc03980c58ba21562039c0b30df20d8c0598073018a1c4c2ec80fc818b02cc03985510a7e03142bf819908361ee20ccc0c501661394062857f07861a6c34c854d0ac6003c01141058d920d8418740c58ae6031207ec37f06e20c1427d40c58aa201cc29f841301660e0c1b880fd044e031435c876b020a066422780730aa214fc209837106fe03f406282b50d721dac115419986e20dfc15a86970d2a0664101822b08e20e4439f87b50e9a09b45e587ef009a273c70d8639139909b6305867104020cbc5a882318b961562115c6c916aa1fbc73a420384622d3a0ccc6970082285431c8a0e820b0dc41bf82b5058903f62a880730a7e104c0d5854d018a124c07e8bc717ba2f7c1b8837f056a2d3c11880410ce601f434586c90e2a1b741f086e1045616e410187910f921c5a07ec37106fe0ad437884450d9201041f48671179d031613680b3816615f4062830b01f903161b1854d0a7e122c059857d0f2a01cc2a8837f06e20ad40628bb917022efc5a2829b0082201420986c9144a165430486e0818b031405984e90afa1a5c34a8320818b02cc2be87950c6e1a6c34c86e30ac615941ce81870db6111405c40b386c602cc1b18073018a2f045dc8bbf0ce22efc1bf837105761e4c02040c58d321a542a6853f018a155c7098105018a15fc2538073020a03142bf82970cba153429f848b0a8e13ac2a8841307060dc411385a70f361e1c73a8729040211dc57641058a7e031434c85570d2a153470986990d3615940cc854d0a7e122c2a380c50afe13ac2a8807308260412062c363018906660cc8364823f033c22340c5823e02ce06280b2894f14fc2a880730836153424582970cba129c5f187870d92060c2d344a780e60a5c2a3853f09d6153424586db0c09128e21585370efa1e643cb835e823f047c1b1c69b0d3215442a6856306c60eaa14bc5470a7e13ac2a6848b17ba1dec578411f8a7e01cc08f854d09160a5c39186b90f4e0fd43cd82011ce90a5e08f807306e20e0c1138784823f00542a6853f091601cc34d837f06e20a5c39182b5023e2d5c5c88be30f0e0a6c020875f1439047e14b80730a9a14fc245872306e20dfc15a854d0a7e122c34b84450db6010450f86710c7618e408f42978d361a641bf8371060a070415d856504ba003c056410586fe0dc40828723056a0a5c162cb5717222f8c14d84a2852f0dc41bf82b50abe0a5c1f48bcb0d6e2e1214bc54d0a7e122c36d8758820b151c29f84eb0aa201cc209854d0916129c1628787179e0a5c18281050f510b162a3853f09d6154403984130a9a122c254876107d20c141624761979611dc5e244a78a8e14fc275854d091601cc5ef8773094d1be62be86ca8dc71544039853f082615341bf8371169e2d545a48b5707d215f43ca82b50d92122c365c5d50ab11b263df86990d2a1b8a353c57303c6070232ec76b07d22ba2227c44f0ab1189e1fa8e708c0b1544039853f08261d643b5836107d22ba45e582110ce2189a2afc5470a7e18dc275854d09161e6c5a483e90eb113f635380068953151c29f863709d6129e18284fc894701045ef869b0d32154429f8413179e284414b87b081fb1a5c34a80fc858b128c25486970d2a129a118cb8b05362f72082c0a3022d01ce34d86950aa214fc11885790b5a16bc10c841500e6041416280b2870b02bc04a4105870a0dc472585d109ca0c1408244cf9c2a1c62162c073018b1a6434a854d0a7e1fe2059c6990d2a153429f837f06e20acc246862080e7154434a869b0af216b429f85af043210541ef82310d3203145698b45016613941e18563073a0e343a0879f0d92157c0fa81b7022e045409780731562011404b40b3846203145a286950d3615e42d683df0d2e2d343cd83910e7e1ed438c875b01662ce4067844b088e12fc22c82c506430c2c32e42c5969a2ce406786990d2e2d5c254825304ca18142ed855881671a5434d85790b5a16bc10c8231018a1e6c2a6853f09161e541828b5709fa0b1405940c58aa21a5434d85790b5a14fc2d78219082a07d41ef823106fe0dc440182b5100a39d45738bbf17822e0414d817b0dfe1be43ba87b50d961d8438c880909ca133c1708e47049e001404b8095025e03ec19081111776049413480c503462cb2404c29b00821a6434b8bb7019e399c254863b0896182451448058d2e1a5418584e90cb9200e34a869b0af216bc2d681f507be156473a85cd1776395c2ad8b2c90030a3c23885128fff3aac0bd47fd8eea) (ReplayFast.packedGroup 6 0xb1e2b8826b1cda00fc1c18371002e0b1a135c03f07060dc4135807308061014163c019044d09ae01f838306e2209c2018405044904162b88405008713a41e2403f807e15c40214041840205da01fc03f008202de2b98558816b15cc0f181be808700fc2ac4041808200fc2ac856f175d01063598ba30c6e0b1c359869b0d2e15442a3853f06e20104338801700321064194813f105e010c2ca845d13c22bdc31c80b509d6275a021c6370d2e151c29f860d139a02d431c84eb13910106021803f058e1acc05b8105002e02d41b885510a7e106409f832304ae0064020832904d62b4c57b82a1159d0ca62a883830026031a191c37106fe097c00c82ba84d71a5413587ab139d09ae34a83610f8504161b8803f058e1acc34c86950aa2153429f838306fe041400b80130032106409f8ebf018e0aec417861b139e248c43987f3072e0214191802b151d041629f803f0d321a542a6861d091e00fc34c86950c3a0b1c00c86b3002e151c31b853f09d61a542a88419105e04144ee8bcb099a2f5a05bc043007e098c1638019016d073e1a0835e816f02dc1bf8371057502de02186b30c6e0b1c2a3853f016a0abc275856108e5010e31b82c7016e010c3b58019039d010e1b8837906fe0e0c05b8b5916d618dc186803f058e1a6434b86950a8e14fc05a849d0c3613ac5b7828f08e213340678043049a112c3b1868504a2099413585e3065109ae2cb85de816f18dc16385470a7e02dc1358baa8c7738a4385426b816a13ac1358b9c816f0b1c3038671003202da194c5ff065109ae01f82c7093a1a5434c861b08e20a3c05a86b30d361a5c027826b17a22e241748e0504da0c3c12a8361038a1c7c2c887530bc30f1c1c9426b809e13341358b8b160a0334225875d0e9e0ee41b08e1a8727013c1da403f858e006401f865d058e15442a685470a7e2d041008017104900fe1638019058e1a6434a854d0a8e0e4c01f89e50c7602d42e385e08c772eac1c986990d2a279401f854d0a8e02dc2e685d90bc32e9423787b2816f2d041bf8371056a02dc5be43938cba1a6c34c86970a9a151c1bf8371072617242ea85cf0bae0ad45a08b7d175611bc5d2829b106226b42f089ae888b0c2c0e14393975e19741c985d308890e4e1bf837105660e4a2efc63b13b511163388baa8727197434b869b0aae162416386990d2a111405a85c70c4220cc41a8725072627844ef867b16f90e4e392869b0d321a5c2ca85df072627322efc5950d32151c29f86390bbe27644e583bb09d520d65c68b1705322d4233dc6390cf62c4c14c8b4c90671a6c34c89ab0b2a0e4c4d244458d2e11144d788330ce22eba419c44517c62e3c5aa8b1b0c76032c72348319432165c4d3406b808a01aa2dcc0450b7120be1c1837f06f20dc456b882f16651dae5bc867116ed178e06786990d2a00fc54285e30bc23974128467b819e18ec730465d8d662e8a1c9c3930ac50b1e32e86b3104e2ee41b18b4f0cf62bc434c869b0ac6003c163467b80e61dac33d8e74905f07fc0fd8ad28cbb1a6434d85650ac6209c03982c70346003c4178ad70cba2e52417c3631681197634c869b0aca0e0c1bf816f1cea06a4007865c8f9b0d043e6482d8ae20f5c1e043238d361a541918361137e16544e1482b808e06c2413c57100e61a6c34c86970aa215341c183790ac6162c2c4856507560f5c0d181f28d671a6c34a86b28b5716ac227480d8bae2032412cadf15c61552411c5d509ce1152410c6910719207e1ce8566903b189430a481b899e094240cc16902d60714132822a8f6b033c3da48179cfe06ca408c4e701f5203613d8260901311c4402c4e70f25200e14e80cb04a91c8e0e287228ff30a2c0b547ef865a08d41c347c995862b041c347c18aea086c76847bf9cfe06c20bac29b02e91ed614d82508f6309940b547ad8f161bf23d4c0cd08f60a8407b47a788ee0e3a377c1c50ddd1e7e13e825e8f3707ec0ff8d15002a32023bdc77b0ea91e661f487fa85a738e427e42bd85a61072115c1b30456094a15cc2bd06d60ae2090c51502411e5e25f84710f2514de1d2831d0a6d1e566bf81f919551e4e2ea84568f2302f403a46c9824a1adc08880db01c20be418181490d911b5636a844a8d430fa43508e0a8f0f0c2435b47838cde185a3c0c00b180904ae088814b025615523bfc7fd0e151df60b284468ef73a040d8477983fe06c23bbc01718dd1dd600b8c728ee7026409f476f854205ea3b6c0cd19a51d86092810e8ebf0f7c36d472f8d0e1cba3acc1f902f51d5e70881b08e93159c2b182dd0e7f12bc20e473b85c2043a39cc00b17e51cce13482508e630b8414782628e57175c753472983f206c235fc6150c221a341a286bf0cf11c8e0c381688e430fac71083b48e3b1aac38f82508e2b0be438a428385063b3238bc439018d1c5618183868e2712f406f46f1850e05b2377c2e103651b8e1aa813e80d702bc03546e1897e1ada36ec0cf1a611b6e33785b48dab3ae471646cf83ea06c22dcc0af00121a8c2dc806a8d930b5c1c346c584a606cc361c265038a05b235fc77f0f9d1ae62eb830904c118f631e84a68d6f049408a46ad84a21b3c07a469f8cde184234ec3eb07211a2e30b844b0cde12fc33041218282048222ec59b08b919762c9865c80770b6c01d468985aa3b6233bc68d0ced)))) (q (q (q (ReplayFast.packedGroup 6 0x2b32222cab5008a2b62209c39d030e15a215ac4430a9e15040a781490296053400280ab03ea043c24688b7160e11e4225875b1c1a05ec0d7c5e300a61fa2014c2b5005206bc2bf80c5173d0ad620981af0052111402287f1002e00542728bb510962e1c5ea837d06de2d2c15a829b17aa153c2a0814f02960e242458b1108fe20963fb805311e51fc62728aea8f931fc45064413805222b40d7c029035e011c209844586fa0ddc1c0836f09ca1f22209c14f02960f5c03b41af805213945b64029973200a402680e98a9e15042a98549104900a61be814f0292052c1bb838106de001425f80290b0606bc2bc8219038602ac0df82e1002a005c1ef80770826012455d8aa9155e1f2442580e90532095438c80c51c2a1fec564441383860b845e18445109622e20d7c5830a82053c0a4814b0aa6001400b8413015600540fa81af0292052c024810f109622da2c1cb5f009e2e621d9c8b3116106be5a38b0d021e212c1708109170500a61e381490296043c45d80290b2e2f0c0278b6c80530b8400b800f002a15040a7814902960ddc2a4836f097e13ac18685d9076602ac0fa81af009e22c403a8583152a0dbc1c0837d06ee2ccc5b28b010a9e15040a7814d16ea0aec249847f054200a20d7c14f02962da45a388b300ea07140d785830e0a2f24706889f02f50ece2ec854f0a820df40a7814b06de05341d98b69153e2ec458688b300ea160c5e482bb0926227c23f802984be221c3fb80ad0052259245ec62d0bfd0ece1ef83c7029e052c02783b311622c045b2874d00ea38543fd8b750b07160c06248bb8296052408782e1002e00542a0814f0aa6152400284bf10960c2c27588b9009222dc05583df08260ecc2bc8751037e031471c80e91176095445e8299168522de170814f029607d40db8075116d22f62a08553000a0f7c20983b30af21d343a88e151c72095406288bb05321fec5a948bb95fa399c58c48b986de0df400a82b3002e053c0a48005168e2ec45868bcd17060a64723825503ea1c6438d80ab1c2a1edc1ef83910ff6191c2388bc90cde174431148b7800a2aa45578109156922ce0278047157d22c6559804916d122be2908349026d22b60a783d710c522ae31685689153173412f48a785a60952452c1ef02d9228e13d816a91430e1c17882b68fd31fa407287d8913f2d1c1508b0c892b0fac3524491892a14ec248489d8a6a04fa0f3c1ed03ce0e1a0f2c1e503d60e1a44dc40507812266333865a827b15dc20583c0806704f4019489788f2111a44ac4331127149420d407987ae07bc03c489183260b640b5488d83b62232447c1a303ba05a2446c1bf03821ec41b1488b8afe0d6c1a881c2911315fc1a9834b038521fe298835706c921ee298835106c90d8e0ed836310f621fc0b64883838206fc0b4816d10fa0c94441487f864a21fa442c579037d220e1a6887f846e0e1a43ec16d05aa05a20cfc19f02d521ee0ed836305aa05b243cc4ab092521de0b4832d02d521d60c9816890e713342254871885a10622d5c5310b5521be266822890db070c19381be90d315e42da486787de0ee23c4c78b0f1121962be821308890bde0f082f70381218e0f1807890c30b3c428485d86aa14bc09f485b87de1b1e1dc86c7012d21562bc821310aa20f442cc34f027d20f62bc883c90ab14cc29a85b490a715fc0e04851847a0c9c1c3484f859e0e1a426c1930ad1212e0a4814b060a043a424c14b029a3b0a423ce8b08dd1bd602584a881d303a456c80450de903a6002814f0292052c42380ab01d2005c1ef8b031d2e2dfc55a80491706044425f84e510862e1a423c1b7108b05240a5810e908711e473840e9838a053c0a480ab07be03a240ac30d021d1bd60f18ab481d32c84000837d02960e040a68017001e00545818b7f152e06a459b818b01d21bd40b0826501b103a60a4814d1c2a38341c8817901d203bc40a4829829e05240a688ad0fb2021441448418bb2114a198c58b0b1a0cc441fc50b064120f610981c2907703dc1c886830e8d20e625588378a56155241ac4e3078520ce2eb82609063175c12f482f8532032c413c6a902f1204e255844d091d1fbe2ba87c68f8716042ac47b3842602d23d8c1bf069a07023d5c5bd0ef60d6c2d6477b8b7a16c23b5c5010a0e1152392c07b00ee08fc063471588ce1b2607080db05ae3afa359c56d07b61ac62de858c807f00fc3f7469b807e1b22095c03f02551a6601f8714828700fc0a14689807e1a222aac03f0aa90e1e01f83868d2f075c0df469585c2391a33dc4bf07be0f1233cc3c707be0f0232ec4bf08e918e639181ae8c2310141e2460d869219e22f1c8cf01ca204a2efc8cb01ce202a2cbc4e7022116562be830b038115863db8644817311fc15080b88aa3032c14c82508a9b15f42224547824a01ea29fc04b0129127609280e0876b13941e143838efe025a1b8c3eb1c3e0a7a1b1c1db02d10886338861082370a6c2894073809e3a141c9403f80e600fc0fa838306e2046c1b18221076a0f7c1b18b951cea2d0208dc073023600fa039c57300e638fa239c04f1d0d11760678e5e8647013c19143b58d361a5435e437f851e099412f437986161a9a1b0c1870f610ca62b6855886471dec1da42c7880a20b2135c6b1036901ce2b8803f07060dc41358e6d058e01cc11280150441) (ReplayFast.packedGroup 6 0x210a488c1970309243e157818487ab3944223412d87b604b403d43d187a20f52486c64f06560c8241bc3c50d5e20da485c359027d24260a6814b01b1241e11c80c6920b084c436490383e207a41c349018a4a1ecc43184330835225e066889691ff0abc12f48fd89fe141c1e1455184d2154241ac2690f690fe61fc83d1078119ee1c8867b0895138e271883501ce0f1247dc4bf11c923e6182826091ef013c0d948f5830e05da479c2e103ea070a32ec3df0cb90f561ea855491df138c44f48ed9d7e3b04258839a8d27036476280e08b07059422444a5819e160a07fc4a501fd128e34984a291430d2c4504495809a12521c1c04b07050d8e1a683628e43013439041b9864e06e2211c04f084501ae004806a91cf15d477141bd8ae606f2472c5d908ad06be2bc81ae891f15d424742ed83ba0bb23bdc56d0ef5204e29188128f5715b43d542f78afa0bda41ac57b1069238e2e78ea290d3084c43448e1860a045a01dc14d0075237e2bf83c28ca70d44329444586ba111244ec35d1139236e2bf81c291b3176413148d78bb2098246ac4bf08e2115a469c5bd0ac923461fa82010a25233e1b6837b0565232e17783ba918f11fc1c748c58a060c82325c32b0c960c8236bc1ef02d105f611b835302fa087a329c6530caf149c20b41b98cae06e418640ff81fe117c3b286d69187171c19441bd83ba06f22d5c65f0246173c2d548c18ade16f42ac88b90c92162245fc1490296044a45dc365117315b42de85ae916f174424484569167102c04048b18ba60ca21a0c3410b7522b63388616913f15c41eb83c29137173413f8260910f032c3554883834605a2440c62d0ac5218631685648447088c1db460d88ee046a191c3ef03fe0c8a2fbc5210c190a8e2bc80d0852f0a5c2fb82a2909f174c76b4839859a0aea414c4bf07890bc617882608e53012c39448258a461232405c1ff0b391fde2bf83c08fe708fc06447f1896e11ba3ecc5790432070a3e4c0cf03011dae02683ef077216c43a6801f1cee0252363c3ef04021b1a19ac335046a07ca39dc5cf0e5f15bc3304383870606d2357c3c3085a0f122efc56f0b92199c32f45b187de1cd20ecc30504f6097413085570f0a07040b5823506a6076442745838e361d74129844904ca1164070448b860a214a222c53506c90ef63dc84e50aae115a1ddc215040e0e1a1d9c261059a098a176c573110504de1a5816d10c205aa073c42d0baa1dac2ea879310721152040c5770789014e2248e990c8900ae19f82ed0e5e04da014c549029605242a08029088600ac275805307660c2c08740558326159a029c3790b0500ae015805307be00a400284bf10862c1a029c05300aa005400c87f080ab00ac1dd862880a700ac1dd83bd029e052c245889b00a62b440228077155d014e01583bb077a226c1c0836f0806089c014837d029e05240a5814d097e18a4040884b0386111417082b30b622a9c5668299049a1abc2ef80e700aa014c3f246af829605344408055101516c602285b11589122e01583bb091618a60a7814b00ed122e5a1802b077600a41be814f0292052c1b7814d097e122c55d884b16fe043c17082b316120a6412685df00aa014c3fa45b1800a01141008e4705322aa2247c67d0b59122e5b28047157500ae2b8802a856b09941708252835f084c2d84081856a2acc0258aa680570204416802a805b11ec126402b8052053c0a484bf005a005c00780ab03ea0054015402d8052110c2a7854106fa053c0a4836f005a01140258ac91566212c55a848f056e2aa423d829d0f9101fe0028628805b00b401485410292052c1b784bf154e2bd40238ad509d2212c1b28af915b2043c170807f000a06bc109862915a106be1c0836f044e2bbc33886cd08ee0064572407f829e052c2da8aef0ce223b402987f2805b00a42a0836f000a12fc0fa807f154e2bd40238ad509d2070c1b28af905c216d457786710d9a11ec566402b8d5e1cec1b7837d0576110c2a7854109160014015844b0eb63854706802d16a62b2458c81af02f500b60a7814d071e1fdc548802d005e1f623fbc14f0ede2abc54981af005a1fda357c36f06fa0aec221854f0a82122c0a7814b15762ef45848b4308f60a84412402b8886153c2a0848b000a00ac5de8b09168611ec357402b86de0df415d814f000a1cec225875b1c2a3c0c7068177155e2bf454981af071e1fdc01580f48e7711dc23c8b18810303442ac84bf0052174c2e780810886153c2a4814f029611bc1bb837d029a03a474b828d01b903a60a5814906ee0dbc40a40818b9e174c0a4814b06ee0dbc074808110290ad6023804515a903a600b8ab7008a03a2040c5d30886153c2a081490296001415a8015088a1fc42468081008a2b3423c844b0ec61a1439d81af829e05240a5814d035d02063f88aa71552110c2a78541029e05240a6800508f2123422588290ec61a1444387e901ca020449c48878292052c002873b8e7609523f8cabb008a2b9215ac5d3029e05240a58005056a2aec5a18b7f008a2b9405581f5021e2c241708108856b174c221854f0a82053c0a4814b029a0ad45578b37021e123457e82e108f206bc12642b58ba605240a582b50e76174c22287f100fe2b343f3c4790532093203fc14f02920224046807f0fcd1fc62e98445000a391c14c8aa9008a)) (q (ReplayFast.packedGroup 6 0x20560a4814b06ee0dbc2cb881494e32124538463b8c7606c2538ca7107020ddc31481f294e307141e381490296044408784bf05c229c253ec5410292052c2a48111021e0c2c2754a7b87ea0e4253cc5530a9238f253bc1490296044253ac1a90ad129ce0fc81768dcf032c37346558a8205240a5854909d619540874a7196be108c5cc4a6f80021d5a536c5d304bd1e7e2e6879e94d7063c137816a90a305ac428816c94d312fc07d4915855e245447f42bd89720af2532c52711c9298e25884b708a5182e0c9816a8c07058c301450b87ba142c2c542f385e620ca269c55f0c16134a530c5bd0acd168e1a9834b0b4526664a4899884af095c51e80d702291196232818292330b4448c4a5f83f605da52ec15b04a5296e153827104bd147e067800912690d9e28f83670d0e04d252cc4690306172c22987d10a461c4c249494782da251c0b44a578b9a098252ac4ff0a4e1552529c20b032a0612528c57d0cc1283610b8a0c841f15fc17d820f038528f62ec845491fb23f451e4a4f8afe06fa526c5d3055e188a41cc8d91072235a525c74d149314742d44a479cd203da4a5c94b021d2916087835504c5074e0c681d29487176412f45a38ae6070a0e9c1d302d109f617d830706c908962e6827d04be04dc13041838b9611520bfc62d0b8e00540c1817f0c3a21842d1835b04760892520c2510e3238544634a3f80ee10cc04e8724947b12ac41b4a3b89fe12ac29185548e271c4c3004a39869e0c32320c4cd0c8128de186834f022128d616c85689467367c1008d6a946307d43c24a2f808a26ea511c23514450e167548384945b068c451416782e607140c381669457049403d4a298dfe1c7c4c2c98502f5289e0228c2c92b71d1c3b1867a894701344ad4165819e05920a3c14709451b1e02686c689c715ec27149058af2241247fc5d111fd0fe62bb83f88487090c512c2d50351288e08b8359044d28862058a1f84321dea50ec0a5022d050e1d4814294370b5c1464a19812e12fc50bc2e1142b04bc08b4a13897e045a508c1f9009625c2502c0f5140a0942507c1f904d904260fc8108941b08241c346598cce1962505c5c7016d28260c986d6940f0a644e349838d520a64453898302f5281613280f901bd280e2bd87c6940307d41ef877a93ff068c0b549bf937e19424fec6671dd927ee14d875893f316f42b149f78cce162a40fc4471cd60e3a328ce151c1a0e3440f81768b5b0f1432885ac92d715ec4b540438af6010a4f9c1dd0b2917fe33385fe93e30a843ac49ef88ee0f54223875b0ec63834342868f0f6927b630a839d0c4a15a24f5c29904a21a3c12a45f38be6162a347c265049218e6739816a87ab11dc1ea8e6685970b2c13282530e321c6c70687070c7205da165c16b02da061c0e282cb02ed1a362b985711b4d190e346868f0c8527a626683e91085279e0fa88b893cb102c3bd465d8cba112a4f1c57701a122f62e388bc93c315c406845fd8b8e18b42fe49019202227a016c29d0059277e2e98eb093bb068c36b49db8ada163a4ecc6ff0081275e3338588938315cc4e049d58ae6078417a81c093a70a844e8c47b0ede273e3d688ac939b14b419749a58ae226924e5c5cd0ab109ae338826a9393071440b496992d2070240fc187103d271e45286d7128f09940c38946938b0d7422749c38b923b824e0c1e307ae16324dfc5b70b3926f62b787c693771aa472749b99c1a393a4dbc29b1c9d260627e8e39130220ba4b3c4cd115a259c22549b583ba3a2a4d9c4bf0bbd1ace0f186b2935f011c61049ad818e067436b49ab8a061622453c299114d269e0ff81b4934b0fdc200855507a613641e14961853225824d1c04f05d2229a4b0c2e912c1268626682e908e5267e02783b892df0ba4025896e933b13342d8c04d0b61266e198816c93331bfc0bc44178a5a105a365c5750d95265614c829d1b1526464c884fc926b012c49a499386c21ed24c8c6d301ed263e3c588ac931b013c0268c8c931701340248c18930f347c2e38d1c8fa3171c4c3406f80de1f424c4c57b1dc5261e3168600930b09544c1c1f505c2236a4bfc28b12fe3a2a4c0c36104a125fe0b581c5030e3a3a4bec1fb03621c8c0bb497b8c5a186a4bcc57b1cc925de2eb8ee092eb0a840bc49738af222324b8c2990e4d25be73f8e828dcf0a6438e43db816a1b9c35343d987b20f6a4b6c4e9113d1b3e0e286ce92d713a41e149358d5624d23dfc1ff0f7d25a60df86e785c21b9a4b3ce5b0f4525961a9821e92c70a64727493d8dfe1c7c49e817a92c307ec723495f91e605ea4aec29d1159256e1f58e2292b31e9430a49578a7604fa4aac2e90369254e10c80b48d231a44492495185c21f624a7c67d0cc124ce4998622929b332c2058c6e92970ccc0e04949808a1aaa4a3c49702f1251673b8092928711fc14e883a92830a640bd493f83ea05da49ec8f304a924d638587288ecf07fc1fa8766926719bc2cf47a99d121ea2498c92b01ee023c0bd492f9cde111a496c4791d66249227cc29d09f124ae23c8390925307ec3df492788f239bc44b416582ca225a492c479071d248e23b839090bf0e1c42f854f09190f6e1ed85549243049406d47178a8a141c392407b80ea1c5c03d490187ae2404416491f85ae24662588ebe922f052c0a78074922b0c9446c4913819a) (ReplayFast.packedGroup 6 0x133c4014a898a5e14cc1de40a18142241a542c23703520dac10f4a7d83f620aa53cc2cd11b6214c444803e94ef1ff429f4a55838a23aa525c11110b2045251fc1250d6e005c42c811094770dd41bd828c941b0c2c3ec49a5825e04424b9c91f01b5253e0928a3e92973af4655491b824a01d248bc8e50d3228f2484c7fb08fe1d0c3c5895c8c570334315442784c609742ab84270381183e13083b3007d146628c860e92070b3c1c345af8cfa15d42d748fd85b606a2478c35b06c90cd62c483350b1923a61b683649197156c6df48c985361c7245fc32b070d22be29384ea91430e4c0278e36911b172c234845290bf374c1748d9885bf0b7c25e8ebe807b00f476048578a0e10d41c5437788720dda33bc4bd05be1072307c60f0ced121e2e8848708ad2146192834d070d17be0678e391cb21ebc12984490bde191235ec5bd0d7916ae2bf80430a9a13a418585aa90970fa40fd84728eaf013c3ab462788ee189a0ddc37506d207040dd8579044d13e627c88028267191c0da866f03ea04ca3e7c4b9085e0e2a343c7cf0d0e22ba037c2e50a420ba409a806f0ced212623c8cfa908b13343f34843874e0e2a41bc3fd0715203e0c5800b0fb5201e0e5800d1cfe20aa3fbc0cf04a5127e24f855e8feb139c15f82570d711fce18288db007e122a3f5c04f008e30fa3f4c5290a5e23923f2c17b1d1203da3f1c30504c51f7e17a894a8fbb0fbc52583b88faf173c2ba894e8fab07e41c144ed819e036406d826508b213b23e9c0cf009a0fac43742259cf605da014c02904491e0e0148a0c8d3300a447e4695805220da344c02914a919560148a3a8c9700a442841438052050a1ecc02907b118a601489a48bc700a44b9455580522232271c02909c50f4601483d08aa700a4481454f8052232a0ecc02903b1079601481e48a9300a445041e78052079a176c02905d90eee01483ba826f00a409b40e78052039a1b1c02906c500fe014803e8a8300a434c442780521a221c5c0290aa90e1e0148386844713341114381857e175c184828f0f0619821bbc0710fe50dbe02683eb10410ace23b8720829f0f7c495414b89521d1c1c541498d561c7c401408787d60a7a02dc4cd076d015e325858a8053015c02d8ab700520f5c014808700b6245c55b405b80b62e7c01485530a92014454483dc80b705240a5810f05c2016a0a6c1cb0b71021e53c865480b7110c2a7814b0a92053448480db04ca1164237845d04fe2dea014c02912d600a402d802913fa1f74042c5d51dad016e02d865480bf109c131405b8292052c2cb8a7c8053016c014884b16bd017623c818080b7016c3148ab680b706ac1598029008e178c02f86551732016c56f8a77097e0214583814f029a212459381cb00ba038c04387d4810b053c0a484a906fa1d540fa83b907be02aa02dc05f173200a42f18047175a06ac583805b0a8217645d48b9f01070334266806588f6060202dc1ab00be195401485e30566016c02e81cb11d101760a781490296246c464805d0fc5016e032805b03fe0ca45d04065960e011c0a7814b029a023c042837d06de038c03287d480bf00a4159837715be017c2f1804706fa07d40ff808317420f7c20183811725178e00688e887032c1c37a87470ff622c45d4437780be011c0a78149002a003c59e8a9900120df40fa81fb0156102c5d0405f960e03345448b9e80b72c1c023814b029a06d41be83830e0a038c73b853f010e017c02d408782960534403805d10ad020e028808303560ddc1c0808680cb01943e9437d8d56385a02dc05b101d0dbe583814f029205343f280e30fad0ace170884480c30f7c3fd40578292052c3f54029960e0df40a7814b06de2dec065802905662cf414c85e3108a0b844538077156e01843fa805711e101860a7814b00c201643ef45e38292052c45f4029803200a2074c3df0e6900a6583814f002a2b7c0148b99009a2dec065814b17260fac53b84bf07721d54254807700222a1455b402996f62c1c06580e906fa053c0a4814b06ee0e041b7814d11be1fdc27284bf00520f7c5cf8a8f15be1a540fa88db05c2210c59e801910be2e4c23c8181049a178c3f4807700ae2ada421cb070fce08045c9840317411a5658380e916f6032c46f84bf0fee0f7c2728b9f151e0e041b7884308062a4459e822705321a5446d4a9181d21fdc5838b7b0196237c27284bf0032210a1c2c3850d45210e5838b9f07be210a547cb07002e210e4218b92951b172c7584a898292052c5444a8b87be1ee2544c4e50221265e18388d8926f11e44ad48e990922c9a3edc6a902ed0cf62bb8e94810f21240f94083829e05240a587db067a020c4cb805b11d1020e0418087126d2a1e14782e111b123364668e82950b002454c48159d420252169ce4100160b4a3f6c18b02ed1fae25f81108fc30b4c12947dd8a9e1524237814b029a036a3edc14f02921f843f687db00ca1f8c04787ea8fb7053c0a4814b0fba023c3ed47ed8292052c02f808500ba23223f0c7e100ba20523f0c14f02961fb403287e08a83174c2a04a838b9e3b5a2a0c5d10b9e1502540c3ef03fe16a253fc193030929c62e8832891d71ca4466ce0f0eb122fe0148110902b05240a588eb010623322a0c54106ee15241b7830d09d622fa32aca71102a15040a4814b0a92044427586551dad))) (q (q (ReplayFast.packedGroup 6 0x2d56192830c840f081c6be4b538396063a5a8c299169f39ec0bc4b4d8ba2115434c8ade8bdb07fc1be4053819e17b42f880529697013c0da462987be16a2204c5d10c361a2456f43fb87f610221dfc4e50c520efa565c4b3095a2102483c439120d1a5609780aa8c531014565442985b21cfa1e9c1fb0f590f3e1e785710c520f021e7c57107a60f3c21486948eb336f43388db68dd3170c3a446098212366a269c4ef09a514563428802867f172c19443358ada04f43bd85bd0f5608640f38334862701340fc87570eb223343ff83130dfe0cfc3a986ab133e0e4c28a84f1026a048437480cf0c1108a60678228969311e425145ad9cfa3a0439840e181c216b406d4b478a4e1af25a2ce0d12e916d61b2821f0b692d0e1e983cf0715042617480cb02111eb615087ad0edd2d0615089750f5b1eb430b4b3d967a00340048bee967b30bc0058be491db364c64f81f91ae916b616b88ec88072a641c3414388061dec35e85bd167a050c47885ad1529050e20186bd167a15dc04083c10652050c30c89f8967b100c293808080d70f1c0354b398c622cde0d388d2831f07ec7088a7c831b06340c78386966b05a40b581c504ca2a7a599c29b1451214623b869c840f361c2668d7e807f081c10a803f10a20702102c20505de0e1a596c4b510810f7621683dc96570bbc593c697070d2c8602686aa963b383c0d947319d061cc43ac486f819a21ba178c27705e12c6e46c825711ad2c661fa879d134d2ab61f58202917f0a6c17488cc915f033c3e147e589e204823e1c47712b51c9e2388aac896313a408b431b896210a216ac34d117d0b3e16a885083bf0b3c18d41bb83be06ea358c4ad091917860cb86310aca155c3e188748a0b1dec09e83df0bc104f62b686b0820f0f5c09e40f780961b9a047c04b03f21f6a046c3ef03fe11ca045c0ab020e01da044c0890fca03dc41d86d3011a13f2044c0890e8e0e44047808b0e4d022673e84a9011205ea222c445021e045c28288ae962f1abc58b83c2881310241c54b1787a60e2a58ac5711d292c4e3bf853e962338345484b0f80162faa499c28f12652c362798e590d151ec614c87b095fb0b8425f87d692ab013c4aa4a3394662bf46474a33946607e40ff8d8092e725cc07046578c5a1de430f83570cad2c2e14481a1033a0e1a344c4b30d112c2608f8e5112f52c1e00b8022887710ec1d54aab86da2aaa403c047100d1c4e235871292e3032c4b849458012251242dc04d10b516661f785988fbb01343ee4691819a1a42496c0cd12592a562bd8558948b0bf45224961819625824bdc0cf04a11de62e3897a8a33012c3bc4345868a1462503c04f036124362808a9490af12cc42b45038a0624324e2c5351389215600a885493d7032c4f549ef819e27ba2d6c5770b59229e0658a0687ab033c1ea466b8196229a0bfc17f030914b630f852d0c390a26144866b11792c160278734960712cc2e88489074e25ec34484569603081434b4831832e18cc2b247b1853a361232ac8310ca900be70a838f1c1a3c0c07a802f02f108e605982390f62089a575c52b0a5a16d2343c66715d517de34385f695fb2bf46564aff85360a7466d4afd83f6325a31dc04f0c752bee205804295f3072c5634af7847a159a51dca3b0d252bd614d8cfa95e7343c14d8cea95e312fc7124aef8196033c6874a0f8096283a576c55b1bcd2b266158c25182e2b246114aeb86b60d3432d465f8cbe149c32d4ae9869a00fa2ddc35b007d10a62808523071508be11784290b752b9e244839a95cb13741c5460f860a1e1430781c094af135c233845085530ac4154838692e725cc229427984e609e41c340dd84fe295c44680dd01f50196066806495c715fc0624a49934e07fc524870495bf174422b4adb838a220a56cc6d7006e01e21b1c6a706c602d256bc30b0fad2b562de818710c12b4e00281fb1c32297a568c30504b92b3e0fc8e310e512b3600486aa959713941da83bf0aae10041fb845508ae292c255850907152b2602580411c1e1de2563ca5f1c1e29f2562c29b02f12b0e23f82a111a110d621a84b907552b0623b8e70957f002c35544f789ee19921aac355070d2af6640818b17d120c629e854b09192036406827b026e20c232cc5c90ade196255dc3f5124d27a606689e8957315c43dc44178c3e18741a8841685e709dc17940d9824a036206ec44d0216037255bc2af057d2ad61b5837304e20c32054c5330152242a42cc52f10b12ace4a783c0915309a438e4837881a20da223c507071505162e38ea4814310cc050414188ee111a079c0cd028a050423c84a71e0603ca40dc27f115117a606784770f420e4449785e9103508ee2ba848f0b6a08ec4b24aaf84f6174c557827b11b92ac613f8a5704be0b8414788cc955f04dc12f4aad897e128a1a5c34b06aa043a555c85106b2043a554c287070d2a9e145860a954b0a2c23485cb0c020b7c06f4a9f8006000454dc2e904550b262b6882d07ae07bc03c840b0592163254cc19d02d116662cc8866952f152c7874867809a219a4a2c045015e251425343078bae0c1a3f9c2710fe5182630482ea8d2f15cc34b449f828a127a54ac525085a0e2a549c4b908392a4606684a6940b032c3698e3914092a3e36187f6934f012c4d34a7987d60e32183c30704c229e413144cf8ff6) (ReplayFast.packedGroup 6 0x308e4de8bce98430a84610417d82fa0af21abc35711713086066847901111ea63d4897498330fbc14f4bbf95e232b23cbc3e90f2d1cce14d873315891c9e07d872711192ec63658db696cb20dc573404180822d9437f84710ea6115c25f88669757156c67c4b7d9cfa1a1434f4afb865233da50ec4a71c1a0a6c5be8ac4940b3aec4ba48018c5a1de4400861c937f05740ac8ace92bf2ec4398494d80262fea498c55b1b71249e6e480131801207e1ce8a788f9b07541c346eb87ea08044df469f8536257c7334635851e393a2d5c18b133116762b78c18880b156c6ec402189c60082073c78b0d3d008607380211a810d6e065894281cf0084274804312d6039c5018bd8804325b4010434588ee207a010c35b004208be0078b3c80430084202835b143a2bec2d5804307be34c4067857b0c6e08bc61981fb0c1a3b8c61b422f87be011c41084a9094e1aac352878f1c1a1c2c23c83df00fa25340fd8a7d0b3e16740bd83450f9a08ba1d2c135074a18d437546d992562814493468388f20a644ad8a290d0639f43a2893086b7008420286d900860f7c1ad8c811a6207e450bcbc1198d101650b80210086101469e4a17804230bc50e8021008613a41ad8d31019e011c1ef8bab142e32025d5c0091a7a004c5f74a1783f20df450b8318943b008436cc1231a490086010804315f6048c1ef86d90b56003c5df8c21143a033c5fd8bab1b6d30862ad8a0318ad2efe00783df1b262fe40c58cdf08f22d4250ec00d0396011c35586a50e1611e453e8cf68e7b11e441d46d98042010c2028c4f0042010c202812315f616ac6d88d991b9a033c0fd88068b5713a40218309143901b61fa86d90e6100860368021019e0d6c624406d8246008406680cf000a000c5df85ab06b6327c4c4896b078e010c1ef835b09d2072c677847712461e7439e8ced0d82101c0368119149516ae01080cf06b6364a019c0330e79008602183df06b6048c2d58bbf189205bc60f802117a7309c5e0c29908f2144a2d5c04302462efc2d580470cc3011464b45ab87be003435284770b5600345e1857b1dc632c22d5c00d07be1a9423b857b17a50d6e27480430af61982091c4e912d60c2c2a685950b0e16ac1ad8122977f05bc61180cf008613a45df8143080230845198c2b185a2f0460f8c73008e25c2616c01316792f060258a110d56309c67b870b178130ae5da8cdf1b3e325c6218c25853228ba5dfc247189e329c678800d008a252414c866b142228bc1708d991b9a1f5c5df4c238af6010c2748c230cc2327c6d88c4919ce012c0a1800d039603344948db6984713a4021857b184610043308c211b25308e6d889771b3119862eb8309184614c43304c23857e0c24371811698430c2c2a6890b022d30662ad87c7195d0c6602581f90631305e02585ec85ef0bdc1c383bb0d2d2f8e17087d696672ccc33dce5b0e8a11dc33d405f83f6017c1be47318dfe1c2c3984be1854211fc5a74bdf8b86106a5eec3df097e2b0217fc5d7055a0bfc1314bdb8aa236825ecc55b1bc12f5e2ad8dec97ab0f7c5a748359b4620d46d04bd39dc6368a3cec3f50f3a29f25e8c7db02aa24d25e7c55b1b4106fe11c81be979b156c6034bcb8ab6315a5e4c55b195d2f1e5fc8d9f13b2325a5e2c00d189d2f0e0e589349783072c53e4bbf9b622ccc6e84bbd8e16297c0aa8e54977724d40aa808e97731aac5994bb78ab6373a4ecc18b157e2762399ce450e652ed60068c42976708043ee4bb18ea6267a5d7c4bf05c202325d6c2010b512bc607d8af111192e2e02784cd07d207ec1dc863b17161d325d5c18b15f12ea60278ba583f625c243dc84115e228f241ec2130ef622e443d883c95e311c457842d585aa2e8e2de858a974311ec4394b9f899a1cd248ac0cd0de9243e066899c918304f446082fb838a07d450342058bae3b5a0cac2af122a0d1c46c841705f618c41c38205032a243a5cec471173312fc56f47978d4a1e5c39a4b9587d2382c3cb899e97270f7c1ce869e9723013455f4b8f81960a744d14b858ba22e122f5c81d0d391586129845d0e3617ac2b044178ba6105c1314b8d83f62e0c3828954971738340aa8a5e80bf0b8402f4b898ba202da5c3c5d30cae23925c2c4890cae22da5c1c1fb07d226fa57ec04f0cfa16f435e88b907be07d432887050e9a2d2c57e83b8937f14744df4b8187d2080a209c4f308252dbe5b78ac496ff0a3c3ab4b7d82ae1c721e9c67107a521fe3bd887f11712dee2e680b696f31734194440f881e287a5bbc5cb016d2dd60fd83e90e1a05ea282c1c50a092dce0e282e106620972309c1f5030e22e4469866f0c4a184a5b8c3e90e1b1c3437d481d897e2dc2209c81d08252dae1e38b6a96e311c44724b6f830e29820bac7b502a605d2502c459140a1d0a5b6c45914090b4e174804b05a5263e4c7874296d7071409e42bd94c20af44694b69801212a2584c47905322c22595c54f05f62caa5b2c3f504020892144c28916160e1c2e2886096c70dcc3494b5f84ca182a09bc27b026d290614e80cb148119de53f8ae910e9104e70a8e0d071e104c0bc44298cee10a406f4a5984fe29625adc193114525a60ee8968826f290c09b88d696b30a040cf474b9c160fa43a5469f93f21af4312869e888f10b42234af785d239220f9caf703e52d5e1b683750619)) (q (ReplayFast.packedGroup 6 0x12041d383968f1322b43c48a808f5332046a18d4708cb07fc3ee42418bee090400c84648bdb333c6668c6f05d20fbc52445b590ce269c1f781ff143111960278c7b1a42330417480cb0dea0df435585ed0eaa07d43858d1b088314140d94241803209021cbc38b09ae22f2120c5f70b6a09041cb85d1116e114c25f84dd08c616fc1d38ae707be1ea21cbccd511d2361a120c485090211941cc8397090a004c02781ab0b86158c2b382dd03520db41ba8241027e0c342208117078e12fc1db87550e9212a2474c2e9009e032c2f689a3053a324a2dac5b50bed11961c584d708ca232a38ac1290e2922f60948a4a8b6b16d445e801319b636446488bf701960b4c4d18d8d15fe2e146c748bd917a0e6c1d383a90b7e137407d88cb8ab6360a2dfc5bf071522f61ef840d0b7e20dc2e084bf0f532c143a4c0cb19a9170623184508b7f135c22885098a12292a2dac01303561204242839709120e642da8cdb1b222e3c6c745b58b6a17042df838b0def135c23245c18ac6159c16e8a85035223a42d945b58e9217042df838b09ae292c28484550aae16d41b5873f14e904ce1ef81328bef00646ba43b187620e1a044c29b019611fc044459588e22232239c00f17f5054e23c829907d2382c5a8874302ae054a17bc47b168217dc3d44215894e1aac7068bbc80e7085423986f917b2165410a807308e6003c17b854d03ea033c37b4667802e373a17bc473042a25dc498421588e601cc2a6821506161f6433382f7089e0a1445e480787d2183237bc55b180e203c1bc804918ad11ce039802108e620142388811080a201c4658bcf009e24640c5800b0dee20bc3658cf6923320440078bcc9197005c4088bb6900f00840398473100a1fd40078811080a005c23888cb1b262fec0c58bb10def07ec1f482248da70f7c11241ad8016062c06781ac8d77062c005882e8d0f20bc0ab86e6835b203c35586f70dfe1c2c38f8179035a056c12481b288e711cc0058687134911ce03980210d0e25044d2818b08e637546ce804f09db20bc67a44738316033c61184ed08e6013c407882f143a07ec40344ed819e062c3bc804f0d561bfc5628a5f0d76156c00b8dcd1ba2313c6e785cf0cfa049427646bb809e1aac38586ff0316072c35d86d303651de600b8dc889db18b43bc861d08e20a3c48c84ec934b156c4de8c0692831a1c4a08db512f71ae413f8bd8928300844a0897b186a062c35c82bf04fe0a3c2ad81791b4238340278a9119f125ee6d986b904fe10124a0cbfb0d7209fc5e6493f948a21662a98791070d06b60b081ad0fed21264de8da0906b032c67a480799ee2bf467d47d5819a339a289c3e903f6144a369c24902f11aee0e581718d561c7437b880702e20582343c00f00e5165601084738ab626f46ec405f8d52017a1e5c01717fd0ec610685c10b5d0c4e23b884885f70f7c3ae83c70e0e0a563bd82fb0279054e71c897a81f301340228c5080e7288c0398153052a002c5f48013194e0e946558125000631cc14c847909da03e407a86d30dfa05640bc429582a601cc125c00d183d054e0398153137e00341258379074a3672125cc430df2314a0a9c073137e054a0bac3e707e6128426941539446054c039800d004205d41bc802100e6054c5118d9b07d6337c23c815916a105d66218c510a9a0fac0fa8bd282a701cc4df815282e707e414d815d14dd054e039800d02a636641bc8c4e82a703dc3f88c2c81ef002c0098bf8816305e45a786ff07621aea039c59d1446008431b80b10796165407b81f900960fac0b9897106260a540a9824b00e611cc3f287d482a72c1418c87e5114103de05883cb0042288c2ca817501ee032c1d28cf481ef07e40258b21126a0df437f815313f603dc343417583f2033c5088b21126a1bfc38f81750d0f1a1c678801315063022343c18b011d19ce25f89a48b2b165406783a51ba9165602586ab0dfe27ec5418dda874b04941d243cb81620de40108a2301620f2c0928595074a36722cac04d019e2c8438f85951b320fac620459580262f1c66f87ef17b50f2e1bc8d9a874b139c402859710b21ada090c12f142502c605881f90096288c0908971184d05ce0fc804b019e2f420a9c153049205ca090c0b103f2012c51186371786072c06780cb074a281c382870b1cee38343a989fb0b2a0fac043817b133e025c1e58295024116562ca880519e2122467d45959506378a1d2ca2301960084679406b8ce601aa058ca23004202c4621854d03ea1be46288c53019e2c8437f8941184d02c651180b1019e032c1d2816f186e33d21d2cd9d10222f3a058ca230042252437f8c3f106a15342ca893f046a01142be855b03ea252437f871f0d3e129c73b816f18961a1c1f5849506de05ec4b88095012e126c14a80b10a360e92625c0130f8e301a343cdd11b9e239c3438226906b288c4a4871f106931063158cde906b15bc04289bd1dc620d46ce4c3f808a366c2a681f512e233ca49fc18b127e153261bc4e70d96196a3f8c30b0a9a1adc3b084e1121516de24e87f101b10c562b789fd13ee0f1c2db831496232c443b7439387d601342de81f90ca21c143a681b116d60e4a511c2051869197e0428db48cb70c2c2a68a230b29113e33385c90ade0c2c2a6865f0cb61a1c2274c35937a24c2619c5b710151a1e2b785c90d0d) (q (ReplayFast.packedGroup 6 0x246c21c89ac81ef006461e40e9816603a407b8cc6837b000c14d815902be125c56240f78016004c5f540e38032038a074c0b301d203dc698800b129903de0de80f7072f35240b9c1091a4903de07b810902e637c20dec29900060f6c61640e9803203a20b3c00d18b103a60598d1501c7004c39c40b382ce31cc071813702ce038c0de83a902ce06f41cb8ca10166174424480e901c602dc64a84090ea622dc25f84dd133e0f7c30744098dfe1c2c4be439794e202ca0dec0b30ba203a40718299019602dc0de89c711f506f607180cb01d20a644c040b3810a03a40b782b902ce038c1cb81bd019632946518ca10ce20a8417680b3192a07ec4d887ad113a03b448e41bd81d2059c0718397037a327a1d4c049009e10220dec8a7037a0ea42b988fa837b05bc4b8866b03ea0b840de8a3288c3076c4a3439781c60ca42e580e902ce0e5c0658c9e872f15b41cb8049009e0ea4204cc9506c630721d4c299114e25a447d43978d560e5c35583a8872f11846514167810a059c09b80e282cf10240b383970ba212240748cf7040222dc25f88670b321d343378e0d0c6a188a317c4bf011910265388397872e059c673439782ce038c0748cfd19f622fc1768cde82cf0e5c20480e902ce1c3445b84bf0c5e36da386c5d109120134590878d1b6e0fbc100893313750e5e07480e3009a0e56417818702d60994373416781d210241cb80e901962c8438f86ff009a1b9c13282991376038c1ca81671b3d0e562b983951bd11b1e49a855d8e46023a204ca7101c603a42048dbb01c6157407484090d8e0a842b6816f1b2623b4386455d81d2038c20486c7009a05bc6c988ed12fd102602680cb05322c8437f84090dce09942ae81671b45204e74087288e1b1d5c2de88708d8f0bb40714657850205aa0b3c1f902ce24d22aecb2108c31e8c37f855c881315e402688d6872b032c34f40e3810a038c1ca8409116e122442085d908c21032071c395081222dc25f8013091221042ec80e902de11842d08329016e02cc13484631d7e195c6a18a3301c5195e059855b1466379c071c3ef01c5118627f84890cae2c0c2308b6481c701341dc87350e9a39dc04b80ed01c621aa218c5d909ba10c2204c395081203a40b78485890a1032204c40901d20e54309c16f090b226c40d80dd05fa0b4415d4409872a176419480b70812351c6a18d4904823492204c55b1bde37b46d082411bcd03862428a3f024a004c1cc881301c10e561ca84090d8e2e121cac395193e03a41ca86c7072f01346dd8ce71b6e1d6415083ef04021eb44dd80ed0ffd0e561cb84090d8e172c0748c73195a32cc4b083948bdb11a424e439788121b1c38680e9009a172c1cb82990c250e5e66585ed072d184e0658971137607e4309470d809a03a43868cfb1bd208044b8470d809a28740658cf719fa29a45d946c7867e1022344c3ef04021c344db44098812158a317c8670d8e1d3407589b88c1f183c5734409881229c40748b89081a01342d0882f12e21b9c0ab820103f234aa204c5a10ac61024074840d0532032c02688a913762c8437f89f1143a184e695857311ad102620485a19756331a204c4090ac724c4698455d85421dbc309897488131024206cbc91901102606580e9009a2c841d4c6ff053220bc0bd818703ea298446988b90ef60ea420e840d06d60d921d3c5d10ab2122400988b708a613fc1d38f0d106e16843178562874f22dc2e8848908a63ab457383a70d121024311855d119e25942d948a9809a26ec45448d78cd623cc4b848a99b86380c6b180cb11510bbe2ad8dc684eb074c1c3827505de235a47dc049009a013c60d48e9809a013c64b48bd83fe216a3eec57909ad168e2ec83050fc6168c41c46c5955205b22c8c5911a9103a607481370d89090612081ff08e223ec3ee46c580321b1466a80cb1ae921c60e2899a908716f42b6813d0b1207b419046c581d204dc6ba8019010a03a4421804f09fa1a8c71c87071b0e0ba4362484381d20bb46b540e9810a03a23c4c5cd156108ee33e823a8e2b150c38a405d819a017237bc36b155519565da8d248bf315c458b45f78afe245a2e1c56f13ed1066226865485932b6416442cf846e0b3a134c5d314b501ce0a8807283e7032c4c140e98032323c02681f308320064134848915be12fc26e860f0bf203a457342698b8607cc00c85f70e9209a42bc82310dd3232c68a4269809a33446b98d11053a1c74134833f1ae117de20c85f68c1f0e9c1d485be8b8707cc20c80190b8612242e88adf0026114c25f84dd08c616fc1d38ae707be10b44a785f913161cd22fccb8919a2032c6b445c3991e34546ba804d1b0a33546c0829d01961c742d88269097e03ec6c145918ab637ba284cbcf1a49135e3f1860f06a61e12218c30511f21f8c06b86e3021d10660f980190bb202dc6b54397816e330a1cac0b7192d09061f78789150e29220f9c241003214241cb884111ca004c26b839503e6118c41b41f391ca13741d6841910e210c40f98b870ac6159c31985c3035107ce47284d70bb206ac178894f064207cc2c845c386da08f415d85910bf2290a1cbc397048114261cd8397890a120400983970dee0e2c2e183a70ac60b7c06e439b908223941cd84b309ba135c42143978902121424483970a121ba41c5450989ae142451e4397890a) (ReplayFast.packedGroup 6 0x35244b08a69802a3452532c2e11135296e2e6840c94931b746a04a3f9a62352421e8c80944728743888d46943b350423b8d468a5f0fa44cf874d1c1a212c54389b888331064249852f0221286623f82a10a25284e266808c93ef27dc3154a11923602643b049f787ea07fc00f892b1d6e02524f8c3f503fe1c424e6cd5b117e35621c2c0090709271e1fa80450c5522b623b88ac8dbf19bc36f49b983f605ea494c0cd125126de23f83d293630fd41008710935b0fd45d649a787ea248a405c3f51015269618286a68a07140c353458f8f062c9a281c3d7113e078c281858e93370f7c5604273854e09ca4ccc57107f62d0c1e04995991619c464440dd8bb209fc06e87131d7d262e1e3814c8eeb005c4c58981019e004c4ca8775181232c467d818b009a20ba3bac01700e6033c009899903162b1437f8e5b16421dd45d08cb29333033c5f4804d13052656000800b130630224c5c01300321ce44c08d85002e323c66a804d1231260605989811a81260e0de8a1c9303260406580b319e926064c589811306265405989938ab6264a4cac0b30016378c14d8a1d00920f6c629499394163782285c5bd0a1604f24c5c0b31a82262c4c989830016013c0598d7f0d0e33d24c9c0b31b3916d602785b4931705bc4c04983802602cc6014981816600646bf46a98d5227ea4b4c2e91281253606786349233033c14e847b09fa2db43be48b785d21faa34fc6ab0dfe1c7c34f43bd85320ef231ac9fb0c6a1aa241cca8f03650d864cc83610e391fae14c89188f5b30643a984088eef1a1473e899315891cce4ca8af319b1183e66a8073198d02ce00b80b28c13013c0248c3a8bc71fac6b642ab809e0124621427594d60aac13a427384e6097a2e0cd431a920f4c66344619b36050c6cf4401985e012469f43cf8ef623c435e43bf9c2225521dec0cb128e07143ab419b833605a21d3c83f0b15038e33884f8816702cc27283bf01c60ef4228840108c6111a071c3cf016702cc65484610f02038c17685e308c2170405983a71a1517062f184610e66021405985c119d1178e23087810bc50e9e00c83a68bc71184399808501c6004c0598609180236cc2bc85e301f2314400488d688c320e407181370eee1ccc0718019002602cc0d58c011b66032c14c84610c1e25323bbc0b319e602cc07180850e6604dc3044733816600646be45c18b8222fc67146099b6618246ee439b83f2012c31a897081c7038c1cd84818bb215421e7c481079d0cbe4e68a65065d0e6e07185d9065202cc69f839b01c61fd40598ddb170a10121cdc0190166038c3fa8ca90166375c6798d7d1bba0804150867102f61eb437d84710e6e18a41cd45c182863432071c0e3028602cc69f80b301c6050c19f840487330f6c62c40e9816e366a071c0e3073203a22a8c5710ab10e664b2856281c70064074808501c6350c2a88c7b19161ddc4b0839918f915462a88d488b7f25bc69645519a2a331c100896302121bec69287370afe2b8c6a38a8b0b51038e00c80e9010a038c6568deb1b02139445b80131bd233dc60288bf0196062c6cf87331d62172c6f340e3803203a404280e31966323c6398961192e0e66546840c81c7154400c80e909ca22dc0718cd519f6156c45f8cdf151a33e2071c55101d2139445b80e30032032c21e89690afe11d43578399080217042df4969819635ac44f8c2a81c7004c00580e3037a30222a8c01901d202146c38cfd12c61bf471c85511bde259627280fa924f2a4c2b2414981960ba4025814881d302cc6d988390166249c00c8ca9016603a44a6c0cb1bae31446128d7c924f006404280b3124e34cc6428d191ab63324065829902120f6c6944927816636cc41c8019010a02cc1c48927019637746be8ca912de0a641ed8d9a924f002c4934839816633ca3d4c0cb087b0ba460b40e998a2003469f40e1999201cc66b40b3887a02cc61680e901c21e062ec832881c3038421ec13701d10386009843d016603a400980190bb21fd42d18125148a20e417080e111ca12fc07b88a908a602343c087a8928307e41654635853618d2074c08501d124ce68a800d1879245e4538c728c6b000c48b88ea89132c3c66340e9802603a40598489087a2272244c0e9003202cc21e886b106e233c391810901661c8c00c88cf10d618d4244491d80123152244c0b3167a10f407444539a92002c605443d8ba212242298463116e049426e85bf123a253c03b843d15cd24762e8848908a6118c1ec4919861e245e0e2894691e73ad45fc48cf97e6002461e48a997f2002c69248719a62002c5fd47398e723452074c0e918e6004c43880e9016600646478c9f114e227660f800917d121c600988708497092c640487181d202cc07bcbe900163202074c0f719ce004c07b80e9016621c444e8cfb00060a6c2308947038a23ac66f489d81ee006466a487181ee02cc435cc2700122faa07bc01301ee125c07440f7816603dc391cbfb0012312207bc01301ee03a40598723114e20de605800918b51c8e07b80e9114e03dc07480b3021218d2386cc090012316231ac2990006251c30781dd17f1183e00482ed188503de07b80191b0d03de00980e901ee00646c240f7853a03dc00c8bf2892f07bc1d440f78166002407b80b30006000424b80191ad6076c1d4449785d20c3c0e283a98a8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c439a83b709320f7c27a886908be19bc36886410c8e1f1418b8664933b372c4ce8dcc8d432c040f18a2a8307172c350818285a700441698abf87ae253c4164a3b82222a24525443d86f628ea169c01905a62c6c4b28af285a700444d78019157e0ba44e78a3117ce0b4c21e8c6118be30a44f1814918c52afe00c8abf189d0ade1bd82b714a52afe1d68019157e1a345db82311b952afe00c8d99008a26bc00c8831176e2ffc505883d157e37446e687a313af0c8c67849af803220c46e9495d809e26ba191c47b12b90c562b783ef03fe012c18a81c50a320c8c38283c70a3a30cc4eb4831962e2bf23e0c5bd0f8220c42a985c2963700645db4b17803226f45db4b03893a12dc06c4971816625c21b3c0af00960c440d88091038e0d9a57fc00b17fd2bf600c8d3c8c2f185c5f84af38196033c680453389d2010c088853314952b9e538860e95bf00346134ab99c16367a4e7c00d139d2aae0068c5a954700346244aa1816636c2540c0b31b3129460598d3c948f08c44984a31801a002c5f345ff850a17fa511ca03179d28760058c0289f72a8455184fa93ef002c600468b88ee1a2a220c04f08811d663ac8dba93db130c18f49df85d21b924e7c0471cfe1b92041cb3d1a7e331c6a38d490802020a4caccf319ee2e0467d45499136152440d498f899a01723fbc7f71a69261609d84ea93030c341928b6292e337544c08db48dcb011c372492793962eda2a4c2a50a91231e23f89ed118d159e493856692cf03344b3422188ee08824b3c479148d250e0f3858c90f7273c0bd483b88f62644090806487a711ec1e9481d8ae20f0a404c9bd0ac51fde4c08d548f4301145dc46e39a5234cc642843d1ab5095e2ec83050fc623e412b876109ba1b8a3c9c9011679183e036860f016e00aa2fbc4e50bed02de2ec80b68c1f183c6a1474b92e2333a357c47f12b9183e036802b0df2183c0158b8900d9183e35783e90c1d1cbe24a88d50e691abe69f802b0d5e2b8c03646df89ca2d32357cd3f00da15cc0158a8b0c1d140e2b985028ceb226c2d046738b9a16822f5c9d5070d08e62bf81e307ae02d411c8862860f05ec40086df0df508464c78e0a8057350c015806d1a8234c41088d3f198e27a44bb8d48842300ac6988d4100da15fc1838d49198e19cc1088c8107ea3a542f5467380da15fc6988d150ce6277c6a34673819a0a8433d87a3115908462bf82110f0917ae5188a228a2711fc150898f0ff5106e2e684d6870b11e4289402b80da00ac66380cb0bd63504640847907ea0e443a38e7d12c634541c28d3f13d212540088d490fe22cf21c2cc8107ea11e40658e71097e01b41c4857f08ea1abc20d8533097e0fd406881171a8a0b841c24617801230c22f5ccc700da35042f58d3f07d227a46a4854d002a07d45e08d148bd711e4065857f12b6005473e86851a2a0a644c245c18092002439a452f8a8614ec2754385819e256c49786850be21fda188c045070900ae0368cc70a5e17040158d471a7e0fa42f5402b8c6e032c0d58d5f1aaa0a7423f83e90f321e8441d84cf0e821d0c170874f1c721e2c12886170bce0c4433786751aba172452884bf10ce00aa2f5c4cf05c2032c48981211285170606585eb08f2170414e8d4912ce34fa2f5cd611abe35541f489088b83359c4f48d588a5f01b4091806d0afe331c0658d41143a351c6a4851392ba19ec3d1426d87d22e7a125c0cf0afe2cca071c47f01c503be2d6895f0e8e17aa036cd431a4a170403687f50b8209b4289806d01de07fc2ea84e70f2611c458c874b05c219bc39740ef809e31bc63f80cb0f2e0e94125406d8a2609b42e080ef0ce6202468a85d90a5e20740364809809e21ec234840c8ce7013c40481ff009e21ec1f48cc71a9227dc6a388ff055e2364170808d0706035c339480990f631bc40488ff055e105c2fd840c901321ec1c483ad01fa0fa41978995191211fc533844d01f61032077c51304da32041f4804f03fe331c6988d4915020ba4077460f998e34c46a489091a8d144e13685c10a261fd428980151a9234540fd852f097e23945c184710e0a1d2c31f8b4a8a270054555860f1a62345414c88090a252ac606585a09557331c6988d4912c23452540ccc7019634c2537c1fb023528fe578856293ef11fc3884879947a21e447244ab88fe29ba22bc4e508aa115c25584930a562ae2401c8870e3e032c401829d08fe0b8450a89908f371ee41ef89090b411a8634c845684db170469f8cc704da1a8464084e3002a352468a89b715011a8627288e508e22c641708b1a84db34c406584e31a9225841748d150d42000400a8c810f360fd4077cb19070603bc13646a19a62032c00a8a3e8b83350c6a086a113ee349466384790b8234fc4f48e0b1a921d1c73e82bf051e26e40088d148b83331c23c80111a2a00842e08d470ba601b40078c8093ef34944fb8cc71a62345423c829912c2144c6a48a8f804234fa4fbc0110d411bbe1fa86a48d43350c69289f7009e0fa46a08cc708f218ac4958e250d422cf43a084bf078e1c1c2a386ef0d6d16d638587551cee16d2534c4cd109527de69f8a691a822fbc6408cc707ea012c4fb4a6994d23502543c27f0b412a162b889ca94d329a44bc8cc708f2005468a85c115032c546a34a6f85d2038a534ca6f004229a2537ccc71a62) (ReplayFast.packedGroup 6 0x2040cb81f70c1e15dc69282e9029507de00381231a91065e01880070c1e15e404080c50062001c30785790426215404082310fbe070c18082b7070e065c15e81848297331c0a586df1a8d052e54584ce8103001c09180311a9229246a080811a7e1f4c0a4c479198d02060188007024602043078011167a0fe409283d70e4902065948b251a92183c0a68d3f0aee00446638bef08f20acc692804b05d205241be86ab02ca01746a381fd03ee1c7c27784bf099203443e5825301023514148826707be116c162839f02950ace30785770426241446d82e106020acc6a38b0100cd0ace28a87c2824700c4003860f0d96001c6a08031000e183c47381231a7e183c1e683eb019e15d46a38477056624bc1e385bd137a11642c480110cd20b4c59e43cd9a7e0fac02680cf0c1e2c84254870b0e3e1d1c4288d4710ca349458284bf079a1f5c1708303169609540fa828f14a6019a091ca030c1e29246a08d450086048c27483df1a4a012c4738d4708ee17a449786a5051e11640088a530d362cf21e6c2f90fad0dbe3ea8db4866f15cc118840482b7012c0268d9a800f004400380f7000e21c4003800b02b62cf4092831d1799056e003800b00622cf450e83371802056c1b7855b0f82301a1b7c03108a61f4c23c848882b700c4003800b143a2cf40018c0502b6122219bcb3d0016000c5f5815b180a15dc15ac3d71565056e1fa8abb122624ac22c84bf0e86127435b8e390569001e0038c9f000e056c2b68a47066d056e018815b000e0cdc0268a3f1b6d0cde018800702b60fac0268db5055318ac673415b82b6001c6d981af8ae2291a0adc031000e056c1548bfb0ada36cc6da8a0313c220f46c981af19cd0aa60038930835f012c066805d097e227c1e1898b1891056e0038031071236cc6db8db50ae20fd44988a0301a236f46dd84770e2207fc6c989011892271c67340e98e8e1e94332406b8b7a15b409e858b066220fc19b8b6280cf0aa44888386800f00c4035800700ce03a4655833f16ee32b44748af081d326f465980cf099a056c65685bd01d2013c3d940e9992e03a44cd81ae82b727a4639411989e62e4a074cc970af203a2089c049183d019e003806b00ce25946544067800e01ac2ee803100ce32a465580cf0ae204640238abf183d03a60688cb080cf001c0358067019e32aa033c031195232ac64b857f024627846598cb118e620f41c28cac800f01ac01880070e4e019a048c3eb009a1cba033c06b000e172c0338551067e02146eb8ddd0f5233ca033c06b000e172c2a880e8800f01ac018815b0122177c41a83eb0096001c4508b050da20dbc24a86c1097e13c417082e90936109428784d10ee2181433684fb079a072c057894500ce04bc08945df87d6033c1d786f5160a1d1c26688510bbe0dbc1ce8deb1be218b44fc45df819e0fac58284bf11420f1c02585df13fa0b844e440918616056c018806b0dea012c2ee86d105d226f46ee85710121056e0ad830b8196033c67a415b806201ac2ee815b061601341f587351b3a13344248da48617056c6ce815b006201ac6cd89e10ae2368c45784a9008a310c4168bdd113d056e018806b0616056c24a857319ea11fc0688de282b70c2c03580310712056c6ea89e11202378c629883d008a33d46ef847f0ddd0c2e018806b0d4201341f5862b0e6a12fc2668cfd0616177a350c06b02b61a842bc80d110791a86018806b02b61d946eb83f519e618ac35080f88ecb0e242bf80d112020c4c4ad84a9008a316c62a8c59070a309a332c47712462e4c3d343e3808a31120adc54d04262a0c227406b979201ac018866507c60214558804d1642056c174859087c7156c1f5804d179e2e246f685a101961ad2035cbc90eca00c403583e28ccb01ac20243e3880a01342538e1507d62f6449585a0829b01341f58b9e80d700c40a6840d09ca227c1f184e30ab6301c62b87690ae2072c385806b07690f8e2ad84e50712368457189011bda315c022880319f10536206855b0eca1994025814d0d560f8c6f747699bde277c62b466580621d9433285031b411d960678bd88ccb2f646d08c570afe0114254893719f105362ad896b078e00c4332896d029a033c6f0414d8dea1d940a68c568ecb15ec60988af1dc63052332c1231445169e2c6813d17bd127e1fa81ff1626146222fcdb510a236ea0f8c13d0b1207c446243ed87ea18aa1f1c2e902b50ebe067804b094e39dc37a878f0e8e0fd40ff8c17134e18ac2cf806f012d0e8e5788bcc823312a465780d1195622bc65840919bde379406888af1be100c60188afc80d312fc00386c1094e39dc057831101220ebc097806902270464089418389ca060a169c92114361272018c0191b620064653801105a6006441880310746032c67843a38f7601345ff8dd31b320ba45c8815b8e161c7c129815b036500c6018801916ee2eda18ec5cb08d225ca018c01915e6004400c82d3106219943dd89af1b96156c5ff800b099a013459084a9094e1cd43e4870b0ec61d542d383e307da03c41db849909ea117c3b48765063a19b41d183cd015e277c0188b67093d1f1633786bc8f7737dc6068da70016012c3d9c2e90da31aac40b871f14b9199600882d3003220c46e9855b1b92199457f87b3133919960268a31133a2c843dd8dcb09521d543b184cd10e6)) (q (ReplayFast.packedGroup 6 0x1c04882c5090233dc1fa81ff01b611c447284bf19e6267c42d85990e9a146c1a481351cee1474376853f039e202a06dc3f514f61d047548737056d025e0488cdf000e02dc00f4091800e007c04888ff055e0044197891f11b20e04226810b01b5024622d8091058a001c00f809708e211fc47284bf1bd211fc1fa81ff1bb622f431d80ed02ba16c204bc09108b6007c00382c5012e375c3938aec812f012c12383f503fe29ec3b38b190e823aa43838737012e025428c859f0262072407582eb13e218fc7128dda81d710ac11983410e590246003801f01220cbc23880eb01f90cbe15788d911ca194c52640fd800e007c15785d90fc60b146cd804d1b3e001c71284bf070103ae0038b1501210396272838081230b14003801f0122116c6d180e508e2210421888e481cb0fb46ed4091858a007c059800708fe0cdc1d680fd09920fb4059847f094612fc43c87e9147a0cbc2ec8da50122057c6cf83eb08fe19c4108846513ea039406a88b4812302446cf847f042203ac23243ed8bb21f8c1f684a289931fd40034337803e116c19b8d9a88cb0fd4338893a88b7001c240801e858b007c003878105890fb625f88e510ba23821c1c0b319e10b1600f80b31b9a0b1400f800707060fb454080b31ba20abc46c8baf07010fb62ec80b30fc60abc6e8438387060b1400f80b3000e02dc6e680b31b3209046e94383810a007a1c0ca3d11fe0c8624380d714950b16003801f016612046e4420b864214e42a28415079d048e060891a81e711ec0668a91161a13f2054c57f0f0a23840548474806315fc20d401f800e00c400f80f31956048c4588cf51bc637541f5847f0ff61d043a1874f0f16084c6ce899f097e0b145ec881b0a92082c43f42c58aea0e02091c03101e632ac00f8389000e377c07e83830ba60abc67a8123058a1f8c6ce43839baa377c0268de312f637943388cf50706048e0088a1c81e7007c018800701e632a40918cb118e611e4066845b195a0d1c42788e9196613341f6818088b731cc4f48ab71965048e654812307db004407b4123824632b400383ed19661334639805d179223a4212c5cd0fb90fb60918cad08ee001c4bb88e918e618ac34881191521048e5c0859d196503ce0798123054b22c4003412381e6007c01882a507da048c22d801109110fb655b8006854b001c15785d3156e1f8c131815b05c20a941f5862b19ee33f45098cde854b375c1f68cf281e700c400f80f300160a94091845b084a2ab467e445b87d6000423c886f0022114a152c0f30016000c018801f000e0a942ba831302460fac212885115821d0c25f878b07010f9e1f5800307cd0a9600f82a508b633dc6798cdf062a168222dc0070062007c0798003057e0c24147812307d60f9e5a481210e79048e00889f681e700c400f800701e6048c10983e719f633f45568cf287cf056c06684a908f212540748dda8427084c2bc8784824700c400f80f3000e0f9c0ad83f308f2033409143e787ce0fce4ca8cfc87cf11e40668495029503ce003845b12ee0c4c0798cf309460c244d985a081e7033407984951bb503ce0ad8a9109e6385407980cd0b2618dc3be806512461e9c25084ef07e60f9c1ce86bf0c4a27e222dc007054a056c1898123019a2a1c35c42a592ee001a091c4950dde375a00fc0070246001c00f8235950a2f2200fc007162a001c11a801f002215dc005855b1396301a00fc23500161094018801f054910960088c08854b002c23b8425054a004460289f1181510961c480110f250a9600888a8846b00c40038235054a03341e6c57713961682152c007079a00442bb84251b46012c15244258f861bd42548045056a310a1e6c57704261e12152c9cb094e13cc70a855b0cca37b211ac031000e083c11a80cd19ee33ec23b83f5134e1d047548737056e15c44e58bce846b0f346f48da307ea012c3158cfa841f001c107857f0fe6122c3c28ad1046a0a942f543cd88ee0f346cf86f507f315c43e143cd8dde189c0258045097e227c621438387d20e2435a847f0922084453380eb138a24e2162c1ff07ea001c13182e105890d7e25f8786858b305c58c80ed07050af623b89f0856f012c0ff8767012a025c2cf835f0a420d242868134806300c400c801115fd00c601882b38032329a148c0cd174107de5bd8bc8806300640188dca832f14a409f4031832e001c45880190062001c6e98dd103ee372402684cd04cf019467841fd96f22f620bec17d10fd065e00c8dcb003200c413381fd000e0a442e982af032e373413182e105661334487808d19c10ace6d38cff019a305a148c0190062099c0fe8197052237e46f9804d099a019468142919b9213344878d0708ca3382133c0191b9607f400c8031000e156c6e68dd30356099c4878b7b1a09099e6fa868d139507f600c800703ef2a145db41979b5237ec6fb8d090096033448a8a91164216d20a5cb7b0809048e2a885cd17b102064e58bd880cf0a3c41d4031840a001a00fc979000f001c698801f000e320200fc031000e048c0408197029607dc00080030022331c2298b3d17de007c69f8d2505d20fac2678d47024a0c7421e807b038a06cc115870504ca39dc349853f06d60dcc0fa806683ef001c0918197029600c43078d491a7e34940ad8cc707d60ba4065881716d622820a5c031000e) (ReplayFast.packedGroup 6 0x83c2be88e70375073e04187f101f906ee698869f1a8d03f607e80830376004c0268b3d041e2a0c10940fd81fa06ec00986dd024a10f403d81c5039e21c4663829903e5073e59089350dfe34ac66189631a4506ee102808281fb073c0dd8013009a2cf407e820f0427351c69286a91a61083e0678562839f06ec02680fd0026049421e807b038a073c4388d47053607ce4758d24839f1b7449a8cc31a5a246469141bb8e56020a07ec8e7010503ce3a784a48107024469e80f3009a03f42b981bb0b42020c74a856300262cf446b4083875a004c04141bb8ae6001c05a86a703c60ad41a6822706ea17141d3858c821701ac0e2893481fb03cc07e8d49099a042c00985a1000e350c5f78a330ed5042e00985a100d60714692810911d6158c15088b11a8d03f606685a0812f025c4cf40f381e603f469f8d49012234f40a185631a4a2c546a18d4707a6168207ecd3f0a0603cc0488d3d0286158c6178b151a8601146168d4704022c4466340f381e635240b985a081e734fc0488d3d0a0630bc02285a1185a07ca048c02b01223502074c1f912a902460038d1501fa02444de80e901e6073c2e6810b03761e2469741bb87d62ab4266895f1a59042e0e785cd0fba183a079c0e9021606ec02683eb01e6183a0ddcd2f0f1234ea098c4cd12bd042e074804d07d6183c2bc820b1a7603ce26683b90e9a18b470a881f13f103a61f580e91a8e2ab430680f303f234ba079c60f0af2033c098885081d30fac0748d491a4a07e44d040e98c1e171c2bc862d1a92033c02683eb0fa6133423883b90c3e1d4c107409181fa001c048802101d234a407987891a6503ce0488021000e03f40748d290b92183c2ba80cf01e6356414d89fb141e1bfc37e82e11cb61e2c34540f38122008400380fd01d234a40fc85c90c1e19f431688010c3a0f7c11d40e9804203a44bb8d3281d300845978b310c1e00842ba863702160382048c0fd0c1e06ec109809101e635646998d290b9a16b407440f38c1e15dc4e585591a4634e42de80e91cfa3a045398729030e07142f988d2812303cc0678091113e20b425f83df1582351a048c0cf0c1e024415284a901d216fc6b342a59a92351c45f86548427084c3078579139634c20f8c1f703e1084e69f824b0c1e15e415f8ccc837706ec69f420f851e24f20ddc60f13c603f20bac2f50375047e72d87450cba0e4207ec02b1a8203bc08f80fd0042001c107411f854a05d4109811e854b03f410982a512ee34e2152c8e70c1d084e0ba83eb042635140be8d468427033c0ba83eb01fa183c1098e7108e2238c147804d07d6183c2ba8e291279084e25f8ad682eb2a3c07e411f81fa21443a38e7d12ee15340fa876f1989042e0678299127a11e406787451cb624ac492811f02ea112a07ec02b1a82001c68a82a5000e083c08580cf054a091c307802b0aee352419480fd0bb6024410986550212331a162c04b009a34a2152c02b1a82001c68a810b054a183c2bc8cc7057f033c34142a5821600ac69f82a51a810ad62bc85bd0d4e078c09e858b065620fa152cd490fa611e42d042419862185c4a442138d561bfc10983df0d7a1dec30c81f5046723d44694213894e16f4410839d0ca227e40fa8619117105f614d85e88217001c085817d041e34c419e860e841f183c68a8d25072634fa105c5d309ad05f6085860f068e158a085c20b000e042c3078577005605f407e83290bb6351c30785bd1a8203a47408d151a4a30bc0fc882b16e63a0a105c10b0c1e06540fa81f103ee061c6a3860f0056001c6a080e91cfa05dc68a41f7880e16f42bb88d314c212e43e78b43135617e20f8c475168e0f3a085c02b1a82042c6a341cf9a762ab469c41c98aee0312079c9cd1a5100ae528802b0baa03ca015cae7005506563bd88b9080e222c1b240fd8b7a0f5c0f8889e8057351c0728d310c1e00ac0778d250af203f469f87b907be04d466340fd9a8e03bc0728d3101fa172c307802b1a4a02cc1d685790b7a06541e3813d0b1207841054195810e0dc43a6839d1c1a2dba02bc5bd0af21a9c0f186b300ad04d606587fb02632df43a340fd8c1e00ac7568d2481e70ca430740ef800e3452015c0b30056036e3078d3c8057001c53886cb0ada1e0411885631a2a352445f8d46803f0fac2ec80ee800f007c06d802b190e02cc64180e5000d036e00f802b1a8203cc00f80b301b6349c05b800681b703cc06d801f0166001c3c08d4f016635442ec87f51aa6090422b8d4a81e700ac00f80071a8203963c0860e81b700ac00f80e5190e007c00380b301b6320a072c0f3000e0abc015801f054a03f405980e51a4e265c0ca40e5800e0abc00f802b01e603f446c82e10166353c07283810c5e352a07ec0191a9903ce003801f01b722c4307402b803e001c06d8443116200ac57e40ed94a60e1a06dc01f1902007c6a380db003e001c07680fd0426042c2ba83090bae0afc147815b198e34fc1f380f2821735245568d3e81fb007c57e40ed81b6001c1e68011019a03b423b80db0aee007c107895b1a4a245415a8b3c81db007c06d81431a79036e00f860f15f9025e3a68e770a7d02460258a26803f007c04880db012e001c00f8091046a02cc5e48ca7195232b4075c04f15e1036e19f8bc8812f024400381f7192d024600380910f02007a048c097003e))) (q (q (ReplayFast.packedGroup 6 0x71404a877f140d0fb664f8bfb009e0d2424b8c48879b203408280a71b2636c41e6804f068236dc1f484090e8a24ac67343cd814e36c40828d93009e327c2b783931b6e10243a28ee308bd044e6d981431b6d041608980a7079a20340828db2879b044c053816f150620346dd8d931b6623b464f804b00260e6c39183808737004c36b882d00f206741fb80c687032c446734113814e044c1c0856f101a364c6d88dbb1b6611dc67380cd0542256c73e817b137207d44f28db68703029c089816f101a364c6d88dbb1b6623b416480a7101a327c1c0888319ce071415088ea8703312423b8bfb015e010c1ef83911d6e14fa116c16b045a05b2089c5cf155e2a546d940a785da2a0c05381131b3a378c1c0801719550e061cd8cf486a737540a18dde82270bb41a940f9875a03e4089435386a6005c053437591e6368c253829b119238341c04353814e0dd40678353150607bc4538af5128d0d4e4748013019e2a0c1f68353072a0f32201cbf9192e0c4462143ed91d223cc386863511390d4e1a98c4286eb0dd405343e7802e05ca1e6ccfb0c6a31ca1bac3750026005c24b437586ea04144c482ed0286033c00983cd07c70f8c0258047183d0f8e3308c42879b05bc51983a70536251c0bd81c50dfe1bec3558707036223ca1d3ccfb0e1a368c5d28de886eb0bb41ba439781f232a21c0c2650c710dd60098cf31b3631441528c0086a723cc6d18c9705360d8215fc0cf057d0b26164882d00f2225444f42e383f60fa431d417382e60b8a053c2ed014d0b960678448814f26f40538341014e15d4047816f06ea029c047816f05ca06841b887ab06a62a5c1c08a970fae20944714381883a234c4fc81a3085e0eaa1bac5590b7a0c6445c81a106e20d64258437183ce2a6410f4341811e0b3c33f81e702d205b40ce8aa8863315d433f864903ce162a172c5bd0aea22e4175877b0cfe10542168942859f0ae445c41a1811e0d340d082cf15d205a215cc08f043a08340f386c4814f0b9418c8341048e05bc6e68dcb03f60d9c6e4857b1dc6374424882b919e20a6c23d89a9014e010a1b3c1fb077a33c21a0cd9906330c6454183411bbe378c0fd829b02f61bfc3a283651baa010c0308cf486cb286467a434186820d946f383711bd10d960fd818f07d20ef43068cfa8683033c2bd831312b639f4342877713d633ea0c7c0cf19e60a64453894718a207140c74319863215bc6ce8da31b3e3684067829b0eee17a41f487c31b350c664c48d9d1b3e366c18c829919bd0c661f4831919bd0b96172857b1dc60d946538d9900960d021b2c57b1dc60d941b38caf195632c41b8c29b13de11dc3bb85e512b10d9e2bd8ee3009607e41b38ddf1bc60fd414d88cd0ffe0b8409784b086cf15ec1b38777115d0d9e0fc8de907ea2f0467d4365992e367c1fa836685cb0d941728d991506329c02783419b9625346e842e586ca18dc1b88a8305ca05bc5198cad1956201c65842e583f20ef41f5804f0682377c6f184090f5a0a6c3a988cd0ffe267c17287e4868307e41f5804f019e18344a08de905c20ebc20487ad06821d4c02c899f0dc231621b8c3651506325c1f5836782de36746d18a330c190d966e4856f1dc6366c65481f91bae37546ed83f50c190d26057834183f210241f78a76866f157428f432f9d0239f4023897c857f0a6415f431988f21b6218ac1e708050bae3bd8531117100ce057803314f10b9e2668e0685c723ec1f18c98858b133471642c385d213342f7870901d10afe5148479023d0ad60248acc854b011c0048394852709ec17e81a084e7244c3af86cc84831bfc38f89ea84770c041c3422d838a061c56742138b9217fa107c2470e6507ce05987f683a32aac6a441cf8c12178a0ddc0b314b10686047864a82e7012c4ae40ef82a21dd2058c5c704e502463078d4e811f068432b4083802a001a037c005016100ae640806f00563502037c0ef012234f403781bb0106270c0108d431a7e0c54692406f810606ec0378b7b011e34fc6a182010afe35240688d31198e351c14c89d0811f020c0dd806f16f6004c04780031a86352410084cd198e1dac5f7408f809a350c10083ef011e1b745cf408f809a1d2c69d406f8106073c6a4806f002621c40b98cc680df020c0dd806f039e07cc6a4820f011e348c0b98cc2811f012c0fc896f06fa24d404786ab0d462c8c58f8d3705c60b9c11686ff0e163aa44dd801305862fb44f082931a721c3c3b7836703a1083e3718d5683e7020c36e81cf8f123492037c1bb010607cc00981cf0dba01ba0e7c8711a92349417481ce80df0134254875500de13344338d2b12de34da037cd2f1aca01bc69d41f391360b840e7cd491a86284c69241bb839e15e404187c7039e020c0dd81430af210946998013019e07cc1518d5883e70a6c1ed829b048224f20ddc1cf0af2020c5bd80130376000c4388d49198e07cc0688d4683e72df43b18290837707cc0268b7b0af203442bc81ba83e72dec36e41cf81061fbc04181cf16f2004c663839710e1073e0a182c501062de446186dd042503f609280d900260b44349406f87de07e40268c1717522c8435483190f1a01bc2cf4083812234f404180211a7e020c07e8205002601340f981cf041e2cf42548755000e196c25f88671a8507ce04180fd039e08140098b3d009a) (ReplayFast.packedGroup 6 0x79c23c87290f3a1c146db8e15029e1eaa03cc571019a005c0968db100f236dc23c8c49065e256a164cc9f05861c8c36342c3873601e20cec0a700a6033c0ce8ad9012a003c15cc3e305720a6445b894714aa32ca15cccfd12d231ca0cec0cf014e014c04a819d05720ba44538cfc8573250416581fb122e229c0f5419d819e02540ce826705d2316c67e8837008e0e52133c2cb03f607ac3f58047025a31520f5c12d19ed067606783e3033a227465984fd0d460ba471c870710710676067894105d2316c41b83371815063e03c80170735029e6c980a702fb229c66f40a7814e014a096c2b913c9029e04780a7001e004c0d18883192e36640f38cdf08f20a644688d9f023b07dc3d540a78ae2033c4798cdf0532029c00b8d9908f2256c73e868513d5029e62183e306c2325a029c0530052014c74581ef014e36d402980a7025a047402787f9030e0a2c62989ff18060024276412d9b3a029e029828b1d16071408e812d02fa063c3fc8187159e327c00b80a71b61063e266804f0bba0ba4067842303660c3c385870905361d4c72d87af133e21cc0788643083e145c22c84f509321f445d3831e82fb014c3fc8187023a04b474581c5009e023c04a817d189a2b1c4bf8dc503ea22e40f383510d0211120bec09500a60a2c4ff8837023a04b40278395012a33f2096cd93023a014c14589ff02fa1334067828b13fe310c5fc82ab16d20dd43b1812d0fa105f63fc8187012a311c6cb8837009220bc672411d80a63a2c0e280951b3605f46328dc11c02011c17481b30e0a38343fc81871d16071414589ff158e2b146fe8dff0b8e18b4585871313f204743d5417d9b36014c74581c5051602544ff8c511b663774600804705d2033c0048816825b1164172410b84f62292074c125146e1ada073c28703d605b2029c08f00a6229414386d7033a0e1c0f78883012a039c096812502720444275853b08de1b22031c1ef00c62292073c8830751025e1ce83df01cd014e029827b02da07140b58187155e025404b80e91baa314c6f182ab19ea25d41508ac70df61d5c6ef870703ea06cc43f82e104b903a604a805304f605ac0c38aaf01d2042c62d8c59184e05ee5028290821703a404b8053021605f4155827b02d605b40e28aaf045a02540c3817b099a063c00b82671ba1063e658806518e505ee67e892902f505f613d822d001205f451683ca82fb28b444e410b80a6025c04a80e9021609ec116816d038a05ac0c38ac705562abc0bd84cd00ba33ec6398cf70592080a085c27b02da07140b58187158e2abc04a8a2d021505ee67e82f71be1042e00480031816301438684cd040611dc36a82fb089503a604b805318a2011c5168c0100122abc6ed827b02d6061c6798b451521025e02980951b3636746d284cd012e366c1558aaf1b4636740328cde812f28b447940638ada16f4198405380c6014c6d88c491b66004c1f38723002e2fec04a8db51b26327c1a48db719ce0334085405380c6014c333809701d2005c62740e981d2005c6e540e9808e033c07482e90ef213342f78709036607140b682650ac103a604a80171ba5025e00b8d9880a7018c04a80531bde37846d08dcf18ae32bc067801312de0024603405382e6018c04a809700a631446298c5b0586307a029c09500a63794655810919e9014e06780e905d205ec266805282f732a46e4896f0026002460040e9812a37746598dd30026302c1a4851f1bd607140354097812a05bc6cd8d9d1b32310c6d28c97019e004c2668bf911e617042d883df1b3e1eac04783710ef5018e04a80631bde36e46f08da11bb2133417487e719f1018e04a8063189236f46d98db5099a025c053cdb31b6a02546de84cd19ce27a448982c91b6d025e6c9816f193e23b41f5863b012e0714057888317f5018e04a806318a2314c6218c5b0556033c45b8c2680c705ec0238063106a02546f288b719e9018e04a80e9014e011c067817d00c602540be80cf19fa023c04a8395077a0a6441b81fb128e068c6f581e714c2234c1678681152505f606780951bba063c1748dd7059607d42b6808f059e1dec1ef83ff02fa142c6ed868103cd029e0238cb31952029c65540e9812a0d640678de51baa0e4c0748ddf17061c121acc1f9012a25041748ddd077a33f20bdc0951b3636746d2817b192e366c6ce80951b4a337c26689e91226367c164c3df05721dea0bdc4cd1692337a053c0cf00c71334174805380a617bc115875109fa018c1624079859220b404e8078812b02542718095026e025437c80a682371bfc34740a7812a1b2c1ac80a7012a02cc6d88dc91b9a02540598366814f0254053856f1dc60d6404a811b1b6636dc02783cc82370254402847102f6013c1e68de90236003c67b8c05114e24741ca411b82de28cc65683eb023505ee6eb8dd91bb607ec14d817b0dfa38e43c58cf30c2a032c2f38250879b10243a2875317290d6604a80b31b3202546c98319100a11c41c887430e8e38e473e89eb19bd0c666cd83e91b3d029e2ea846901f63a2c3fc86030c9a156204ac80d012a029c6da409585da02520d0c3870a8204e43b0410594c22a4c4694095901a0f3400b80a702de0f34082856f075a004c5fd8d93009e23b464f822d050215641f68db70b7a0c6445c86bd03420dc41ac83df07fa1d84624850b015e)) (q (ReplayFast.packedGroup 6 0xbc2668c0a844701cc0298b3d043a309c5f581cb0dca062c0b0421d809e033402e89cf099a316a05ccdd5043a378c05c83651bbd02e610e800f1bc6300c0c58cf5012f11fc4ba80b917c2025c37e421d80e6174c4588ddf03f60fa45ec862d060e0a3c20b41a58b7a09e40d2886082c31c143818e0d0de605e41bf8160820f003c601402781ba06ac02982e50446087408380531a8234f46a3802700a635246a08d3d1a8e331c11782a1019a11dc017875b06be112a013c0531a7e013c66384cd00a605ec032892d004e08be0078bee843b014c11180dd03560b9410e80210816018210ec0531a8206ac17280531a7e30bc0238d4702de331c1178d4906123ba441982cd057608741ab422f80a6133411780648447014c06e81ab05ca0cf402981ab05ca34f469f80531a82331c029823308f20334027886f10e60bec11142339a920bfc17982690761046e437822307be0f1c134833481d7013c11940dd81ba03ac2e582f71b62014c69880731b7a36ec194811a85ef03ac06e8612859f1cdc314882c83d72be44db818b17d503ae02985630902037400780eb176e07ac3c08aec83d701cc0fd8bcd0ab6062c6ec8def1bda2dc452f40eb8bb2014c0d5832905c9037607580dd01f6223426d84d509062662075c0dd00a62c542b1408b84d2174427281eb05e2049447286b7090e0e1c0888483017a028c05283d10115037600782cf14e203746d98db101d636da06ec0b101b90b3e0078053035629c417282cf05ee013c20242f780a606ac1728aed03f62f340c5880f14be2b4c37d82e10e0e06c40e28a1085ab014c2b142cf859e06740d5805305aa0b940e58af91caa062c3828c0117062ffa172c06d1a790b560298aed01210b3e0298c570ab630ba165c26905e2049442c42c998162fac602896117f1082610482d485870c0c0cd42b99bb6230c6eb42ab809e2a6a152c3eb0e010a4e1f587470eaa1a7446a899e846f172c75642278286077400b8a4f10a60d34113823702d109be01b807484cf22244814241860a1f8c1d98354847b0c1408a405f80be37aa0cfc26f033d08ce0238c5c83370e1c0f3819a83d7176415681ea845b376c6eb89b71bb907ae17e826283bf0ba40bec7e10d86205a0adc19d0556366a0a7c329081622cc4f286bd03ea149c4788619046504ce355870b09521ef417484cd02662e7a096c3ef062104a62bb823080c315c403083c4812b102c1e7406b93c231b2030c4df079d014e029813700d6014c05980611b62025402980b31ba604a40078363194e36640848cf08253223c02980b3189e02546cc885f008e07ac678406180d6223c035800f00c2364c0968db3193e0e4c6db812919cd04b6176806100d6014c04a8dbd16b2364c4b28571018a03246dd811b99ce26dc6db406180d62774035888f00c201ac096800f012a0f8c08d412d812a014c03e812d034605a40e282b90e5223ac0658705053633cc67d8b830ba22bea096c15b00a6366c1f58cdf04821d143a9869d0ff60ee42388b991b450186176806b001e02541f180610237325c65982e903d631ca030c06b00a6003c04a8061045a0ae408d80cb0ba233ec45f8cfc80c3014c66f82410ae203143a287b900c2368a08dc4e50166115c190845481bf11a414587f90b961c4c01d80de8193068c082406b85da01ac0298aa519ce02cc6d88d930192046c6d9808f025236dc53882cf020a36ec337818708fe2d02094c04f00a602cc6d88a1907d210246dd87450ea6382c5ce899e823701ac0298ce7012a36f40598db11b2603242b8812d018a36dc4db8dba80d70bb40298095023605f407380b301d212fc27288a719e2014c552809519fa33cc17481ef109601ac67b411b8192014c059811b02522ffc62782a519e104a608d80530e2a02545528129029e0ba40ce81eb19e6077c0628cfb05362dd41df8cf703ea210c1ee877a83d7032c3f541df8aae33cc5c68afa833b013c0238c50829f02546ee883719fa0aac1ca41298236014c38a84e50ae222cc5a683c507be02941fd811708c60b84228826708e2001406583a714de07aa08dc09500a6023c6d28bf9188623cc66f80cb0532251c0f381390252366c15582b50dce046c335412981663664272812d0ae22d3408b8d9f1b460b84071411d815e127a064c05302de029e059801a80f30a64724405385da01e413d80a7002e014c6ce822d1955014e03c8053014e005c04a8143155e09ec0b78a33019208b46598c7319620f4c65640c99b46337c6d289d31b3d029e03c827b00a602540538d9d1bca372c1168cab19ea2abc6f189b7025a377a053c079145a014c03c8aaf04f602540538d991ba633c46e883d3045a37340968ca6814f01e455780a7062601e413d816d114608f4047869306660e1c0c3805305262294094813904ba045c14781df09be2d3c4cc83df0a96032405540a782de006a03cc05300f2367404a8de51b6a0eb4053835312c233d2053cdb5012a37941748dcb014e33d4065829912c21f2c7238ddf0e3607d42bb88b308161edc25f86db0c8d029e6da80951bca0ba40b78cab0f2a012c741897f0e0a383405386eb1bbd029e04a808f0652029c2ed816b02da061c0f381770d02279a053c5bd0aee0cc40b1811d03cd01e60538053033a339c066808f00f2327c16182c91892004c4418db1038a) (ReplayFast.packedGroup 6 0x15640c985c9020b234c44881048467079c441422f89c635fa10ec22d043a08960398053044a183a116c2230c6e080a112ca0d0055088e0298073028d0876039814e827b2e8c41f813c842b0bac45d420d848e00ba101c0531a7a01cc6e941fd80961efa0fcc3c311260f020f5c0bb02a2020a0dfc57303c606fc48d40bb8ae602ec06888ca817702ec0a880831ae902ee05d81eb02a2020c0778d7c83d705440418d8502a2020c6bd81510106360405d8151010635f405d815101060fa42ad8d8303d635fc4088d87121233520f5cd7d1702113c6c340bb82a2020c6ba80bb02a2020c6bf855b12ca360a05dc151010602ec0d7c9bd119502ee0a88083017636042bf8d7b1b0e36141c28cd4834b069461e40bb802e054404180a1187a05440418d8102a2020c05d81a5808a323a05dc151010602844998d871b0a12a466a87a50645028605a83d7105a218c11c80bb01410586163823882ab0554017833d1b3505561a38155005e05842de80731b4a36642668bcf110205de1ce892d19bd05860178a711b39055601785d30fba053e0298d2481ef050c0098c04805f053c00180b3005e36d407b8c9f137e1f545dd40f7802e000a017c14f00060554009801701ee0584002804b046a00ba0b0c01701ee156c0bb80cd02c105de10a802f1776050c65640f780a626fc07b402f977600bc654416199f21e2463941558006004c001814f02aa02cc6ef8c0317b207ec0c585cd02ee154437d8dd50e0e29945a54155816607f20a7c00300a6051e00b802a826304942728a3a82470494007831c8243026405f8ae50221046613f85ec81bb0374138810101b1010623b8141068a24bc08c875a804f12a43a385bd110221841ce8187071a28043ed401f8ba6049452282ca8007014c001802b003e327c013805f035e0dba013c003003e327c029802b00e636f46d88db307260b546db8027171636d2013c5cb00820a4c0aa8812803f014c001802b003e04840138003003e0484029802b00e6048c58a87890262156c5ec859115da0af46f641318f12014c0158123162a07e4039806107be07dc0c382250ab62f6423b8dec824701cc02985d90b5a1e3c2ad8b1506521e242c88aed135a37b2090c053005601cc0d5816f1966329c2408cab162a32c423b8121146632b443d828f10362f22090ca5b0651007e00180530056007c6548789080903761788125148a0e1c2a98122803f014c01580dd003e009e3c48bb6803f01cc029801f0f12164200fc01f07d61e2401385d317b2080c5eb4027803e0fac0fc85ad0e62257c01387470f1e1ff426584c514f21a7429f83930936377c0a3880a81bb329c06e8cab00a600ac0398cb302421334027805d18e500be029802b00e632cc0278215005e32b2090c0530056013c5e4815d02b2206c44d828f05c22c740bc40dd80a600ac0dd8bc88173014c040c55b0055017e4df8bba804f0fac098400381ba000c0138db51b62017c49889e11b761f542b880730cf61bfc0a78db714be062c239405f9b6a1f546da80731b7a36cc266804f00be36dc10a815d05c5017e6da8dbd1b6600bc0058472805f013c01740278006014c698400381ba009c03980031ba6372c0408dd100be37341e98cf080bf000c02f8577124d020658a805f8006372c0398dd31b92013c02f8dd119e213340bd815900c9017e0018dc91b9622c46e681fb009e33c40668215176e05745bf881a805f2e7c25486ab07be1d543858295078e016a001c003005e017c04080b9001e01cc189812103f606940b08beb07a6302a0d2cc0902c320b40c586d2824337a467b8c05054220b40c58bd48237206c60340b980e602e408d8cfb19fa33dc00781ea823701cc05c800d008e03344e7821505c237a4150883a8173316462d8c5507a6309a040c40b00e6018202fc0731bca378c02f8ddf03f60204629800f1806062c0bb82cf0df502060fd804703962d4c53e828f17b21c142b885cd0a3a098c2d482e107be20a4135405f8aee0202017cb15000701cc05c8003005e377402f822d1329017e0078003005e376c600818b012e33ca017c04f017201cc001805f07e6003c0398053024200ba02fc00f009e01cc029805f005e19cc2c98afa805f017401784cd054237c202fc07300a6002c5878453181205640bd40038172000c679805f1bae003c0fd8479019a01cc6ee8b97173630040c5855b14be089437f83f107ca1d1472d8925112e112c25089ec80bf000c2c9860705721012001c0b90006174c08d8263051e003c2e9805300be33dc2d081fb07d20c1a08dc07305c2046c007805f80e6014c090804f019a0174266805e8243002c587845313d2301208dccf714d233f2001c0b90236013c2e9800311ba098c156800f04c60a3c166807300a60484017867482432c3c229827708f21334437838712ce0f7c05e820d0d29000e00782e10b26174c039805300062bec027898f0241000e0278003161e114c23c84cd10de1b341ef87c482430334039805308a618ac500837c8237013c2e980530446046c17088dd04c60a3c1568121034a1682090c0cd08f2058402e812113210586006889b1795046e02980730ba6046c56f8c2703961b940b08ad50b41046e02780cd08f2087408d81d08447164c02785d300e6014c59e822305c2098c1478afb005f033423c8a9100ba)))) (q (q (q (ReplayFast.packedGroup 6 0x20c00a81d303b606c403d408b913e038c05a8761036e0f5c2a3403b9afe11746ba4007803e049400384e309ca04c435b8111001e0d3c4c080a508e9001e092803b08ce118c003812100ee022c09d83d88117049401d846708c6001c090807700ea003c00f87610b2e044448680ab036e0d344c040078076118c233801f024a0e94003808b013a01dc01a80c301b20e2c19684dd03c603a204ec03b0116118c05181e3074a007c04e83271471027604e86b68147118c0928111013b13741ec408b8116001c01d846908c6119c00f8125123606c401e826f007203641c584dd0d6e0c9451a828c81172774003c007014d02060ea823a800f001c008818d03de0db4515403d923610e42a3403b803e0204091817f1242223407d85cb14c600ec24e82d7007a148c05988ab092502061b1849d04ca248416b8823003e0494045891b0a8e06c404083c708721d84088831b05c22d5419284bf111a0db4169807b00a600546be8d6b1c5a1d4471c8d750e92094a045c49d12420b5c045809d002a0b7c056803d0ad1027624e892105ae049404e800702c607941a586f703090276053808b9046007c24e832d01d213744908125006a040c1ec8076803f091c08581c1003e02740b9808b1afa046401784051a51022e04e84e5011628f204ec125013a0c1411e80fd0ec214a446d80a31215027600f81c1048e02746be802f1b3502760928571105a0f5c03b8ab3013a10cc009803703ee07e2040c125123606c404c807b1d7e0db44ab401f875a007c04040d58ab6059200fc0d5003e036409285d914860bc452282d1070d035600f812506f603542ec80dd0d2503561d680818256096c00fc3ad024a09c413b808104be035413b8271003e070409285d902e6298c51e8a45097e13741c38973027e08fc0d88761078e071417084231ad5097e13b8271024a248412f85d908c629141c3823f07b21fa426e811084bf09dc13883ad024a0206040812b127d02060e0801f04fe360c085808083ff150c29d84eb1495007e0ff83ad01fa007a09fc13f001e1b2211fc12500ee08fc2a3425b84be0364168849d096e037475f412b824a175c2e6825704b60bf424e80d9096e11bc29c854509fe141c095877300ed095e09286b70ec214a427582418a8613fc2808221924201dc01a86c881fb04944bb8305047a1d8429484eb09fe1404490849d0a8e0b5c13b81d504820e1c2ab86f70f09007e123802f0216349400f85cd179d007e123802f003e325c47481ff1b3a042c69280731b4a13345e780dd103609fc5fc828f01fa062c0bc82a51b31007e0ff8247005e042c69280731b4a36740078bf90316007c6d1817b19bd07fe123802f021605cc08c850882e717640928a4502e6095a0e0c10b0105022e23181250166139409888e501161062091c49d12420b5c09182d31dba0c9450841b1806a246a0cbc579110a070417a878282ff0b4c092849d06d20c94087417385e223e418282710f9a2842096c1ff025904560d18818821f04540cb810e81830e1c06081d5123505963078d16821b033c02f40e3821a1a9a05cc00701722a9c6574029817232bc003828300520bb40c98289056205fa014c007017232bc4da80071412001c1498011071209d40b28029193e05cc2b880e3113a033c2548c9703be1f0c65f40e385260e2413a8029193e32dc65d8c9b19720ba40718c7482e7227465580cf02e632d40ef8c9882e732cc06781df04da3272014c007017200a46574165800e064c00386d707c502e61598007059605941498173195a021405c8cb3192e327c63984ab196105ce00382cb03261b5c0b285d10aa205cc06285e1056606343058875056207142c08a7f00aa07d42dd839d0c4611c41c787410e0e06c464b41658022001c50482b307120a4c003889d04ea32b46598be91956307c15781930596325c1f18165159a033c4518c9e82cb001c1ce884d0c4a1e8c1108cb104c6327c63980cf05d205942f887e0855f32ac159800705960f8c3488c7284c729ac15785d314da19dc13142938526001c0c6821b05760614158887e831b3b3c0f3818d02d10a4e2b68235000d09d66538a83195632c46568637000e00440c982cb040a1b5c23b8add15c22fa444e83e3193e1f24067863d0d4a14443be839f07420fa426940b9817232bc5bd82ce817309d405c8293000d09d613a81bb195e004405cc0b9191d09d613a8c8f00a6121213ac0b3000e29ac13a81930ace0b544268acb08750b5639f8b2d083909d600382cf04ea1e7a167c2cf0052001a167cc8f048e00bc64b42cd853a1ab20c8c27b03210b2e0ee8874857b27fc4418265038a0aaa15dc193000d0a4e53582af11fe19dc46c427980a601cc015420998e6011461341a985ba06a20f8c2791af107b6025898d1ad9049e33481ed050e049c19c41e185ae0b6c0b541a78f06069a0e1c1c1038607843c141a78526070a0cac1951672082446d886d052506560ca8209034e07c2104c2170b1e078410488528573050c41683d703c6101c2d342ad98aa0114656429391720d442c781a705250a561a882148527234c318821484f3346c6c4826b819e07aa130c261165607841dd88da84c3293c2a78852807f2cac0e1803f04c108e60298020812b072445984db012904160c98104846b15642e78234831b06340f386f0846b) (ReplayFast.packedGroup 6 0x6bc68a40358ade3b8c01a8019000e004c01d804309d2005c0a183df0cb6323c66a80cb007230f201dc035003235f40778007006a006400988cf016630f46bf8bf31a2a0124067808f05da005c0118d6b191e049c0968b21062a3604254870b0f561d5446083df078e0a7a01ccbf314660c4201ac0351af500de0c98055086a159201ac08310ea26f4767803503262a0c2b3858512d6372201ac035010607740f7856f0022021411a801515e602e46cc8c4f17fe04b46e6403590ea020a011c2f906060c5200fcecf0acd001e00f807b0046246c01e8035000e00dc06c807103621d845ab80c700720dac05e4039806e008c06c81b1024a01c400f807b006a26043b04037800e00d4011803d0a8e246c03d801f007614041c585290ec22ad45aa836d006e06c405e80c6806f00d400f807b0076008c01e80070a8e14041c585290ec22d541b68075156a0c941468083124217ec01b800f160e29d201bc01f006a008c48d80070a8e00ec01e8501071601ec294876116aa01d455a8325051a24842fd836d145600e401b8568800f2c0c003803b806a01ec00f86b7064a03a2003c007004600d42a383d70a5d00d603a8083004600f42a380350a0213841c58b030076003c0928791144a01dc42b84b50ad101de03a8083004600f42a380350a0213841c5812500761e440078921097612f447e85688077008c2a3800700ea020c01a8279097e00f428084e107162c0c132801f024a26f40bf809d08b200ec170810e806b0494088803500e3008c01e85471236127406c8b030a0e06c41c5813b018e0dec75f40358d6e0be403a801f006a01c44de82d280e31adc18182f9024a0444011891b00ea007c0388387051a09142e140718046151c2838007050a255c2374035824a044401180991235008e03d801f00460da401a86b7060603a201ac08100ea01ec011812506960dac0e280070106007c25f808b0a7214a429285270a461d84170834d006a0f1c03885870156027404d8077013e029c05184231b32325c6c98d9d01e6021a04fc07704ca049400f800700f601d404181c5010212fc04585290ec20b8401a83c700460d3429280710156026c29c809d0a46149c29d80130d9211642fa85fb0c3602b405f4077800e01ec0e28081097e022c294876105c200d41e38023069a149403880ab0a4e16142d984e10a760dac24e80d908b201dc0098ebe813735f44c6809a80ef01dc2118d9d19be36946cc89e91b3d01de6ea8dc91bae33cc55d8ca8806b008c04585290ec20b8429185270a7614f425f808100ea01ec092834b06d6001c00f8077013e029405380d9017a00d439240bd801e3afa056c02f08ba02b46ea40a788b2071404182651dba17ec31080bd1afa029c017845d1ba902f604180bd015a02fe6c9845d1b3902f6041803a815b00bc47b845d0e12083c71c824e814f36546d58da707aa36b2052c1250441022e09282410115028e6cd802f0bfa376c6ea81991b91027e00b80130e49022e040802306d2022c181856f0ec20d7404e85c9113102761b5836900ea001c00f828d0b6d020603a802306d6007c092889f07ae20b426c84df00ee253c21980350716248406c846b1db9008e03d801f024a008c0878327061a14cc0928023003e001c03d80750106071408782e1064e0c3413c8081078e35f464781ed013612fc525853b0a72044429a81e90cb211bc34d4081813a008c00380750106007c092810f064e01ec186827905c201dc11f8725070e00d449080d908b20204132828508de14ec52584bf00750276011800700ea020c00f8125021e0c9c03d830d04f2323c17081c50a7a292c25f81b90c9e13a46be81ed01360f1c03b843f0b11026e1db84230e9e35a42528d6e811701ec003801f09d603a2011c125004601ec007801f0ec2260403a8083011626f403988ca811701ec00780750106022c05680170aa60b6446982e4804701d4041800f011602b41968017024a008c2a18545013a08fc1c383ab1469008e09d800700ea020c007808b015a005c092809b027e0e2c05f846f00ee17ec01180a28137026c03a8083003e003c04580ad065a154c4de82d905a612cc2b4409b8276001c00f808b065a01ec07484eb014a20b2045c00f00f6007c092849d01b22c0c045846d0d260b7c1b98213061a1d84053813b1331022e0078007024a022c04e85b68117049403b80bf01b2003c16f849d1d922c0c00b83ab0ad101d6092808b00ea044409c809b03ca0a040f080d8813701d435b81250116044409c807b001e007c4c082f9000e151c3c88e8b013a0e1c14085b680eb022c0078007024a01d429d81ef013e151a03ac09b011601d405e818f001e001c280837709d6039c43e81a080eb04940f78074813f027442386c8813707bc2a3408b93ba125a03dc37900f62484045850703c6151a045c08b00f6248404d80a706020bd406c8007024a078c48d8791070e02d4142809f08de14bc088409b83c6001c03d80d9024a026c4908717011607fc237828b01060a140cb81be813701ec06c89210116001c092800f002205d412b8301010207fc23782850181020629c84ff149501ee045800700f6026c00781b102021fc40ba808104ad026e0f1809a814f001c35b876109fe2612051c4370ad5026e48d8547016a026c483409d8a86141c364407b824a)) (q (ReplayFast.packedGroup 6 0x11fc1088db70af2291a051c5d911f1025e1328057005201d425381571c1a20bc4138975051e290c6dd405780ae01d405980071789015e03a81590ab6028c00780291712015c04b8bc91bda2b0c6f34097800200f43938bbe80af15cc03a800d00520ca404b823100ae3162051c075001602cc5ff8001007a028c1d18c04814700a40298b3d02de02cc4a9801a80eb00a4029802b00ea028c30740898bb23ab201ec02900a602ec01e8089005628843074089807a17dc01e80890052014c5468562811300f42bf8183007a00a4029850301522cf4060803d0afe00a405d80530ab62f240628ded01121682054c03d0a060304014823900a6156c5e485a118ae02a414c80cb001a28bc57640c1807a15fc0c18029007a28842bf82390176014c2ad859115da03143cd8dec807b03046d980c70b9615cc06180b308860ca46eb803d01ab032c67940c7880a030e05d802900a6183c01580a38fb2086405140c1817600a402980e50376101205ec0b31b9102ee0598dc900ea02ae0598965176d01d6014805314a101662b9803e807b00a40398ddd1baa37245c48ddb16fa1e943578cf2807700a46e887a1189d00b61538631082d00a6176808300ea35f40168029009a003c647402985da02f402c802900ea35f401d83df07d60fa46478a1f015500ee01d80bd018202ea01dc2ed007602ec03a80c31af900b617680bb00b201d46be802d007a033c5f98c8f07d60134015800b01872e7c05f403d817a35d2016c2ed017a02ec01e85dd00b20e2401480751afa030c6898165019e15e450687d90432361c17084cd198211e401686cd049a347c4c3866f051e188c30e8aeb095e1232061c0bd0176016403a8d7d018207ac2bc8a0d0fb208646c382e119aa133423c82728183033c3b640bf8042361a05ecb7b007902ee0148d7e815b001c61e405980ea35ec0d58058805302cc0148d7a814702145c48295117100a605182370146360c2ad86cb00523452051cd810176360c05980751afa02f405180ad000a2bc2051c0bb014502f605d8d8316f635d205dc0b305da0352051c0df1b0501d603a80bb014635fa05dc965014600f203ac07501470b2c0414075814635d405d80750ab600c46c140bb83b235d4051c2ed017601d4067824703d6288405181a4817701d401d80cf0afe156c6c184a9048e07ac0a18d7b115e0a8c6c24075835600ac510807502c902b60568164816b032c16640ad848e02ea055c08303e102a62bb819480c3091c0aa404380860182053c3bf005d02960298abc814715dc15c409f844a08b204ec08701c1026e5d4802e8133283c0174093821200ba045c961005d021e0298d7c80d3002403440818b8e0c1a03dc1ad005d01d60598d7f1ad601640a1857f00ea12fc1e288df0c220f7c1e38c8f010235d403d80cf1a2a004c5f98087149e07d418885551879021e0e281db0b7230f2040c4bf015101d60a18161044e15fc0a180b31afe345403a8d851d2a01ee1358d7480eb02cc4998017034a35fc038c06519a9016666a8d7d1ad602cc02c801312ee361c103807500e201de00b8c8e80eb076439c4071809a02cc6bf890f00ca36041a38d8480b335f46b58013002e016439c8075119d0166647804d1aea02cc6bf89191b0a282c01ec03d1b0501560ae830e808302d44e0882d0b4a028201ec55b05da345201dc007126500e6086802e806b156c6c1802f179d00a60ee8573174604f41b9832b0385008e1b5837b043e0852010c021005226f46c1803d0072010c1ef856f1dc6008c01a8d8519aa1ec42f44029804600f401a83890ade020c504805513e608d477181930022033c014800111e61c3440c816b08ee005443582e104ca02e452082cd007600946004029888601046d180291bd1010622180411bae366c014c3af0051010623b80cf08861254014c015005100f601a8389004608142b7803d0106282402a8011046a1c8c6db8db318920fa402482a8807b00841028d74806b008410280351aea008401a8205003236c2011c021040a008c01a865e8047021401182051b69008e1c4803d0ade01040428ee300aa3b3c00a80230172378c6ea803b19e901560c9801112d600dc2c2816880830084020403d8042020c01e8041845e00e201ec2051011008601e805300421b2c0398d408043014c0398021040a00f40f980da8007014c0018d22807b01cc02982050c6e34c411182030c1e16f401e8d470b5e123c0fa83df142d00f602980730c6e081469882230406183c067829b08ee01042098719137a1ed42f88d44807711fc25183eb097e28541ad4039800e30f401c89f3039e35f401a803b191e0fac03b812f00aa12fc27383b90e9a39dc049803d0e6a01646b58d7f00e21b5202ac03507d627cc03d812f006a233c5ac8055024e066c1ae8cd50e760d6c6c240779afa00ec647803913e6073c03b8081119e2d6402a8116810300d44f9807b80f635fc06784a90e8e21446b58d85075e05f45f18d8080f700d41f589f3100a11c435283910e42032c3a083c71d521c1c39b8d6b056e23046c040779afa00d401d8c8f07d600e44f981cf097e139c6bf822900e311e466a403d8196033c66c403b807227cc0e78d7d007600f400788ce80ab0be4161403d806a0d046c083e90c56335201dc0351afe003c66a88cf01961e5c3658d808073) (ReplayFast.packedGroup 6 0x96023804f18cd008e2c28036800301540418a090001006e14e8083032605ac13282510e32385427980928003018c00080550106006c01e80231506004447980d5106d008e031805500ea008c00d803d002202143868083032605ac1328011000202745208025181603545fc406380aa021403a80830326004404580870036008c2538e15110e1e8c385803d012602445388063051e29fc04481f5002a0c64201408780aa01d4041801b0046129c70a88870f4600f40438193010a0244049c29d118d02466d180d51be1022e02a803d002a0f8a044ca7f0d9e21d203ac0750166001c6274075810a01d406340878ba2154203ac04700aa006c03a80d5010501d60598dd280c72d7c38e4055804601540318075015608e4029803d0166349c0158d530116030c0484081805622cc036407580c60154011857100ea0f5c1da40758472014c01e8075010225942ad803d179e011c62b40818102014c01e80870d0e057c0ae8a9f0ca9021e11c8053007a01d2040c23900a600f404080870ab602244b28c6a811300f402389651b5d021e697804718710206029823903a200f43438075805602540364063807a35ac011807500aa15c406c82e90dbe1ee41ef84cf1b090156031805500eb02cc6bd406380c601540118299010201d405982030036268c05e407580e60a64059800b17fe003c00d803d0166217c03a408180a601545284063818e015602a80c10046018c02a8087067e00f410e82991b3e0c646d28bf90a26368c040800f1465021e01e8bcf029d01560318023010e0224029803d00aa01b43658d4900a600f402a806d0532006c17487cb1c8e01e438c871f0e3607d40c38e1509e61d4c38388c7088229c46ac40558532006c2ad809b01260154657800f1821026e03980ba8113014c19f860f00e6008c14c801b007a0b240448055001e01cc19f80230036029c5dd809b1969029e0398053016d026e0398bbb013632f202ac04f05d201544d14087810e35f4031801b0dd2025e5f982bd017d021e19f8d7d009e02d2031c023010e018c19f8097009e029c05acaf11b01029e02986bb0c1d025e01e80c10532053c0c581790dfe1d142ca8ab880c7021c011803d012e014c0318d6a813b11fc05a40638046021c04b805300c6027400480ac813b013c029801b03be361c3cb8d8080c7013c029801d00361b2c6c381df00a6018c46740978dd200f404b814f009e01b414c801b0d9602ec05387cb05d207d438f830f0ea6141204bc03d00161a1c0278bce810f021c6be8097080a34fa04bc023007a0cfc044cd9b012e022c6eb4023811233cc065809d0046006c0648cd518e6014c01584891775032606484e319f9032604180cb013a006c639804b01a9027600a8cd500a625942d04099808e0352011c089013233dc679809d001e072401e8129002203243658022813b04a42d04099807a337c1c185930112026406d80830c1e05740af8159153e035c04e8d0c81af003401e800f1592035c47789bf19b9036e029801119a903662718d8681af021463c40998036003c04c80d715b607f206bc0530022323a04cc5930036183c04c8bbb18e50226044805319aa032c044804f003603540428cfc81ab064c59a81de819700f466f4089807a337c041801b19aa013c663807319fa0ba4368815d02be0aaa00dc0cb0706006c0658cf30196022401080df01aa0054003803d002221d405c8715038a0fac66f8c2719fa2fac17480af08fa127c1e3884319ed035604480cb00a6335200dc5710196139407d808900a602cc36f87b900361a642958429092612b44268cd480370ed43dc84e514ae1144231844707f62a2408880d702da05ac2c280b30036004401b401b8346006a061c4e30129022604480c2818f00f454040898196001404480d9007a330a060c03d1ad502260658099011207ec06585a10b962bea044c0890182032c5f540898106032c0638ab1001e001407d888d097e13942388089067e128c5788c76818f003c065803d018e03ec44684bf09ca11c463884a319c5031e007802b007a2f3a060c0c1010600f46b580c10042031a060c00501aa1fb403986fb0e0e036406081b481b3156c01e8da101b2367c4b28af11b3503662ad803d067e368206ac0cb198d031e04180cb1982030c00280c1036a1c1470a80830ab6360c2e580fb111a13942388d7d1c1603161948d808187032c1c140c181960ba467e40bb80a6164205bc00703a102a60178d748147001c59e40998106335204bcd3f00e63772044cd7d01aa00ba03acd7b0132329a02bcd15041a349201ec057007a2ddc67c40578ab601d201ecb8900ea00f40148057000a013402480970af2022405185cb015202dc23f855b195e08643ec82e1126204d43af84f8816f0bbc01482990ab60f6c63440a98146172c03a80b3176d028e7568097816e00f403a8029012e028c6dd8073054211fc6de82111b6d028e04b803d00ae028c0148299009200142b983db026a0fa462a40a380520a6401e8057009200141cc409780ae2a840148299007a012400280b307b6313a02bc057005200f405980970dce028c05d80a909521d1c6dd8db10f3236da054c0a9017700a40b785a2814702240148057012e1b9c0148053046e158a04bc265012e028c054c029007a032c03a8073016636ec6d88dbd0542))) (q (q (ReplayFast.packedGroup 6 0xc5bd80010046000c014897700a6006c015800b17922f642c883eb099a244c2d040238002000c0148053003600ac005897717922f642ad84050b2215cc58a8ded08ee26c46f38305091627543c2804303ae085c13384268037008c0058003003600b42b9841b0002000c004802912ee014c01a8bd9080a1644266804900ba168201ac0030052014c04e402d8016008c01680030052014c510860f031625dc13082690ab600d46f68def15da11dc3388b410b4100d60188002805b0004001802900a62884307803117b1006e00080230006002c014816f0036288401680a118a500b6001802900a62884307818b12ee05bc13080a104d2316c62a8c5908ee19c45a08c268037000400d8c53134a000a00dc003001625dc2b9802d006a174c01f80b10ab6315c0f1801a806b000c4bb8035134a316c6288c591702315201ac091000500b6001802900a6183c4a98c2e8047091c01b85d30046000a013c0531679008e1348058803702c41b9813d0059000e0008d9d0006006c0a78d6a8037006c04180110326367c0118d93004e1b5c03a40278106064c3fc8607020a020a011c083010a2de4082401b8106064c011801b1146364a00dc0cf19be006c00c800a8047004404181931b46098c6c98cdf019e00640058479002a21d464b802307ea244c25f86d7103a23cc24a8d9a80072d840018007006a056c0a880830076024c0138bf900e601446d28d9b099a160c0c0849916ba2e7c28b8c4316d21d5402d84f50792157c19d86ab0dfe0f7c3de87ed0ab607d43bd8d9f0b361904323831709ed00d601a800b004e0544041803b000601445fc818b179e01542b88da30cf61bfc0bc8ac5051e206c6c94035875a00d403e8027000601440038151010600ec5fc846107c6276201ac017192d009e013801d000601440a880830076001c0498073188636946c980351b36004c005814d00c6325c6cf8061010d00d60138d9302a2020c01a4027801e009c00383e2804f009c001805102a2020c01d8bcf13c2260c6d140278006054404180510076001c04980730026002c4c18da3179e36946cd802704da367a031c04904d901560a8808300762fe40398da50b8e18b44f08d9b099a015422c860102ee020c4558243110101560008151010600ec0c5838900a203c43ad8e151c1a05e4147861f0a5a11c435889f9157101460668cde807700a46b5803b00c500f660b8c8e80770004014808900a2073c01e800b007605444998021040e017466a405180a202b201ac571139600d201ec089048e00a401a85cd1afa00a401e803b0042226c1708d87099a0ca402a8d808113156c5428d8280c700ec05480bf019e0ba44e780ac80af05740af822a807700046bf401f85d202fa005c00b010635ec00f800b1a79007e1018007189e00ec017801f019e0ba44e7400b80a635ec0058b5b1b61002e00f8063048e002a00fc0011b95002e0108db1019e00ec005805701d6007a02bc053141235ea005c0011b96063c0318057001636c40678d99189e0084023801e80c7014c6bd405780a62d6c6bd403b9b32002e01480531a7a2edc02b800b17fe00ec0448dc880832754031403b8002372c067802900a634f40b7804113c2003c5e2803a811300a40298d3d0ae6015c0038bc5189e012446b8cf08017002c6e6808b01123722045c0011b96015c067802900a634f42b98bb7040627846e88b7d0f4a275a005c0010052014c69e800b1b96015c0678bb702de02246e489e30082288401dc03b194d0226000802900a634f40c5800b1b96015c0678bb7040613340038c4f0092260c0c088271ba211c4147814480c715cc0d38633166d015e6d8802900a634f45bd8bb6806f018c0088095006e018c5168d74806f02540418d7b012a020c6c28083012a00a401b8d75006a015a01bc083006e022c04a8d7d1aea17340108d8717020312031c095011100de000809500c62fd401b8bfc80c7000403180111aed018e00080631afd0256043809481231f6410c877b1172104413e408780a6022c04880871b66052c69f4087810e024404d847312ee014c2b980a708361642053cb81060a003c3ec8c04813b183c18287d88127014c32a408b8116021c23980950126026e0078bfe812b0004083409388ee08e402980911442183c0078c0b180a024c08f80cd17d5024e3d188ad0ab60a3c08d4091805e003c5fc408d88ee1d1472d87a70722050422584a10842144427785368117003c044c01517e5021e0078c08808707dc021406d8106064c0b5887714d60964036408584c6020a03ac001010605bc014860b011e0994143801506160f8c042806d00ea0a3c386871c810b05bc01483e318aa367c602807780020c2c0418009159a1c74385828f011101d6041819302de00a4473806d051e1c744798b35106d01b60418a7f043603b2031c191010501560468076807b35ac01bcb5b0105000e6ce8001806e000401e800300aa091c01a4055826e015a01bc1bb0001000e0418137000300040018aa0803f03546e94003800200dc02a8003010636dc19f81930b7a29c400f4003816600f40018d7480ab00dc059803d000635d40088063189200dc01e859300da01545fd819302d2071400a811d0171018e01b803d0b2628240364055807a364a01bc03d006e00040178d92806f054404180011ae9) (ReplayFast.packedGroup 6 0x5405c804b0032002c6798c270aa202bc24f807719ee01b46734011802e00440118017005a2d6c5fd402d8046007c6008017001200b40108c0a805b000c067818f01322f92015c02118b500260008dd516b600040c78c531b6a0044601830b0002000c6da80470012077c0108de4803f005c0118b5b0022006400180011412005405c8021009e002c1f58029003e379441b862b19f900a60008db50e460aa200fc0010616000c000800b009e077c00f8c030012314a00fc4cd169221aa00bc0030046005c452801f04f602a200fc00100a6005c0c788a504ca35fc067801f04a61c6c0108003000235f40278d87040e00a200bc0010006014c6bf80171afa00c400e802b005a35d4067809680570004001803100a6005c6be8c3d008e35fc00f802b01521d740cf874f101a361c10383b907be004c11987ab00160b9c6c040318002000c0298017187a011c6bf88cf0062007c054880d040e2abc0388d848057000c029801f015220346c380010006014c00f80a9002e35f40158d7e806300040018053119e30f40238d7f005a35d4067817c805b00040018053002e35f461e80471afe20346c3820700521d74015caaf1b0a0a4466a40298002000c6bf87070e9e1edc0d981b5058a0ee43238645038a0f1c2cd866313b6360200bc0010006014c61e8047167e2cec6bf8571005235d4067801f002e002c01588cf17e62b34254837d102e1f8438f8937039a071c12a88af06860b0414b402b8002000c02980291aea007c6bf80cf187a011c08a40178002014c0148d75003e35fc067800300a6050c6c08013002e233c01e4029945a00040018053162a361461e80471afe233c13d808f02da079c17e8cd504ba0334033401f803e000a011c02301063452011c0011a8200ac00b8023000600bc0148d3f04723524174800b010212fc3f38cc68053000c014802f019e2fbc009800b005a0524001804f16522c940c086a50efa18f426084c707c2128429b402d800600a45f78013001600bc0a48cc70532034c01080b68053000c00e8029009e00bc06780a3004204cc6a440298c1e051c00540238356000a00dcc5901a2315a001c0010006008c00d89930069006e0018029006a006c0678037007e002c018802d0026050c281855b180e32bc6f38c57008a2762016c0350ab6000c0148053007e002c0168013006200dc00d80351bb2301c657818b009a20bc2d04031806200fe01f8037175600d201fc0370036000c014803500e60afc23c855b1bb237bc0a987d3099a379c65789510fcd00de01b80228037008c00d80379416000a00dc01b126200d6001802900a600ac01880010036000c01480531a623504015860f141a1f645108d4905c234fc4228cc68047000400d80030052014c011802b1a82351c6988007006a34fc04f8d49099a00dc005860f12a2066201bc001000600a40298d411a8e00d469f809f1a921334200802d00ca331a01ac0010036000c01480531a623504015824b0063005c00540238002006c0018029004600c46da8007154600d464f80370016308467340378002000c0148007006e0eb400d8c49008a2a8c6da811304020e0201bc001003631240228aa3000600a40398dbd1b6a00dc6d940358002006c0018029000e2a8c62480731b7a36d401a8db3009200de266806519cd00d6000801b000600a40398db508e628840c58759002e002c23b8b4119cd00c60118031001e00040018029000e005c0058037006a062c6018be51802033c0248982806b001c00b800b006e00040018029158a1bf471c86ff00e60c2c4c18e6705c21f6401a8c051bae0ad462a4035800600a456286fd0f160a6c01a8477115a01bc6ee4035800200d46f240378002000c0148073049628840078de51806377c0c58ac50dfa1e2c01ac6af19e900c60018029004606f414d801b00a600c401b800b0026001c01a89711952314460080cf0b5500d6000830b000615fc014807313062df43d28143055a00d401f804519660c8c639403f82860ab401a8c5b0646082201bc0310046000c01480070066260c01a824b072d00d60008cab008a314a019c001061500c600080030052008c0de807301de002c00380f91306033c6f28cab1296314c3448ddf006201045ec40318002000c014805302de300c0c580af006620541ce81f514c227e434b81a88047000c014801b1b76001c0b38c59004632c4022857311ae33ea011c0010006006c6dd8de30052008c6ed801700160afc67d402382ce316400d8dbb000600a4024868719f5006e0018023068e00c4001802900a6008c2bc801b019a106c2d0401b800600a400d8023081e25dc01880530056050c2bc855b0296272c67c8def081a37b40bd847b099a01340ac81808063000c01480530036008c20780310055008e00080030052014c0118d41006300045bd8bd88047000c014802302de028400180290036008c0098053002e00ac018840d0ab616846038c57008a03344ec8aec8047008c00b801a8047008c001802900a600ac2ad803516f6301a01ac013003500b600980a28047008c001802900a6052c015402380060c1401480530056062c2ad8023000a001c44d8c5717922bb4057820107de2052011c0030052014c015855b060a25dc2b989a516f6082c3c280f918ae37b45e48aed0b2207d40348bb28037)) (q (ReplayFast.packedGroup 4 0xc00680470021004e001800d0012005c00c800f000e011c0028be518b2062c14d8022801f000c0048019002e0074002800705d2156c02580130016009414c807904aa003c0c481570e3211e43f38b091e0603d426180fe800f000c0108047000e316a006c0210012000c00c8001000e00346f28c5305d2273c00ac0330031003e000800f1955003600b80030012003400d800f0072005420689e1195100960078c728037001c00c80170012000c01380cf004a0ba4368819d0032000c00480cf05d2273c2ad86070ae2006a012c6070006002400b8021181601ec023802500d602ea011c01900062bdc00b401f800600640048017019e017c00480170316300416380a4801b001c00c80030012007c02780cf001a0ba4155815d0da10036010800d18b5007e00c800300420034027801f05d2316a00fc01900060024067815f0da10036001804f003e000c00c8009002e003406786d10492055c413401f8006013c0018019002e002400681cb019e05c200cc017005e000a00bc0170076002200bc083002b05440044011800e3162004c003002e008c00f80090032002c00880150172012c43a8193038a07bc0b58265005a03345ad802901aa01dc01540298006012c00e8db3189200a42b886790b7100b6001819302d6099443a81ef038a) (q (ReplayFast.packedGroup 2 0x64010800d05d237c2002c0190012005c000800f000a001c008829b0046062c60180190006002400b800705d2004403f81fb000a0a6c011818b002603dc0058e670d0a0fe2009c009000600640008017000e0ba400280111cce1c6c3db86430e3e0a6c011818b0026003c0278c0f153a007c046800a8023) (ReplayFast.packedGroup 1 0x2e002400c8005000200544c14001801a000400c800715de006400280030012015c36840078006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30800 : (runProg 6 (evenMask 217) (s30800,get4 s30800 0) p30800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h34 h50 h67 h69 h74 h75 h77 h98 h115 h116 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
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
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s30800 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4900,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1167,Z5665,Z1167,Z1167⟩,⟨Z2014,(R (R Z6840 u34 34) u98 98),Z2014,Z2014⟩,⟨(R Z2996 u114 114),Z7802,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z304,Z4993,Z304,Z304⟩,⟨(R u74 Z1347 74),Z5864,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2217,(R (R Z7085 u34 34) u98 98),Z2217,Z2217⟩,Z3255⟩,⟨⟨(R u74 Z605 74),Z5189,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u77 Z1506 77),(R Z6246 u75 75),(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u112 Z2376 112),(R Z7363 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3506⟩,⟨⟨(R u67 Z970 67),Z5379,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u96 Z1655 96),Z6500,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u118 Z2764 118),(R (R Z7593 u34 34) u98 98),(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3763⟩⟩,⟨⟨⟨Z153,Z4927,Z153,Z153⟩,⟨Z1196,Z5697,Z1196,Z1196⟩,⟨(R u48 Z2035 48),Z6893,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3050 u115 115)⟩,⟨⟨Z336,Z5018,Z336,Z336⟩,⟨Z1380,Z6001,Z1380,Z1380⟩,⟨(R u48 Z2253 48),Z7124,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3320⟩,⟨⟨(R Z695 u13 13),Z5231,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1534 32),Z6358,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2411 48),Z7500,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3561⟩,⟨⟨(R u116 Z1030 116),Z5470,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1827,(R (R Z6554 u34 34) u98 98),Z1827,Z1827⟩,⟨Z2816,(R (R Z7649 u34 34) u98 98),Z2816,Z2816⟩,Z3855⟩⟩,⟨⟨⟨Z186,Z4943,Z186,Z186⟩,⟨(R u96 Z1244 96),Z5738,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2079,Z6969,Z2079,Z2079⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨Z391,Z5053,Z391,Z391⟩,⟨(R u32 Z1414 32),Z6074,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2300,(R Z7307 u75 75),Z2300,Z2300⟩,Z3372⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5317,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1576 32),(R (R Z6412 u34 34) u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2476 112),(R (R Z7524 u34 34) u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3645⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5548,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6600,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u116 Z2873 116),Z7705,(R u116 Z2873 116),(R u116 Z2873 116)⟩,Z3875⟩⟩,⟨⟨⟨Z265,Z4968,Z265,Z265⟩,⟨(R (R Z1305 u73 73) u81 81),Z5824,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2165,Z7006,Z2165,Z2165⟩,Z3157⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5086,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1466,(R (R Z6131 u34 34) u98 98),Z1466,Z1466⟩,⟨(R u77 Z2337 77),(R Z7334 u75 75),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3454⟩,⟨⟨(R Z904 u17 17),Z5355,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u32 Z1627 32),(R (R Z6455 u34 34) u98 98),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u116 Z2674 116),Z7551,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3704⟩,⟨⟨(R u118 Z1130 118),Z5582,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1978,Z6708,Z1978,Z1978⟩,⟨Z2958,(R (R Z7751 u34 34) u98 98),Z2958,Z2958⟩,Z4760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4907,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1178,Z5671,Z1178,Z1178⟩,⟨Z2018,(R (R Z6846 u34 34) u98 98),Z2018,Z2018⟩,Z3005⟩,⟨⟨Z314,Z4997,Z314,Z314⟩,⟨Z1351,Z5871,Z1351,Z1351⟩,⟨Z2229,Z7093,Z2229,Z2229⟩,Z3262⟩,⟨⟨(R u77 Z648 77),Z5196,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u77 Z1511 77),(R Z6258 u75 75),(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u112 Z2387 112),(R Z7369 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3522⟩,⟨⟨Z991,Z5394,Z991,Z991⟩,⟨Z1765,Z6508,Z1765,Z1765⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7614,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z3822⟩⟩,⟨⟨⟨Z158,Z4931,Z158,Z158⟩,⟨Z1200,Z5705,Z1200,Z1200⟩,⟨(R u48 Z2047 48),(R Z6923 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3077 u52 52)⟩,⟨⟨Z346,Z5028,Z346,Z346⟩,⟨Z1395,(R Z6038 u75 75),Z1395,Z1395⟩,⟨(R u48 Z2261 48),(R (R Z7129 u34 34) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3325⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z5257,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨(R u96 Z1548 96),(R (R Z6363 u34 34) u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2431 112),Z7504,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3589⟩,⟨⟨Z1036,Z5526,Z1036,Z1036⟩,⟨(R u116 Z1852 116),(R (R Z6562 u34 34) u98 98),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2829,Z7659,Z2829,Z2829⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4947,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1255,Z5764,Z1255,Z1255⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R Z6982 u34 34) u98 98),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3132⟩,⟨⟨Z405,Z5058,Z405,Z405⟩,⟨(R u32 Z1431 32),Z6094,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2307,(R Z7312 u75 75),Z2307,Z2307⟩,Z3385⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5330,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1582 32),Z6420,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2480 112),(R (R Z7530 u34 34) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3654⟩,⟨⟨Z1100,Z5561,Z1100,Z1100⟩,⟨Z1928,Z6622,Z1928,Z1928⟩,⟨(R u113 Z2924 113),(R (R Z7733 u34 34) u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3881⟩⟩,⟨⟨⟨Z269,Z4972,Z269,Z269⟩,⟨Z1316,Z5828,Z1316,Z1316⟩,⟨(R u74 Z2172 74),Z7034,(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R u118 Z3193 118)⟩,⟨⟨Z522,Z5106,Z522,Z522⟩,⟨Z1484,Z6140,Z1484,Z1484⟩,⟨(R u77 Z2341 77),(R Z7345 u75 75),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3462⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5360,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1643 96),Z6462,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7567,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3712⟩,⟨⟨(R u118 Z1137 118),Z5588,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1989,(R (R Z6738 u34 34) u98 98),Z1989,Z1989⟩,⟨Z2962,(R (R Z7764 u34 34) u98 98),Z2962,Z2962⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4913,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1186,Z5683,Z1186,Z1186⟩,⟨Z2023,Z6860,Z2023,Z2023⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨(R Z321 u3 3),Z5002,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1363,(R Z5966 u75 75),Z1363,Z1363⟩,⟨(R Z2239 u75 75),Z7103,(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z5201,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u32 Z1520 32),(R Z6266 u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2403 48),Z7489,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3530⟩,⟨⟨Z1018,Z5414,Z1018,Z1018⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6532,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7629,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3826⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4935,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u32 Z1219 32),Z5711,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z6951,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u116 Z3087 116)⟩,⟨⟨Z357,Z5033,Z357,Z357⟩,⟨Z1404,Z6052,Z1404,Z1404⟩,⟨(R u112 Z2275 112),(R (R Z7135 u34 34) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3331⟩,⟨⟨Z741,Z5271,Z741,Z741⟩,⟨(R u96 Z1558 96),Z6371,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2435 112),(R (R Z7512 u34 34) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3613⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5531,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1886,Z6570,Z1886,Z1886⟩,⟨(R Z2836 u115 115),(R (R Z7688 u34 34) u98 98),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3863⟩⟩,⟨⟨⟨Z247,Z4951,Z247,Z247⟩,⟨(R (R Z1278 u17 17) u57 57),Z5785,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6993 u34 34) u98 98),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3143⟩,⟨⟨(R u74 Z497 74),Z5073,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1445 96),Z6118,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2318 u13 13),(R Z7320 u75 75),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3425⟩,⟨⟨Z883,Z5342,Z883,Z883⟩,⟨(R u96 Z1602 96),Z6440,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2484 112),Z7537,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3666⟩,⟨⟨(R Z1121 u54 54),Z5571,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1954,Z6640,Z1954,Z1954⟩,⟨(R u113 Z2933 113),(R (R Z7739 u34 34) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3886⟩⟩,⟨⟨⟨Z289,Z4977,Z289,Z289⟩,⟨(R u74 Z1336 74),Z5836,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2189,(R Z7056 u75 75),Z2189,Z2189⟩,Z3222⟩,⟨⟨(R Z533 u3 3),Z5129,(R Z533 u3 3),(R Z533 u3 3)⟩,⟨(R u77 Z1498 77),Z6156,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u48 Z2350 48),(R (R (R Z7353 u34 34) u75 75) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3467⟩,⟨⟨Z941,Z5366,Z941,Z941⟩,⟨(R u96 Z1647 96),Z6480,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7575,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3738⟩,⟨⟨(R u118 Z1141 118),Z5612,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1994,Z6798,Z1994,Z1994⟩,⟨(R u50 Z2966 50),(R (R Z7768 u34 34) u98 98),(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4822⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4923,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1190,Z5689,Z1190,Z1190⟩,⟨Z2027,Z6888,Z2027,Z2027⟩,Z3026⟩,⟨⟨(R u67 Z331 67),Z5014,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1374,(R (R Z5990 u34 34) u98 98),Z1374,Z1374⟩,⟨(R u48 Z2243 48),Z7110,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z671,Z5212,Z671,Z671⟩,⟨(R u32 Z1530 32),(R Z6286 u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2407 48),Z7493,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3555⟩,⟨⟨(R u116 Z1025 116),Z5453,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u67 Z1809 67),(R (R Z6538 u34 34) u98 98),(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨Z2797,(R (R Z7643 u34 34) u98 98),Z2797,Z2797⟩,Z3830⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4939,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u96 Z1235 96),Z5726,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),Z6958,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3108⟩,⟨⟨Z378,Z5042,Z378,Z378⟩,⟨(R Z1410 u75 75),(R (R Z6064 u34 34) u98 98),(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R u112 Z2285 112),Z7156,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3339⟩,⟨⟨(R u77 Z764 77),Z5286,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1570,Z6408,Z1570,Z1570⟩,⟨(R u112 Z2472 112),Z7520,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3618⟩,⟨⟨Z1077,Z5544,Z1077,Z1077⟩,⟨(R (R Z1897 u33 33) u53 53),Z6588,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R Z2865 u52 52),(R (R Z7694 u34 34) u98 98),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3870⟩⟩,⟨⟨⟨Z260,Z4958,Z260,Z260⟩,⟨Z1284,Z5813,Z1284,Z1284⟩,⟨Z2136,(R (R Z6999 u34 34) u98 98),Z2136,Z2136⟩,Z3152⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5078,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1452 96),Z6126,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u77 Z2330 77),(R Z7325 u75 75),(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3436⟩,⟨⟨(R u50 Z899 50),Z5347,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1606 96),Z6450,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z7544,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3677⟩,⟨⟨Z1126,Z5578,Z1126,Z1126⟩,⟨(R u118 Z1966 118),Z6652,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u113 Z2939 113),(R (R Z7745 u34 34) u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4745⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4983,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1340,Z5856,Z1340,Z1340⟩,⟨Z2204,(R Z7067 u75 75),Z2204,Z2204⟩,Z3235⟩,⟨⟨Z565,Z5151,Z565,Z565⟩,⟨(R u77 Z1502 77),Z6166,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2361 48),(R (R (R Z7359 u34 34) u75 75) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3500⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5374,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1651 96),Z6492,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2720 113),Z7584,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3759⟩,⟨⟨Z1160,Z5653,Z1160,Z1160⟩,⟨Z2006,(R (R Z6819 u34 34) u98 98),Z2006,Z2006⟩,⟨Z2985,Z7792,Z2985,Z2985⟩,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4903,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1172,Z5666,Z1172,Z1172⟩,⟨Z2015,(R (R Z6841 u34 34) u98 98),Z2015,Z2015⟩,⟨(R Z2997 u114 114),Z7849,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z308,Z4994,Z308,Z308⟩,⟨Z1348,Z5865,Z1348,Z1348⟩,⟨Z2218,Z7086,Z2218,Z2218⟩,Z3258⟩,⟨⟨(R u74 Z606 74),Z5193,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u77 Z1508 77),(R Z6250 u75 75),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2377 112),(R Z7366 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3517⟩,⟨⟨(R u67 Z979 67),Z5380,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u96 Z1656 96),Z6502,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u118 Z2770 118),(R (R Z7594 u34 34) u98 98),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3764⟩⟩,⟨⟨⟨Z154,Z4928,Z154,Z154⟩,⟨Z1197,Z5700,Z1197,Z1197⟩,⟨(R u48 Z2038 48),(R Z6919 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3051 u115 115)⟩,⟨⟨(R u67 Z343 67),Z5019,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1385,Z6003,Z1385,Z1385⟩,⟨(R u48 Z2254 48),Z7126,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3321⟩,⟨⟨(R Z697 u10 10),Z5234,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1535 32),Z6359,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2428 112),Z7501,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3564⟩,⟨⟨(R u116 Z1031 116),Z5511,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1839 u34 34) u52 52),(R (R Z6556 u34 34) u98 98),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z2822,(R (R Z7650 u34 34) u98 98),Z2822,Z2822⟩,Z3856⟩⟩,⟨⟨⟨Z187,Z4944,Z187,Z187⟩,⟨(R u96 Z1245 96),Z5741,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2083,(R (R Z6972 u34 34) u98 98),Z2083,Z2083⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨Z392,Z5055,Z392,Z392⟩,⟨(R u32 Z1418 32),Z6076,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2301,(R Z7308 u75 75),Z2301,Z2301⟩,Z3375⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5319,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1577 32),Z6414,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2477 112),(R (R Z7527 u34 34) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3647⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5550,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6602,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u118 (R u116 Z2878 116) 118),Z7728,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩,Z3876⟩⟩,⟨⟨⟨Z266,Z4969,Z266,Z266⟩,⟨(R (R Z1306 u73 73) u81 81),Z5825,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u74 Z2166 74),Z7007,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3158⟩,⟨⟨Z513,Z5087,Z513,Z513⟩,⟨Z1475,(R (R Z6132 u34 34) u98 98),Z1475,Z1475⟩,⟨Z2338,(R Z7335 u75 75),Z2338,Z2338⟩,Z3455⟩,⟨⟨Z920,Z5356,Z920,Z920⟩,⟨(R u32 Z1632 32),(R (R Z6456 u34 34) u98 98),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7562,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3706⟩,⟨⟨(R u118 Z1131 118),Z5583,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1981,Z6712,Z1981,Z1981⟩,⟨Z2959,(R (R Z7752 u34 34) u98 98),Z2959,Z2959⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4909,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1181,Z5679,Z1181,Z1181⟩,⟨Z2019,(R (R Z6847 u34 34) u98 98),Z2019,Z2019⟩,Z3006⟩,⟨⟨Z315,Z4999,Z315,Z315⟩,⟨(R u74 Z1353 74),Z5872,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2236,Z7094,Z2236,Z2236⟩,Z3264⟩,⟨⟨(R u77 Z654 77),Z5197,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u77 Z1512 77),(R Z6260 u75 75),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2388 112),(R Z7375 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3524⟩,⟨⟨Z992,Z5397,Z992,Z992⟩,⟨(R (R Z1787 u3 3) u33 33),Z6520,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7616,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z3823⟩⟩,⟨⟨⟨Z159,Z4932,Z159,Z159⟩,⟨(R u32 Z1210 32),Z5706,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),(R Z6928 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3078 u52 52)⟩,⟨⟨(R Z350 u69 69),Z5029,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1397,Z6046,Z1397,Z1397⟩,⟨(R u112 Z2269 112),(R (R Z7130 u34 34) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3326⟩,⟨⟨(R u77 Z706 77),Z5258,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1549 96),(R (R Z6364 u34 34) u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2432 112),Z7508,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3591⟩,⟨⟨Z1042,Z5528,Z1042,Z1042⟩,⟨(R Z1866 u98 98),(R (R Z6564 u34 34) u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2833,Z7660,Z2833,Z2833⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4948,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1266,Z5767,Z1266,Z1266⟩,⟨(R (R Z2109 u33 33) u57 57),Z6990,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3138⟩,⟨⟨(R u1 Z420 1),Z5061,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z1432 32),Z6096,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2309,(R Z7316 u75 75),Z2309,Z2309⟩,Z3388⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5332,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1599 96),Z6422,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2481 112),Z7531,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3656⟩,⟨⟨Z1101,Z5563,Z1101,Z1101⟩,⟨Z1933,Z6624,Z1933,Z1933⟩,⟨(R u113 Z2927 113),(R (R Z7734 u34 34) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3883⟩⟩,⟨⟨⟨Z270,Z4973,Z270,Z270⟩,⟨(R Z1328 u10 10),Z5830,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u74 Z2178 74),Z7035,(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R u118 Z3202 118)⟩,⟨⟨Z524,Z5107,Z524,Z524⟩,⟨(R Z1489 u13 13),Z6142,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2342,(R Z7346 u75 75),Z2342,Z2342⟩,Z3463⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5362,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1644 96),Z6464,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z7568 u34 34) u98 98),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3713⟩,⟨⟨Z1138,Z5597,Z1138,Z1138⟩,⟨Z1990,(R (R (R Z6769 u34 34) u75 75) u98 98),Z1990,Z1990⟩,⟨(R u50 Z2963 50),(R (R Z7765 u34 34) u98 98),(R u50 Z2963 50),(R u50 Z2963 50)⟩,Z4799⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4915,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1187,Z5684,Z1187,Z1187⟩,⟨Z2024,Z6866,Z2024,Z2024⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨(R Z322 u3 3),Z5004,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1370,Z5978,Z1370,Z1370⟩,⟨(R Z2240 u75 75),Z7105,(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5202,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u32 Z1521 32),(R Z6268 u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2404 48),Z7490,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3531⟩,⟨⟨(R u116 Z1019 116),Z5416,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1796,(R (R Z6534 u34 34) u98 98),Z1796,Z1796⟩,⟨Z2787,(R (R Z7633 u34 34) u98 98),Z2787,Z2787⟩,Z3827⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4936,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1221 32),Z5712,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z6955,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u116 Z3093 116)⟩,⟨⟨Z359,Z5034,Z359,Z359⟩,⟨(R Z1407 u75 75),Z6054,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u112 Z2279 112),(R (R Z7136 u34 34) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3333⟩,⟨⟨Z742,Z5272,Z742,Z742⟩,⟨(R u96 Z1559 96),Z6402,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2436 112),Z7514,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3614⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5541,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6572,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R Z2838 u115 115),(R (R Z7689 u34 34) u98 98),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3866⟩⟩,⟨⟨⟨Z249,Z4952,Z249,Z249⟩,⟨(R (R Z1279 u17 17) u57 57),Z5787,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6994 u34 34) u98 98),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3147⟩,⟨⟨(R u74 Z498 74),Z5074,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1446 96),Z6120,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2319 u13 13),(R Z7321 u75 75),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3427⟩,⟨⟨Z894,Z5344,Z894,Z894⟩,⟨(R u96 Z1603 96),Z6442,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2485 112),Z7538,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3668⟩,⟨⟨Z1122,Z5574,Z1122,Z1122⟩,⟨(R u118 Z1958 118),Z6644,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2934 113),(R (R Z7740 u34 34) u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4733⟩⟩,⟨⟨⟨Z293,Z4978,Z293,Z293⟩,⟨Z1337,Z5837,Z1337,Z1337⟩,⟨Z2193,(R (R (R Z7058 u34 34) u75 75) u98 98),Z2193,Z2193⟩,Z3224⟩,⟨⟨(R Z534 u3 3),Z5132,(R Z534 u3 3),(R Z534 u3 3)⟩,⟨Z1499,Z6160,Z1499,Z1499⟩,⟨(R u48 Z2352 48),(R (R (R Z7354 u34 34) u75 75) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3488⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5367,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1648 96),Z6484,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7576,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z3741⟩,⟨⟨Z1142,Z5624,Z1142,Z1142⟩,⟨Z1995,(R (R Z6808 u34 34) u98 98),Z1995,Z1995⟩,⟨Z2973,Z7772,Z2973,Z2973⟩,Z4825⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u75 75),Z4924,(R (R u67 Z139 67) u75 75),(R (R u67 Z139 67) u75 75)⟩,⟨Z1192,Z5692,Z1192,Z1192⟩,⟨Z2028,Z6889,Z2028,Z2028⟩,(R Z3046 u115 115)⟩,⟨⟨(R u67 Z332 67),Z5015,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1375,Z5996,Z1375,Z1375⟩,⟨(R u48 Z2247 48),Z7111,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z5213,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u32 Z1531 32),(R Z6288 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2408 48),Z7497,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3557⟩,⟨⟨Z1027,Z5454,Z1027,Z1027⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6539 u34 34) u98 98),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2807,(R (R Z7644 u34 34) u98 98),Z2807,Z2807⟩,Z3831⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4940,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u96 Z1236 96),Z5727,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),Z6959,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3109⟩,⟨⟨Z380,Z5044,Z380,Z380⟩,⟨(R Z1411 u75 75),Z6066,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2286 112),Z7157,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3341⟩,⟨⟨(R u77 Z765 77),Z5291,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1572,(R (R Z6409 u34 34) u98 98),Z1572,Z1572⟩,⟨(R u112 Z2473 112),Z7521,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3619⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5545,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1899,Z6592,Z1899,Z1899⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R Z7695 u34 34) u98 98),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z3871⟩⟩,⟨⟨⟨Z261,Z4960,Z261,Z261⟩,⟨Z1287,Z5815,Z1287,Z1287⟩,⟨Z2139,(R (R Z7000 u34 34) u98 98),Z2139,Z2139⟩,Z3153⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5080,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1456 96),Z6128,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2332,(R Z7328 u75 75),Z2332,Z2332⟩,Z3437⟩,⟨⟨(R u50 Z901 50),Z5349,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1607 96),Z6452,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7545,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3699⟩,⟨⟨Z1127,Z5579,Z1127,Z1127⟩,⟨(R u118 Z1970 118),Z6692,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2942,(R (R Z7746 u34 34) u98 98),Z2942,Z2942⟩,Z4751⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4985,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u74 Z1341 74),Z5857,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2205,Z7082,Z2205,Z2205⟩,Z3236⟩,⟨⟨(R Z588 u10 10),Z5154,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1503,Z6168,Z1503,Z1503⟩,⟨(R u48 Z2362 48),(R (R (R Z7360 u34 34) u75 75) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3501⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5375,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1652 96),(R (R Z6494 u34 34) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2724 113),(R (R Z7588 u34 34) u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3760⟩,⟨⟨Z1161,Z5658,Z1161,Z1161⟩,⟨Z2007,(R (R Z6829 u34 34) u98 98),Z2007,Z2007⟩,⟨Z2988,Z7793,Z2988,Z2988⟩,Z4868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4905,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1175,Z5667,Z1175,Z1175⟩,⟨Z2016,(R (R Z6844 u34 34) u98 98),Z2016,Z2016⟩,(R Z2998 u114 114)⟩,⟨⟨Z309,Z4995,Z309,Z309⟩,⟨(R u74 Z1349 74),Z5867,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2226,Z7087,Z2226,Z2226⟩,Z3260⟩,⟨⟨(R Z616 u75 75),Z5194,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u77 Z1509 77),(R Z6252 u75 75),(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u112 Z2378 112),(R Z7367 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3519⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5389,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1657 96),Z6504,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u118 Z2776 118),(R (R Z7595 u34 34) u98 98),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3820⟩⟩,⟨⟨⟨Z156,Z4929,Z156,Z156⟩,⟨Z1198,Z5702,Z1198,Z1198⟩,⟨(R u48 Z2041 48),(R Z6920 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3052⟩,⟨⟨(R u67 Z344 67),Z5020,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1388,Z6020,Z1388,Z1388⟩,⟨(R u48 Z2255 48),Z7127,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3322⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z5237,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨(R u96 Z1546 96),(R (R Z6361 u34 34) u98 98),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2429 112),(R (R Z7502 u34 34) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3566⟩,⟨⟨(R u116 Z1034 116),Z5524,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z6560 u34 34) u98 98),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z2823,(R (R Z7651 u34 34) u98 98),Z2823,Z2823⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4945,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1247 96),Z5742,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2084,Z6974,Z2084,Z2084⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z403,Z5056,Z403,Z403⟩,⟨(R u32 Z1420 32),Z6086,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2303,(R Z7309 u75 75),Z2303,Z2303⟩,Z3378⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5327,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1579 32),Z6416,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2478 112),(R (R Z7528 u34 34) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3649⟩,⟨⟨Z1095,Z5558,Z1095,Z1095⟩,⟨(R (R Z1923 u69 69) u97 97),Z6604,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u118 (R u116 Z2879 116) 118),Z7729,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩,Z3878⟩⟩,⟨⟨⟨Z267,Z4970,Z267,Z267⟩,⟨Z1307,Z5826,Z1307,Z1307⟩,⟨Z2168,Z7009,Z2168,Z2168⟩,(R Z3184 u54 54)⟩,⟨⟨Z518,Z5092,Z518,Z518⟩,⟨Z1477,Z6134,Z1477,Z1477⟩,⟨(R u77 Z2339 77),(R Z7342 u75 75),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3456⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5357,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1636 32),Z6458,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7563,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3708⟩,⟨⟨Z1133,Z5585,Z1133,Z1133⟩,⟨Z1983,(R (R Z6721 u34 34) u98 98),Z1983,Z1983⟩,⟨(R u50 Z2960 50),(R (R Z7753 u34 34) u98 98),(R u50 Z2960 50),(R u50 Z2960 50)⟩,Z4775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4911,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1184,Z5681,Z1184,Z1184⟩,⟨Z2020,Z6848,Z2020,Z2020⟩,Z3009⟩,⟨⟨Z316,Z5000,Z316,Z316⟩,⟨Z1355,Z5956,Z1355,Z1355⟩,⟨(R Z2237 u75 75),Z7095,(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u77 Z660 77),Z5198,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1514,(R Z6262 u75 75),Z1514,Z1514⟩,⟨Z2401,(R Z7376 u75 75),Z2401,Z2401⟩,Z3525⟩,⟨⟨Z1016,Z5403,Z1016,Z1016⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6524,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7627,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z3824⟩⟩,⟨⟨⟨Z160,Z4933,Z160,Z160⟩,⟨(R u32 Z1212 32),Z5707,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2058 112),Z6947,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u116 Z3080 116)⟩,⟨⟨Z353,Z5030,Z353,Z353⟩,⟨Z1399,Z6048,Z1399,Z1399⟩,⟨(R u112 Z2273 112),(R (R Z7133 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3327⟩,⟨⟨(R u74 Z715 74),Z5269,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1556 96),Z6368,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2433 112),Z7510,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3594⟩,⟨⟨Z1044,Z5529,Z1044,Z1044⟩,⟨Z1871,(R (R Z6566 u34 34) u98 98),Z1871,Z1871⟩,⟨(R Z2834 u115 115),Z7665,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4949,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1275 u17 17),Z5771,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2110,Z6991,Z2110,Z2110⟩,Z3139⟩,⟨⟨(R u1 Z421 1),Z5065,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1440 96),(R Z6106 u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2312,(R Z7318 u75 75),Z2312,Z2312⟩,Z3397⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5334,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1600 96),Z6424,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2482 112),Z7532,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3663⟩,⟨⟨Z1103,Z5564,Z1103,Z1103⟩,⟨(R (R Z1950 u34 34) u54 54),Z6626,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u113 Z2928 113),(R (R Z7737 u34 34) u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3884⟩⟩,⟨⟨⟨Z272,Z4974,Z272,Z272⟩,⟨(R Z1333 u10 10),Z5831,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2181 74),Z7036,(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3207⟩,⟨⟨Z525,Z5114,Z525,Z525⟩,⟨(R Z1490 u13 13),Z6144,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2348,(R Z7349 u75 75),Z2348,Z2348⟩,Z3464⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5363,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1645 96),Z6466,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7570,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3733⟩,⟨⟨(R u118 Z1139 118),Z5610,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1992,Z6795,Z1992,Z1992⟩,⟨(R u50 Z2964 50),(R (R Z7766 u34 34) u98 98),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4805⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4921,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1188,Z5685,Z1188,Z1188⟩,⟨Z2025,Z6881,Z2025,Z2025⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R Z323 u3 3),Z5006,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1371,Z5982,Z1371,Z1371⟩,⟨(R Z2241 u75 75),Z7107,(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z5203,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u32 Z1522 32),(R Z6280 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2405 48),(R (R Z7491 u34 34) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3533⟩,⟨⟨(R u116 Z1022 116),Z5417,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u67 Z1798 67),(R (R Z6536 u34 34) u98 98),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨Z2795,Z7635,Z2795,Z2795⟩,Z3828⟩⟩,⟨⟨⟨(R u67 Z172 67),Z4937,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u96 Z1229 96),Z5714,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z6956,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3101⟩,⟨⟨Z360,Z5035,Z360,Z360⟩,⟨Z1408,Z6058,Z1408,Z1408⟩,⟨(R u112 Z2280 112),Z7151,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3335⟩,⟨⟨(R Z747 u13 13),Z5274,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1560 96),Z6404,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2437 112),Z7515,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3615⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5542,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6574,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R Z2839 u115 115),(R (R Z7690 u34 34) u98 98),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3868⟩⟩,⟨⟨⟨Z256,Z4956,Z256,Z256⟩,⟨(R (R Z1280 u17 17) u57 57),Z5795,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6997 u34 34) u98 98),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3150⟩,⟨⟨(R u74 Z501 74),Z5075,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1450 96),Z6122,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2326,(R (R (R Z7322 u34 34) u75 75) u98 98),Z2326,Z2326⟩,Z3430⟩,⟨⟨(R u50 Z896 50),Z5345,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1604 96),Z6444,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2487 112),Z7539,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3670⟩,⟨⟨Z1124,Z5576,Z1124,Z1124⟩,⟨Z1959,Z6646,Z1959,Z1959⟩,⟨(R u113 Z2936 113),(R (R Z7741 u34 34) u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4736⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4979,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1338,Z5849,Z1338,Z1338⟩,⟨Z2202,(R Z7061 u75 75),Z2202,Z2202⟩,Z3228⟩,⟨⟨(R Z536 u3 3),Z5137,(R Z536 u3 3),(R Z536 u3 3)⟩,⟨(R u77 Z1500 77),Z6162,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u48 Z2359 48),(R (R (R Z7355 u34 34) u75 75) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3489⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5368,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1649 96),Z6486,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2718 113),(R (R Z7578 u34 34) u98 98),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3756⟩,⟨⟨Z1148,Z5631,Z1148,Z1148⟩,⟨Z1996,Z6811,Z1996,Z1996⟩,⟨Z2982,Z7773,Z2982,Z2982⟩,Z4840⟩⟩⟩,⟨⟨⟨⟨Z141,Z4925,Z141,Z141⟩,⟨Z1194,Z5694,Z1194,Z1194⟩,⟨Z2029,Z6890,Z2029,Z2029⟩,(R Z3047 u115 115)⟩,⟨⟨(R u67 Z333 67),Z5016,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1376,Z5997,Z1376,Z1376⟩,⟨(R u48 Z2248 48),Z7114,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3317⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z5223,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨(R u32 Z1532 32),(R Z6292 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2409 48),Z7498,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3559⟩,⟨⟨(R u116 Z1028 116),Z5466,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1818,(R (R Z6540 u34 34) u98 98),Z1818,Z1818⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7645 u34 34) u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3852⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4941,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u96 Z1238 96),Z5730,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),(R (R Z6961 u34 34) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3115⟩,⟨⟨Z382,Z5046,Z382,Z382⟩,⟨(R Z1412 u75 75),Z6068,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u112 Z2287 112),Z7169,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3351⟩,⟨⟨(R u77 Z766 77),Z5309,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u32 Z1573 32),(R (R Z6410 u34 34) u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2474 112),(R (R Z7522 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3642⟩,⟨⟨(R Z1090 u81 81),Z5546,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1911,Z6594,Z1911,Z1911⟩,⟨(R u118 (R u116 Z2867 116) 118),(R (R Z7696 u34 34) u98 98),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,Z3872⟩⟩,⟨⟨⟨Z262,Z4966,Z262,Z262⟩,⟨(R (R Z1301 u73 73) u81 81),Z5816,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R Z2158 u10 10) u34 34),Z7001,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,Z3155⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5082,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1457 96),(R (R Z6129 u34 34) u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u77 Z2334 77),(R Z7331 u75 75),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3451⟩,⟨⟨(R u50 Z902 50),Z5351,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1608 96),(R (R Z6453 u34 34) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u116 Z2671 116),Z7549,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3701⟩,⟨⟨(R u118 Z1128 118),Z5580,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1972 u98 98),Z6696,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2946,(R (R Z7747 u34 34) u98 98),Z2946,Z2946⟩,Z4754⟩⟩,⟨⟨⟨Z300,Z4991,Z300,Z300⟩,⟨Z1342,Z5859,Z1342,Z1342⟩,⟨Z2208,Z7083,Z2208,Z2208⟩,Z3248⟩,⟨⟨Z590,Z5156,Z590,Z590⟩,⟨(R u77 Z1504 77),(R Z6242 u75 75),(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u48 Z2364 48),(R (R (R Z7361 u34 34) u75 75) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3503⟩,⟨⟨Z967,Z5376,Z967,Z967⟩,⟨(R u96 Z1653 96),(R (R Z6496 u34 34) u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2725 113),(R (R Z7589 u34 34) u98 98),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3761⟩,⟨⟨Z1162,Z5661,Z1162,Z1162⟩,⟨Z2009,Z6832,Z2009,Z2009⟩,⟨(R Z2993 u114 114),Z7799,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),Z4906,(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨Z1177,Z5669,Z1177,Z1177⟩,⟨Z2017,(R (R Z6845 u34 34) u98 98),Z2017,Z2017⟩,Z2999⟩,⟨⟨Z310,Z4996,Z310,Z310⟩,⟨(R u74 Z1350 74),Z5870,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2227,Z7088,Z2227,Z2227⟩,Z3261⟩,⟨⟨(R u77 Z647 77),Z5195,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1510,(R (R (R Z6254 u34 34) u75 75) u98 98),Z1510,Z1510⟩,⟨(R u112 Z2385 112),(R Z7368 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3521⟩,⟨⟨Z989,Z5390,Z989,Z989⟩,⟨(R u96 Z1658 96),Z6506,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 Z2780 118),(R (R Z7596 u34 34) u98 98),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3821⟩⟩,⟨⟨⟨Z157,Z4930,Z157,Z157⟩,⟨Z1199,Z5704,Z1199,Z1199⟩,⟨(R u48 Z2044 48),(R (R (R Z6922 u34 34) u75 75) u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3075⟩,⟨⟨(R u67 Z345 67),Z5021,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1390,Z6030,Z1390,Z1390⟩,⟨(R u48 Z2259 48),(R (R Z7128 u34 34) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3323⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z5252,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u96 Z1547 96),(R (R Z6362 u34 34) u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2430 112),Z7503,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3572⟩,⟨⟨(R u116 Z1035 116),Z5525,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1850 116),(R (R Z6561 u34 34) u98 98),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2827,Z7652,Z2827,Z2827⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4946,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,Z5743,Z1254,Z1254⟩,⟨(R (R Z2107 u33 33) u57 57),Z6981,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z404,Z5057,Z404,Z404⟩,⟨(R u32 Z1426 32),Z6092,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2306,(R (R (R Z7310 u34 34) u75 75) u98 98),Z2306,Z2306⟩,Z3384⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5328,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1581 32),Z6418,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2479 112),(R (R Z7529 u34 34) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3651⟩,⟨⟨Z1098,Z5560,Z1098,Z1098⟩,⟨Z1924,Z6616,Z1924,Z1924⟩,⟨(R u113 Z2921 113),Z7730,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3880⟩⟩,⟨⟨⟨Z268,Z4971,Z268,Z268⟩,⟨Z1314,Z5827,Z1314,Z1314⟩,⟨(R u74 Z2169 74),Z7015,(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u118 Z3189 118)⟩,⟨⟨Z519,Z5105,Z519,Z519⟩,⟨Z1481,Z6136,Z1481,Z1481⟩,⟨(R u77 Z2340 77),(R (R (R Z7343 u34 34) u75 75) u98 98),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3460⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5358,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1642 32),Z6459,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7566,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3710⟩,⟨⟨(R u118 Z1134 118),Z5586,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1984,Z6722,Z1984,Z1984⟩,⟨(R u50 Z2961 50),(R (R Z7763 u34 34) u98 98),(R u50 Z2961 50),(R u50 Z2961 50)⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4912,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1185,Z5682,Z1185,Z1185⟩,⟨Z2022,Z6856,Z2022,Z2022⟩,Z3018⟩,⟨⟨Z320,Z5001,Z320,Z320⟩,⟨Z1360,Z5960,Z1360,Z1360⟩,⟨(R Z2238 u75 75),(R (R Z7097 u34 34) u98 98),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z5200,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨Z1519,(R Z6264 u75 75),Z1519,Z1519⟩,⟨(R u48 Z2402 48),(R Z7381 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3528⟩,⟨⟨Z1017,Z5405,Z1017,Z1017⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6528,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7628,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z3825⟩⟩,⟨⟨⟨Z161,Z4934,Z161,Z161⟩,⟨(R u32 Z1216 32),Z5710,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),(R (R Z6949 u34 34) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u116 Z3086 116)⟩,⟨⟨Z354,Z5031,Z354,Z354⟩,⟨Z1401,Z6050,Z1401,Z1401⟩,⟨(R u112 Z2274 112),(R (R Z7134 u34 34) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3328⟩,⟨⟨Z724,Z5270,Z724,Z724⟩,⟨(R u96 Z1557 96),Z6369,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2434 112),Z7511,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3595⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5530,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1873,(R (R Z6568 u34 34) u98 98),Z1873,Z1873⟩,⟨(R Z2835 u115 115),Z7686,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4950,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1276 u17 17) u57 57),Z5776,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2121,(R (R Z6992 u34 34) u98 98),Z2121,Z2121⟩,Z3141⟩,⟨⟨(R u1 Z426 1),Z5067,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1444 96),(R Z6108 u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2317 u13 13),(R Z7319 u75 75),(R Z2317 u13 13),(R Z2317 u13 13)⟩,Z3424⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5340,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1601 96),Z6436,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2483 112),Z7535,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3665⟩,⟨⟨Z1116,Z5565,Z1116,Z1116⟩,⟨(R u118 Z1953 118),Z6628,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2930 113),(R (R Z7738 u34 34) u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3885⟩⟩,⟨⟨⟨Z287,Z4976,Z287,Z287⟩,⟨Z1335,Z5834,Z1335,Z1335⟩,⟨(R Z2183 u98 98),(R Z7054 u75 75),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3211⟩,⟨⟨Z531,Z5128,Z531,Z531⟩,⟨Z1497,Z6154,Z1497,Z1497⟩,⟨(R u48 Z2349 48),(R Z7351 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3465⟩,⟨⟨Z936,Z5365,Z936,Z936⟩,⟨(R u96 Z1646 96),Z6468,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7571,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3735⟩,⟨⟨(R u118 Z1140 118),Z5611,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1993,(R (R Z6796 u34 34) u98 98),Z1993,Z1993⟩,⟨Z2965,(R (R Z7767 u34 34) u98 98),Z2965,Z2965⟩,Z4817⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4922,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1189,Z5686,Z1189,Z1189⟩,⟨Z2026,(R Z6885 u75 75),Z2026,Z2026⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R Z326 u3 3),Z5013,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1372,Z5986,Z1372,Z1372⟩,⟨Z2242,(R (R Z7108 u34 34) u98 98),Z2242,Z2242⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z5205,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u32 Z1523 32),(R Z6284 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2406 48),Z7492,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3536⟩,⟨⟨(R u116 Z1024 116),Z5422,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u67 Z1800 67),(R (R Z6537 u34 34) u98 98),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨Z2796,Z7642,Z2796,Z2796⟩,Z3829⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4938,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u96 Z1232 96),Z5715,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z6957,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3105⟩,⟨⟨Z377,Z5036,Z377,Z377⟩,⟨(R Z1409 u75 75),(R (R Z6062 u34 34) u98 98),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u112 Z2281 112),Z7154,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3337⟩,⟨⟨(R Z748 u13 13),Z5277,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1561 96),Z6406,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2471 48),Z7518,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3616⟩,⟨⟨Z1070,Z5543,Z1070,Z1070⟩,⟨(R (R Z1896 u33 33) u53 53),Z6576,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2840,(R (R Z7693 u34 34) u98 98),Z2840,Z2840⟩,Z3869⟩⟩,⟨⟨⟨Z258,Z4957,Z258,Z258⟩,⟨Z1281,Z5801,Z1281,Z1281⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6998 u34 34) u98 98),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3151⟩,⟨⟨(R u74 Z504 74),Z5076,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1451 96),Z6124,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u77 Z2328 77),(R Z7324 u75 75),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3433⟩,⟨⟨(R u50 Z898 50),Z5346,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1605 96),Z6448,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2515 113),Z7542,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3675⟩,⟨⟨(R u118 Z1125 118),Z5577,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1960 118),Z6648,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2937 113),(R (R Z7744 u34 34) u98 98),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4742⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4981,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u74 Z1339 74),Z5855,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2203,(R Z7064 u75 75),Z2203,Z2203⟩,Z3234⟩,⟨⟨(R Z538 u3 3),Z5138,(R Z538 u3 3),(R Z538 u3 3)⟩,⟨Z1501,Z6164,Z1501,Z1501⟩,⟨(R u48 Z2360 48),(R (R (R Z7358 u34 34) u75 75) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3495⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5373,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1650 96),Z6488,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2719 113),Z7581,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3758⟩,⟨⟨Z1151,Z5649,Z1151,Z1151⟩,⟨Z2004,Z6814,Z2004,Z2004⟩,⟨Z2984,Z7775,Z2984,Z2984⟩,Z4843⟩⟩⟩,⟨⟨⟨⟨Z152,Z4926,Z152,Z152⟩,⟨Z1195,Z5696,Z1195,Z1195⟩,⟨(R u48 Z2032 48),(R (R Z6891 u34 34) u98 98),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3049 u115 115)⟩,⟨⟨Z334,Z5017,Z334,Z334⟩,⟨Z1379,Z5998,Z1379,Z1379⟩,⟨(R u48 Z2249 48),(R (R Z7118 u34 34) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3319⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5225,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u32 Z1533 32),Z6357,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2410 48),Z7499,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3560⟩,⟨⟨Z1029,Z5467,Z1029,Z1029⟩,⟨Z1825,(R (R Z6542 u34 34) u98 98),Z1825,Z1825⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7648 u34 34) u98 98),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4942,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R u96 Z1241 96),Z5731,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),Z6963,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3121⟩,⟨⟨Z383,Z5049,Z383,Z383⟩,⟨Z1413,Z6070,Z1413,Z1413⟩,⟨Z2295,Z7172,Z2295,Z2295⟩,Z3352⟩,⟨⟨(R Z775 u75 75),Z5312,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1575 32),(R (R Z6411 u34 34) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2475 112),(R (R Z7523 u34 34) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3644⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5547,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6596,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u116 Z2872 116),Z7702,(R u116 Z2872 116),(R u116 Z2872 116)⟩,Z3874⟩⟩,⟨⟨⟨Z263,Z4967,Z263,Z263⟩,⟨(R (R Z1304 u73 73) u81 81),Z5823,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R Z2162 u10 10) u34 34),Z7005,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3156⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5085,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1458 96),(R (R Z6130 u34 34) u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u77 Z2336 77),(R (R (R Z7333 u34 34) u75 75) u98 98),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3452⟩,⟨⟨(R u50 Z903 50),Z5353,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1624,(R (R Z6454 u34 34) u98 98),Z1624,Z1624⟩,⟨(R u116 Z2673 116),Z7550,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3703⟩,⟨⟨Z1129,Z5581,Z1129,Z1129⟩,⟨Z1977,Z6700,Z1977,Z1977⟩,⟨(R u50 Z2957 50),(R (R Z7750 u34 34) u98 98),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z4756⟩⟩,⟨⟨⟨Z303,Z4992,Z303,Z303⟩,⟨(R u74 Z1343 74),Z5862,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2209,Z7084,Z2209,Z2209⟩,Z3252⟩,⟨⟨(R Z591 u10 10),Z5164,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1505,(R Z6244 u75 75),Z1505,Z1505⟩,⟨(R u112 Z2375 112),(R Z7362 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3505⟩,⟨⟨(R u67 Z968 67),Z5377,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u96 Z1654 96),Z6498,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2726 113),(R (R Z7590 u34 34) u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3762⟩,⟨⟨Z1164,Z5662,Z1164,Z1164⟩,⟨Z2013,(R (R Z6839 u34 34) u98 98),Z2013,Z2013⟩,⟨(R Z2994 u114 114),Z7801,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30800 ok30800)
