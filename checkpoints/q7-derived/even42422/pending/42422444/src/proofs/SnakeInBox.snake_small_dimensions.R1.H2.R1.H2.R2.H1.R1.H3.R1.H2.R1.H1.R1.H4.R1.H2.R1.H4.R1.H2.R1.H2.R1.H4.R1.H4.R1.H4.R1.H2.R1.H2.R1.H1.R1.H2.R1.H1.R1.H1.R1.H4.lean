import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s15102 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1126004373065261210) (lf 139654621749430) (lf 9371900852629469298742)) (node (lf 113809185431691) (lf 8560262142083443769480) (lf 3424553) (lf 1157532865769537548)) (node (lf 33537051025429) (lf 134704470319253) (lf 3219847) (lf 1360001)) (node (lf 163831125229611) (lf 1826977) (lf 8043600158137004769310) (lf 16509927436))) (node (node (lf 92919001325703) (lf 8523341855) (lf 138555311210682) (lf 9298239979323086733370)) (node (lf 7674638256168252850312) (lf 59928551710733) (lf 3473729) (lf 1157554856136638478)) (node (lf 34636696870927) (lf 5973286937) (lf 7526983229984559317008) (lf 17248632906)) (node (lf 3154468879) (lf 1941669) (lf 9372080983420424912926) (lf 1622038))) (node (node (lf 13624270987) (lf 2105533) (lf 1056881) (lf 9372026966613175435342)) (node (lf 116558702772373) (lf 999913480378728646) (lf 3293515) (lf 1318934)) (node (lf 1319071) (lf 9224371956933029675210) (lf 7822338305145354944536) (lf 17248878790)) (node (lf 11879686289) (lf 1639378441399271468) (lf 7600977387255553949740) (lf 1359914))) (node (node (lf 112710479126669) (lf 118211393167559) (lf 3440913) (lf 1157503178686709768)) (node (lf 50029859676187) (lf 16174948559) (lf 3514795) (lf 909815645750247450)) (node (lf 100066833784966) (lf 6376087583) (lf 8043699236229295472668) (lf 141303754883180)) (node (lf 3825541145) (lf 8523472943) (lf 9371783754641110941742) (lf 16510386244)))) (node (node (node (lf 13355786375) (lf 4094009373) (lf 13872528070710125068344) (lf 9372080996614564446262)) (node (lf 96217938911367) (lf 181424653697099) (lf 3244331) (lf 1157562552583929868)) (node (lf 85837127663781805736280084) (lf 9003002018649834291348) (lf 3441021) (lf 17248878758)) (node (lf 59926403964941) (lf 1777873) (lf 9297996769550045495326) (lf 13288718350))) (node (node (lf 110511187435657) (lf 17114325175) (lf 114852675792889672121417788) (lf 9372081006510169096264)) (node (lf 679957) (lf 112713566560397) (lf 3178821) (lf 1157532866306408468)) (node (lf 52228882882575) (lf 14564384921) (lf 9371729694952907980816) (lf 17248911468)) (node (lf 855780697969049742) (lf 1099008067021340836) (lf 9298239969427482083368) (lf 15838576662))) (node (node (lf 24740957921293) (lf 1450145) (lf 2105585) (lf 9372026971011221946454)) (node (lf 47830836387863) (lf 5436465229) (lf 3490125) (lf 141300800765974)) (node (lf 1351717) (lf 8389369947) (lf 6346391615862070296604) (lf 141302815080522)) (node (lf 134702322458773) (lf 132507057627309) (lf 9298077842039919706156) (lf 14094221394))) (node (node (lf 918820095555379338) (lf 117661570236615) (lf 3375385) (lf 141300532838408)) (node (lf 3959676955) (lf 120410953392339) (lf 3441009) (lf 1157559254988521498)) (node (lf 10920724719606218129416) (lf 8523603999) (lf 9150566931048665137180) (lf 141304023400570)) (node (lf 16711622839) (lf 2007157) (lf 9372080992216517935150) (lf 15839314028)))) (node (node (node (lf 1122313) (lf 12685058221) (lf 2056315) (lf 8855364999165921312826)) (node (lf 9346855575561) (lf 113813212455051) (lf 3506477) (lf 1157509776159227918)) (node (lf 121506572230797) (lf 999917878962176198) (lf 3359103) (lf 17248878634)) (node (lf 130303739076749) (lf 1712289) (lf 8043708244528061857822) (lf 9932455956))) (node (node (lf 900803498022609030) (lf 466993) (lf 9445872510601273245884) (lf 9371900864724097204300)) (node (lf 1220629) (lf 8707854109071898132620) (lf 3408201) (lf 141302814638100)) (node (lf 999903581619609754) (lf 67626072694811) (lf 9372026932528314974224) (lf 17249026170)) (node (lf 3288702993) (lf 132506789159081) (lf 8855220876281263800364) (lf 13288816666))) (node (node (lf 1206988891270283277) (lf 1613893) (lf 3482023) (lf 9298276037806919712880)) (node (lf 84628054252200188107210760) (lf 5436448841) (lf 3359067) (lf 141303619682326)) (node (lf 99517413531813) (lf 6241755165) (lf 9371657643955939688476) (lf 1157562556744679498)) (node (lf 9002857885867424645268) (lf 1135039063399170220) (lf 9371873825534146887724) (lf 2015398))) (node (node (lf 1171471) (lf 1646665) (lf 3490073) (lf 1157503178955145228)) (node (lf 87421711769739) (lf 1744981) (lf 3252619) (lf 1157536165915082788)) (node (lf 128104447385737) (lf 14967038111) (lf 9372080982320913285148) (lf 129751499767816)) (node (lf 1531963) (lf 139104933028021) (lf 7822338320538517733428) (lf 16510435402)))) (node (node (node (lf 40134926082057) (lf 4228341791) (lf 69827243499579) (lf 9150566947541339553850)) (node (lf 82209907429036952849055752) (lf 119860593516682) (lf 3350935) (lf 1157532865903755278)) (node (lf 1302559) (lf 5973401625) (lf 7526956208386795044880) (lf 13154656324)) (node (lf 1062952877965025420) (lf 1908933) (lf 9150566932148176764958) (lf 11006148630))) (node (node (lf 9597722763) (lf 2105535) (lf 2105473) (lf 9372081008709192351820)) (node (lf 117108525703317) (lf 52232104534031) (lf 3539273) (lf 141297579147286)) (node (lf 270367) (lf 138003407855819) (lf 8043492068447412797464) (lf 141303754555460)) (node (lf 7583703057) (lf 68727060930637) (lf 7600896322462261133356) (lf 13288898596))) (node (node (lf 95118293049483) (lf 178126521466949) (lf 3293453) (lf 88520082333708)) (node (lf 7969822190145161560200) (lf 5436416017) (lf 3408225) (lf 141297579278362)) (node (lf 100617059377319) (lf 14832804045) (lf 8043618171436002656284) (lf 141303620632692)) (node (lf 3825655833) (lf 8523751471) (lf 9371765740242601426990) (lf 2015274))) (node (node (lf 1215997190170869775) (lf 110514274869385) (lf 3359007) (lf 88520081621004)) (node (lf 981886983818403978) (lf 64327135043605) (lf 3449251) (lf 1125990077601628196)) (node (lf 8560118009301034107016) (lf 761937) (lf 8043555122140730982430) (lf 13288701964)) (node (lf 11585104751533025091610) (lf 140204444672215) (lf 8043618185729653817398) (lf 11585104751533025091610))))) (node (node (node (node (lf 1130630) (lf 4094124061) (lf 136356019486902) (lf 9371909859828724056118)) (node (lf 87420906365063) (lf 8560262142083443753096) (lf 3457321) (lf 141302814572556)) (node (lf 51129237069845) (lf 134704470204565) (lf 3375485) (lf 2105510)) (node (lf 1417261) (lf 1810641) (lf 9371765731446508404766) (lf 9529638926))) (node (node (lf 110511187370119) (lf 12819325111) (lf 139654822838458) (lf 9372026955618059157562)) (node (lf 7674638256168252833928) (lf 59928551661581) (lf 3506497) (lf 1157559254183215118)) (node (lf 52228882915343) (lf 8120901657) (lf 8043492064049366286352) (lf 14094180434)) (node (lf 855780697969049742) (lf 2007237) (lf 9371765736944066543656) (lf 13556596758))) (node (node (lf 13624369291) (lf 1515697) (lf 2105599) (lf 9372081009808703979598)) (node (lf 116560313417877) (lf 8191291231262545068174) (lf 3342667) (lf 2105366)) (node (lf 1319069) (lf 8191345281055680184474) (lf 9371864807339775852568) (lf 141303083483244)) (node (lf 64325524299813) (lf 16175177901) (lf 8043699245025388494892) (lf 13154697284))) (node (node (lf 112711552868493) (lf 113812943986823) (lf 3457297) (lf 1157506477221642248)) (node (lf 3959660571) (lf 14027432137) (lf 3539297) (lf 127554154610714)) (node (lf 100067236438150) (lf 8523604055) (lf 9371864809538799108124) (lf 1157562559026380908)) (node (lf 8120639529) (lf 13577380161132188794928) (lf 9298086850338686091310) (lf 13557612618)))) (node (node (node (lf 11208351879) (lf 8389107757) (lf 136905775554793) (lf 8043681238323460374586)) (node (lf 113810124955783) (lf 181425459003467) (lf 3309867) (lf 1157506477624295438)) (node (lf 85837127663781805736280076) (lf 1540282755513507862) (lf 3473789) (lf 2105386)) (node (lf 59926403915789) (lf 2105561) (lf 9371783745845017919518) (lf 129751902421006))) (node (node (lf 110512261177481) (lf 516153) (lf 114852675792886373586534460) (lf 8855365009061525962828)) (node (lf 221207) (lf 8707854109071898132676) (lf 3227973) (lf 945844442366623764)) (node (lf 52231030431767) (lf 14564368585) (lf 9371765723749927010320) (lf 16375881844)) (node (lf 3288719401) (lf 15638012073) (lf 9372026945722454507560) (lf 2015254))) (node (node (lf 42333143965709) (lf 2105521) (lf 3350935) (lf 9372081014206750490710)) (node (lf 47832447000599) (lf 5436465225) (lf 3391829) (lf 115459526115350)) (node (lf 1315079681447624741) (lf 8389369941) (lf 6862900449926877265948) (lf 1157554860163170378)) (node (lf 846777897163456660) (lf 16980484301) (lf 9371864818334892130348) (lf 1900710))) (node (node (lf 918828891648401546) (lf 113263121064070) (lf 3408153) (lf 141302814539784)) (node (lf 6107160603) (lf 14363033811) (lf 3457393) (lf 1157562553523453978)) (node (lf 92919941079177) (lf 14967070927) (lf 9298140883638609985564) (lf 11141185544)) (node (lf 12416622745) (lf 68727597867093) (lf 9371765743541136310324) (lf 16376184948)))) (node (node (node (lf 22541666230281) (lf 12685058205) (lf 69827377979483) (lf 9371873833230728282170)) (node (lf 82208726765350394861289480) (lf 120410282221707) (lf 3391797) (lf 1157515273717448718)) (node (lf 8117414157133615939732) (lf 1108007568621101266) (lf 3383707) (lf 141303082745898)) (node (lf 846773498580074636) (lf 9445732885817342951584) (lf 8043735266125826129950) (lf 13288767508))) (node (node (lf 900812294115631238) (lf 96718788214909369626001440) (lf 14093889002893577273406) (lf 9298239989218691383372)) (node (lf 29139004497941) (lf 8707854107422429315212) (lf 3424585) (lf 1157554856539291668)) (node (lf 8191210140627843104910) (lf 67626072629275) (lf 9372080975723843518480) (lf 141302815031364)) (node (lf 7583703085) (lf 136904835670185) (lf 9371729710346070769708) (lf 115459056353306))) (node (node (lf 1207006484530069517) (lf 46734412161093) (lf 3514795) (lf 9372063014101892137072)) (node (lf 84628054252200188107194376) (lf 7583965261) (lf 3490139) (lf 17248993302)) (node (lf 11611218085) (lf 8389369885) (lf 9371720694350722990108) (lf 1157554860700041298)) (node (lf 104465954168998) (lf 1040497) (lf 9298239971626505338924) (lf 1622058))) (node (node (lf 25840603766799) (lf 1477229061658452036) (lf 3391773) (lf 1157506477490077708)) (node (lf 837756402579759242) (lf 64327135158341) (lf 3375481) (lf 141302814769188)) (node (lf 6789194545579406164104) (lf 778333) (lf 8043537107742221467678) (lf 16509894664)) (node (lf 34638576050203) (lf 136905641074869) (lf 9371864822732938641460) (lf 15570976850)))) (node (node (node (lf 84122371432583) (lf 8523341883) (lf 139654890217690) (lf 9298140900131284402234)) (node (lf 79724190736521) (lf 1679437) (lf 3375425) (lf 141300532887566)) (node (lf 17044242358287) (lf 8120901717) (lf 5829873768000938803216) (lf 17248583748)) (node (lf 1062952877763625100) (lf 1908901) (lf 9298140884738121613342) (lf 1359894))) (node (node (lf 10403029131) (lf 1548473) (lf 1056895) (lf 8855392031758801862734)) (node (lf 117110136316053) (lf 5302214671) (lf 3162443) (lf 90170758299670)) (node (lf 270365) (lf 120410684874907) (lf 7527046284777389129752) (lf 1157562556342026308)) (node (lf 11879702697) (lf 68727060930605) (lf 8043618180232095678508) (lf 115459727441956))) (node (node (lf 112710479093899) (lf 117111747322053) (lf 3326221) (lf 141296773898254)) (node (lf 1269787) (lf 7583965201) (lf 3440993) (lf 10805788698)) (node (lf 96218610196615) (lf 14832738461) (lf 9297996768450533867548) (lf 17248993512)) (node (lf 3825639465) (lf 7583948847) (lf 7600896323561772761134) (lf 13289160772))) (node (node (lf 1216014783430770703) (lf 128106595147913) (lf 3178789) (lf 141296639754252)) (node (lf 981886983952621706) (lf 102762974726248130400632852) (lf 3473785) (lf 1157562554194542628)) (node (lf 1342104577880981547) (lf 106390194915959185433296928) (lf 9297933719155262193694) (lf 115458116829196)) (node (lf 104466222637210) (lf 140204444672183) (lf 9371846809433940754486) (lf 104466222637210))))) (node (node (node (node (lf 9597689991) (lf 4094074909) (lf 13872528070710125068344) (lf 9372026953419035902006)) (node (lf 96216999387271) (lf 1663051) (lf 3162411) (lf 1157554856002420748)) (node (lf 33537051025421) (lf 9003002018649834406084) (lf 3391869) (lf 17248600230)) (node (lf 24741897609229) (lf 2105565) (lf 8043618172535514284062) (lf 11141234702))) (node (node (lf 110512261111943) (lf 12819325087) (lf 68727732084845) (lf 9298239987019668127816)) (node (lf 188437) (lf 100344827939109294114947084) (lf 3522881) (lf 10805739540)) (node (lf 52231030431771) (lf 14564384981) (lf 7527046280379342618640) (lf 17248698450)) (node (lf 104465417232550) (lf 2007205) (lf 8043618178033072422952) (lf 14093533206))) (node (node (lf 909811796654784651) (lf 1515681) (lf 2105597) (lf 9372026969911710318676)) (node (lf 2080579607) (lf 999913480378728590) (lf 3391821) (lf 107762944606230)) (node (lf 1319065) (lf 9224371956933029675162) (lf 9372026936926361485336) (lf 141303620354164)) (node (lf 64324987297813) (lf 139104396091597) (lf 8855355984270085161004) (lf 1622182))) (node (node (lf 112711552966797) (lf 118210990497927) (lf 3490065) (lf 141296371154952)) (node (lf 6107144219) (lf 14027432081) (lf 3342701) (lf 141302814687258)) (node (lf 1384489) (lf 6376054815) (lf 9371873816738053865500) (lf 141303754948724)) (node (lf 8120639513) (lf 1153054011597390000) (lf 9298239972726016966702) (lf 14094483538)))) (node (node (node (lf 13355835527) (lf 8389107741) (lf 9445854497302812229816) (lf 8043699252721969889338)) (node (lf 113811198697607) (lf 181425459019851) (lf 3326251) (lf 141296773808142)) (node (lf 85837127663781805736230924) (lf 119311441748167) (lf 3506557) (lf 17248600106)) (node (lf 90673421238059478307651596) (lf 1777825) (lf 8043681222930297585694) (lf 16509943822))) (node (node (lf 110512261243017) (lf 516145) (lf 9445872513900345000124) (lf 9298086866831360507980)) (node (lf 679959) (lf 8117504253868195217548) (lf 3293509) (lf 1157540562887917588)) (node (lf 86441664369572614550798350) (lf 14564368537) (lf 8043618164838932889616) (lf 17248977012)) (node (lf 3288719377) (lf 136905372803273) (lf 9372080988917983051816) (lf 16778215446))) (node (node (lf 42334217707533) (lf 2105505) (lf 3416479) (lf 9372026973210245202010)) (node (lf 13745439023113) (lf 7583965263) (lf 3424597) (lf 17248878614)) (node (lf 160531650773029) (lf 6241820701) (lf 7526983236581629083676) (lf 1157559258209747018)) (node (lf 1098981675520925860) (lf 15906480301) (lf 8855364991469339918380) (lf 15839051884))) (node (node (lf 918828892453707914) (lf 117661167575174) (lf 3424537) (lf 1157554855733985288)) (node (lf 50031738740763) (lf 14631469267) (lf 3482023) (lf 141298250367012)) (node (lf 128104984289447) (lf 17114587355) (lf 9371927859933582409756) (lf 9127149576)) (node (lf 16711622837) (lf 68727597867061) (lf 8043618184630142189620) (lf 16778838138)))) (node (node (node (lf 40133852274697) (lf 4228341815) (lf 69827377979451) (lf 8043735281518988918842)) (node (lf 82209907429036952849072140) (lf 113263389532298) (lf 3424565) (lf 141296773971982)) (node (lf 8117414157133615939724) (lf 1108007568621101254) (lf 3506559) (lf 17248993322)) (node (lf 1062952877965025444) (lf 1941737) (lf 8043744273325080887326) (lf 129752305074196))) (node (node (lf 900812294652502150) (lf 1564849) (lf 1153061709118423230) (lf 9372026965513663807564)) (node (lf 46731190542357) (lf 8707854109071898083468) (lf 3457353) (lf 1157559254585868308)) (node (lf 999903581619609742) (lf 104576584825608357357961290) (lf 7526974227183351070744) (lf 1157554859760517188)) (node (lf 3288670225) (lf 1117024664621220008) (lf 9371765739143089799212) (lf 16510042138))) (node (node (lf 95117487743115) (lf 178125984563269) (lf 3547567) (lf 9372081028500401651824)) (node (lf 972878685320454292) (lf 5436448785) (lf 3318163) (lf 738678859909857306)) (node (lf 12148088997) (lf 14832853205) (lf 9371729701549977747484) (lf 1157559258746617938)) (node (lf 135252682408119) (lf 925743) (lf 9372026947921477763116) (lf 14093533226))) (node (node (lf 43432789811215) (lf 1477229061658451976) (lf 3440925) (lf 141296639590412)) (node (lf 981871590655615114) (lf 64327403610181) (lf 3408249) (lf 1157554857613033508)) (node (lf 8560118009301034123428) (lf 778329) (lf 6862963501421172195358) (lf 11141218316)) (node (lf 67624193450011) (lf 16443416757) (lf 9372026952319524274228) (lf 2015464)))) (node (node (node (lf 92918464454791) (lf 4228309023) (lf 139654890217658) (lf 9371927876426256826426)) (node (lf 6493974569610265067656) (lf 59928551710789) (lf 3408193) (lf 1157536164438687758)) (node (lf 34636696870935) (lf 5973385241) (lf 9371648630159615164432) (lf 1622177)) (node (lf 8707709976289488437388) (lf 2007277) (lf 9371927861033094037534) (lf 344086))) (node (node (lf 13624254603) (lf 1548465) (lf 1056893) (lf 9150666037728258162766)) (node (lf 117110136348821) (lf 6375989263) (lf 3195211) (lf 141298250317846)) (node (lf 270361) (lf 138003407855771) (lf 9371765728147973521432) (lf 141300801781834)) (node (lf 16174686383) (lf 62129722466349) (lf 8855274919476792344620) (lf 129753378816036))) (node (node (lf 112711552835723) (lf 13758963909) (lf 3211535) (lf 17248878625)) (node (lf 2080612379) (lf 14027448525) (lf 3473761) (lf 17248239642)) (node (lf 100617059360903) (lf 6376087631) (lf 9371783744745506291740) (lf 141304023285882)) (node (lf 3825639449) (lf 1040463) (lf 8043618181331607306286) (lf 115461874925636))) (node (node (lf 87420906365067) (lf 128106595131529) (lf 3309861) (lf 10805673996)) (node (lf 1286173) (lf 102762974726248130400518164) (lf 3506553) (lf 1359905)) (node (lf 163830319906859) (lf 1827025) (lf 8043564129339985739806) (lf 15570403340)) (node (lf 137451705696443) (lf 136905775308983) (lf 9371864823832450269238) (lf 137451705696443))))) (node (node (node (node (lf 11208302727) (lf 8389107765) (lf 1693423836756377656) (lf 9372062982216054931510)) (node (lf 113809185431687) (lf 50033081294923) (lf 3195179) (lf 1157559254048997388)) (node (lf 51129237069837) (lf 8117540287063797563540) (lf 3416479) (lf 15570616481)) (node (lf 59926403964965) (lf 1810593) (lf 8855274911780210950174) (lf 9529802766))) (node (node (lf 92919001391241) (lf 12819292335) (lf 114852675792889672658288700) (lf 9372026963314640552008)) (node (lf 221205) (lf 100344827939109294114897932) (lf 3547567) (lf 17248190484)) (node (lf 34636696838159) (lf 16711885015) (lf 9371720687753653223440) (lf 2105576)) (node (lf 104465417232526) (lf 1613989) (lf 9371864816135868874792) (lf 1900566))) (node (node (lf 1155085) (lf 2105529) (lf 2105593) (lf 9372081013107238862932)) (node (lf 30238650343447) (lf 999913480378695822) (lf 3457357) (lf 111061479538710)) (node (lf 1319057) (lf 9224371956933029609626) (lf 9372080980121890029592) (lf 141304023007354)) (node (lf 93091568025198314593222676) (lf 139104396091565) (lf 9150503889449974857772) (lf 13557350474))) (node (node (lf 774704907479523466) (lf 118211393151111) (lf 3522833) (lf 141296371318792)) (node (lf 50031738724379) (lf 1728595) (lf 3408241) (lf 1157554856941944858)) (node (lf 1333096279248805896) (lf 6375989279) (lf 8855419025868775440412) (lf 137455463571578)) (node (lf 12416639145) (lf 9445818463007429755056) (lf 9372026949020989390894) (lf 1900742)))) (node (node (node (lf 13356032135) (lf 12685107381) (lf 9445854496202495295672) (lf 8855355991966666555450)) (node (lf 1187857) (lf 120410416455883) (lf 3391789) (lf 725164211931660302)) (node (lf 86322065875085) (lf 135804116164807) (lf 3539325) (lf 141300800765994)) (node (lf 90673421238059478307602444) (lf 2105553) (lf 8043699237328807100446) (lf 11141283860))) (node (node (lf 756688309946753158) (lf 499761) (lf 9445872513899808129212) (lf 9371873843126332932172)) (node (lf 679963) (lf 8707800064226900869260) (lf 3342661) (lf 127554154561556)) (node (lf 86441664369572614550765582) (lf 1794139) (lf 9371864802941729341456) (lf 2105590)) (node (lf 3288703017) (lf 136905372803241) (lf 7600842279266732589100) (lf 11141333018))) (node (node (lf 42334217805837) (lf 9445588753034933305504) (lf 3449251) (lf 9372081016405773746266)) (node (lf 84628054252200188107210772) (lf 5436465169) (lf 3359063) (lf 141303082745878)) (node (lf 160532187676709) (lf 8389369933) (lf 8043492070646436053020) (lf 141303754604618)) (node (lf 1098981675520925844) (lf 139104127393965) (lf 9298086849239174463532) (lf 16375922804))) (node (node (lf 918828892453732493) (lf 117661570228358) (lf 3473689) (lf 1157559253780561928)) (node (lf 6107389979) (lf 14631485651) (lf 3506545) (lf 141300533067812)) (node (lf 128104447402121) (lf 14967038159) (lf 9372026939125384740892) (lf 13288669192)) (node (lf 16711622825) (lf 139104933028053) (lf 8855274923874838855732) (lf 115462277578826)))) (node (node (node (lf 40134926016521) (lf 4228341807) (lf 68727731871803) (lf 8855419042361449857082)) (node (lf 82209907429036952849072136) (lf 119860459298954) (lf 3359035) (lf 882794047180668942)) (node (lf 8117414157133615890572) (lf 8120901719) (lf 3539327) (lf 141304022384682)) (node (lf 1062946280693858444) (lf 2007273) (lf 8855419026968287068190) (lf 10334978070))) (node (node (lf 900812294652559497) (lf 1564833) (lf 1153061708849987774) (lf 9372062994310682837068)) (node (lf 99516339658901) (lf 1695823) (lf 3490121) (lf 141303754162196)) (node (lf 1318945) (lf 104576584825608357357961242) (lf 8043483061248158040088) (lf 1157559257807093828)) (node (lf 7583703081) (lf 1941613) (lf 7527109346167288709164) (lf 11141414948))) (node (node (lf 112709673787531) (lf 178126521434181) (lf 3383707) (lf 9372081032898448162936)) (node (lf 972878685320454280) (lf 7583965257) (lf 3375457) (lf 1157515274522755098)) (node (lf 12148121765) (lf 14832853197) (lf 9371765730346996776988) (lf 141303083761772)) (node (lf 1107989974287311014) (lf 8523751503) (lf 9372080991117006307372) (lf 15838576682))) (node (node (lf 43433863553039) (lf 12101460473106039078920) (lf 3490077) (lf 1157515273583230988)) (node (lf 981886983952629915) (lf 64327672045637) (lf 3424633) (lf 1157559255659610148)) (node (lf 8560118009301034123400) (lf 778321) (lf 7527046288075924013086) (lf 9395585036)) (node (lf 67623924883483) (lf 1135043461982617780) (lf 9372080995515052818484) (lf 67623924883483)))) (node (node (node (lf 110510650499207) (lf 4228243487) (lf 1144052860663316666) (lf 9150666026733141884986)) (node (lf 7674638256168252850316) (lf 42336231399437) (lf 3440961) (lf 141302814588942)) (node (lf 52228882915351) (lf 8120901705) (lf 6346391609265000529936) (lf 13557309514)) (node (lf 1433647) (lf 1941701) (lf 9372026940224896368670) (lf 13153894422))) (node (node (lf 10403045515) (lf 1548449) (lf 1056889) (lf 9298239990318203011150)) (node (lf 98966516727957) (lf 113813078204559) (lf 3244363) (lf 17248337942)) (node (lf 270353) (lf 138003407790235) (lf 8043618169236979400728) (lf 15570878625)) (node (lf 11879686313) (lf 68726792233005) (lf 9371783753541599313964) (lf 16510124068))) (node (node (lf 95118293082253) (lf 14295867589) (lf 3408145) (lf 1157502079175065608)) (node (lf 32437673631771) (lf 14027448521) (lf 3490145) (lf 882794047985975322)) (node (lf 95668787273862) (lf 8523604059) (lf 7822338307344378200092) (lf 1157559260491448428)) (node (lf 8120639541) (lf 1040431) (lf 8855274920576303972398) (lf 129755526299716))) (node (node (lf 96216999387275) (lf 7969930299079227113608) (lf 3326245) (lf 882794047046451212)) (node (lf 15944730714125) (lf 117112149942421) (lf 3187075) (lf 1360033)) (node (lf 163831125213227) (lf 2105567) (lf 8043591150937750011934) (lf 129751768203276)) (node (lf 1126004373065261210) (lf 139654621749462) (lf 9371873831031705026614) (lf 1126004373065261210))))))
set_option maxRecDepth 524288 in
private def p15102 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18c032852b0aae21340f2883c8907110c22486050d621114304883b0eae0eec2da838b070a093412582470482067408b8557107a052422184490c0a111c303827d0bf60c7c21c81e5016610242f584fb02a211442d18483036e00640b443178886111c30384450c1218041f583170a030e641d18758862f11142218609088e181c30083eb0892181413e85fb10760e3c1c58385048e0c5c2fe82ab056a00f40238501072e1d7c1dd85b500c60194295855710a2078c0f285a30a7a000c01084bc8a030e141c7883b0886111430484490c0a09f42fd83170bfa0ad402382ab007a111c303824b048e1d5c1dd85b500c60194295855710a2078c0f281df0b4614f42f5815102f2008400143178772094c39a427d9076110c2238607089218142228609071e0e2c13e8011062e17f41dc85010c020fac3af83a3072e0a0a280c4430892181418b85fd05a6111430483b9069e20ec223860708720e1412682410a0209442c185d90a5606e41f184e7089a131415380470096155c08b80bd060617ac1f6875e8bb3110c224860504fa00441c7824d0496028404280870bb1160e1c7827d0022140412884430892181418b85fd05a6111430483b9069e10e4126824b0b06011c15384c5089a139c1f181b90a561fe4050458388860c5c2fe827d00220e3c126824b0b05140622183170bfa09f4008838f049a092c28085838146212c29545018a02110c2248605088a182418b85fd077220ec126803b007220c437386a10b06046c367450184fa00441c5838f04fe000c22184490c0a111430483170bfa0ee413e801110760dfc126824b048e090411c800d04ca04d440c86cf0c06160c064853c862f09f4008883b08860e3c1c58385049a092c123824104720c5c2d1850104b60b8c15582b5007a000c00680a1103214ac009853c8a03110c2248605062e168c13e8011088a18241c582470a020eec2da881f0a56004c42a4501888a110c30484470c0e18041f5883b0eae0e5c3af4317862e20ec1d58756862f09f4008883b0886111c30384490c0a1114304838f07160e1412383bb10a616d440f852b04ba0aac15a827f007a011c0328557062e21341f685eb0a0206fa18bc443088e181c18b860304ca000a426c4450886182410683530892181416d81b9027e111c3038439049a2132428c4450886182410683530892181416d81b9027e111c3038439049a0fac18d884d881213d427b844d089e11cc23084db021602541bd80db024601c441885829097110c2248605088a18241dc883b04960904342804d033216d241fc1150cdb010c001412b888a110c304843906fe093411c8353041a0dec08582330256036c098858284fb20ec22184470c0e112430284450c120e3c1c58385049a091c33683bb077216d42fe885310a209f415a804700c601942958557027e06e41a9820d1096117c226847302160434058883f1099214e22184470c0e0e2c12381e510a6215625e853c90a3110c22386070c02111430483eb10a219ac1cb866e90a3110c22386070c020c6c222860907d610e420484f7089e118422486050cda0ee42fe83bb0b6a20ec1c7838510a2212c12e82b49097011c031852b027e212a336c83b0cda1d5c13d874290a7078c0f285a3005a14f2428c1b70372168c015852a909f0e2c12384bc84fb20ec22184490c0a1114304825b0bfa0ee4336827d0ead213606d883b0886111c30384490c0a11143048439071e0e2c1c2824d048202c4184811307d2155c204884501fe13dc1dd83b9089e16d42fe8461056a018c29581b910970b6c04c484983720b6c1f14847840e10aa422c20d06a61024215884389ea21062838504907f0c8c41ec0d50a79207e1c7824d0496018c051480585f6207c27a44ad88fa11fe26a84ac82971bcc399814b08fe201412c483b873a110c2238607088a18241238241074207342f583ed0e5917fe3898685030a1bd22ecc5d907b617fa41cc38b049a091c06a40fb83fa03ea3a9c753015a1b3a41bc03b0005149614f8185012214920d1c24b0472003c00681a28cff00fc00141bf837e05440b942e385c619fa41ac823021920ce1bf82c6906308e41bf8132905f00ec03544d786f610cc28884d68d03124c0e3467f84b609fa127c67f0d02093a1f3c44907cd20b624e82329057098c00148298076019a413c45509c520960ac81d290470dec239850709b12086283848e86b7050c1ad80650229207e28384ca89bf114c26f837a89230d3c1df818f054e1244264c4e1099114462898510903b05dc007828090370c0c0e643b38766103a37dc1bf042205440c946f98df21bec1274819828a12f41c5824e902f096c1414223844607ea280c00f00050cb605f80c3065a12f60a280d688bb117428084bc902b083440a44978a26125a40ac43d06a608cc086849d1027141c2394811846613ac27684a0901f0bfc17644d186f6134428984d6891b112422284430c860f6431f444b88961232402c44b095d06061468805030113c6280845c897f13c425f480d889611fa405c04d0d0913fe36e80ab0d8511ee27f847a90130bfc061480789820a32402c48b0983135426048038072200600680028fff0a2c12c84bb095313fc25447fd888e110c18783fe8ff7001400147f98072000a3fbc29d04b11226278848882eb092c123815902e9) (q (ReplayFast.packedGroup 6 0x1542ea80270b56078c0d78233043a086403182230c45009e2218449005a009c313853103621d4a02ac4450886112432a83530272011c1698473089a12c422f8011088e194c02a805d0a6206dc16a8099036a16ac01686270ec30c7c13a47538892110c16c813b08be0e2c12380990022005439cc4bd0a89015e22284430892195421c838f070a0dfc126824b048e1bdc023805d00b600e401d8057007a17542b788310a620aac10581b102760d4c2cf82d9076e1ce43268347082210a428283a1089a05e422f801101311ce609d80e106c2208c08546f78892110c1c78385049a092c12082ad0526010402182910c9a027c08a88310c8214c42b7859f00ea0384348468188720e3c1c284730a0a0b4c21580470cd70edc15a463783ca101406984fd0c6b13842384631872a1d020a5c04102950b4e106810c8593112422182d305921902317c3ed108d181e1c2824d048220fc060460588da13e426d460388a2118a297c38b06fe09341238239097a001409a412d88f204b20c7c18f073a180c222844707ee072429781b68c070e740db8603010e0e9413b460386021d4a300c03b106114be13b808788921114221852f010e19522f9c03d000516d613587f9058902161d181d3072e02142f585b5036e092c123839d0be60e940bc45fd8ec217ee39c829d0e9d17ce1c7838b050600641dc87568bd7111c22280b9016e0fda2ecc0170cd516d62228443071e0e2c126824b048e137400680a1097a14cc2a38397088a110c1c7838b050618a400a866a89bb0e5c3a041d3800e111c22182470472074c200872e810f0ef42eb4085810a00140048007088a110c2da84490caa0e3c1bf824b047206a416385d8810b16d4123808503920cb2042c001036e021403484dd0b9502162228443089219541c7824d0496028404280870bb317a41ed86428b97111422184490caa0e3c126824b0482028c0ce85330bae01341de86848b6b092c12382410472172c06080c30392206400081b70496090400d806909ba16d22e5c001036e092c12083f5073a02fc427801b00d20e942dac19d0e5214be22484430a5d169e1258247048208e400388188033112422383b5088615142d58627003219aa297c3b9077e17520dbc449088a110c31a8639036e14bc2d383bb04ee172a13ec38f049a092c123801d04fa05ca2d3c1b70e51072e12382411036072a2d1c52f036e110c2228639089218d41258241033a172c1dd872888ab1154233456383a6018a2abc0130cd5150e00380028a7b046c34f452f836e110c2228639089218d429785cb07760e6c3ab452f82ae111c2218637088a18e42f983ed074a0e6c3ac452b8872141e27a8408804b0e3c1c5824b048e009440e44eb87361c9a0dbc1b709d30e8426ec445089212b61e8824b0482064a247c255090712b40a641b7873a011c222844907a206440db801109060e543ac4483888e110c31b84450c72091c12083e907da0fac2f9863103a202c405e80bb0ac6150c09d8353041a043419181e501a60c5e239850708d506de22384430c6e111431c831707da06dc2f94317872a0e743ac42cd88a213aa0dbc44508920f440c88047076e110c22386370c7218d421c838f049a092c123824107d20fac0e88631016202f405d85630a8604ec1a9820d021a0c8c0f28473089a11ac27380d3062e169c0db801307c614bc1668055014218bc0438002862f1114123844907a20644125839502f109f600580a084ef092c1208194840f112422387590dee05c41da41b389da12d20c7c39d0e51052e00580028257092c12387fb02ed018e2248447088a110c21c838b070a1824302860704fa17ec16b831f062e052c031853d027a079410385b503660eec1f184e9089e11b4259812b01a6120c13b412b8256011c22180630a7a09f42fd838f049a092c0088015014614aa095c4430892181413e85fb05ae111c30384450c12081c2da83bb087206cc1f184eb08a2137425084e9089e11b4273844d091e11cc0a5883b0ebe0fb42f5820b00c614f40f2813d062e0c7c1238241031e05240e880b1017a033c0958556840f110c223860710761114304824b0482081c1f685eb02ae0652241c25101620c22103c443088e181c031853d03ca052c224860504fa17ec18f82d7107611143048439071e0e143af8409077213ec2fe8451096a081c13b848304a20ad2103c44300c614f413e85fb0022005440f852a80c70c5c22184470c0e09f42fd831f107611143048439049609042d185d9107202c405d80b90bd6155c10381df0812018c27a819d089a052434045d9862e110c2238607088a18241f685830bd5168e0a583170886112430284470c0e20ec222860907160e142da83bb0eae1d7c1f685eb01760e64184414b872e052a2c1c0bb1071120e023844308921814223860704fa17ec18f82d70872079420484f7089e018c09e84610aae017c29581b90131018e023844308921814223860704fa17ec18f84450c1210e4422884d077214ac03185fc82970fa418b82f10886112430284470c0e09f42fd831f10761114304838f070a1d5c1dd83b90b6a17f424182b5008e018c032852b0aae21340f181df0b4617ac0a8814a8907110c2248605088a182441d84470c0e09f42fd8757077217f41dd85b507d20c5c18f838b049a091c1818483008e) (ReplayFast.packedGroup 6 0x92c12382410472035440c802701761b44322818f063602240f185ab005a0084313839700060e8c02b4089849a091c1c580d5004e110c22384490ca610e4204402388d6111422184490caa111c32983ed01121514046831b063e1914313801b071609341258247048208e406a88190da2063c18180230dee000a046c443088e112432981df088a19541f6852a8113077c09d83230166033a041c0df0c45017e18781d480b313e42364055893e08ca00fc24d0072180200dc01b003b000c01d84fe8037110c224801b0a8a015400e800b0d7e110c22480550036151400e80830b3e002c123823902710076221844708920e3c1bf824d0496091c11c80a1000e007c00e8135076a167c09c86cc80ab074c02a8443089214c400d854500c2016431380150cd1016602a805f088611242988059088e194c00d854503ca0c8c09e84450caa10e41c2824d048e09040d780710016023432082cf025e179c044859f06ce024c11681b10baa06fc2fa83ed016610242b784f30226115c06d812c8127110c22384490ca6006c2a281e5064604f40238439012504be22184470892194c00d854503ca0c8c09e8047087206b4049c09508c2113c27b8406811b06bc005807100aa110c224801b0a8a14c4030805f088e194c0f28323027a011c222865508720e2c045808d0b3e179c10f81ad04160254049837705aa03340db812f05c611e4322845707d613cc204420b8886111c224865303ca0c8c09e84450caa10e4123846108c6113c22884f70942102411983ed041617d40df85d4835f0154030838f1066015422184490a6219040d785e700ee1a6a0d7c24b0472059e0ad81a880c3092c123800f02ee0e6c0b940558886112429880010036151409e80470b56004c0da80610032059c22784610132024c16780710c8220ac02a4167836a004c22184470892194c0f2848102cd018e000844908860dfc1268239105600343208661026a01d42cf40618886112429885ab036a006c2a28013088e194c0f28323027a011c1bf824d048e08e40028009000e04d42cf806101321184227846d02720342030c44308920e3c1bf82cf058e190202fc6a700b3110c22384490ca6006c2a281e50646011c2228655048202c402c822f041a082c2b785d5021e0d6c02f81b70a620b5411180150026189c2d583ab004901660588443088e1124329801b0a8a07941918047088a195421c824d00b20de41a9834b069e15bc32281b7021e02f403280610bea175429883ed0362018c418859f035e1022111c13d01a6026410cc46d09f211820d7c13d09ee13f4227845308c2127c23880950466049c0674063888a110c2248655088e194c05e85f507da15141c5800d000a002c17180630c4e0e5c00a866e80b3110c22384490ca6006c2a281e5064610e402c800b080e02c422184470892194c00d854503ca0c8c09e8047088a19541bf824d048e08e427a84fd089a114c239847105a6033c2b7810f0262167c09cc0c70ac5021632280bd0be9018e1c7838b0496091c0bb82810031016e224844307160dfc1238239062a075c32480cb00c501660588443088e1124329801b0a8a0c8c09e804708720e3c1c5838506fe093411c81350b3e016402d80850192192409c82c30622190405c8631035e0ba417f864d055606dc14382c90e961a7441a808700ea15bc02f8530835f006c22284430892195422386530c8a03041f5810f0dd2046c35140b9871e0e140c7839d07460aaa042c0b10886111c2248653003615140f28323027a011c222865508720e141bf86c9019e02e423583e9089a11cc28282d3084e15bc208810f068e1ae4199864c80b7110c224837f0472093409a859f0162111c329801b0a8a0794191813d088a195421c80850552016c32480c90d1a033c05c846b08da0fa4226844f0d02127c2b7810f00ca018435c85d50a6204840d8823280b7110c224837f0472093409a859f0162111c329801b0a8a07941918439071604e418882e700b60fa41808405100a191202dc37f0886112400d85450472093409a859f027200041c7805b10660a6209cc44908860e3c126824b04ce002413286410142189c298801500ea1982042c44308920dfc11c824d026a167c000801b0a8a021405c80c90c920a541c7837f04ce0b1a05cc0b10886111c2248653003615140f28323027a011c22286550da2033c1f583ed08d619142fa844d017a11cc169856e80b7110c224837f0472093409a859f088a1954223865307160c44174833b0c8a0fac37486a302361b4202cc44308920dfc11c824d026a167c2228655088e194c1c7838b06c20d9c1b2864d0c821924133831105860ba419d828f0c8a02141f586e902461a8a02ac44308920e3c125824d014214c41c5837f059e0b6416a86410c4e06dc16182a904fd009e222844308921954223865307d60fb432280bb0be9006e1258247048208e440c80470892110c2228655088e194c1c5824d048e0354058802700060084011852f003600142d583b50b3e14c40f1865d0d9a1a7c0da812702362054372810f0add009e12682470716035405884450886112432a84470ca60dfc11c8039026a167c013856f017217ac02d80590c8a06dc1e885d507d60efc3af4027827200ec02384450886112432a84470ca610e41208353041a0b4c239844d093a))) (q (q (ReplayFast.packedGroup 6 0x12542868089085605241db819d00ad00d6010801b0892110c1c7838b070a0dfc12682470472036c098859f01c219341a180370a8a035401380b905fe1a1c39b874d055a0a7c0db402d8042111422184490caa08341a984470ca610e41c5838506fe0934123823907d60c6c01680db0262167c070864d068e0d0c20882e7084e142422784cd01060bea016c443088e1124329831b088a19541f58021041a0d4c09d801b08720e3c1c58385049a091c049854501aa02c4084847508ee113c22984cd0a1a0bf42158251055a06dc0c782a30d0d00862228443089219541068353088e194c1c5824d048e00d406d802d0022016c32280930a8a008406a4093863604ec0f280b5011b034c18b81088043110c22384490ca6016c322831b088a19541f5802d006a010c06d820d06a604ec07e84390162042400180c108e6008422685ab09ea078c204405b805a00d42248443011a193419d804301b6008c2228655041a0d4c09d801b08720e3c1c5838500b60c1c18280b107d2063c08482b508ee0edc229850d0855016e224844307160dfc12682470472000c0028009026a0c442cf86490192151406a802706061d12016c449088600b402d8644805b110c22384490ca6092c11c8241048e20642a281e50646111432a843907d600b4226850680b7110c224824b047209041238023103215141c7824d0036028c2988035011a193419d804307160dfc0018093021a004c2d580610622016c32480c90b3d04362218449071e092c126801b014614c41c5865f00c6012c17185a28127110c224824b0472090412388190a8a0e3c126801b014614c43138019002a0184334408d865e00d402180fd01f20234049405b86fe08e412681350892111c221838b0a5e0034005854506220ffc02d4093848208e40fe408d865e1114221841a806b111422184490caa08341a9813b003610e41c7838b070a09341238035011a151406a80b1004e04243748477031e114c286842b074619aa046c0230886112411c837f049a04c4062859e806f110c224823906fe008c12681310b3e111432a84470ca610e41c5838506460794064864905d20d14208803707d20fb418285f5074e072a01bc20d06a6109c4218404806b02ac011c4430892006c1258241006a008c0c985d48047111422184490caa0d4c09d8023089a11cc12380350872111c3298505011a0edc31785f50482083421583e903a202c416983eb0c8a00dc00d838f049a092c0248531013e028c002800304be1bda046c01b0cea1b3c2218449003609041258035033a17540c586bc806f00d400d84490886092c12081b7006e06742ea8087009e1a1201bc035088a112400d84ac806b0e8401a8023089a132c2228443089219541a9801b088e194c1c7838b070a09341238037056a094412d864507d60c6c17e8083816202d406a8544806f06dc00d867500361124221824b0482013c0cc85d4806b008c2268505088a110c2248655041a0d4c00d84470ca610e41c783850c4e00d432283eb08560edc1d382b5036e094c043873707ee054401b407d876e0e3c1c2824b0482010c0cc80578562021c0db40358886112401a80b1006e05542fa80b31072151201bc449088e0ed4366403580ae0524011844d092611cc22284430892195410683530276006c2238653071e0934125824104720b4c08480db011217d401b8531013e001401a816b02e204ac03e81fb0106167a01ac449088e00d41da80bb0d6100de2248443011e012401b85d481130fb40ef81c6806f05442c1803680af008c2268473088a110c224865506a604ec00d84470ca60e3c126824b014614c40168645011a0fa41f685f500ae0b4c02485d502a2024c313801901760222049c01b088611241c7824b049a028c29884450caa0d4c09d8023089a11cc04683e9088e194c1f685f500ae0b4c02585a3005a19141c5839b102d015e2248443005a19141c7824b049a006c0518531098a11cc222865506a60e2c1c282470162015c06c83090a8a094412d81b700960b5404982a6811b11242218023089a00b4322838f0496093400d80a30a62141423984450caa08341a984390716091c213842b076e023405880d90a8a02cc2fa805707360a0c12d81b70096024e043865f02a2004c2d54057888611241268247071602c406c8545016617d41c7824b0036028c29886270032015c0a880490ba90236208844308920e3c125824d0036028c29884450caa08341a9813b070a0dfc16981090096036c2d182b504b6189c044830305fe0d143aa83310c9902262218449071e092c126801b014614c41c5824701b2198c00a8544805b110c224838f0496093400d80a30a6214142658473088a195410683530276111c3298439070a0fac18d842b076e00b416982fd0096094415a85a2805b1124221838b049a091c05880b50059015e2218449071e092c126801b014614c42228655041a0d4c09d838b048e043432f80b1002a00b606c85448047111422184490caa083409d801b088e194c21c838f07160e14126824b08d613d401185f5005a151419181e501a2033c00880b1016a028c3228531002600542d58627011205240a885d50092023402b8308811b06c4128825b036e0b5424840898872091c12081d100af0fa4204402d8886112401185f509ea111c329838b049a) (ReplayFast.packedGroup 6 0x1b3432385710b4204a41a6837a810f008c00c84450886111c32b862900c2007432e80570eb21bcc16b831f04ea12dc27084a300ee10e4126838f06fe092c11c81df0386000c09a86cd003e1684093809f046606e4299408380ae1d6437984450886091c120809280c3111c065839500ee1114221826b003218a416b8657063e09d425b84e109de13f400e8077088a110c2238657003210e41c7837f080e08c41f1800304ee021c31c82910589008e22284430c5209341c7838b0496091c00880a10a66005406b8546803b020c2218445071e092c1268023014214cc09f801d0162032c1c5837f048e08e406b81350a8e168400a80130c5216b404782610c86018403a868d018e2094304408f888a110c22386570646079432580c906ca033c2348513099e0c2a041c24b004608e40d38661088611142f481a10ccd00ce023844508860e3c1c283b701720ad42b8804b0c71008e065802304f601dc12582390e1205ac0d3815e804701dc1cd8023006605ac3844023849a0e3c125809f073601dc001801f0d9900760a480cb00ae1114221824d071e092c00e85330142033410383a70736020a00ec0cb00ae007405e8445088609041c2824d003a035408b85710022006416d808f00ee111c32b84390c5200cc18f8171004609d425b800309c201f4277884881ab004400c82db037204fc2228443088e195c023809908ce129c25c80d50ec218a206ac0cb019b015c05ec27904f61d64041c4450886015c1c583850612191c05e80830e6502f635a86a90d6e0bcc3fe86ac803b01dc00e8443088a0934123838b01b2151c02b83850482045c05e8571016a191c1d383088197092c11c838f06fe0b1c0d38060808b0e3c2228443070a01141ca82b50b9618e205ec6730cc6024434540b9849a0e14120811500fa000a049c6b103a207142fb408380ae1114221838b070a094417c8082811b1a4c222844304ee175c35081870d29020e184864680ef0dfc11c8077000e00241c7824b058e06a40304077888a110c03b8629049a0e3c1c5837f0496091c11c80a10a66020c00780d7026a151c2d080150cc201cc0d485e881071d041c7824b00ee1124223837f04720ed4163816700c31114221864300c2006203bc083088a110c03b8642811313bc042c4e108c901de22284430032111c1c5837f049608e41ed85e90352169c0ae800f0a8e1824200807681070e3c1bf8263058d02060dc82db012901fe223844307fd01de18a803480c714cc2ab85ac80c30f6c2f4401f888a110c00f803b0072168429e86e480b701242eb4057872e1c9a022c44508860e3c1c5824b048e05e414085ad0bb218a201bc1870de500b62248445005a06da01ac445088600d4325401b8036000a01ac0cb0da5009e013856d0aba03b42a84027806e162c070861c80471a0c37280ff0d61008636e873103ee1c2a00dc24b0482009c01a80210082006c1c28241049a0454221838f073a0ac40db8023010e015c040807f0aaa006422183db0ac900d61c28241049a008408a838f049608e404f8035008a008c14881a700c20e7402d4061870a090412681150032111422180610ae20eec2a94061849a0e3c125809f003211142218061077614cc2f48643009201dc33840618032110c2e883db0b65016e1258239034e0e3c126809f08861c4c34286a1034214a42aa80490b65008e2248445036e0f44043802280af1b9c34280ff0d6500fe40883e2806f039c06f859c806b09041258027873a0662010c38f070a0934125824100fa010c01f809f0036045c01081b7073a008e221824b04821a140cc80230a3a013c2934023809601342a94021870a010c1c7805680370e3c1c28057031d006622184470892194c120801b070a0934010856f022e02c401b80270bd6151409e8019002210e419186368033009c011801b08861124010856f04820e141268117088a111c1c785eb006a0fdc18182b50dee18c400c8002806b110c22480210ade090400d8385049a045c2f58023071e02f401a80190c0e015e1ce82b08033110c2248545071e092c126801b014614c403085ab0032004c031403580360e14011838f0c620e8c15a4027806e1cb2011c44308920e3c125824d0036028c2988037070a0904010856f022e0e2c123818f0cde008c2d580130e71008e120801b070a09342218449004215bc08b818f006e1a1c1c7824b014614c401180350c62009a01bc24100360e141268443089200842b78117088a1954223865307d60fb40424035888611241c7824b049a006c0518531070a0904010856f022a19bc04886a3007e2002013c01b0482092c0a9819c804706dc00d8449088a110c2ea83d1010e202a010c01b088a110c2248655088e194c1c7824d0496091c12082390046009c05188190a62151401081b70096197c06680130ce616ac0c7868707da17d437d802d87a2021c3424021871e006c0108385055a0e7c158402788861124222865506a60834008802d0c8a00d40138545088e194c19181e5006e02cc2fa83f5088a110c224865506a60834008802d0c8a00d40138545088e194c19181e5006e02c405985f5048e09040e7403782760232013c0350042111422184490caa08341a9813b0036111c3298439071e0e2c1c2824d0496091c12080d5004e02ec05885f5021211d423b844f08a6)) (q (ReplayFast.packedGroup 6 0x654010838f06fe0b041268449088a022c11987170b9e17341dc818e811700841c7837f0582093427582410496081c0ca86ef088a1d043868087030e173a044c03b021e01b2041c24b048e00240b94037840e00dc3ab40778006112422281f90bc5019600c83b900050086047820700421b3c12d82568043022412082390116046406b808307a6022404180210e6208e412082010116046403b82070886092c00183b9077610940db85bf051e06540cc8065074a009c374402181120082041c08b023201dc0448241047203ec1008083051e00841038449088e111412582410c42187c30783bf0b7a06541d2839b02ae17bc1f687588107046407d80190442022411c824104020b9c14280210032112422286210106185a045c0db0112081c222824b0482022c12d86eb0db21b941cb839b0dd2065436b8425030e15ea12dc08b01f70224120823901af010c19d80fa811701dc1bf823901b2035c045867e81b70224221837f048208e406d80d70402096c010858a84b7022411c824101b608041bf80d708920f4c010858684af02ac373408d8826162a03bc089048208e4046820100ed052e0d3807480ef023404480210472092c03b81a50296069a129c2070e85093610387288467081c1258247048208e43b186f9030e1c5a0c4c5ff04661bb40c486768467061c0c5867a84630034135415182a20652117c4450886106c20e832f03e20602116c00b0cfd063e0c78288844f07540b0411590820452105c8070915081e39786310ffa023a0fcc3d70bc907b61ef83d5003105ce007817280eb112422181e900ea16ca0f4c05b0892110c2e683d90ba1057e003815e82c7003c0b141df86560c9413441d78d2e1a641c941d38256130a0e8c33d05dd071614e81c48397134419b418f831e130a0e3c227034d031e0f480c6838b0a2c19782ed037f0bc412c41af867a0bb20d6c48b02bb11fc260825502ba0a220d4c2e101a9044607a814302220e4a0cfc0ad0f41063e225817c82e302b43cd416785420244029415d84e20adc135415388fa122c0a941558896054e0a6813f82fa04f60b2819f02bd04ee01d810f01f1001609e8004811b010c046402d863a00b200fc43d003d04e622383b2826b10fc203410b8276042a099c43b0865026609f8098812b04fc04a413188820f8a069c13d01a5033e09e80ce81a304f4068412f887a109a096c43d085104ae24c845a8253135422c412789da131a08bc4e306f5045626c837a8227128c119410d894208ca041c43d06be104c1a48082812f04fc04b4081827e0202084c441109103c602d848c813b051c04e40a1828e0282076c143022503660a0813481af050409840d588920f92066c4450861032e223840e8193110c21b40c7888e103205ec443086902ee222842e8173111421640b789f21202058c23306f6209c25240a3846607e424b849a813f02b43cc409b8466129c25240938072026c0354087872a0e5c0438742811f1c9405686c280fb008403bc07d00ed023619d82988113111422183390835021e212874481070cd421984d309c2145203fc3b9036d01f602d8449088618441ec861280ef112422185db0bc20f5c2ef40758b620f5c2d74073834205f2031c5b70832170a030c68905421d8a02dc3e107b60062022c1b708921114315803587ae17041dd862c805b04ec05a81e101a500a622281ed07e2103200fc20d0851007618082ec800b0794191837b0c0a033a001c003000a00340058704800b00143fc8002800b0e141c7801d000a0ab400180410ff6007a002c003003e00142228443049a0e1412582410c7213a40cc85d7005a013c2b8867f0229007e2228443049a0e3c1258241014614cc00f8029006706641d081928053110c22286390bae0134016401f871e0074001838b070a0ab415a801f001a0afc13583950505007e2218445071e092c12680a30a660074022839b0e8100761cc87268007007c00183990d3d000e00f80cb088a110c126838f04961a7c00185330142004413d80608007007c00e865b003210e4001808d008e0edc04080891091008e241825680071114221801f0046168403b867100661a84001801f0ce200742228443049a0e3c1c2824100520454348857101c2012c327863905260ab2014c449088a0e3c1c2824b0482010c0c982ad07a1008e00f801d00ee1114221824d06fe092c1208239026620dc001867101e215c40c9805a803f032c126838b048e008c00f827b01ae11142218547088611141c7824b049a032c011801f04f60284299837f048e08e409a85a100e601d42f4864304c2192c03f80c9006a1994304801303ae05642d6401f803a020c0588445088609341c582470052151c00f80d68053111422184470cae0c8c031401f80460074065844508861124126838f070a0dfc1258241047209e40148533026a1b342d0811b00ea1b94321882b003e010c03e8193055a0f443ab406380c600440434063803a1114221824d071e092c12380a102f2018a043c4450886111c32b81e50cba10e4069847109c213f42034023803a111422184470cae006431482d7063e008c13a84b509da11bc030865d010602c4043854703ca034a043c443088a021c2fb801d0032111c32b862900460184041865d05ae0c7c13a84b309f2136c21c824d06fe08e405d80b7026a) (ReplayFast.packedGroup 6 0x6c1d68353003e05a430b814905b60eec04c85bb008e067205ac0e302e604e40b581470a5a00d405d80b505b6185a0b9c1410b0a050c110821d004e034c2fc41398286038c2ac81410b0a08fc1c38205041a17b409c801a816b051429f81430ab2051c29681410b0a0e3409b8113105a18d442080150c1601940978615069a0c7405a80b1023e033a00ac635010a0c8400a412f87d20fbc00d8353025d05ae0a3852d036a06e42d280bb0c2d056e1c6814103c207742b9857f07e601920acc517026503261c0823707f203220a5c1410286085410d858101a6009a09cc3f1019900a6069838d0052107c3b340d3870208dc1fd80c8802b005416c80d301fe0262071c0e30282050c074c0e90a9d00d61c08237082202f401a4135810203fc06741158ad2037c2cc411181be0d4c2cd410b8282050c0a2853901be14da05dc39104920ebc1f340358282050c0138387047e104405d80fb006a05042c2814301ba156207dc1410286106420a8036806b05040a18413006a1622078c185029901f613682df04dd016e16e805b05de01f417640ed87220e1c15580e7828e050c03440e184f6002413540db832e08f40cd409783ca0c8c0688219012d03660f381bb02b205da06bc32b064a09b2063c2bb0fc5024e08a812e811f003c137408b85660e0c157408782de057a03dc2bb051a117403d4083844a036203fc1fd01e501f6192836f008901de19c829680eb0a74144406b87fa031a032c1ef0271018e1a9884110262084096810b03ee0632030c33905d9016e1ab835905d9015e036806903820282001c003022101160018392806f006c2cd403581c2156a015c3690442135a012c5610b1e037c3064021867a03d200ec5490af2039c2ba401b8c36037c2b54019866607dc0c0400387160e3c00c80030756006c1d3828302d61c0a00dc01900060eac3a082410496081c0ca80190006091c1d581790056009401b8021003620bc0c4867f0069006e010800300320eac2228443070a0dfc00d841b06861ff43ad401b8482006400183ab088e110c11c820100360ffc200826102ea01f200dc38506fe00841a38241000600641d58207048e092c0bc8279075206540158025006e09c40b2838f0716006c049806f058a03b4137801d0625006e1c2837f068e08e412082010496081c0ca82470312006c3a780450e76018424786f8808b081c2fe80628033008400c8720806b0e3c1bf824b04720b140a5401980060084103838f070a0dfc125824104721c9c1cc839b0556065400c800104fa020c03582c1031201d40ad81a480331c9c1cd82410496081c0ca8019071e00841c283990556015c14e803504d60a741cd82410496081c0ca838f00420e141cc82ab008a0e3c010837f058a081c1cd87f9031100d60db8449088a0e3c1bf82c1006a1bbc03f870c80af1c9c1cc871a80331c9c1cd8207049609040ca8021040e000c0b2872707360e3c1c2839905560e5c3af87350032000c010838f0e4e0e6c1bf8253010616d2022c1b708920f4c2e24019840e1bd4223844503121a140a6829f08fa17242e3847f07d60962001c04500060f4c00c40378042081c1c7838504ba0aaa00cc045003200dc12680210892111c2228443071e0dfc328863f0b520b140f18071001a016c1ff8261076a189418f8749026a13ec0d9806500ae18ca032c2d1053a09ca02dc38f00420dfc2228449008a006431f82c5006e0934275800d00e200841038449088a092c12080570c66035c02d804705420674378818b0ba5016e1cc800d0115015e0108207071e0e1415882ab008e0e640474045803200dc12684eb0042081c2248447071e0e1403282ab008a015c1d483b500ee021c3b284250ed2016c38a40d7804217ea043c449088e110c1c5838507fe1ff413083050c7a18ac31d829d07d61cda03bc3b9071e00841c2820705560f4c0db4065808a093400c839907461d64212875d0e22016e0f6822e803300dc12682b7008a0aec043839900b60064032869f04ba08c202dc0870732011415d805b056e00dc1268449088a000c03b83d7034609ac12e86330542023e34f808b8ff21a0a043c021040e1124222838f070a0aac04581b7010e0f5c319408b871e0e1402282bb006e09341c5837f0496091c1208239053a0a840eb8803049d021e126838f00420e1410382ab00ca00661ee801880ff061c2e2406587ae01fa022c0210e4100de12684eb0042111422180870836107419781f1006e016c377870d030e05ec24584c10e7a0a2c1ee8064806f13ac120824b040e0654010838f06fe0b041268449088a0e1402285cf0c7e0ef401b862c808b13ac120824b040e0654010838f06fe0b04126838501160efc022803785560e6401b8710811713ac120824b040e0654010838f06fe0b041268449070a17341dc804505560e643a0408789d609041258207032a00841c7837f0582093422284430472021c378870f0ea2061c04585cf0ba210540fe85b88117093401080870e1e13ac37881870ea209041258207032a022c21284dd0e99022e2248445011d021e27582410496081c0ca824d0892111404587470e1a1bbc0c38087011f000c1eb85d2810f021c3a0408b89d609041258207032a00841c7837f058209341c2808b03d203c411983bf084a011428082aa811713ac120824b040e)))) (q (q (ReplayFast.packedGroup 6 0x8dc03881fd008603ca00ac3810029008e011839b0e7e0e041c886ff012a017c187808f00620b1202fc6ff001e008c11f824900be0e8441b8198812b1bfc04a80318046002c11f82490ff200c204ac6ff048a092411b81d50e3a069c0b140938dc202ac3634085814a1a9203fc723015a1b02038c381047e0e1c11b81fd0682001202fc381047e0e1c11b807080bb05040a1823f046e008403f403187420662011c23f049206541cf8022804b082c0be4023810a092411f8193028e050c0348183049208fc0c98093032a0e741ca8001007601741c68143070e0514371802501820bc418280230e7e00c43834025814e1aba011c38d028e0e440a28271050600940114031848a051c1248237028a00c4136817900be0582049c085049208fc0c980e700761b7c05586c480e307ec038405d80ba1b52046c0af0e45017605586ba8067000c11f8249006500b636080ab0db5000e042805d0282050c11f8237011a00b40498005000600840fd4003800a0e341c08141047e0e4411b80028127064412880ed06761a9405386da805b02140ab802c811b0944046838d02860e1c0a2802d01820724182408d8d4a023405486ca811b02b405286aa810b08fc12483cd0329000e001820081030a7c145401b8086006a03bc10f01e500fe0b7803e80e30d0c0024015846e0e1c11f81ff002901b620583fe805f00bc14e815c80d7057423e401b867e0a5a009c0130035019e0c2813f01e100be0c38152804b05940174013801e03840b7815f02c2004c0124065821e030202ac0550399018e0f583290979016e0a1814700cd0156109821100aa08f410982110142019a02cc235048605b4113405580da0b940334047861a035c175403f800e058201bc007106d00b60a28143017d0096130802504c206a41da402985d60bbc1aa8308804f12bc12c4025837a0ed200fc33900ee016c14c401d86aa011200dc00904f609b200ac3450009000e01d800280270c9c035401186da02f2002c02d000a03bc002802d01ca00b40028141028603ac2a54005828600142ac802d028203a2002c02d000a0edc0a080650216037c0128027003608ac0fa814b008e0c8c00e80370222007c2848059002202ac0684011805a019406f8141028e148c0858025004e006c1158005076e07d400e8111006e007c28680150b1a142c16682170afa08542c08011002615cc06c83b10212015200ec02d00ca042c06f8025004e006c0a58047064605040a181f3028e148c1018005076e0e0409b83910052015416d803f003a0f3c2c7804b06a2018c27780850992137c04a82a5057201c414282c50b21018e0a381410a460b6c098403f85b601240c6882109ce04c2014c141028e148c0a183c5078e163c037804b0cf1009e0a38141005a019406f8523000a050c220843d00aa166c1e283c70b1e01bc0258658804b051c0a0802d00ca037c29181b900aa00140a181b10786007200dc141005a019406f8203021604dc0a1823f070e006c1ba8319063a0c8c19085950b26011c2c680c902b6009c04d8159082203ec1f780b880370504016806501be042c00283b70286006c0ec81e503ba1604023857f01a6009c0128037022203ec00f85030a2204cc1b1859507fa00a2012c23f070e0fc421180b88037051c0a0802d00ca037c2918203021600141db8137028604344168113024e0054031801b010202c40888351004a0f1401f8054810300b403280df028216341b98071028200b403280df028e148c00283b70702050c1c88237057a164416282c7050a09842ca8363004e02f421083cb0b1e012c152401b826e0194101882d00c6026c287810d0c06051c0a0802d01be148c00283b70702050c11b8081012a0dcc024804b003a00941e78037025a104400d4063828e0504016806501be148c1018005076e050c16a82db004a01541e283c9006e00740248062810304340588603020e0252032c02d028203742c2403f83720b6c01f40558282050c2b380df0b2d011e01680470c3100de0168141028600da023c1410286045201ac30f05dd00b60a0814301ee1b6a002c141028603dc00286da80570aec0d0818e803702f400d8417082a167200dc08d0b09001600d80ef0009006e00281410286006c072854a803703ac002c0e307220924023814501c614fc01586190646079402a81430ab2051c29681410b0a04dc11f8387049206e416d80050036033401a802d040a082408081050bda16ec111801302a2169201ac1450a7e051c29681410b0a048408e821f043a025c2ee85f9072e004400980d90b4900b601682db037202c40898103020e021431a80810236033a016c1b9005900160dc832303ca0834002802d824a048c08f8113010a18d409a4005841a0d4c16d81b90646079405881170242047422a808101fe0012015c05501c6051429f81430ab2051c29681410b0a00d41c68137047e0e1c09c802d03c207640ee85a50bf217b405d80d30c2e009c16d836901260334032801b0c160d4c190802a8127051429f81430ab205042c2813707d20fcc1f8861500360d3418e809280ab038c1c882490882011e06a8616805b038c0b9813902d6051429f81430ab2051c29681410b0a00d41c68245026e08fc1c38249022620b402a80850c6a005442080b70c1602d42d28013005a185409780cd0196) (q (ReplayFast.packedGroup 5 0xe643b5807b009e00743e1811903e2016c02940178fa2003c00b803f0fe9005e00b83990fe9005e3b980630fc21e340d080170f01018e0078836807f016401f81c7010d017e02f81ad00c5022e142808b01b61dfc292878a810b1e6c052878e80a71e143ba8091030a0a7c04081d300a5020e055806a80ff067c3f2407d8f2602943d0407580ea1f52022c0af00d50086087803b067a07440108045027501de05687a68073061c01c4029815a1e8a00ec30f006a00a41758389003a077a013c29f004d01d6056879c80df02ac3d0406b80d61ecc3da87af002a1ec2017c00f005d013614e804d08fe13043fb825500ea0a2c17a82f705960d740e5406d84760cb2035c0ad0f2d0176261805c802b00d4187801505d501a605587b2806306144068154802f061414f803109161214094847f08f6014c12a801702990056007801480cf1dfc1ca877c80c704f4018405f853e01ac078405d895e071202dc03b00ed013e15d81a10301004e1cb80128037006c0614011881601b42018229002100561aa80d7001e0052026c18708fa122c0a6814f02fe05f40ed81ab0386085c051404b81561e6a024c0ab0f05006e00d82ea808f062c0b340418082000a022c371010500e614e802a800b0c3c0024029861e00a2019c03d000500c60c2817c805b03d404180f8800b0014177401f860206ba00ec36b0589006e03180c0800312bc40684ab091200040334015811e01f41b580148007000c00f401580060112002c00304de0dac03e82eb008e0072001c01500fe000c01886a48007000c02f802c8007000c04286c08007006c1c38391000a0ab438c8003007205140a180c105e2051c019882905361b0412c84ab015612fc347802385760a2200dc143070e0e4400282ad0e32051c01988290125001638c8005004601740028023003601a2011c049028e050c011806f0cf901263608023009601340628048809b0a7c38f404b809a012a024c143028a14d40a381450a76012428c404d828e05040a1804d0a9a0124290404d828e05040a1804f009a146a025c1470282050c2bb85490096147a00ac0a50d81001611f823703fa1c6400a802d000a0cbc0a1814500be016c38f867d01820a7c17887fe802b1c6400a872b047e0e341228387039e0c2435282f9011a00b402f805b0e3e0a7c33e4015802a1b040a18145014a1a9418080c080bf05040a1804300be03d2046c143028a17c42af80b30a8101c619d804301e901a604686da80bf0cec19f801480b700ec001c1470286016c001806880bb08fc11b8339000a07ec02e823f046e010c0fd40318286051417f80c0802b00540a08143047e) (ReplayFast.packedGroup 4 0x3c0028029005e1f74006877b0f4a20dc041402f800a0e643f94029803a00ac014800f015a01143cf8837005e00340334029873201da00ec00500521fbc3d28005003a01a2014c029003a011201ac005002100ae3e9800500e90076007866c8027007401882f10986004c1764027872a1f9a010c0210f4a02ac116806a804308b4022401f830e0f0200ec031004d005e0fe820f00d9001e00385f2802b0bfc404806503d60152008c09f0f75003614f805e80130a7c0c2802a800b002400680050f56002400680ab0021004e1978080802319fc3da4009802200243cd80ab0f5e0cec01a87d08023002400780150cda00443d540098026005400487f0802700243e3401181561ed2004c011001200543fa40118f9600261cd80090022004c00e80170f3100761cc879e802f004c00b802f0f39004e00b8015072a004c1cc80a5015601ac3f087bf005e01743c887870eda04ac01080470eed005e00a83950026003c1cc80170f520294055806b0fae01643ef87710f2a008404e808a802f0e543de401180120e541cc804b08220b9c03587c10f6e02143e186fd0f9a1c04026801f0f9d002600487c1002a1f62004c0090f6e00543df4009801201ac02482bb034202ac00c87ac80130a1400b830f002a001401a87850f96002419780110342))) (q (q (ReplayFast.packedGroup 3 0xa6c044805703060df400a832f0059001e003803d0f4202ac3d8810f067603e407a8225002d002600687d30ef20614011801b0f1200943f1801500120072012c00d0fa61de40c2878900e6122c094848709e2068400d802501221dbc2a1804300510096028807901fa046406e80710f61008e006807c803b0cbc40787da8037003403f40158fc6031c0d08024801f008c25d84a9037e006a001c10f07460052000c001006a1ee2000c02b001a1e2400e87db001e00043f1839500721fa2000c19f0fca0e543f4800300c200cc178877905460002017c037005301bc3d840018002096200ec399001f1f9c006c01d0056) (ReplayFast.packedGroup 2 0x143f34013800a009a008c149000a002c3bc800f0025002e00287c4800f00c40058006801f002c000400d80820e6c0004009800a1f4a003c1490001000e0108001800600043dc4003800a0044000c00d001200bc00680010036008c00480070fc61f4c3c487ed018e068400c87b1021e00ec00187db001e)) (q (ReplayFast.packedGroup 1 0x160b887c90003002400a800b000a0e643ed8397073600143f587b90002003c3fc8013000a1fa43bc8011000e0a8c3f184e5003e003421287ec802b) (ReplayFast.packedGroup 0 0x800500060e6c03b80010fe5)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15102 : (runProg 6 (evenMask 217) (s15102,get4 s15102 0) p15102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  intro h9 h25 h50 h51 h55 h66 h75 h85 h89 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u52 := (R u55 (R u51 (R u49 Z2576 49) 51) 55)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have u19 := (R u55 (R u51 (R u49 Z2588 49) 51) 55)
  have good : Claims4 f s15102 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z1516 u85 85),(R (R Z3047 u115 115) u121 121),Z5692⟩,⟨Z330,Z1869,Z3510,Z6064⟩,⟨Z677,Z2172,Z3868,(R (R (R Z6407 u19 19) u25 25) u89 89)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u112 Z2476 112),Z5253,(R (R (R Z6990 u25 25) u59 59) u89 89)⟩⟩,⟨⟨Z175,(R u32 Z1582 32),(R (R Z3156 u117 117) u121 121),Z5748⟩,⟨Z404,Z1934,Z3617,Z6152⟩,⟨Z738,(R u48 Z2260 48),Z4775,(R (R Z6504 u25 25) u89 89)⟩,⟨(R u55 Z1164 55),(R u114 (R u113 Z2555 113) 114),Z5312,(R (R (R (R Z7344 u25 25) u35 35) u75 75) u89 89)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1651 96),(R u48 (R u32 Z3284 32) 48),Z5834⟩,⟨(R (R Z507 u66 66) u73 73),(R Z2024 u119 119),Z3668,(R (R (R Z6250 u25 25) u75 75) u89 89)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2342,Z5022,(R (R Z6580 u35 35) u52 52)⟩,⟨(R u96 Z1241 96),(R (R Z2759 u50 50) u53 53),Z5473,(R (R (R (R Z7567 u19 19) u25 25) u85 85) u89 89)⟩⟩,⟨⟨Z288,Z1796,Z3394,Z5960⟩,⟨Z622,(R u112 Z2064 112),Z3763,Z6318⟩,⟨(R (R Z986 u81 81) u115 115),(R u48 Z2405 48),Z5160,(R Z6684 u59 59)⟩,⟨(R u32 Z1430 32),(R u55 Z2807 55),Z5541,(R (R (R Z7695 u25 25) u59 59) u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 Z1533 32),(R Z3078 u52 52),Z5707⟩,⟨Z343,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3521,Z6100⟩,⟨Z694,Z2188,Z3876,(R (R Z6428 u19 19) u52 52)⟩,⟨Z1105,(R u112 Z2481 112),Z5266,(R (R (R Z7119 u25 25) u35 35) u89 89)⟩⟩,⟨⟨Z185,(R u96 Z1605 96),Z3182,Z5788⟩,⟨(R u9 (R u1 Z415 1) 9),Z1957,Z3632,Z6196⟩,⟨Z742,(R u112 Z2275 112),Z4825,(R (R Z6516 u25 25) u89 89)⟩,⟨(R Z1199 u119 119),(R u114 Z2574 114),Z5413,(R (R (R Z7348 u25 25) u75 75) u89 89)⟩⟩,⟨⟨Z261,(R u96 Z1655 96),(R u112 (R u96 Z3310 96) 112),Z5859⟩,⟨Z519,(R u48 Z2032 48),Z3677,(R Z6264 u75 75)⟩,⟨Z883,(R u48 Z2351 48),Z5058,(R Z6608 u52 52)⟩,⟨Z1353,Z2776,Z5479,(R (R (R Z7581 u19 19) u25 25) u89 89)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1812 u97 97) u115 115),Z3432,(R Z5996 u35 35)⟩,⟨(R u9 Z630 9),Z2110,Z3828,Z6340⟩,⟨(R Z1015 u52 52),(R u48 Z2411 48),Z5184,(R Z6712 u59 59)⟩,⟨(R u96 Z1446 96),Z2946,Z5586,(R (R (R Z7700 u25 25) u35 35) u89 89)⟩⟩⟩,⟨⟨⟨Z141,(R u96 Z1556 96),Z3105,Z5728⟩,⟨Z354,Z1901,Z3533,Z6112⟩,⟨Z706,(R Z2237 u75 75),Z3880,(R (R Z6472 u52 52) u85 85)⟩,⟨Z1140,(R u112 Z2485 112),Z5287,(R (R (R Z7227 u25 25) u85 85) u89 89)⟩⟩,⟨⟨(R Z189 u66 66),(R u32 Z1636 32),Z3210,Z5801⟩,⟨Z459,Z1974,Z3653,(R Z6212 u52 52)⟩,⟨(R Z773 u75 75),Z2314,Z4900,(R (R Z6532 u25 25) u89 89)⟩,⟨(R u32 Z1215 32),Z2673,Z5427,(R (R (R Z7435 u25 25) u35 35) u89 89)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z1712,Z3335,Z5869⟩,⟨Z590,(R u48 Z2041 48),Z3733,(R Z6284 u75 75)⟩,⟨Z920,(R u48 Z2363 48),Z5072,Z6628⟩,⟨Z1359,(R Z2784 u117 117),Z5487,(R (R (R (R Z7586 u19 19) u25 25) u59 59) u89 89)⟩⟩,⟨⟨Z300,Z1818,Z3437,Z6032⟩,⟨Z646,Z2136,Z3854,Z6372⟩,⟨Z1031,(R u112 Z2434 112),Z5192,(R (R Z6834 u25 25) u89 89)⟩,⟨Z1466,Z2985,Z5618,(R (R (R Z7710 u25 25) u59 59) u89 89)⟩⟩⟩,⟨⟨⟨Z161,(R u32 Z1575 32),Z3121,Z5744⟩,⟨Z379,(R (R Z1923 u97 97) u117 117),Z3613,Z6132⟩,⟨Z724,(R u48 Z2249 48),Z4742,(R (R Z6494 u25 25) u89 89)⟩,⟨(R Z1145 u85 85),(R u114 (R u113 Z2551 113) 114),Z5304,(R (R (R Z7309 u25 25) u75 75) u89 89)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1647 96),Z3264,Z5816⟩,⟨Z498,Z1992,Z3660,(R Z6236 u75 75)⟩,⟨(R u48 (R u32 Z787 32) 48),Z2338,Z4932,(R Z6564 u59 59)⟩,⟨(R u32 Z1221 32),Z2748,Z5456,(R (R (R Z7513 u25 25) u35 35) u89 89)⟩⟩,⟨⟨Z281,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3378,Z5879⟩,⟨Z617,(R u48 Z2048 48),Z3759,(R Z6304 u85 85)⟩,⟨Z967,(R u112 Z2385 112),Z5143,(R Z6664 u52 52)⟩,⟨(R u32 Z1419 32),(R u55 Z2796 55),Z5531,(R (R (R (R Z7641 u25 25) u59 59) u85 85) u89 89)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z1848,Z3460,(R Z6054 u85 85)⟩,⟨(R Z669 u73 73),Z2156,Z3861,Z6398⟩,⟨Z1041,(R u48 Z2462 48),Z5217,(R (R (R Z6983 u25 25) u35 35) u89 89)⟩,⟨(R Z1489 u25 25),Z3031,Z5658,(R Z1489 u25 25)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R u32 Z1522 32),(R (R Z3049 u115 115) u121 121),Z5697⟩,⟨Z331,Z1870,Z3512,(R Z6080 u52 52)⟩,⟨Z678,Z2182,Z3873,(R (R (R Z6408 u19 19) u25 25) u89 89)⟩,⟨Z1095,(R u112 Z2478 112),Z5257,(R (R (R Z7057 u25 25) u75 75) u89 89)⟩⟩,⟨⟨Z176,(R u96 Z1599 96),(R (R Z3157 u117 117) u121 121),Z5749⟩,⟨Z405,Z1943,Z3618,Z6160⟩,⟨Z739,(R u48 Z2261 48),Z4779,(R (R Z6506 u25 25) u89 89)⟩,⟨(R Z1195 u85 85),(R u114 (R u113 Z2556 113) 114),Z5362,(R (R (R Z7345 u25 25) u75 75) u89 89)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1652 96),(R u112 (R u96 Z3300 96) 112),Z5837⟩,⟨(R (R Z510 u66 66) u73 73),Z2025,Z3670,(R (R (R Z6252 u25 25) u75 75) u89 89)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2343,Z5028,(R Z6584 u35 35)⟩,⟨Z1325,(R u114 Z2773 114),Z5476,(R (R (R Z7578 u19 19) u25 25) u89 89)⟩⟩,⟨⟨Z289,Z1798,Z3395,Z5964⟩,⟨(R u9 Z624 9),(R u112 Z2067 112),Z3764,(R Z6326 u52 52)⟩,⟨(R (R Z988 u81 81) u115 115),(R u48 Z2407 48),Z5164,Z6688⟩,⟨(R u32 Z1431 32),(R Z2866 u52 52),Z5564,(R (R (R Z7697 u25 25) u35 35) u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u32 Z1534 32),Z3080,Z5712⟩,⟨Z344,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3524,Z6104⟩,⟨Z695,(R (R Z2214 u35 35) u59 59),Z3877,(R (R (R Z6452 u25 25) u85 85) u89 89)⟩,⟨Z1114,(R u112 Z2482 112),Z5267,(R (R Z7123 u25 25) u89 89)⟩⟩,⟨⟨Z186,(R u32 Z1628 32),Z3184,Z5792⟩,⟨(R u9 (R u1 Z417 1) 9),Z1971,Z3635,Z6206⟩,⟨Z743,(R u112 Z2279 112),Z4848,(R (R Z6522 u25 25) u89 89)⟩,⟨(R u32 Z1206 32),(R u114 Z2670 114),Z5414,(R (R (R (R Z7351 u25 25) u59 59) u75 75) u89 89)⟩⟩,⟨⟨Z262,(R u96 Z1656 96),Z3328,Z5862⟩,⟨Z522,(R u48 Z2035 48),Z3708,(R Z6266 u75 75)⟩,⟨(R (R Z905 u17 17) u50 50),(R u48 Z2360 48),Z5062,Z6612⟩,⟨(R Z1354 u89 89),(R u114 Z2777 114),Z5480,(R (R (R (R Z7582 u19 19) u25 25) u52 52) u89 89)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1814 u97 97) u115 115),Z3433,(R Z6008 u52 52)⟩,⟨(R u9 Z631 9),(R (R (R Z2133 u73 73) u97 97) u121 121),Z3829,Z6348⟩,⟨Z1018,(R u112 Z2429 112),Z5185,(R (R (R Z6807 u19 19) u25 25) u89 89)⟩,⟨(R u96 Z1451 96),Z2958,Z5597,(R (R (R Z7702 u25 25) u35 35) u89 89)⟩⟩⟩,⟨⟨⟨Z158,(R u96 Z1557 96),Z3108,Z5731⟩,⟨Z374,Z1906,Z3564,Z6116⟩,⟨Z720,(R Z2238 u75 75),Z3881,(R Z6476 u85 85)⟩,⟨(R Z1142 u85 85),(R u112 Z2487 112),Z5293,(R (R (R Z7239 u25 25) u35 35) u89 89)⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1642 32),(R Z3234 u59 59),Z5812⟩,⟨Z471,Z1975,Z3654,Z6216⟩,⟨Z774,Z2315,Z4903,(R Z6548 u52 52)⟩,⟨(R u32 Z1216 32),Z2674,Z5430,(R (R Z7437 u25 25) u89 89)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1723,Z3337,Z5870⟩,⟨Z591,(R u48 Z2044 48),Z3739,(R (R Z6288 u59 59) u75 75)⟩,⟨(R u114 Z922 114),(R u48 Z2364 48),Z5101,Z6636⟩,⟨(R (R Z1407 u75 75) u89 89),(R u55 (R u51 Z2792 51) 55),Z5504,(R (R (R (R Z7634 u25 25) u35 35) u85 85) u89 89)⟩⟩,⟨⟨Z308,(R (R Z1839 u35 35) u52 52),Z3452,Z6036⟩,⟨(R Z665 u73 73),Z2144,Z3858,(R Z6380 u52 52)⟩,⟨Z1036,(R u48 Z2456 48),Z5203,(R (R (R Z6837 u25 25) u59 59) u89 89)⟩,⟨Z1480,Z2988,Z5624,(R (R (R Z7712 u25 25) u52 52) u89 89)⟩⟩⟩,⟨⟨⟨Z172,(R u32 Z1576 32),(R (R Z3152 u117 117) u121 121),Z5745⟩,⟨Z380,Z1924,Z3614,(R Z6136 u35 35)⟩,⟨Z735,(R u48 Z2254 48),Z4751,(R (R Z6496 u25 25) u89 89)⟩,⟨(R Z1146 u85 85),(R u114 (R u113 Z2552 113) 114),Z5305,(R (R (R (R Z7321 u19 19) u25 25) u75 75) u89 89)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1648 96),(R u48 (R u32 Z3274 32) 48),Z5819⟩,⟨Z501,(R u55 Z1993 55),Z3661,(R Z6238 u75 75)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2339,Z4957,Z6568⟩,⟨(R u96 Z1232 96),Z2749,Z5459,(R (R Z7515 u25 25) u89 89)⟩⟩,⟨⟨Z282,Z1749,Z3380,Z5882⟩,⟨Z618,(R u48 Z2050 48),Z3760,(R (R Z6306 u25 25) u89 89)⟩,⟨Z968,(R u112 Z2389 112),Z5146,(R (R Z6668 u52 52) u59 59)⟩,⟨(R u32 Z1424 32),(R u55 Z2797 55),Z5534,(R (R (R Z7688 u25 25) u35 35) u89 89)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z1854,Z3488,(R Z6056 u85 85)⟩,⟨(R Z670 u73 73),Z2159,Z3862,Z6400⟩,⟨(R (R Z1064 u17 17) u53 53),(R u48 Z2471 48),Z5220,(R (R Z6985 u25 25) u89 89)⟩,⟨(R (R Z1513 u85 85) u89 89),Z3032,Z5671,(R (R Z1513 u85 85) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R u32 Z1531 32),(R Z3075 u59 59),Z5704⟩,⟨Z332,Z1871,Z3517,Z6084⟩,⟨Z679,Z2183,Z3874,(R (R Z6416 u19 19) u35 35)⟩,⟨Z1101,(R u112 Z2479 112),Z5263,(R (R (R Z7096 u19 19) u25 25) u89 89)⟩⟩,⟨⟨Z177,(R u96 Z1601 96),Z3163,Z5784⟩,⟨(R u9 (R u1 Z408 1) 9),Z1948,Z3619,(R (R Z6190 u25 25) u89 89)⟩,⟨Z740,(R u112 Z2269 112),Z4804,(R (R Z6508 u25 25) u89 89)⟩,⟨(R (R Z1196 u85 85) u119 119),(R u114 (R u113 Z2557 113) 114),Z5368,(R (R (R Z7346 u25 25) u75 75) u89 89)⟩⟩,⟨⟨(R Z244 u85 85),(R u96 Z1653 96),(R u112 (R u96 Z3306 96) 112),Z5849⟩,⟨(R u9 Z513 9),(R Z2027 u119 119),Z3672,(R Z6254 u75 75)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2344,Z5053,(R Z6592 u35 35)⟩,⟨Z1327,Z2774,Z5477,(R (R (R (R Z7579 u19 19) u25 25) u35 35) u89 89)⟩⟩,⟨⟨Z293,Z1800,Z3397,(R Z5968 u75 75)⟩,⟨(R u9 Z625 9),(R u112 Z2071 112),Z3817,(R Z6328 u52 52)⟩,⟨Z989,(R u48 Z2408 48),Z5171,(R Z6704 u59 59)⟩,⟨(R u32 Z1432 32),(R Z2890 u119 119),Z5582,(R (R (R Z7698 u25 25) u35 35) u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u32 Z1535 32),Z3101,Z5720⟩,⟨Z345,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3525,(R Z6108 u75 75)⟩,⟨Z697,Z2217,Z3878,(R (R Z6460 u35 35) u85 85)⟩,⟨Z1119,(R u112 Z2483 112),Z5272,(R (R (R Z7126 u25 25) u59 59) u89 89)⟩⟩,⟨⟨Z187,(R u32 Z1629 32),Z3207,Z5794⟩,⟨(R u9 (R u1 Z421 1) 9),Z1972,Z3639,Z6208⟩,⟨Z748,(R u112 Z2281 112),Z4854,(R (R Z6524 u25 25) u89 89)⟩,⟨(R u32 Z1209 32),Z2671,Z5417,(R (R (R Z7352 u25 25) u75 75) u89 89)⟩⟩,⟨⟨Z263,(R u96 Z1657 96),Z3331,Z5865⟩,⟨Z567,(R u48 Z2038 48),Z3710,(R (R Z6272 u52 52) u75 75)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u48 Z2361 48),Z5064,Z6620⟩,⟨(R Z1355 u89 89),(R u114 Z2779 114),Z5484,(R (R (R Z7583 u19 19) u25 25) u89 89)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1815 u97 97) u115 115),Z3434,Z6012⟩,⟨Z634,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3830,(R Z6356 u85 85)⟩,⟨Z1022,(R u112 Z2430 112),Z5186,(R (R (R Z6818 u25 25) u85 85) u89 89)⟩,⟨(R u96 Z1452 96),Z2959,Z5603,(R (R (R Z7704 u25 25) u35 35) u89 89)⟩⟩⟩,⟨⟨⟨Z159,(R u32 Z1573 32),Z3109,Z5733⟩,⟨Z377,(R (R Z1920 u97 97) u117 117),Z3566,(R Z6124 u85 85)⟩,⟨Z721,(R Z2240 u75 75),Z3885,(R (R Z6488 u59 59) u85 85)⟩,⟨(R Z1143 u85 85),(R u114 (R u113 Z2549 113) 114),Z5298,(R (R Z7243 u25 25) u89 89)⟩⟩,⟨⟨(R Z191 u66 66),(R u96 Z1645 96),(R Z3261 u119 119),Z5813⟩,⟨Z472,Z1976,Z3656,Z6224⟩,⟨(R Z775 u75 75),Z2316,Z4912,Z6552⟩,⟨(R u32 Z1218 32),(R Z2679 u115 115),Z5453,(R (R (R Z7442 u25 25) u59 59) u89 89)⟩⟩,⟨⟨Z276,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3339,Z5871⟩,⟨(R Z614 u75 75),(R u48 Z2045 48),Z3756,Z6294⟩,⟨(R u114 Z924 114),(R u112 Z2375 112),Z5114,Z6644⟩,⟨(R (R Z1409 u75 75) u89 89),(R u55 (R u51 Z2794 51) 55),Z5505,(R (R (R Z7636 u25 25) u85 85) u89 89)⟩⟩,⟨⟨Z309,(R (R Z1843 u35 35) u52 52),Z3454,(R Z6040 u75 75)⟩,⟨(R Z666 u73 73),Z2150,Z3859,Z6384⟩,⟨Z1037,(R u48 Z2457 48),Z5211,(R (R (R Z6960 u19 19) u25 25) u89 89)⟩,⟨Z1482,(R u114 Z2992 114),Z5649,(R (R (R (R Z7721 u25 25) u52 52) u59 59) u89 89)⟩⟩⟩,⟨⟨⟨Z173,(R u32 Z1578 32),(R (R Z3153 u117 117) u121 121),Z5746⟩,⟨Z400,Z1930,Z3615,Z6140⟩,⟨Z736,(R u48 Z2255 48),Z4767,(R (R (R Z6498 u25 25) u35 35) u89 89)⟩,⟨Z1147,(R u114 (R u113 Z2553 113) 114),Z5306,(R (R (R (R Z7332 u25 25) u75 75) u85 85) u89 89)⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1649 96),(R u48 (R u32 Z3280 32) 48),Z5832⟩,⟨Z504,(R u55 Z1997 55),Z3663,(R Z6240 u75 75)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2340,Z5001,(R Z6572 u35 35)⟩,⟨(R u96 Z1236 96),Z2750,Z5460,(R (R Z7517 u25 25) u89 89)⟩⟩,⟨⟨Z283,(R u114 Z1750 114),Z3384,(R Z5930 u52 52)⟩,⟨(R u9 Z619 9),(R u112 Z2058 112),Z3761,(R (R Z6308 u25 25) u89 89)⟩,⟨Z979,(R u48 Z2403 48),Z5147,(R Z6672 u52 52)⟩,⟨(R u32 Z1425 32),(R u55 (R u51 Z2804 51) 55),Z5537,(R (R Z7690 u25 25) u89 89)⟩⟩,⟨⟨Z328,Z1860,Z3495,(R (R Z6058 u25 25) u89 89)⟩,⟨Z671,Z2162,Z3863,(R (R (R Z6405 u19 19) u25 25) u89 89)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u112 Z2474 112),Z5230,(R (R (R Z6986 u25 25) u52 52) u89 89)⟩,⟨(R (R Z1514 u85 85) u89 89),Z3035,Z5679,(R (R Z1514 u85 85) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R u32 Z1532 32),(R (R Z3077 u52 52) u59 59),Z5706⟩,⟨Z333,Z1873,Z3519,Z6092⟩,⟨Z680,Z2184,Z3875,(R (R Z6426 u19 19) u52 52)⟩,⟨Z1102,(R u112 Z2480 112),Z5264,(R (R (R Z7107 u25 25) u85 85) u89 89)⟩⟩,⟨⟨Z184,(R u96 Z1603 96),Z3181,Z5785⟩,⟨(R u9 (R u1 Z411 1) 9),Z1950,Z3620,(R (R Z6192 u25 25) u89 89)⟩,⟨Z741,(R u112 Z2274 112),Z4812,(R (R (R Z6512 u25 25) u52 52) u89 89)⟩,⟨(R (R Z1198 u85 85) u119 119),(R u114 (R u113 Z2558 113) 114),Z5389,(R (R (R (R Z7347 u25 25) u52 52) u75 75) u89 89)⟩⟩,⟨⟨Z247,(R u96 Z1654 96),(R u112 (R u96 Z3309 96) 112),Z5852⟩,⟨Z518,(R Z2028 u119 119),Z3675,(R Z6262 u75 75)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2345,Z5056,(R Z6600 u35 35)⟩,⟨Z1333,Z2775,Z5478,(R (R (R Z7580 u19 19) u25 25) u89 89)⟩⟩,⟨⟨(R Z294 u66 66),Z1809,Z3399,(R Z5984 u85 85)⟩,⟨Z628,Z2083,Z3827,Z6332⟩,⟨(R (R Z1014 u19 19) u52 52),(R u48 Z2410 48),Z5183,(R Z6710 u59 59)⟩,⟨(R u96 Z1444 96),Z2892,Z5583,(R (R (R (R Z7699 u25 25) u35 35) u52 52) u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u96 Z1546 96),Z3104,Z5721⟩,⟨Z353,Z1899,Z3528,Z6110⟩,⟨Z702,Z2229,Z3879,(R Z6464 u85 85)⟩,⟨Z1121,(R u112 Z2484 112),Z5280,(R (R (R Z7216 u19 19) u25 25) u89 89)⟩⟩,⟨⟨(R Z188 u66 66),(R u32 Z1633 32),Z3208,Z5795⟩,⟨(R u9 (R u1 Z424 1) 9),Z1973,Z3641,(R Z6210 u52 52)⟩,⟨Z749,Z2295,Z4875,(R (R (R Z6528 u25 25) u59 59) u89 89)⟩,⟨(R u32 Z1212 32),Z2672,Z5423,(R (R (R Z7412 u19 19) u25 25) u89 89)⟩⟩,⟨⟨Z267,(R u96 Z1658 96),Z3333,Z5868⟩,⟨Z588,(R u48 Z2039 48),Z3716,(R Z6276 u75 75)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u48 Z2362 48),Z5068,(R Z6624 u59 59)⟩,⟨(R Z1356 u89 89),Z2780,Z5486,(R (R (R Z7585 u19 19) u25 25) u89 89)⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1817 u97 97) u115 115),Z3436,Z6020⟩,⟨(R u9 Z637 9),(R (R (R Z2135 u73 73) u97 97) u121 121),Z3831,(R Z6368 u35 35)⟩,⟨Z1025,(R u112 Z2432 112),Z5189,(R (R (R Z6830 u25 25) u35 35) u89 89)⟩,⟨(R u96 Z1457 96),Z2984,Z5604,(R (R Z7705 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨Z160,(R u32 Z1574 32),Z3115,Z5743⟩,⟨Z378,(R (R Z1922 u97 97) u117 117),Z3589,Z6130⟩,⟨Z723,(R u48 Z2248 48),Z3886,(R Z6492 u85 85)⟩,⟨(R Z1144 u85 85),(R u114 (R u113 Z2550 113) 114),Z5303,(R (R (R Z7296 u25 25) u75 75) u89 89)⟩⟩,⟨⟨(R Z193 u66 66),(R u96 Z1646 96),(R Z3262 u119 119),Z5815⟩,⟨Z497,Z1977,Z3658,(R Z6228 u59 59)⟩,⟨Z777,Z2318,Z4916,Z6560⟩,⟨(R u32 Z1219 32),Z2734,Z5455,(R (R (R Z7490 u19 19) u25 25) u89 89)⟩⟩,⟨⟨Z277,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3341,Z5872⟩,⟨(R Z616 u75 75),(R u48 Z2047 48),Z3758,Z6296⟩,⟨(R u114 Z927 114),(R u112 Z2376 112),Z5137,(R Z6656 u52 52)⟩,⟨(R Z1411 u75 75),(R u55 Z2795 55),Z5508,(R (R (R Z7638 u25 25) u85 85) u89 89)⟩⟩,⟨⟨Z310,(R Z1844 u52 52),Z3456,Z6048⟩,⟨(R Z667 u73 73),Z2153,Z3860,Z6392⟩,⟨Z1040,(R u48 Z2458 48),Z5213,(R (R (R Z6971 u25 25) u85 85) u89 89)⟩,⟨Z1486,(R Z2995 u121 121),Z5652,Z1486⟩⟩⟩,⟨⟨⟨Z174,(R u32 Z1580 32),(R Z3154 u121 121),Z5747⟩,⟨Z403,Z1931,Z3616,(R Z6148 u52 52)⟩,⟨Z737,(R u48 Z2259 48),Z4769,(R (R Z6502 u25 25) u89 89)⟩,⟨Z1148,(R u114 (R u113 Z2554 113) 114),Z5309,(R (R (R Z7343 u25 25) u75 75) u89 89)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1650 96),(R u48 (R u32 Z3283 32) 48),Z5833⟩,⟨(R (R Z506 u66 66) u73 73),Z2016,Z3665,(R (R Z6244 u19 19) u75 75)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2341,Z5007,(R (R Z6578 u35 35) u52 52)⟩,⟨(R u96 Z1238 96),Z2754,Z5463,(R (R (R Z7520 u25 25) u59 59) u89 89)⟩⟩,⟨⟨Z287,(R u114 Z1755 114),Z3393,Z5956⟩,⟨Z621,(R u112 Z2061 112),Z3762,Z6310⟩,⟨(R (R Z985 u81 81) u115 115),(R u48 Z2404 48),Z5158,Z6680⟩,⟨(R u32 Z1426 32),(R u55 (R u51 Z2805 51) 55),Z5538,(R (R Z7692 u25 25) u89 89)⟩⟩,⟨⟨Z329,Z1866,Z3496,Z6062⟩,⟨Z676,Z2171,Z3866,(R (R (R Z6406 u19 19) u25 25) u89 89)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u112 Z2475 112),Z5242,(R (R Z6987 u25 25) u89 89)⟩,⟨(R Z1515 u89 89),(R (R Z3046 u115 115) u121 121),Z5686,(R Z1515 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15102 ok15102)
