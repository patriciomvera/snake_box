import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s18281 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 141301337702426) (lf 1122313) (lf 1122313)) (node (lf 179226167279687) (lf 1099005860212703306) (lf 179226167279687) (lf 179226167279687)) (lf 111225898279994892218925104) (lf 7600842270470639566876)) (node (node (lf 120958896832669) (lf 129749619949580) (lf 120958896832669) (lf 120958896832669)) (lf 7583965201) (lf 8523849819) (lf 9372062974519473537064)) (node (node (lf 1433773) (lf 127550328356878) (lf 1433773) (lf 1433773)) (lf 16711885015) (lf 3162407) (lf 9371873840927309676616)) (node (node (lf 8120639513) (lf 1108019656671526934) (lf 8120639513) (lf 8120639513)) (lf 15906709733) (lf 3178857) (lf 1157532865501102088))) (node (node (node (lf 1207006484530069517) (lf 1157559255793827878) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 99135754527527676485877768) (lf 66528305913909) (lf 8855220868584682405918)) (node (node (lf 1319057) (lf 108856348983308) (lf 1319057) (lf 1319057)) (lf 14363033811) (lf 1153060609204256988) (lf 9371873826633658515502)) (node (node (lf 12819226791) (lf 90162369609750) (lf 12819226791) (lf 12819226791)) (lf 14765744338) (lf 3440961) (lf 9298140910026889052236)) (node (node (lf 8389107765) (lf 1098969576328445978) (lf 8389107765) (lf 8389107765)) (lf 15503777959) (lf 3506545) (lf 141301337702412))) (node (node (node (lf 12147990681) (lf 141302814277706) (lf 12147990681) (lf 12147990681)) (lf 8560262142083443769480) (lf 9298276040562678857908) (lf 8855419026968287068190)) (node (node (lf 161631296618535) (lf 1062957271447273484) (lf 161631296618535) (lf 161631296618535)) (lf 14832804037) (lf 2105585) (lf 9372026953419035902006)) (node (node (lf 1523892) (lf 891803990382395414) (lf 1523892) (lf 1523892)) (lf 16980353181) (lf 3342663) (lf 9371927887421373104206)) (node (node (lf 1564849) (lf 127550328750106) (lf 1564849) (lf 1564849)) (lf 9150666052579047833768) (lf 3244411) (lf 141303082745870))) (node (node (node (lf 84628054252200188107210760) (lf 74768535699464) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 129757137731789) (lf 1144050661371592886) (lf 9371846801737359360040)) (node (node (lf 97318121824421) (lf 90162369576974) (lf 97318121824421) (lf 97318121824421)) (lf 135804653068499) (lf 3440913) (lf 9371909862027747311674)) (node (node (lf 134702859460773) (lf 1098987168514752534) (lf 134702859460773) (lf 134702859460773)) (lf 1826977) (lf 3424599) (lf 9298239996915272777818)) (node (node (lf 1459212463857270853) (lf 9002902910864219226148) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 9298240007368016167116) (lf 9371873810140984098832) (lf 141303619682326)))) (node (node (node (node (lf 1188989886728896521) (lf 135250735710234) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 1035945575865450695) (lf 1153054011328954544) (lf 9371783744745506291740)) (node (node (lf 52231030431767) (lf 91262015422476) (lf 52231030431767) (lf 52231030431767)) (lf 14027432137) (lf 8523767899) (lf 9371864818334892130348)) (node (node (lf 15772115119) (lf 945846087204503566) (lf 15772115119) (lf 15772115119)) (lf 14564368537) (lf 3309863) (lf 9298239987019668127816)) (node (node (lf 16711622839) (lf 90164919828506) (lf 16711622839) (lf 16711622839)) (lf 16443613413) (lf 3195245) (lf 1157552656710696968))) (node (node (node (lf 1216014783430770703) (lf 1157540566109143108) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 128106595147973) (lf 13724918087124272185396) (lf 8043600158137004769310)) (node (node (lf 160532187643941) (lf 129749620047884) (lf 160532187643941) (lf 160532187643941)) (lf 64327135158341) (lf 2089087) (lf 8855419035764380090414)) (node (node (lf 7583703081) (lf 4966268950) (lf 7583703081) (lf 7583703081)) (lf 6241820701) (lf 3547567) (lf 9372026965513663807564)) (node (node (lf 12685107373) (lf 945863679390810138) (lf 12685107373) (lf 12685107373)) (lf 66528037642281) (lf 3162487) (lf 141303753916428))) (node (node (node (lf 14228357272) (lf 1157552661676752978) (lf 14228357272) (lf 14228357272)) (lf 181425459003467) (lf 69827109511223) (lf 9372026940224896368670)) (node (node (lf 1035927981531660455) (lf 1044943972181000204) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 65426915254295) (lf 3318163) (lf 9150485882748046737466)) (node (node (lf 11363716799950966136868) (lf 1062940778772611094) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 6376054815) (lf 3539273) (lf 9372062995410194464846)) (node (node (lf 1548465) (lf 1044950569250865178) (lf 1548465) (lf 1548465)) (lf 68727060930637) (lf 3441021) (lf 90170758299670))) (node (node (node (lf 2080612379) (lf 891787497707880456) (lf 2080612379) (lf 2080612379)) (lf 52232104534087) (lf 66528440393833) (lf 8855364989270316662824)) (node (node (lf 128105521160359) (lf 4966236174) (lf 128105521160359) (lf 128105521160359)) (lf 1108007568621101266) (lf 3408153) (lf 9371927876426256826426)) (node (node (lf 11437512784544570728470) (lf 129749620441110) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 1810593) (lf 3408225) (lf 9298276037806919712880)) (node (node (lf 117111747322053) (lf 1107976775717699622) (lf 117111747322053) (lf 117111747322053)) (lf 9298226494919463764140) (lf 8043483061248158040088) (lf 90162369667098)))) (node (node (node (node (lf 110512261243017) (lf 1157554857613033508) (lf 110512261243017) (lf 110512261243017)) (lf 1646665) (lf 974963) (lf 9150566931048665137180)) (node (node (lf 1318945) (lf 115454224023564) (lf 1318945) (lf 1318945)) (lf 16174948497) (lf 1702428836518117434) (lf 9150404811357684154414)) (node (node (lf 11068532865974057410572) (lf 1107993268392067086) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 6241869899) (lf 3522857) (lf 9372081006510169096264)) (node (node (lf 16711622825) (lf 1098968476816801818) (lf 16711622825) (lf 16711622825)) (lf 16443547813) (lf 3244399) (lf 10804707340))) (node (node (node (lf 82209907429036952849072136) (lf 1157560357318737988) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 128106595147913) (lf 136905641074869) (lf 9371783745845017919518)) (node (node (lf 125906229469349) (lf 882796790993436684) (lf 125906229469349) (lf 125906229469349)) (lf 121510330785989) (lf 140754602934462) (lf 9371765743541136310324)) (node (node (lf 16174686383) (lf 134148203429910) (lf 16174686383) (lf 16174686383)) (lf 14832853205) (lf 3260741) (lf 8855392031758801862734)) (node (node (lf 4228309039) (lf 1107993268392067098) (lf 4228309039) (lf 4228309039)) (lf 1621357445551554600) (lf 3309943) (lf 141298250317838))) (node (node (node (lf 2080579607) (lf 1157554862176436328) (lf 2080579607) (lf 2080579607)) (lf 51132458688581) (lf 13798732086666477846582) (lf 9371765736944066543656)) (node (node (lf 1384489) (lf 129749620441100) (lf 1384489) (lf 1384489)) (lf 65427317907479) (lf 3482023) (lf 9298077849736501100602)) (node (node (lf 1515701) (lf 107757106135062) (lf 1515701) (lf 1515701)) (lf 17114587355) (lf 3293515) (lf 9298239993616737894484)) (node (node (lf 1515681) (lf 1062977062656868378) (lf 1515681) (lf 1515681)) (lf 1639378441600868428) (lf 7526983229984559317008) (lf 141300532297750))) (node (node (node (lf 50031738724379) (lf 1062924286098096136) (lf 50031738724379) (lf 50031738724379)) (lf 5302181903) (lf 113643749955257345633878072) (lf 8043744278822639026216)) (node (node (lf 128104984289417) (lf 134148203397134) (lf 128104984289417) (lf 128104984289417)) (lf 5973401625) (lf 3391773) (lf 9298276008120105762874)) (node (node (lf 16577388711) (lf 1062964968028782614) (lf 16577388711) (lf 16577388711)) (lf 2105553) (lf 3514795) (lf 10805583884)) (node (node (lf 116561924391109) (lf 945864778902487110) (lf 116561924391109) (lf 116561924391109)) (lf 7583948847) (lf 9371765728147973521432) (lf 141300398063642)))) (node (node (node (node (lf 109962438312073) (lf 1157533967026012198) (lf 109962438312073) (lf 109962438312073)) (lf 40136939708425) (lf 68727597867123) (lf 9372080982320913285148)) (node (node (lf 270353) (lf 135247849242636) (lf 270353) (lf 270353)) (lf 7718215763) (lf 8389501021) (lf 9298077843139431333934)) (node (node (lf 1433647) (lf 1098993765584617486) (lf 1433647) (lf 1433647)) (lf 122060556427474) (lf 3506485) (lf 9298086866831360507980)) (node (node (lf 1548475) (lf 91264431472666) (lf 1548475) (lf 1548475)) (lf 15638257863) (lf 3408241) (lf 107762944606220))) (node (node (node (lf 936845490254913672) (lf 1157554859894734918) (lf 936845490254913672) (lf 936845490254913672)) (lf 128106595131529) (lf 1135043461982748852) (lf 8855364983772758523934)) (node (node (lf 125355869667493) (lf 1098969576328445964) (lf 125355869667493) (lf 125355869667493)) (lf 14295916741) (lf 1056881) (lf 9371846809433940754486)) (node (node (lf 16174686353) (lf 945846087204503574) (lf 16174686353) (lf 16174686353)) (lf 14832804045) (lf 3211591) (lf 9371909873022863589454)) (node (node (lf 12819292335) (lf 1062958370958917658) (lf 12819292335) (lf 12819292335)) (lf 9150666052579048063176) (lf 3473785) (lf 141300532297742))) (node (node (node (lf 47832447000599) (lf 1157560360003092588) (lf 47832447000599) (lf 47832447000599)) (lf 59928551661581) (lf 140204444672183) (lf 9150422822457658785832)) (node (node (lf 57728185999399) (lf 1108000964973576204) (lf 57728185999399) (lf 57728185999399)) (lf 119311441748167) (lf 3211529) (lf 9371873833230728282170)) (node (node (lf 1482917) (lf 108856617779222) (lf 1482917) (lf 1482917)) (lf 1827037) (lf 3391829) (lf 9371927891819419615318)) (node (node (lf 2105505) (lf 1108015258624950298) (lf 2105505) (lf 2105505)) (lf 139104396091597) (lf 9371729694952907980816) (lf 115457378631702))) (node (node (node (lf 6107389979) (lf 9076743914961557405704) (lf 6107389979) (lf 6107389979)) (lf 122059751022790) (lf 9445854497302812229816) (lf 9371927866530652176424)) (node (node (lf 8560118005452542083208) (lf 107756703137806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5973286937) (lf 3195173) (lf 8043708267617806041160)) (node (node (lf 8120639543) (lf 1099005860212703254) (lf 8120639543) (lf 8120639543)) (lf 1892581) (lf 3228003) (lf 141296371073032)) (node (node (lf 1630279) (lf 1044950569250865226) (lf 1630279) (lf 1630279)) (lf 201219084238894) (lf 6346391615862070296604) (lf 17247584282))))) (node (node (node (node (node (lf 22541666230281) (lf 141302814277658) (lf 22541666230281) (lf 22541666230281)) (node (lf 179226167328839) (lf 9076843034835289964626) (lf 179226167328839) (lf 179226167328839)) (lf 132507057856721) (lf 9371765730346996776988)) (node (node (lf 17044242358287) (lf 135247849177100) (lf 17044242358287) (lf 17044242358287)) (lf 14027448525) (lf 8523849787) (lf 9372080988917983051816)) (node (node (lf 15772016813) (lf 129749620047886) (lf 15772016813) (lf 15772016813)) (lf 14564384921) (lf 3211559) (lf 9371909869724328706120)) (node (node (lf 12416639157) (lf 747687700647411738) (lf 12416639157) (lf 12416639157)) (lf 16443580645) (lf 3211625) (lf 1157533965012746248))) (node (node (node (lf 25840603766799) (lf 1157560355305472038) (lf 25840603766799) (lf 25840603766799)) (lf 99135754527527676485861384) (lf 68727329169461) (lf 9371729702649489375262)) (node (node (lf 1351717) (lf 4966268940) (lf 1351717) (lf 1351717)) (lf 14631469267) (lf 1153060609204256956) (lf 8043744282121173909550)) (node (node (lf 104465417232550) (lf 91262015455254) (lf 104465417232550) (lf 104465417232550)) (lf 14899962066) (lf 3473729) (lf 9371927886321861476428)) (node (node (lf 8389107757) (lf 1107976775717404698) (lf 8389107757) (lf 8389107757)) (lf 1108013067185733798) (lf 3539313) (lf 141302814277644))) (node (node (node (lf 14295670937) (lf 141303082745930) (lf 14295670937) (lf 14295670937)) (lf 8560262142083443753096) (lf 2023543) (lf 9150566932148176764958)) (node (node (lf 161631833489447) (lf 1098986069003108364) (lf 161631833489447) (lf 161631833489447)) (lf 16443416773) (lf 3187075) (lf 9372062982216054931510)) (node (node (lf 1523894) (lf 91264431472662) (lf 1523894) (lf 1523894)) (lf 1826911) (lf 3424585) (lf 9150666037728258162766)) (node (node (lf 1564833) (lf 129749620441114) (lf 1564833) (lf 1564833)) (lf 9150666052578913616040) (lf 3277179) (lf 141303619682318))) (node (node (node (lf 10330573028833030774792) (lf 74771756924936) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1062970472298815684) (lf 1117028512710705334) (lf 8855355982071061905448)) (node (node (lf 92919941079177) (lf 91262015422478) (lf 92919941079177) (lf 92919941079177)) (lf 135804116164807) (lf 3457297) (lf 8855419042361449857082)) (node (node (lf 16443154597) (lf 1107994367903711254) (lf 16443154597) (lf 16443154597)) (lf 1810649) (lf 3490135) (lf 9372026973210245202010)) (node (node (lf 178125984563269) (lf 945846087204814884) (lf 178125984563269) (lf 178125984563269)) (lf 9298240007368016167084) (lf 9372026932528314974224) (lf 135247849332758)))) (node (node (node (node (lf 1188989886728962057) (lf 1157532867380150308) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 126457663258823) (lf 7986913395) (lf 8043699236229295472668)) (node (node (lf 122058542678175) (lf 107756703105036) (lf 122058542678175) (lf 122058542678175)) (lf 16174948557) (lf 8523571259) (lf 9372026947921477763116)) (node (node (lf 1925295) (lf 1062940778772611086) (lf 1925295) (lf 1925295)) (lf 14564270233) (lf 3326247) (lf 9372026963314640552008)) (node (node (lf 12416622761) (lf 945846087204503578) (lf 12416622761) (lf 12416622761)) (lf 15906676933) (lf 3244397) (lf 1157554855733985288))) (node (node (node (lf 9346855575561) (lf 1157552660737228868) (lf 9346855575561) (lf 9346855575561)) (lf 110514274869385) (lf 13724936101522781667380) (lf 9371765731446508404766)) (node (node (lf 160532187676709) (lf 134148203429900) (lf 160532187676709) (lf 160532187676709)) (lf 12544308438262711230546) (lf 1040503) (lf 9371927869829187059758)) (node (node (lf 7583703057) (lf 115454224056342) (lf 7583703057) (lf 7583703057)) (lf 8389369933) (lf 3178821) (lf 9298276018015710412876)) (node (node (lf 12685107357) (lf 1044942872669356058) (lf 12685107357) (lf 12685107357)) (lf 62129453998121) (lf 3211639) (lf 10804707342))) (node (node (node (lf 14228553880) (lf 1157554860700041298) (lf 14228553880) (lf 14228553880)) (lf 181425459019851) (lf 66528440148023) (lf 9372080983420424912926)) (node (node (lf 126455515512999) (lf 1062958370958917644) (lf 126455515512999) (lf 126455515512999)) (lf 65426781003847) (lf 3350935) (lf 9298059835337991585850)) (node (node (lf 1387172460931514421) (lf 1098969576328445974) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 8523604047) (lf 3162443) (lf 9372081009808703979598)) (node (node (lf 1548449) (lf 1062964968028782618) (lf 1548449) (lf 1548449)) (lf 68727060930605) (lf 3506557) (lf 141298250317846))) (node (node (node (lf 32437673631771) (lf 74771756957704) (lf 32437673631771) (lf 32437673631771)) (lf 5302214727) (lf 113643749955258445950943288) (lf 9150512894450206359592)) (node (node (lf 128104447402121) (lf 115454224023566) (lf 128104447402121) (lf 128104447402121)) (lf 1108007568621101254) (lf 3424537) (lf 9150666026733141884986)) (node (node (lf 12416639143) (lf 134148203823126) (lf 12416639143) (lf 12416639143)) (lf 1777873) (lf 3440993) (lf 9372063014101892137072)) (node (node (lf 125907840344261) (lf 9076897053841562697766) (lf 125907840344261) (lf 125907840344261)) (lf 9298240007367613317292) (lf 7526983234382605828120) (lf 90168610816026)))) (node (node (node (node (lf 92369178460297) (lf 1157559255659610148) (lf 92369178460297) (lf 92369178460297)) (lf 44535120453701) (lf 7986896979) (lf 9298140883638609985564)) (node (node (lf 270367) (lf 127550328324108) (lf 270367) (lf 270367)) (lf 1728595) (lf 1702429936029745210) (lf 8855274920576303972398)) (node (node (lf 11879686309) (lf 945864778902454286) (lf 11879686309) (lf 11879686309)) (lf 6107586635) (lf 3391789) (lf 7822347340931912024140)) (node (node (lf 16711622809) (lf 1107975676205760538) (lf 16711622809) (lf 16711622809)) (lf 15369543845) (lf 3285391) (lf 10804740108))) (node (node (node (lf 82209907429036952849055752) (lf 141300532330566) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 128107132035269) (lf 139104664330421) (lf 8043681222930297585694)) (node (node (lf 125906229502117) (lf 891803990382395404) (lf 125906229502117) (lf 125906229502117)) (lf 134705007206611) (lf 2105473) (lf 9371864822732938641460)) (node (node (lf 11879686313) (lf 135247849275414) (lf 11879686313) (lf 11879686313)) (lf 14832853197) (lf 3293509) (lf 8043744299713359953998)) (node (node (lf 12819325111) (lf 108856617779226) (lf 12819325111) (lf 12819325111)) (lf 1621361843598065704) (lf 3408249) (lf 141298384551950))) (node (node (node (lf 3691192343) (lf 1157559260223012968) (lf 3691192343) (lf 3691192343)) (lf 59928551710789) (lf 13798705064518622036022) (lf 7379535391378320605224)) (node (node (lf 22542605918217) (lf 1044950569250865164) (lf 22542605918217) (lf 22542605918217)) (lf 65426780905495) (lf 3514795) (lf 9371864826031473524794)) (node (node (lf 16443187381) (lf 945863679390810134) (lf 16443187381) (lf 16443187381)) (lf 14967038159) (lf 3342667) (lf 9372026969911710318676)) (node (node (lf 2105529) (lf 1099005860212703258) (lf 2105529) (lf 2105529)) (lf 1639378441600868396) (lf 8043492064049366286352) (lf 10805133334))) (node (node (node (lf 3959676955) (lf 1098953083653931016) (lf 3959676955) (lf 3959676955)) (lf 6375989263) (lf 136905775554793) (lf 8855419032465845207080)) (node (node (lf 6789194545579406164104) (lf 135247849242638) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8120901717) (lf 3440925) (lf 9372062984415078187066)) (node (node (lf 1107989974287311014) (lf 1098993765584617494) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1712289) (lf 3539297) (lf 141302814277665)) (node (node (lf 125358017413317) (lf 8560235114981610897478) (lf 125358017413317) (lf 125358017413317)) (lf 8523472943) (lf 9371864807339775852568) (lf 108862456250394)))) (node (node (node (node (lf 24740957921293) (lf 141298384846886) (lf 24740957921293) (lf 24740957921293)) (lf 57729259986953) (lf 64329148440629) (lf 6862963501421172195358)) (node (node (lf 1319071) (lf 90162369609740) (lf 1319071) (lf 1319071)) (lf 7718232147) (lf 8389500989) (lf 7896134300734210031662)) (node (node (lf 4228243495) (lf 1062977062656868366) (lf 4228243495) (lf 4228243495)) (lf 122060556427474) (lf 3522871) (lf 8855392030659290234956)) (node (node (lf 1564859) (lf 945847186716147738) (lf 1564859) (lf 1564859)) (lf 15638257831) (lf 3441009) (lf 141300398063628))) (node (node (node (lf 221207) (lf 1157559257941311558) (lf 221207) (lf 221207)) (lf 128107132035209) (lf 1135043461982617780) (lf 9371873817837565493278)) (node (node (lf 125356406538405) (lf 891820483057057804) (lf 125356406538405) (lf 125356406538405)) (lf 16443416787) (lf 2105599) (lf 9371864823832450269238)) (node (node (lf 12550856885) (lf 1098968476816801814) (lf 12550856885) (lf 12550856885)) (lf 16980353237) (lf 3227975) (lf 8855419053356566134862)) (node (node (lf 17114325175) (lf 1098987168514752538) (lf 17114325175) (lf 17114325175)) (lf 9150666052579048063144) (lf 3506553) (lf 17247584270))) (node (node (node (lf 3691241495) (lf 1157560360539963508) (lf 3691241495) (lf 3691241495)) (lf 130306155323589) (lf 136905775308983) (lf 9297996775047603634216)) (node (node (lf 57727112224777) (lf 1099008059235991564) (lf 57727112224777) (lf 57727112224777)) (lf 135804250415315) (lf 3293449) (lf 8043735281518988918842)) (node (node (lf 16443154597) (lf 945864778902454294) (lf 16443154597) (lf 16443154597)) (lf 1827033) (lf 3424597) (lf 9372026971011221946454)) (node (node (lf 9445588753034933305504) (lf 1108019656671526938) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 139104396091565) (lf 9371765723749927010320) (lf 141301337702422))) (node (node (node (lf 1286173) (lf 1476509708) (lf 1286173) (lf 1286173)) (lf 7583965261) (lf 9445854497302006923448) (lf 9150666016837537234984)) (node (node (lf 8560118009301034123400) (lf 108856348983310) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8120901657) (lf 3227941) (lf 8855365006862502707272)) (node (node (lf 3825639449) (lf 1108013059601661974) (lf 3825639449) (lf 3825639449)) (lf 1925349) (lf 3260771) (lf 141296371089416)) (node (node (lf 47834058006599) (lf 1062964968028782666) (lf 47834058006599) (lf 47834058006599)) (lf 1974385) (lf 6862900449926877265948) (lf 115454224113690))))) (node (node (node (node (node (lf 40133852274697) (lf 129753177489434) (lf 40133852274697) (lf 40133852274697)) (node (lf 118211393167559) (lf 9076861049233799479378) (lf 118211393167559) (lf 118211393167559)) (lf 1153054011597586640) (lf 8043618171436002656284)) (node (node (lf 34636696838159) (lf 1745010700) (lf 34636696838159) (lf 34636696838159)) (lf 14027448521) (lf 8389550171) (lf 9371765739143089799212)) (node (node (lf 1532077) (lf 134148203429902) (lf 1532077) (lf 1532077)) (lf 14564368585) (lf 3227943) (lf 8855419050058031251528)) (node (node (lf 12416639145) (lf 882795691481792538) (lf 12416639145) (lf 12416639145)) (lf 15638241477) (lf 3309929) (lf 141296371580936))) (node (node (node (lf 43432789811215) (lf 1157533969039278148) (lf 43432789811215) (lf 43432789811215)) (lf 114912455614661) (lf 13724936103172250681428) (lf 8043591150937750011934)) (node (node (lf 29140078370853) (lf 115454224056332) (lf 29140078370853) (lf 29140078370853)) (lf 14631485651) (lf 1153060609204125884) (lf 9150548926545760272430)) (node (node (lf 3288702993) (lf 107756703137814) (lf 3288702993) (lf 3288702993)) (lf 6241820749) (lf 3506497) (lf 9150666036628746534988)) (node (node (lf 8389107741) (lf 891820483057057818) (lf 8389107741) (lf 8389107741)) (lf 1908841) (lf 3178869) (lf 141303082745868))) (node (node (node (lf 14295670941) (lf 141303619682378) (lf 14295670941) (lf 14295670941)) (lf 1486237360290627659) (lf 69827109511283) (lf 9298140884738121613342)) (node (node (lf 161631833538599) (lf 1107993268392067084) (lf 161631833538599) (lf 161631833538599)) (lf 9003002018649834406084) (lf 3219847) (lf 9372080996614564446262)) (node (node (lf 1482805) (lf 945847186716147734) (lf 1482805) (lf 1482805)) (lf 6376054863) (lf 3457353) (lf 9298239990318203011150)) (node (node (lf 2105535) (lf 134148203823130) (lf 2105535) (lf 2105535)) (lf 1941739) (lf 3391869) (lf 141303753916430))) (node (node (node (lf 12416393353) (lf 945830694041600008) (lf 12416393353) (lf 12416393353)) (lf 1695823) (lf 1144050110474928310) (lf 9298077839840896450600)) (node (node (lf 128104447402149) (lf 107756703105038) (lf 128104447402149) (lf 128104447402149)) (lf 9076798002144061571270) (lf 3490065) (lf 9150566947541339553850)) (node (node (lf 1499191) (lf 115454224449558) (lf 1499191) (lf 1499191)) (lf 1810641) (lf 3539287) (lf 9298276025712291807322)) (node (node (lf 178126521434181) (lf 9076743930354720194596) (lf 178126521434181) (lf 178126521434181)) (lf 8855504637150434525356) (lf 9372062961325334003728) (lf 135248588226582)))) (node (node (node (node (lf 92919001391241) (lf 141298250629156) (lf 92919001391241) (lf 92919001391241)) (lf 126458200129735) (lf 958579) (lf 9371864809538799108124)) (node (node (lf 122058542678175) (lf 108856348950540) (lf 122058542678175) (lf 122058542678175)) (lf 16174948553) (lf 1702429936701030490) (lf 9372080991117006307372)) (node (node (lf 1417261) (lf 1107976775717404686) (lf 1417261) (lf 1417261)) (lf 16711884953) (lf 3457321) (lf 9298276015816687157320)) (node (node (lf 12416622745) (lf 1044925280483049498) (lf 12416622745) (lf 12416622745)) (lf 15906676901) (lf 3309933) (lf 1157559253780561928))) (node (node (node (lf 44531361882121) (lf 1157554859760517188) (lf 44531361882121) (lf 44531361882121)) (lf 128107132035271) (lf 139104933028053) (lf 8043618172535514284062)) (node (node (lf 99517413531813) (lf 135247849275404) (lf 99517413531813) (lf 99517413531813)) (lf 12544308438262711230532) (lf 1040479) (lf 9372062977818008420398)) (node (node (lf 11879702701) (lf 127550328356886) (lf 11879702701) (lf 11879702701)) (lf 6241755165) (lf 3195205) (lf 9372062994310682837068)) (node (node (lf 16980091067) (lf 1062957271447273498) (lf 16980091067) (lf 16980091067)) (lf 66527500509225) (lf 3252619) (lf 10804740110))) (node (node (node (lf 14228553884) (lf 1157559258746617938) (lf 14228553884) (lf 14228553884)) (lf 1679437) (lf 65428660084791) (lf 9371720700947792756776)) (node (node (lf 126456052383911) (lf 1098987168514752524) (lf 126456052383911) (lf 126456052383911)) (lf 47834326425623) (lf 3416479) (lf 9371846811632964010042)) (node (node (lf 11363716799950966136868) (lf 1107976775717404694) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 14967070935) (lf 3195211) (lf 9298140914424935563348)) (node (node (lf 2105533) (lf 1098993765584617498) (lf 2105533) (lf 2105533)) (lf 62129722466349) (lf 3383707) (lf 141298384551958))) (node (node (node (lf 50029859676187) (lf 945830694041632776) (lf 50029859676187) (lf 50029859676187)) (lf 43435743043599) (lf 113643749955258445950812216) (lf 9298086847040151207976)) (node (node (lf 97318121808009) (lf 127550328324110) (lf 97318121808009) (lf 97318121808009)) (lf 5973401685) (lf 3473689) (lf 9298239979323086733370)) (node (node (lf 16577405111) (lf 135247849668630) (lf 16577405111) (lf 16577405111)) (lf 2105561) (lf 3473761) (lf 9372081028500401651824)) (node (node (lf 125908377215173) (lf 945863679390859332) (lf 125908377215173) (lf 125908377215173)) (lf 8523751503) (lf 8043492068447412797464) (lf 141298384551962)))) (node (node (node (node (lf 109961364504713) (lf 1157560355171254308) (lf 109961364504713) (lf 109961364504713)) (lf 48933166964805) (lf 942163) (lf 9371927859933582409756)) (node (node (lf 270365) (lf 129749620015116) (lf 270365) (lf 270365)) (lf 63227757764691) (lf 2072701) (lf 9371783754641110941742)) (node (node (lf 15906218149) (lf 115454224449550) (lf 15906218149) (lf 15906218149)) (lf 6107586587) (lf 3391797) (lf 8855365009061525962828)) (node (node (lf 1531963) (lf 882796790993436698) (lf 1531963) (lf 1531963)) (lf 9003074085041038983332) (lf 3309935) (lf 17247191052))) (node (node (node (lf 114361021759633) (lf 1157540566243360838) (lf 114361021759633) (lf 114361021759633)) (lf 114912455598217) (lf 134705544077493) (lf 8043699237328807100446)) (node (node (lf 98967590600869) (lf 945847186716147724) (lf 98967590600869) (lf 98967590600869)) (lf 14832804051) (lf 1056893) (lf 9372026952319524274228)) (node (node (lf 11879653521) (lf 891802890870751254) (lf 11879653521) (lf 11879653521)) (lf 16980353243) (lf 3342661) (lf 8855401038958056620110)) (node (node (lf 12819325103) (lf 945864778902454298) (lf 12819325103) (lf 12819325103)) (lf 128108608430249) (lf 3424633) (lf 107762944606222))) (node (node (node (lf 5838675991) (lf 1157560359734657128) (lf 5838675991) (lf 5838675991)) (lf 42336231399437) (lf 13798732086116386258998) (lf 8043618178033072422952)) (node (node (lf 57727112241189) (lf 1062964968028782604) (lf 57727112241189) (lf 57727112241189)) (lf 103367511432038939215151126) (lf 3547567) (lf 8043708259921224646714)) (node (node (lf 12685058213) (lf 1098986069003108374) (lf 12685058213) (lf 12685058213)) (lf 17114587351) (lf 3277139) (lf 9372081013107238862932)) (node (node (lf 1450145) (lf 1108013059601661978) (lf 1450145) (lf 1450145)) (lf 1639371844329504812) (lf 7600842263873569800208) (lf 17247584278))) (node (node (node (lf 6107160603) (lf 1107960283042889736) (lf 6107160603) (lf 6107160603)) (lf 122059751022790) (lf 136905775456441) (lf 9150566937645734903848)) (node (node (lf 8560118009301034123428) (lf 90162369609742) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5973385241) (lf 3490077) (lf 8855355999663247949896)) (node (node (lf 3825655861) (lf 1108000964973576214) (lf 3825655861) (lf 3825655861)) (lf 9445732885817342951584) (lf 3162467) (lf 141303082745889)) (node (node (lf 125358554284229) (lf 9076743949046417866822) (lf 125358554284229) (lf 125358554284229)) (lf 201219084517454) (lf 9372026936926361485336) (lf 141300532297754)))) (node (node (node (node (lf 42333143965709) (lf 1157552658723962918) (lf 42333143965709) (lf 42333143965709)) (lf 57729259970569) (lf 68727597867093) (lf 8043555122140730982430)) (node (node (lf 1319069) (lf 91262015455244) (lf 1319069) (lf 1319069)) (lf 12470512453668972429395) (lf 114852675792886373586534460) (lf 8043708253324154880046)) (node (node (lf 3154436111) (lf 1108013059601661966) (lf 3154436111) (lf 3154436111)) (lf 122060556427474) (lf 3350935) (lf 9371900864724097204300)) (node (node (lf 4094124061) (lf 1044926379994693658) (lf 4094124061) (lf 4094124061)) (lf 16577781959) (lf 3457393) (lf 17247584268))) (node (node (node (lf 679959) (lf 1157560357452955718) (lf 679959) (lf 679959)) (lf 8560262142083443769540) (lf 1117027413064843444) (lf 8043735266125826129950)) (node (node (lf 125356406571173) (lf 945863679390810124) (lf 125356406571173) (lf 125356406571173)) (lf 14564368581) (lf 2105597) (lf 9371900852629469298742)) (node (node (lf 12483739828) (lf 1107975676205760534) (lf 12483739828) (lf 12483739828)) (lf 14832803997) (lf 3260743) (lf 9150566958536455831630)) (node (node (lf 96718788214909369626001440) (lf 1107994367903711258) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8855486620552901755048) (lf 3187075) (lf 141301337702414))) (node (node (node (lf 5838921751) (lf 1062924286097981448) (lf 5838921751) (lf 5838921751)) (lf 1062970472298815684) (lf 1144050661371723990) (lf 9371783751342576058408)) (node (node (lf 89464347826477860678582280) (lf 1108019656671526924) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 135804250415303) (lf 3326221) (lf 8043744288718243676218)) (node (node (lf 2007221) (lf 1044943972181000214) (lf 2007221) (lf 2007221)) (lf 1827025) (lf 3490133) (lf 9372081014206750490710)) (node (node (lf 1613893) (lf 7748380198661611896868) (lf 1613893) (lf 1613893)) (lf 132507057627309) (lf 9371864802941729341456) (lf 141302814277654))) (node (node (node (lf 10478164998020239958042) (lf 108856348885004) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 5436448785) (lf 9445854496202495295672) (lf 9298239969427482083368)) (node (node (lf 8560118009301034107016) (lf 4966268942) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14564384981) (lf 3309861) (lf 9150512912042392404040)) (node (node (lf 8120639541) (lf 1099008059235991574) (lf 8120639541) (lf 8120639541)) (lf 1925351) (lf 3309923) (lf 88519813021704)) (node (node (lf 1468220762757857351) (lf 1098993765584617546) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 7584194665) (lf 8043492070646436053020) (lf 115459526115354))))) (node (node (node (node (node (lf 40134926016521) (lf 141303082745882) (lf 40134926016521) (lf 40134926016521)) (node (lf 127008023060679) (lf 9076897078030818508882) (lf 127008023060679) (lf 127008023060679)) (lf 1153054011597390000) (lf 9297996768450533867548)) (node (node (lf 52228882882575) (lf 90162369576972) (lf 52228882882575) (lf 52228882882575)) (lf 16174948559) (lf 8389353531) (lf 8043699245025388494892)) (node (node (lf 1532079) (lf 135247849275406) (lf 1532079) (lf 1532079)) (lf 16711885013) (lf 3260711) (lf 9150566955237920948296)) (node (node (lf 12416639129) (lf 891802890870751258) (lf 12416639129) (lf 12416639129)) (lf 15638241445) (lf 3178861) (lf 1157540562082611208))) (node (node (node (lf 43433863553039) (lf 141300398112836) (lf 43433863553039) (lf 43433863553039)) (lf 119310502125765) (lf 13724936103172250681396) (lf 7527091324072197799966)) (node (node (lf 160531650773029) (lf 127550328356876) (lf 160531650773029) (lf 160531650773029)) (lf 1744981) (lf 1153060608667254972) (lf 9371909855430677545006)) (node (node (lf 7583703085) (lf 108856348983318) (lf 7583703085) (lf 7583703085)) (lf 8389369941) (lf 3522881) (lf 9298239989218691383372)) (node (node (lf 12685107381) (lf 107757106135066) (lf 12685107381) (lf 12685107381)) (lf 66528037642313) (lf 3277173) (lf 141303619682316))) (node (node (node (lf 12080873624) (lf 141303753916490) (lf 12080873624) (lf 12080873624)) (lf 181424653697099) (lf 69827109511255) (lf 9371927861033094037534)) (node (node (lf 100617059377319) (lf 945864778902454284) (lf 100617059377319) (lf 100617059377319)) (lf 1761367) (lf 3252619) (lf 8855337977568157040698)) (node (node (lf 64325524299813) (lf 1044926379994693654) (lf 64325524299813) (lf 64325524299813)) (lf 8523604055) (lf 3490121) (lf 9298276019115222040654)) (node (node (lf 1548473) (lf 135247849668634) (lf 1548473) (lf 1548473)) (lf 1941613) (lf 3416479) (lf 10804740118))) (node (node (node (lf 972878685320454280) (lf 882780298318921736) (lf 972878685320454280) (lf 972878685320454280)) (lf 5436465227) (lf 2039929) (lf 9371864816135868874792)) (node (node (lf 128104984289447) (lf 108856348950542) (lf 128104984289447) (lf 128104984289447)) (lf 999917878962176198) (lf 3375385) (lf 9298140900131284402234)) (node (node (lf 65424633159703) (lf 127550328750102) (lf 65424633159703) (lf 65424633159703)) (lf 2105565) (lf 3318163) (lf 9372063002007264231514)) (node (node (lf 178126521466949) (lf 945847186716442662) (lf 178126521466949) (lf 178126521466949)) (lf 9298240007368015970476) (lf 9372080975723843518480) (lf 141303753916438)))) (node (node (node (node (lf 110512261177481) (lf 1157552658589745188) (lf 110512261177481) (lf 110512261177481)) (lf 126458200178887) (lf 7852679251) (lf 8855419025868775440412)) (node (node (lf 122058542678175) (lf 4966236172) (lf 122058542678175) (lf 122058542678175)) (lf 14027399313) (lf 1702429936701030458) (lf 7896026214343152943150)) (node (node (lf 59926403915789) (lf 891820483057057806) (lf 59926403915789) (lf 59926403915789)) (lf 1794139) (lf 3506473) (lf 9372062992111659581512)) (node (node (lf 16711622837) (lf 1062939679260966938) (lf 16711622837) (lf 16711622837)) (lf 16443547845) (lf 3211631) (lf 17247092748))) (node (node (node (lf 82209907429036952849072140) (lf 1157559257807093828) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 128107668906183) (lf 139104933028021) (lf 9297996769550045495326)) (node (node (lf 125905692598437) (lf 891802890870751244) (lf 125905692598437) (lf 125905692598437)) (lf 119311307530437) (lf 1153061708849987774) (lf 9372080992216517935150)) (node (node (lf 11879702697) (lf 129749620047894) (lf 11879702697) (lf 11879702697)) (lf 8389369885) (lf 3227973) (lf 9372081008709192351820)) (node (node (lf 16980091061) (lf 1098986069003108378) (lf 16980091061) (lf 16980091061)) (lf 1621361844068098088) (lf 3277175) (lf 17247191054))) (node (node (node (lf 116560313417880) (lf 1157560358258262098) (lf 116560313417880) (lf 116560313417880)) (lf 44535388921925) (lf 69826975031351) (lf 9371756729744811786280)) (node (node (lf 126456052433063) (lf 115454224449548) (lf 126456052433063) (lf 126456052433063)) (lf 65426781003799) (lf 3449251) (lf 8043699252721969889338)) (node (node (lf 12416622757) (lf 891820483057057814) (lf 12416622757) (lf 12416622757)) (lf 14967070927) (lf 3244363) (lf 9371927890719907987540)) (node (node (lf 1515697) (lf 1108000964973576218) (lf 1515697) (lf 1515697)) (lf 68726792233005) (lf 7526974222785304559632) (lf 107762944606230))) (node (node (node (lf 6107144219) (lf 1044909887320178696) (lf 6107144219) (lf 6107144219)) (lf 5302214671) (lf 113643749955258445145505848) (lf 8855392010868080934952)) (node (node (lf 128104447385737) (lf 129749620015118) (lf 128104447385737) (lf 128104447385737)) (lf 8120901719) (lf 3490073) (lf 9372026955618059157562)) (node (node (lf 12819292327) (lf 1044950569250865174) (lf 12819292327) (lf 12819292327)) (lf 1777825) (lf 3490145) (lf 9372081032898448162936)) (node (node (lf 1026937276964864197) (lf 9076743947946906239044) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 8523751471) (lf 7527091320773662916632) (lf 107762944606234)))) (node (node (node (node (lf 109962438246537) (lf 1157532867514368038) (lf 109962438246537) (lf 109962438246537)) (lf 57729259987013) (lf 2007157) (lf 9372026939125384740892)) (node (node (lf 270361) (lf 134148203397132) (lf 270361) (lf 270361)) (lf 5839167571) (lf 8389566573) (lf 8043699246124900122670)) (node (node (lf 1062952877965025444) (lf 135247849668622) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 6107521051) (lf 3424565) (lf 9150512914241415659596)) (node (node (lf 4228341787) (lf 891803990382395418) (lf 4228341787) (lf 4228341787)) (lf 16577798375) (lf 3342703) (lf 141298250317836))) (node (node (node (lf 936845490254913672) (lf 1157552660871446598) (lf 936845490254913672) (lf 936845490254913672)) (lf 119310502109321) (lf 1135043461982748884) (lf 8043708244528061857822)) (node (node (lf 1026919682631073957) (lf 1062940778772611084) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 134704470319301) (lf 1056889) (lf 9372080995515052818484)) (node (node (lf 16174686377) (lf 90164919828502) (lf 16174686377) (lf 16174686377)) (lf 14832853149) (lf 3162439) (lf 9298122896727891165262)) (node (node (lf 17114325179) (lf 1044943972181000218) (lf 17114325179) (lf 17114325179)) (lf 128108474212521) (lf 3449251) (lf 141300398063630))) (node (node (node (lf 47830836387863) (lf 1157559260491448428) (lf 47830836387863) (lf 47830836387863)) (lf 59928551710733) (lf 140204444672215) (lf 8855274917277769089064)) (node (node (lf 57727649128487) (lf 1098993765584617484) (lf 57727649128487) (lf 57727649128487)) (lf 103367511432038939215052822) (lf 3178761) (lf 9298086856935755857978)) (node (node (lf 1548469) (lf 1107993268392067094) (lf 1548469) (lf 1548469)) (lf 106390194915959185433296928) (lf 3293523) (lf 9298140915524447191126)) (node (node (lf 2105521) (lf 1099008059235991578) (lf 2105521) (lf 2105521)) (lf 1639378441399271468) (lf 8855220860888101011472) (lf 115459526115350))) (node (node (node (lf 50031738740763) (lf 945830694042025992) (lf 50031738740763) (lf 50031738740763)) (lf 14899871951) (lf 9445854497302812360920) (lf 9298140890235679752232)) (node (node (lf 8560081976655523119240) (lf 91262015455246) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8120901705) (lf 3178789) (lf 9371864833728054919240)) (node (node (lf 3825655833) (lf 1062977062656868374) (lf 3825655833) (lf 3825655833)) (lf 2900082) (lf 3195235) (lf 141303619682337)) (node (node (lf 125358554316997) (lf 8707908146763358076998) (lf 125358554316997) (lf 125358554316997)) (lf 201218144714798) (lf 9372080980121890029592) (lf 10805133338)))) (node (node (node (node (lf 42334217707533) (lf 1157554857747251238) (lf 42334217707533) (lf 42334217707533)) (lf 99135754527527676485877828) (lf 68727597867061) (lf 7600842271570151194654)) (node (node (lf 1319065) (lf 107756703137804) (lf 1319065) (lf 1319065)) (lf 120410953392339) (lf 139104664527069) (lf 9298086850338686091310)) (node (node (lf 11879702695) (lf 1108019656671526926) (lf 11879702695) (lf 11879702695)) (lf 14899970267) (lf 3408193) (lf 8855419052257054507084)) (node (node (lf 4094074925) (lf 1062940778772611098) (lf 4094074925) (lf 4094074925)) (lf 16577781927) (lf 3482023) (lf 115459526115340))) (node (node (node (lf 679963) (lf 141301337702474) (lf 679963) (lf 679963)) (lf 7969930299079227113608) (lf 1135041811574325428) (lf 8043744273325080887326)) (node (node (lf 1368103) (lf 1044942872669356044) (lf 1368103) (lf 1368103)) (lf 16443449557) (lf 2105593) (lf 9371909859828724056118)) (node (node (lf 1491124) (lf 882796790993436694) (lf 1491124) (lf 1491124)) (lf 16980353229) (lf 3293511) (lf 9298140911126400680014)) (node (node (lf 1564857) (lf 115454224449562) (lf 1564857) (lf 1564857)) (lf 9150634525732254580904) (lf 3219847) (lf 141302814277646))) (node (node (node (lf 10330573028833030774806) (lf 1098953083653816328) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 120960239378628) (lf 1144050661371723958) (lf 7600959370658021179432)) (node (node (lf 89464347826477860678565896) (lf 1745010702) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 122609976631495) (lf 3211535) (lf 9298122885732774887482)) (node (node (lf 16443187381) (lf 1062958370958917654) (lf 16443187381) (lf 16443187381)) (lf 2105567) (lf 3359063) (lf 9150666044325327929434)) (node (node (lf 46734412161093) (lf 7305793448880598712356) (lf 46734412161093) (lf 46734412161093)) (lf 139104127393965) (lf 8043708236831480463376) (lf 141303082745878))) (node (node (node (lf 10478164998020239958028) (lf 127550328258572) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 7583965257) (lf 8523849843) (lf 9372026945722454507560)) (node (node (lf 12550791341) (lf 115454224056334) (lf 12550791341) (lf 12550791341)) (lf 14564384969) (lf 3326245) (lf 9298086864632337252424)) (node (node (lf 8120639529) (lf 1108015258624950294) (lf 8120639529) (lf 8120639529)) (lf 15705358564) (lf 3342691) (lf 141296371154952)) (node (node (lf 179225630408775) (lf 1108000964973576266) (lf 179225630408775) (lf 179225630408775)) (lf 7584194641) (lf 9371657643955939688476) (lf 115457378631706))))))
set_option maxRecDepth 524288 in
private def p18281 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd9c0eb81cd04c6045c0ee80a3015a088c32885490252037c26a85108a1b12ec25f86c3088217c40c081a309821b0403086b9074e0bdc13f8a89097a1b14259837106ce215c23883c90b721aec268854508de088c0ee826288df12ec22085f100c21ae400080051526176a220c2ef0976130436084bf0d86018435c83a705ee2a2425e86c50966075c0e6846f0882010c35881a102fa11c42d98117099a028c53d444185de12ec25f86c3097a1104362446f83460bbc25d84c10d8212fc3618a89097a1b1434283cb10ae110620f80430d61068e17784bb09821b0425f86c300c21ae41d3827f097a1b14259841708820e0c21c846f0d0a049c1e581a30802166426685c5093a0cbc022860288df11041c184bf097a1304030843907862a240eb81cd015a045a220c4bb09821b0425f86c300c21ae41d38a89097a1b141b8836710a20f2435d826305860bbe25d84c10d8212fc36180610d720e9c25e86c50d7a107417781f514e20e3c42942ef897a12ec36286bd09821b0403086b915120dc41b38aa10792077c416427b897e12f41c7843680c312ec13d86bb00c200041b881d903ae00e428685da84f712ec13d865100c200041b681d31526176c00182ee84f701840008a89097e12f41b8836d03ae074c13d855910ae11bc1d2824301fa07a40f58163088111be13d8a890ab2215c1b8836710a20edc23784bf097a10da2acca89097612fc36184bd0d8a0dc41b3841d0d7a11be0f4825c84f72a241b8836704ba12ec25e86c508de12fc36184b303ba07a435e841d05e60c9c13d83a508e216cc2668559055909ee25e84bb0d8a07a435e84bf0d8610740f584c10d82018400083cb0d0a075c0e980fd015a11041fe885280c32a2425d84bf0d86130436084bd0d8a0dc41b681d703a601841d283a90ca209ec3c5824301fa0f2c1e483930d0a1aec05681e90d62110420f878c84f712ec26086c1097e1b0c03083a90ca2003c2ed827b0d76143625d84c10d8212f436283c915120d9c0ec81cd0f4a0074040860284f72a241b8836704c1022625e84bb0d8a12cc1af81d9038a0cbc0d28357037a0224045862a80c32a2425d84c10d8212f4362837106ce01841e486bb08de09ec54e826288df12ec25f86c306da074c0c0846f05df299c2f8427b897612fc36186bd097a1b1420e827b0f121e341c1843684f712ec25f86c30d7a0bcc25e86c5083a12cc23885b909a2143426086c100c20f2435d83cb0d0a2a241b8836703ae073454f8263022e07ac11c80a310a6037c22080ad0ca1018654484bb097e1b0c26086c1097a1b14259878b10a208e454f827b0b36133c2da846f00c21af420e82f308e1018625d84bf0d862a243c5846f10a208c411c882d10720844153806105de2a56100877583ca1afe513853688df05fc0c08651002217c2030ca890f16214411c84bb09821b0454f827b0b36133c2da84eb0eea12fc36184bd0d8a12cc238846f083e1afc3588061152909ee54484bb09821b04259837106ce100413d8aa184c61aea54fc1290256194400785da8d7f110c54484bb06da0d7c428823110720bac16986be953b2a2425d84c10d8212f436281e90d760f243c5823910a12a2625e84c106e20d9c1e28a890716050c082825f07cd2a6e18b883e953304ac1408400952f06941978471093a16cc2e385c4952b010c2f84a9386e207640eb8038951f2a3c0f34a9183c22a3e29a84ff0155296652c80c2951b13f4545c5670a652a261e28143098212f408283e28b5314ac2de85a88b9312742e484cf0a2e052a543c2c3086d2a160f18a8386ee14ac2de857494770e4451d4a8185d2083a53ac84b007e201a26bc5bd09ad29562858a550401148626084bd078a0f820bcc2ef096e05e40d8844b037a11bc53a852094ff07141af808c94fb0e140fb4a7b8a2a05320d5c09d035606cc0ed479b870e02ea3ccc7990f36076a53cc1e90672097a28fc51f037929de05680fc8ae713542b94a75899e16d2289c5c70a2529ce2e385588adf134c2b7835694e30e140fa4a6f813e299c1b681da94db0e341c9825c94d70c245334a6982b2011a185c09f0616019a533c09f00cd137e26f85bf0a9929361bb8a4d018129960de859d0b3e148a531c2b9054529862d685c094bf0e441bf45878b7a161a52ec4c30b0e0f4232cc4c1097a12ec3a583ef0e89195e20683768ca7130425f86590ca60e9c32b4a5b8ace14fa52cca430a01132e265850a94af142c1018a5589961502529c26d147328e41bb454f8b5a153a27fc4cb09fd294626084bd14a1155e2b385568aab164c2aa4a51822a0f8a527c377149b140c2df8576949703540544a49823a0312523c2571481291615b8436948716f427b4a418992092251fca110a9d28f625f84bd057610da356c44f0d5928ee25f84bd02b610e251cc57d0aa2092a514c253049228a40f145518ace1542264c55106ee13242be4a37902603544294a35898614ac0f24a3384d6092c518c203145f28642a64a2d84a628ae12481e71453152c513c5bd0a55289625f84bb05c61172511c1670185288625f84bd02ba10e250fc25303cd28761bb8203143715dc50cc5bf0a71131e2638a178af20dda50ac74107de1cea509c2e708b928462d68578941f16fc2814a0d82e20e7c22f4a0b83ae074c06380f494130dc41b682050479) (ReplayFast.packedGroup 6 0x29bc2fa818105f6076401c85e3097a1db40d2832f012a12cc1b6835f082e166c24e85c5099a15a42d9846d08860ba43ad82cf05a21e843c3802d06ad01f625e84bb09821db40d2832f097e1dac00082ad0ea6022c03e85f505f615d20a6c09507cd01f604584bd097613043b681a5065e025425f876b09660dc41b381d7039a13dc02186b500fa13cc27a84cf09a6145c2e5814d093a028c1e381170b8d022e26084bb06e20d9c1af81d9038a022c324806d0ec60c6c27885f509ee152415c87a7105e211412f825500890ab625d84c106ce0d7c0ec81c5055a022c324806d063e1d8a156c4bb097e13043b582f3097a1db420e81a5065e0254259837106ce01f427984f5099e134c2ad85cb055a12740ee825f008a02bc12c87a68aeb02540c083e780c60f9c03e44f1897613040e2835f00fe0764045864906ce015c3ad829f063901fe25d84c100fe1a2c25e84bb09821db41b3835f020a15d203fc4bd097613043b6832f012a16ac26684f100fe0dc40ec81d7003600d42f145758dde0c7c2ba45c784c216e62628044829b107c0be814c8b5712ec2608095097e1dac27485ab0bea0bec0c0805e8b5712ec26085ab0d6a13dc0ae87e08b5712f425d84c10eda12fc3b5841f028a0dc41b387e1087602bc161859d04c516a625f84bb1419166e25f84bd148913ae2db84ea8aeb121c3b1455d870a0ee2111c097044515261b88367015e28f41c4838f04b9146e269855c8a1b0e1c1dc44f7897a12ec260876d097e1dac20e841f0ea6010c35a44d589aa146a271c57109dd001e1d5800689c320dc135884080ff069403f40df89c2037c412821b1055134626084bb09a20e9c2cd44d1898212ec2a4870a8987075c0e98a7687d71344271432b89ee130c13dc57506ed02be05784bd097e057421d41158b7e16aa059c0e30b3102be05780b307420aec153827b008a0db41af8a3b02ba04fc1f582ef02ca05c417484c510b20834416884b0fbe104c10882cf08aa16a40f240b3882e011425f84bd097612cc0eb81d31476057451083eb05de0e0c26280f510a2207c40880d50d021a0c327864d0656067c0be85c8815f09ec1b8836d015e02cc11e40af897e12f40ae85b9008a09ec08a815d057612fc25d836d06be02bc1bc83830b8e1314416883910a2085c509850c8b8f045417745b9872210e2270c0df043a1382286c35f06da0b9425d850d0e0616d641c884b05962162286c4c1097a12ec38883c90e15131626084bd09761314286876c8b3b05741f5459b875a19fa2ccc391017515664188253108d15261d48660800f001c3c44515897e12f425d876f08961d72286c3cd0d19007e25e84bb09821db41b881d903ae073401c81170bce1a3400f83cd0f49140e0b9813e898b130425d84c489c3086441b44c587920f3c34543b5898212fc1b8836d03ae074c079823f07360ee213dc2c304f5068e11c81f28343079c0b1ca8d015102ce1c18a20808b011405984bb097a1cbc260872906ce07640eb81cd022e1a240b1817983ae0dc40ec803482c717740d180810c19052650d8376815f12fc25e8438808b028c25f84bb0e5a13043948149074e0ea437b866702f21774022809902c602b405786b3097e12ec396817d097a1cbc0d084c10e520ea433383a70dee02cc0a68515099a13a41da8001002217cc235c2fb00c50ed61d2837106da090c0fb82c307fa215a0b1c0450976130439480b3097a1cbc34483cb10ae0e440b180bc808b12ec25f872d09821ca40a483a70dee0ea433381790bba02cc25e872f083e1074359871d015a1a240d180450c1905e61b881d903ae003c01c4149897605240ac86b281cb0e1c26084bf073603941dd4149897e12f40a284e1070e10e425d84bd0e5e12fc396817d0342107c0a284e1070e028c25981490a2a13342d9847108d60bdc37b841106ee02ec1da8577098a14e42818575098614ac25f84bb0e5a12f4397841f0eee0684270838709821ca41b881d903ae0eec1dc80d101de039410880391042177406080c30256078c0bc882f040208a441d44e1816612ec25e872f10a228ec237c49710a511061bb8a3f048d02ce059811587121482059c46f028a12f426083c1021a12ec25f872d0e5e1ca41b8836d06ce02cc20e871d022a14841bc838107160b142208469074e1bdc11e8a2510622a4440a4441901e2a3c4154115897a130408a83c0816711bc25e84c1078212ec25f872d0e52110405680b30cce0f841d4837d0776214a237c4bd09820f0425d84bf0e5a1cbc39486b307d6107c08a8441897a13041e0810d102614841c0838b10a620bc1d383a903c62a3405342238066088c27043eb897e12f41c4843887cf13c42e384e887871b4c243872287830fac1bd83e685df075c0e6811683470f2c00d87a4824f0f0c1bc83c081bf1e0c3c082170f1102262cf854480c312ec26086c100c21ae413f84bf0d860e9c25e86c501be1a141e584b3024e10042ce84d10ada148c2cd84cf09d6068c5448857083e1ac422085f10302025c17782f7008a017c044860281bf12ec26086c1097e1b0c03086b9074e2a2425e86c503ae0734286841f0d62037c35d83c910a2045c26084bf016602b41e14223899e13ac03140df88de12ec25f86c3097a1b14286841f0d6211042f8818109821b0403086b9074e0bdc13f8a8906e2)) (q (ReplayFast.packedGroup 6 0x7c001800f006e1efc1d383a90e221a0c11580fc806f130425f8399006308a42ae400f8006001c05784bd097612fc3b781d906e2075c020800d0062003c2f380370462042a020c0030f6e02bc3e184bd09760db41b380dd0f79003e001878f097a12ec0ec837106ce07340408619003a097c3974003800e07641b681d30082003c1188067097a12ec2fb84bb097a0dc40eb81d9000e01040078231006e179c1af81d3038a023c3258023004a1abc3a582050eba127402b807d0efe1b140018173018e1a0a007c041003e001c25e84bb097e1dbc01681d906be075c0e981c5011a0ea434180fd001e00442f385f7011e192c01180250d5e1d2c50582050559010600381f9097a12ec25f876f005a1c4413f83a705ee037c11085450b3e13b40858773008217dc0c08062808312ec25e80850d6e00b425f876f0e220e9c06f810b0ee609fc17b800703f208842a185b70ad612cc0ec835f038a010c020808f0fba1d5430c864b010e0ca41ab408581be00b425e84bb097e1dbc38883a70216007c3b980af10a6203c13f82f7000e07e411085470ae2149425981d906e20d7c0eb81c502fa051c04787dd0c96021401a81bd0256179a085c0070732082c077c37101cb0d7c13b40df897a12ec38881d906e20db40eb81d3000200dc2f3800500ce17da018c7c30f7e11a43e2401f803e12ec25e837103ae076401880370bce026400381f906da0d7c0e981c500ce023c2fb864b000a1c4406f8205083e0564083814081bf12f425d84bf0ede0bec0c080af03a607143ae805706921f8402f84e70b9a157c16b844308d214543ee86c501ca05ca00fc031097a12ec25f876f03b20db40e980670bee0bec0c0801e81bb0b141548754803f00b425d84bd06e2075c0ec8031006e179c140812b0132018c11184ef0ae2168400f83fd0f1600ce1e28092803f00b425d84bd06e2075c0ec8031006e179c140812b000e12cc3c48401003e08a40194031897612f425f876f005a00c41d4868301c60dc41af81d7038a048c13b841e81270e345284033897a12ec1b88367078e00cc1318619003a1cba018c007006208c4269408d897a12ec0ec835f038a023c3ee84cf0c9500c600384bd097612fc3b7802d03ae071438883a7003e1efc0bc801701c6207408e84c2803f130425f83990a1900361ce8a24800f00c40eb81c5097612f41b881d9001a00dc2f3835f04f2107c3a5801f000e0e142608101021602341f1864b004a13ca018c371001a0db404980310481024e25d84bd06e2075c0ec800d006e179c25f876f005a1c441d380310f7e1e2401587a2803f12ec25e837103ae076400680370bce0db411f801f0e22037c018c0e50125007e1b68371047e130425f84bd09760d9c0038127076a0e04131801f0e5d003625e84bb097e1dbc0168001001a0e9c1d487110d0604a4008800f0bee179c0c082fb050200c4111403383b20d9c0e68080806300b425d84bd097e1dbc00683a70e220ea4341800f0bce00441b8836d074a08f40ec8367039a00c40408048806312f425d81d906ce07340f4872f003a020430c400d897a12ec25f876f001a0c6c006812909a608e426284bb097a05e42f38099000213342b884e5006200cc07785a30a52144427784bf0ede0374341801108d617da077c02d097a12ec259837106ce100407783c707ce209206ec0dd017e024a266c4bb097a00342698129000212fc3b7850f012602fc075868302fe0372262c4bd097600b40ec837103ae0a0401a85e6825300b425e84bb025204ac341800f0bcd03be25e84bb06e20d7c13884cc81270dc41af81d7038a1312006c00d02f20052006c4bd09760d7c0e281d9011e192c049802d0e2209fc00084c1097e12cc269812701de00342f3812b09e200c427285710b4213cc1e38a9889e71ec425e84bb05de1a343e0810f0f1d13c625e84bb06e20d7c01284cc89a712f425d835f038a0764047864b0f7e1f74267c0831005133613c874a898b09e4091841e8987048c357441f897a12ec3a5841f0059127625f84bb072e117220fc3f10d5d0f9e12c82630e5d0c6e0bf81810d0600442fb42ad8d8a118403e414d87060e5c1bf4007805a12f425d837106da075c0e980fd04821a0c0038710815f12fc25e80af029a0e3c54341a5845607ca0a6c37106ce097a08bc38f0b3501f625e84bb0a2a1d7402c87e680ef01f430a860900ee17fa03ec07d0c6201b437440ad82ba050204ac36706be0c7a045ca65080101fe01684bf09761bcc1d4865c80fb01c4035864680f700b425d83fd07e2201c42183170e81013e25e84bb0d5e1aac2438694805b130425d836703b2073401680810c2d00b625e84bb09821db425f876b06e207640eb81d3039a071403e803914de178c2fa802d008a00743bc800500061c2c33f80af0f4e107c35a804f078213143d2404f83ae073426180ad076e148408b402d897612fc260876b03ae07140e681d300fa29bc2fa818105f60dc40ec80390bc612f43b681a5065e00b420e8753011629e43858005029900b6016837106ce09841e384bb097e13043b581d7038a07340e9807d14de17d40c082fb03b200e42f1807b097a1db4259878d152e1e9c0028003074a006c385867f0d1629e4261804e805b0dc41b3825f04c20e2c1e384bb097e13043b581d7038a07340e9807f00fa) (ReplayFast.packedGroup 6 0xd7c41983190aea0c4c3a041a3863a01840ec837106be075c0e285a90f9a09e409187b3011e09c40d180830fd90f2e264824b061e0f2c15243a7897e12ec0168749074e1c0218ec31d02510f2e1638a1c85cf1afc1004289945e092a094c36d06be0b941b8827509a60d9c1af83190976145413588470ab612ac3ac41098eea07fa049c6bf03c5018625f8061004a12ec084828908ba02fc1b6835f05ce024c0a085b30865024e1b68061097e12ec0128109051211741af82e7106620dc1bd80bf06ce075c0e98195063e1fd415183170b5e04a407a8a3b0126150a144c83700c20dec05f837106da075c0e9883d079612ac049838b01ea08f4223410986da018425f84bb004a042422e835f05ce0b1c1b8827506ce0c7c15185af051110ce1b8835f04ea01841b3831f00f60a8c27085af098d04261b8835f04ea01841b3831f02120a8c15285af058e0a2614480bf040614e429f85bf0ace153428484ef075603442d980c305af059409f410986ce0d7c18f855b02120a262ba826b0f7504261b6835f05ca0dc413a84bd097615e43a0857b0a2e130425f84bb0e821cf439d83a907de293203dc28906360b5a030c37106be0094030837f04ea0f142608367063e01ec41b87f51066168418b873b0a8a088408486a880f70d9c1af831f06e209d41b684bf0976009422e845f05ce02fc25e81d703a610cc21c8117147604ec11e80f500f6200c42084e1062e0b5a03dc07b098f111c1f684e4886712fc01284bb08be0594263843300f619642378850898f088413580c5108a10062ca850a80f70d9c1af831f098210cc32c807b07de120439d42d7897a12ec16b406180c20c761b6836706be0c7c2004061863a0f1403083cb907a20dc2d080c7895600b2030c36706be0c7418c83c506da0b942ad8061079615142bd83fd0b69018618e855b06e20d7c13a836706320f141b682e5097e12f40ca8109098e018409d8439018e0b2c2da84911099031e06382210d450c76012837e80c30d7c1b3831d06da0b941b88275098e0184110858e8b87009425f84bb06da0d7c50945c185520792219c025097e12ec22f845d02ca0b1c21945b985a6080a2d9c1d703a602c407a45af86e20db40f6823c8b5718ec01185e08b4712fc25e870d09021c1a2d0c3fd1071112e23484528757130422583ab075a0ea437d43ab898212fc3a183ab0df9167e2c985ae8b37164c2e145958a3a15fc32b458f86be0d9c18e84c10976156c50a444b898212fc225457b906e215416588488af30d9c1af831d0a2915d61378271106515a624b883a8abf094c520455d865602aa2adc55b153620022adc31506261fe22a4c4bf097600b43b383a90cf1151626084bd005a1d8424186e28a8720ec24888388253111c3fa84bf06e20d9c1af831f04ea20cc18b84e707da04a437c4529883a19ba248c40d092e0ddc2488a610af1145e244847f0e7d145625e84bb0e6e1ce42408732879712f425d83cb06361b8424086de8a2316b42c844c7898212ec423884f04d60c4c263450f882212ac249450d941e14b227bc3c9008913d654181e689e7211c42184ab0b7113c618b8a3889df200c42084ed862e092a263ca150d390f2e25e84bb07961b72249c493098e1702273c4c1097e1c143af83ad0ce5134e26984ed1079134e27384d2818f130425d80c70d3513b641a82cf0fa1139e16582d30fb5139622384c1097e0cec24186530dd60eb4363433b898212fc25e833a89a7213c16687e689a3296c1014447897e12ec01684d1088e0eac38744cf8fba00f442444cd8af60dda262ca4f0185130e0ca8142889719a433583a70cbd111e25f84bb09a21a02030c4bf09760182063c73907de1cd2030c0c700c21124223868e80c312ec25f80c700c2112c353446b8b7e163a219ca570189107e1b6835f08030bac15243e790b6213c08b883087971d5c2418758876b293c062435d8afe0dda1a4c57706ed0cee3b4867d075a1c2218dc48b090e000a16bc2890e82120c39f42ad84d620e2147c24d04910a2625e84bb0daa1b6424086d684ff12f402286d109021b3a131c3ed0d51090610b81e28447038c05c417982f208861f983f1005905e6260804f07da122c349402786e20d9c130835f063e130425e878f0f761ebc3e0831704ae042a012c36706be0c7c0ec8a7f039a02040eb8371006a12ec0e2827702f21fe43dd8025020e048c03b839f0956211a012c4c109760094013881b023a175c2ea83ed0bb1009e25d83a1073e20cc423827109561782012c4c10976088401280270c420fb4311417986ce0d7c18f817904de12ec0eb81c50f5e09ac18b87b907420e7409187c5095600b41f886aa82f30d7c1b8827706ce0d7c18f81788443068c011860100da1a720d1c4c1097618ec31c83ef0c3d05e60a3831706262004531817882fb12f424584810cb21b5c083869e82f30c5c3ca84bd06e20d9c12f87f104aa01142408718828f130425e84bb0e761cfc3a083ef09061a7408386d482530e9c39e410b8e421c7c1e5868681bf0ddc50d81fe81bb0fdc12385510b29031e34886ad0d490236032804a810f0a241998374810b0a3c01a407d88660cec2524067870a068a02bc38b03e501061ac835d04c1007e17f8353050a0dd2007c2bb0545001e52a80c2800712f425d84bf0ede00b40eb81d3000e))) (q (q (ReplayFast.packedGroup 6 0x103c42a800d10910406206837680ff211c422804f88160dda019c4c1097a0dc41b383c500660e0403f4033820200cc027885282030f1426084bd06e20d9c1c4807f84be0f82027c033105601fc0f18a27009e2154205827a80ff210412a87a2809f105c019882b1082018425e84bb06da0d9c00685a3109205e416283130e9e1d3424181070db500ce0278025097e12ec1d281010066168c083845f141601fa2d1c061001a0d9c1af83188b3b09dc540454587120dfa18dc165051f051409f407f8a8a01fa080c28f009e0f14080859c80ff01fc18d85488b3b130425e837106ce0f041f181eb04bd041e083804e8a8b130425f84bd0a8a0c6c24086ed0de20ea432d4545897a15142ce83a90cee120c32a459d897e12f43b284830dc90a3e290828f081a013c26084bf097a12ec2ce8827108e11a4386870f09061b241bb80ff151619641e0459d8a420a3c25f84bb0b3a19a4418459d851e103425f84bb06ce0d7c2ce84690e1e0c7c2d1459d86ee2a2c0f182550f5114861c5867e851f0e942ce884510b61044339835d142e09ec27f854f144e19ac30f882f07160a3c290461f898212f40f1824d0c3e197c1e0466b878a211402784c1097a0c3c337831301fe21341e083e3049a0e2c151866b105d19be18d84bd097619ba33fc0250cf30f141bf46738066204a337c6cd09021b2a335c2a703c119a623484ab0e1d199e10b80de8cc3205c2d488308cbf0434053465d89561ea232cc24d03c5195e006884d0ca700f43f044cf801a133a328c1950a1d112e205844a820b0474060407b881e0aa414e404f898212f41e2802506fe0e2c1b8836704be0f041af8105012a09dc027807a8c9f2a0c0f245cb8b960eca326c40d08d212ac131c4510b3e13320bcc8490552214a027c4c1044205e4131804e8c9712ac42a4649941e030a31dc34909a60eca2edc13f141e176a31cc0e3019518ae2a7847f142d121624284890005024e10b80928c471afc0ff4093812607fa310c38d06fd187e05180d1146e208401280cb098212f41268101078118660c4847a8c2f0cc418f422f86f60df4117820d06020ee230ac3fd07aa183626c8a168c131ed43db83748c0708441de46018596080a2ffc26b048d137626e85528bef099c0d145af854e16ba2fac159028117ce16385f1854e0a822f3c9950bc700ec49f41e784a6079a2f0c7a10f3e076a2eec8010ffa076a213c469084d141e2cf85068bb7059406145d984da091a2ebc2cb04011756143820a863b087418e45cd82b604fa2e5c211058e08322e4c3790415171e1cc820a8b8b0c3c15282c70ae9170e1538a1e8b7f08e453845bd8076261a2dbc8f9007623922dac18908f116ce12585af861e0a8a2d6c2b30545169e01d89388b4b094c2d0ca1706ee153c54581e784920c3c15182a703cd16561c2822903e50ad615a82a28a2f084428b4191832211e22c9c2b10545164615b82a08b1f00f4490458b8422082a203c287080d160e52d820086d70dac174458186020ba22bfc3fd076115f611581f48af70e64114820a8af3034c0534577829215d22b6c3990ad915d613582028ae7059c062457184220a9c538456d845208322b5c149040115a612984408acf2a0c18e4563870a0dfa2b0c0d31499156e0b280d10199151e07180b4837311a4214416184da28c412340b38166038c0b080cb019a06e40ed4543861a012a29fc03d1259008612b802b0041145e28b820a8a730b1c132820e8a6714bc26c83d68a5711a41a4811508a5149e01e89228a4b0594291c159027d147624a83fb07a1145e1328246896f095c123447184da080a0bcc30f02f111b625b8470812f12dc236402f813200ba031c09700c5017e04b805e8a2b15c42b1450b8ae2151a26ec51d09b9136e2b384da89df16dc2b044e58b26169a26cc5ad0b15134e2df8582898f16fc26c44b18b7a1692257c5bd0b010dde2be837686af15b41ab44a78ad60d5a0dec5250379129629181bc894712ac1fc407d897a01f2042c0a1010900e60508038806b028401a4081813a0202204c4c10811101e2608406880b1304202447d897e11f223dc4bf08f511e625f847888ef12fc23b44a1897612c224ec4bb095d10ce25e84a6883f12f425243a7897a128a172c4bd0941068e0de83570ae6149a094c0d50185023e1bb8a110b2101860d185a9011e20cc25f81a3004a12ec094845f02ca0184260881905ca0dec1e283b9077620e410880d10186142428585670a3a14cc2bf86571076045c412831d84a6078a172c025011e20cc1b8835f04ea018425e836706fe0e041c282e51072097441282530e3215d43dc408f834616a425f81a3004a12ec094845f02ca018424e82c7098212f4047837b07720eec10880d1000e206c13582030a6e14e42de85bf0a5615dc32b8821022e10dc40b81d9854e0792047c02500c2075c0e2837f070e0e04091835f03b20714047837104ea12ec1b381d705de0c7c013803504e2051c0be85ab0d410b961c083830ad220e20d1c36706be0c7c20f81298b8604a441e84ab06da0d7c172883509760d9c41983190626134c3ac41298b8604a2030c1a300c220642d481a30f720d7c1b88279063a20f42558575106e12fc25d837106da1d241d38469047a045c41d431d8346018440c837106be16a441e84ab04f21ee441a84bb06ce) (ReplayFast.packedGroup 6 0x5e425e837106be022413b86fe8113099c03f83fd012e1dcc016800307fe05e403081f909660bdc0f6850b011216ec0bf838f10a6041c50b854f048a12b4188835682ff00cc25e837106ce09741ca8665082e05fc23641ed806612f41b8836706be087c0ee825d01df09dc38c407f805a05e426084bd06e20d7c13b8744805b05e40308267012e00cc26084bf06e20d9c0f6825d00fe0ab41ca8127064e00b419d834b01de1c521a5c4ab0ab10cee01284c1097e12ec1b6836708ba003410282c50e861c543988253083a20ba193c37106ce00cc12e8025097e12ec1b683c9008a0c9c22e800d040a0b1438b8713083a0cea193c3c906e20d9c019825d064e0112156c37106ce00cc0f6825d04ce0e0c15683fd079201143258267055a0ff41e4837106ce00cc0f6825d008a105c01284bf0976117c0b2847f0b520ed2156c02d00fe07b40bc806104ce0ab4193c4ab08fe12042ac8326855b00b41c1837106ce00cc12e84c106be003418c82ad1056094c240871e855b0d9c1af800d0632009425d84bf08ba00b424084c1055a1cea03fc06104ce01fc006883f092e21141c1865310810ab610284e680ff099c423807f07062104063c3fd018d01fe04b880d03da209c03082670066130425f8395108a01fc09383ab151608441d483cf03c507b60f6802d071e0184156833b8956195c42d42ad892e099a0f6c38f070a11bc133417984ce0ab4137833b070a05e41fe87be82f30d2c19d838f070a0ab4137826500c2025c26084bf0f621efc3e1817903da08ac1d6877a86970cec1c282ad04de09940308267012e009426084bd00060fb433e820b03d608ac39382570f7e1e5c06d8778867700cc26084bd06e20d9c12e834b008a0cec1f6872686970dc41b382ad04de099c1b6835f081d0cee133837106ce00cc12e834b055a09bc1328061004a082c108837106ce00b41b6835f0676078c304440f84a61822156c26500c2099c04b8033004a130425e837106ce2034156800307da19f4105840f04ba209c39382590f391066413806106da0d9c15382c503ca0034545807e881f0e14115884101b61e12156c097101a09940308267098212fc1568385071e210442283fd02f207b41158785075b036c294867a855b099c019837106ce0974156834b87da13da156c097101a209c1b88367006609740308267098212fc1568845072a049c108834b079e0ea41d5c40f081620fc006884687530d7413d84ff144e02ac21181e48697130425f872503c6106454142ad805a209c1b88367006609741328267098212fc1c18841055a0f3c3318725075a078c19dca8b05e711fc1bb42ad805a209c04b880d00c211fc01284bf097a09ec2ae8a27028a10ec153858b03c9099e1338060811f128c208808e84cf00cc156885904ce210c25d836d06ce0d7c255800305e60cec1a583190a9221441c28383058a215c20e874e869700cc156885910860cec2878195082209ec51384c1097e0a8415381430282059421a88570c9a0ae4428882d024e08440f2433b80660c3c18982a510950bce01982ad10860bcc18b880685e700cc42c8411099a167c25582c708aa0594261850e84cf00cc04b881104ce0e14428865f006612fc25d8681088e036c115878a84cf00cc04b8811004a12fc25d8267070621441568859082213342cf84ab08a21a040b280d5019a207a156c0330cb5099e0198097105a130425f839510ae049c10886550066210c13d8a2704ea078a04bc03307260e441c38097105a215c42882670caa0ab415382a9109600341508859058e13342cf852508950ab61c98391012e00cc1c3826710ae1954156827b00660e4c51a882c855b0e4c04b838704ce0dc41af82110cd109d612a87a484cf00cc428884306e20db41af8275047a0ab41d54097870e0e441c9809710820ff41338841108a209c26084bf097a0dc41b683670ed20cec234823d108e003441f82c505521d42133c391092e211204bc37106ce29b41c38393012e20ac129804505e6099c325432789920912179c37106ce29b41c3839110a612fc25e835f04ea138438c82470e2e154420c837684cf0e1c267409787220e4c26084bf097a0d9c1af83fd012e094c417806104ce1da42348559001a20a418c83130ec1099e12983930722125c417409787fa00b41b8836714da0e1c1c88393004a130425f84bb09660db41d487250cc605fc1d686f5047a1a243bb868b0e360bcc19384ab10b6025c22e85bb14121c541a582670add1a2e417836d06ce0a9c16281e1001a2a2c42d844506ed1a2626084bf0e4a0db41b384690d12106420e82c504f6003451381e110611a2626084bf0e4a107438d43a9898212fc25e87270cca0ea43954653892e194c1c884bf004a12ec22f8165082a16a41ae84cb007a1f3409487ca876b0ed440e838310410ed61f783b48d0f00b41e4800288df0ff42374685949e2922341c0d3000d18c624086308cab00cc205840f0ca919fe137844083fb0b1c0fe467785720a82295c40b0a5519ce08e8a4c8cbf12ac32f466f842219ae030837106be19a613b81788cbf216432dc00d14e91966019841508221956425800d10b1187e258827a8b470b0c0fa45218faa00ec3fc40e5871619e2019c06106e2039401943e181aa0302019c033042205e6012820a8067148401941078816)) (q (ReplayFast.packedGroup 6 0x8c40483610386127405083730f5a0cec13b84ab03aa16aa19dc7ad03aa008c047880883ab09bc3fb41d1823a048e137808e8047070c01181d50676048a011c79303a2072c0ea81c30fee1eb41a5826f00460c4c2ee82a505460b1c17187f302c2095415c87ee8047028404d86370bbe008c34e43ad85c60a9219fc4ab08a9098615b82a2806700cc130833f06c2072c1b481c308660ed425083ad0e42122c39743b586c2070c36884a1075b0f0c24084830d9d0eae1c1847307710ea61c18473077509861b4837304c10dd625082f985f2121c241864685f318c4316400589c60be4002437186c2070c22b849c86db0d840e1845909390016002806280e701cc2fe403386c2070c250803286cf129c27782d486cb18440358642865f01ac197864486bf026c04e809f0bda01ac2f440338136027403b8369039610cc1ab8033013618b404e80690c090d5e04d809d0916120c01b40338136027424080330c5d0d2e1b0837304ed0cfe3fb879304ae201219dc17102850cae0cc8140864f085c2b54319831e10c423e402984de04740144285841a0a14107415582aa0502188c22b0419058e0d980bd02c6166217bc26b0aea28bc27642f3873208a41c283bc85df043c05342dd842203441df42c588e610e2156c60d07ad09fe1c18473077d09d608680aa8307062c0c180cc84cf05643cd425d8462082a125c1a7028508f613e8325094d08de18282fd041908861d08321063e0d3c16f820e843f119422f82dd08f907b61ac836504ed01f60d7807c83af075c2ea8408821704c408581d7016507ae180847682070a1c20240b786f6040c05b41e1866a10ca05cc0cb06f202e2038c34d00e1076e12a81e283af0a3420441d3867201820e6c28304ed071622f8465060211f20d5c21903c506a61d080ce80e30bfc038417d84de092a0bcc33304bd058e0c281328053092c26f8028826704cc0d48044828f027404f8a68822f0f8c1f281af02230cfc20f410b850e04c420440c783fe296c2c240b38742082a058c38b057207dc0fa82a1054608dc1a68070815f116c2da4095860211ea044c5130221021e19983390545000e00180b280e3000c043401f8006007a036c003035501860018374808b000c0ed4039861e124201bc0b10c8900ce0368606805b058c0f240258c1618d403586ce802317e430e80710c35003626981150766156c229400380c21484019837106ce000c01b825d00221964012804509562164006884b004f0c4c520402580c2000c01b80270a4100460308003006e1484013803906e20d9c0198061000600dc12e8089095600442608025097e0ee410883bb01a214841af8095005a0c6400688311046078c296852f141e153c06082210489025601c837106ce00cc0308003006e097404484c1097a075c0e284810e4e0fbc091869880730dc41b3803300c2000c01b825d011212ac01c40898d0e011201cc03900060dc41b3803300c200dc12e8095005a16a42ac402d8982011401680890e3e03fc1f786968073018400180370022130401284bf077208442908313090a00e40068567105100e62428061000600dc00884c1004a12fc1dc82110ab22a14418400380c2042c00680330006216408b80110a4212fc25d837106ce075c2558261015e1e940228857004e11a40d280390f16179401587c080070184085800d022e00cc008866f0526148426084bf097a0dc41b38003018e0f9c42d81dd04a610dc12e8045054e078454583fd05e61c9a063c0c7022d000e24b8003081a0184085800d022e14841fe8a1709b20f4412b865c822f0184085800d0066214442a811710a6125c2558002822f0184085800d10aa00cc428852106e20d9c08b825d1056094c255804482170d9c1af83190a4200cc1b8826102f2051c20a852100660dc41b3826100c200440128a41021605f4013417f84ca28e2085ca1702160dda0bec2a703ed051e01984bd03ae074c0e681c51096178412b814682f300cc1b8836704c2148426084bd03ae074c0e681c50626212442585e104ae011424083fd0e4d051e12480450c561c82085c54f0aae092c29c829c820f283c52440e388220dda058c6e700d6184a044c4bd008a1c84241827e805b130425e810a804f075c0e981cd038a009c12b879904a6009e019827510590046013802d06da19ac1db83710726090c07181c5002208f4058839106ce074c02582c5001a140a013c66b005a074c0eb83b701fa041c019837106ce0d7c030822b072a02240578179001a09dc18f802702fe09bc0be814682ff00cc27941798cd6074c01681d7076e03d42d48061004a0dc41b6835f0b3903be521840d04f5025e19580a8811300cc177407f84aa1102016c4c1097e099c03f83fd011200b4093884104ae1e8a016c26700fe02241e6802d00060ff4030809701de095c3d18253070a0e0c118880b105e1e04206825306ba13fc2bc84ab0cc103be108826700fe02241e6802d07fa05e40308097097e12f44068841070a0e0c4138845075610641bb835d151613fc0f280ab0552108441f8747040a0a82044c07f04ce0ff403084c1097e022442083850706049c41388450422078c1d58a82811300b40bc84bd06e20d7c04480ef020f00cc1b8836703d60972044c02d02f212fc25e837106be022413b87468113130425f8127005a) (q (ReplayFast.packedGroup 6 0x4ec02340538076004a028c0130136027c029862700a217ba029c0130136027c02d80530bd500ae1538a2a80271e443d580130f9e1294015401380260774050809b013a0dcc1b487d304be095403485ce828f0e0433c4013813a027c0248013057200ae3eb803f0f8d004e3e9832d054e00ac3be81450142027c3e78255028e06840688012828f051c3e440698ba201a43e344b1807a00ec3fe44ad873a10aa253c0d30151129604e809f0572012224ec39b0ac5122e06980c0890f08a4538448580761fda241c26d03fd12063f7803b0f9d10f613882028583057409f42bd857a0b04030443389560fd20a7c14f027d0e9e1c283be85d30d4c1744365860e150a19ec2c3071e10f2125c17104960c82064c39f019109761cf8171025d025623d809504b904be066812f019d0c261d381e10b5a10ca181c30306120a82180c30106c90c5614889b3062a27c2148c313062e26d20b6c1b302e500d6148803481ef056c07b415182da054409f408187060aec15182a1081e0d3422382ea808f011c025833d010111fe1cc837e88e30cc41a8806088df11bc18a831713d911be4d48313134d11b6236898b06262622236c317062a278a22bc45713360c5c4f34457862a0c4c4cc445582e20e7c2324451931e125c4c843418956264a05cc0e1017104e61a08080806b04e401a40b98226047c05c40f781ee0502038c07103e9111e2a1843c83ef0954124407183ee01c4151444186a609da0e9c1f503e60bf40e9442f84321a0a203c383080d000e1c88002876b0ef41da42c587060b12118c383085d087e1cc821e806f08c41c1839b006e0e04118c39b00d6087c11880eb06a616041df4435873603ac066442d94ce0d8c0404407872e01ac118840681eb10b450c8a0f03fe03d40604431842e0354003442f88e610da09ac4ab091903d60688602802b006400a813501e910b61fd83f6820f041c296442b878a1512213c6190879107e12c81e286b30d64053441d86aa12821b8c14506e1101e239808b077e04dc2034419899a167c017440f88e610f2204c5150a311016239845c87ff0c5c12443ed882227fa1f5c43f086e063c04a4223882225d2096c411139d000e1118639025a000a0ecc21103b10f9e12983df951615441eec51703c50f6e1378a3887b309bc06e4037806e087a1eac18908f90a26136828908e10f461ea838707a10f564c6838313210f461c889d2879f0f3c1c4838112f10f3e4bb838312f90f364b3838112d10f0e4e1838113810ef61c8838f13090eee1c7838911810ede1db83810706275a1dbc9d3071227421dac991072626ba1bac37504f50216009808500310bee25882fa8757222c1c58894875309641204375944e09020d5c21903550dc624a835e8357188c0d5436f843207fa1acc35907a90db61a7861682630b1c037403780d603ac06580cd006e04c21b2c18f08f903260b880c886bf02ac1eb835989b213ea1abc27b0962125c21541a9836606a21a5c379069506a60da81a886970b6411b82a0868f06b420f433f8076240219dc31714810cbe1358108865b027c04e8046826308140988205080e049a098c131024d0ca619a82e4864712a4247432182e204fa18cc8f70076238a185c21903c90bee233842885f3094c122428181aa059c0618507089509f610b820084f3079435f85d684e7086454a425d860e0a82121c33100c108f61ae81650996030a10fc231041907a601f803d11bd075628681e4838713341ae84f509ca13fc21583cf015506f612984f48373085c32741a3862628b2016c21901a600b20cec8e7007623ea0cbc03b1205060601d88ea82c7299c1858303041104ae0238a6b009904960b6813e801b102c00640f9873a087a04cc099047903de1c88162815f102c2134091881606e2045c397075502261cb83a880f30e3c2d1407781f2073c07b4075836e0042039c307063101be1d0820e80d70e6412e40638742083201bc301015d00ce0c1813e805f104419f402586460d64190402385a6080200ec335083d00461a884a0800b008c0028079000a008c0378010803729cc27440118046001404d809d00ea17ea002c09d000a1814011809b00e50016011834b0022006c0cb80048037028404d8023069601ac2e98033097212d419d864507b218d400e877080230d840e184a10142026c011834b00d6174c095833b00660274092801107b60be401b40058136008c1a5806b06be02740e58369000a0bc417a82fb0c7e18f40ea837100ee0d5c216841e800b026c011834b00d60d7c04e800502ee06040bd862903aa18941b6807706ae072c1b4842f083d0016050809b00460d2c03585d3033a0d7c01983c706de024404e83730a3e06f427180050c66022400d802f03460cbc1968329004a018c31e83d9000207a419d8243074a022a017c023069601ac04d86330136008c1a5806b06c202741b981c304e618dc13c82050c7e0d1c2508076803702441a5819d0a3e022425283eb0142026c011806b0ba600cc1b0809d038600bc00d801d002200941ef8375006d0226050809b00460d2c03585d3033a00cc1e3809d04fa0a04012833b07ba004400d80888697008c04d80690c59022e095828101150cee04d809d0c1e01ac32041d58046075437240378046026c04e803683ab026c04e8364801b11a400640238136) (ReplayFast.packedGroup 6 0xb4c011853d0b3e1084229404f91ae00f444b4019853e0eec273804f0312236c46688dd042e225c169836d05ce2a5427e8585049a0a9c15082a3069a0bac18182ff068e034406d801908b50d1e05480a70762051408683fb02820d1c1e0404f853e013c225c899007622b2027c4df07020eec2258893111a085c1b6804e889700ec450803b09be0e041dd80c105a6229c10b836d0b62112c210c16506550eee14f80c107760eac25d838b118a22ec1c088bf05a60cac0b2852a86d30154005429f84ba030214ac29f00ea1152060c3f107b2030414a836911951006463803d11190da609483890802233214ac3d9018204a42848a5b15160a541b4829507b20304094850914b6028c1dd8421071613d44454421882e0e941ca82b905420b1c10188d104da220214ac3d901820a541d9c3b3117a0e2c46a43b3807a0eaa14ac1290a0212bc52185091516132c06a84e7042e10c405481e50766108446b829506b9030606083d987b2137a1c3c3870a810f661c0889307020f621b9c03d11250306060837311650fc644e803b11110dce45b838911720e2c4588217113a00fc45a80ef881a0dca060c16501aa13dc27380ef018213e414780a881df233409f814501de02a2060ca0f0182134c50c821703fe0fc41d844f7875613dc1c584ba89ef0eac27ac03b113d13ce455803b112d13be27388da89d30fe40f244e78712137a271c2a307120e0c0a081e10129138606a838707f215041b444df915200ec44a44bb807622a2231c03d11290eee1dd88db0716230a22dc85d0712217a21fca1f04a614ca21dc2a5072e004209cc15d027110e61698418880b0b1c20c43d98076229a1e7c2e300a50ede469838111a90e1e26584ff07ed06261db803b079d0256150813f0876062422d8094866314d40f3432b86f2069a0c5c185031604fa183c19b02a20112182c379019d098e234840b04c500ce0978033016108361d08488813b0e84105809d041906ee13585b882a7043c0a9415782ae0caa045c253143e078c153821101150046239840508c606ec008428d887210fc183861884cf11a42e5844a848704741ec40cf864205c4067423f81a6120204dc305013501061998041063d01be198823700dd01860308140817b0e1c0ac85f504ce04fc12180bc811311cc1c1839701120efc146823e82bf057c046444781b602a215fc2bf088d006e17a801a81c306140704489845612ea07dc1bf01f504e6161813885fb0bc417e433d82ba0cf20aac19902a9103e1c1840e8487061412141e1835a07821a3c335068d10662088418835f11cc1c18437035e103a1aac46306aa117a116c30505c608b4202809b0549042e08580ca811708c428e808a890f0e74171820888c3160c0714073827e0a94150846108ca0e5c0394363869a0bac1b1831e826b104409a415384ae1852076c27b07fa297205ac0ed016904960a9812487f314d427f852d141e0fde06183b9863602a2065c3a1019505ee1cc8229070a0ee41838486820b09c4082811d0a0a14441fb412d89120fe202fc38f025900860878020803705ec155801b00bd0d661ac854c898313042fa44d981aa1202230c14300ea1182079c47306f60df404583bf026e03ca20ec41504f5069e09f80cf819e050a0c1c46308be06dc20e40cf825e033c0c181a689a30e140d044cf854a0a8c16f82b100b50246205861f0121130e1c984c182b20186030813e897f0ddc13884d086d3085c1b4827c85d30834174820a896b0e1425a409f8516027a25ec38f056e07d225dc311013a082a15ec24d04ca0af2036c14f02b2050409f812b017201b223bc15d06410d961a6831e83830d9423b40e182e6038402240fb838205bc07d44b9882a1044503434f807625420a7c16b029d09760a88321073e05c412e8143034e033a19cc39d050b0b8c107c2a50542083c142834f066208dc02d42fd82ee016402f413b870a087c2df81a500d60bf419c83530276016a05dc22907320b8c1064061836602f405d818500c110161cb8404896b15b42bd8229013b0d4c04e4139871e10fc0a0804d035a04e2259c40b08d218ea258c26f04aa091a252c3a101990a0e1358092813b07cc0fa82830139018e03182110015121612c84f489032964054435f84b2043c1af447184aa16821d4c2a505420c3c1538a2c86e70ddc1b6ca5b151608041b4c2c70be20792015c2a1061e00aa1b0c26b04a6024a06fc26b01bd0d6650c857480a7014c152434b92da0cb6171895885cf085c1738240861b085c17383a8857b069411585c8848706cc0304005800a1732119c2bb0541064e0c9830d14cd06d617082a4834f069c0da8044804f105401341fd882a0c4c51c41d3821e095c1fe83588397104c0a485d6835300fc43041a1857201c2037c3a100de0a141a7805a82770a0c11981f282670a841b682a4825b0adc03840f7882a04b2038c071054102c60a1813f0352069c02240a183fa0a82002c00501ed01c60028070813f00140e9409d800a0af204dc00508e1000e002800280d300140584061800a04ca00fc005003d016e0028060808b00140224053800a0de4107834f050a0a841a58242802709ac2764005802612941b4837304be0012028c2bb02ba10fa009c4b10025001602987930902004c0028255090900161b08369063e00140e5809f00a2))))) (q (q (q (ReplayFast.packedGroup 6 0xb44e080d50572064c4d3402d937e001c15081ad018201844e2802d028a05040ca8007137e0a941878491072e0e941e18679138500b64df8007054203041cb8061138a00b415382a500ea084411d809b03ca1174298846709ca1034214407580c2271420689bf000e0304039816513120a8415280e1133201844e2848101a20e5c1d282a703860f0c1bf83bf08b20bea039c2a5028601d40394061937e030400382a1054a03844cc82a71312000c4d98591134e10ec030402d937e030400382a1054a03844c4802d10d503860b88295028500b64df800705420a9c00189b3133206b4069830b005a14b40a285da8183038400389bf054203040d6c2b9134d03064e389bf000e0a841538003136603044e08217035903064e381f510d6000c4d9843502ca03020fac1f5134e26fc003867683eb000c4d989bf000e0a841538219035b2a54169892881c303844cc416d827e05b40a040e1938e0a3400189b3018310e449440619382035410b84e8800f001c12e81f5138203044e282c700c214ac4e340c181820ca44d340c1858e07d44e080031366085c4df8a95054e083a030c165137e001c03089a706560682030c061138a0b1c1594061800e0184195825d000626cc4e08217137e271c07082a701820792070c2a3035a0faa030c9bf000e0b1c00189b3073610d4435821900c2271c1708473036d018600184611365001e0fa89c1058e26fc003898900c2269c034c3930341018600189b302b201841c689c3061a228a003c9bf058e26640fa89c101c2000c4d980d5086204a400389a70a02086c521886b00d2270c17788a281c3059409f8159000626cc163899903ea27040b289bf027e09f44d380e1137e0a044e382e103ea05944cc813f058e270400189b304fa269c1948301036d00e60ca803885030b1c0fa89c102ca266400189b3027e09f44d389890652271414089288653017c4df427d828a09f429b8a43149605644c442dd9432283c10082dd018507d616381f5138a0ace2068003136612fc47e428d82ce24a2101c20307e60312118c2b30476016a07dc2e1057603ea0dbc143036e117a07dc23101f60a8a107c363054507d64df800301030574040415b82ca0b02001c9bf041e000c03740e186f2068205bc2e305be0b641c782b706f607d402d4003841e0eac14689bf05c6271c16383a11382069c0b283bd0742053c52f815b0006038405b80ca841f0eac4df8329041e0de42604329875626fc1718329138d0eae1d583b5073a0eca1dac9bf041e0b8c1d943ab93120a344e083ab07420ed21d5c9bf13120eac1db43bd8a5627121ddc1a702ca101403743b7851a27041dac99907630354173428d937e0a341d88998876710444e343b187320eae0d3806f06e6059420289c6851b0a3405e8988851b26fc14689c705c6087c150886b01a60aec4e28395881a0b9a1c8c0d305cd0a36208892902ce0b9c069886b080a087a0d6c34d01f70cd418f40e182b60e442e6828d01f603840d681408653110c121c1590bea04fc0d98173038e061c02340ef870611fa06ec217012626442068377151603742e0898a81bb085c04980ef1321024e4c48395082e0f441c4898f077a094c06e8093130d03761ca8389131e105c1e883fd077a094c19488f50486091c06e89830a9a046412e80cb09a611ac4c980d107ea11141d7439584de23d2194c32911e90df613785688653226c1de83770aa212c44c4402b84a600aa020c985058e01c41da838b0546040452d8201042201040f842e58342261211bc58f1315089615282950541075601189208327030c10b81d48097064c025420784d601fa102c2e50652164a0f7c45d07aa11920dbc1b70941007e1c782b70b22007c0f74049857219dc0f8822b06fa0ae416f81f1044a081410384cf00b60cdc0244227844e06940f88379046d0df6157822703e10dee1c783eb066a098212dc3fd086507d611281f4846b08a425e405784b608d402b4359849a009a198c3590bfd010e2a9833080570b8c01583ac802b08ac2be8043002901be1d082a100de0a921b9c39f075a0b8c03782a086e30b341444163807a2492024c04d02c601221b6c03b12a5063601d897482c706340b14347881e0dc4118430584a60f5a17dc37d08ba0bec13d4303881612e2089c0d508220b9a05ac11301690bde15d84e2823f035426240ff823e028e0cc804480db0b4c17b404f80da0de431c81590bea03fc2a340198032013c443409780320de41bd8621110e00641bc837b0c42013e01d889a8033006402780a3012e0f3c44840978032013c05183cf012d0bae27f84cb05d50bfe2968535141e13fc175c0d5077204a2027c04f014700f401f8884809f013c448809780762292027c3d90032013c051844b06f2025c06a82eb02ca00cc1f842eb858e0e24175409787b2013c051844b058e0e2404b82eb8a5613ca04bc019009e0e241bc81650066059409f814505d6102c04b42eb912e059c45c408d811a05b2173c27b06ba290c26583f6853f10441ae427982ca1062060ca8b01c5028e0298018809f22a41ec83a5014613bc20b839503ba00ec1d540198032013c1db846307020dca027c04f0032030413c830511b109e601e83051131013e00c840100320ecc00c80c109ce085c0278279053e224213cc2a904f10a7e2058469042e) (ReplayFast.packedGroup 6 0xb740b281b6848b08e423980b7141e004417081b702ca292447d4241851e10344eb80fb81f6004210fc47111510386171821f00e60a840998165054e121c108822d03ca14b45458a0f0186034c080887281bb263c01589870006094c140840d132203840084097800e110c0018147012e262c3fd87ff139203744da8245085607aa0c4ca43149503d606a80f481bb27242568240812f001c33c828501ba19e421583c70312025c00140dd930e03744c6424581aa0dd40dc8327098a199c127825100ba0bb41348366831308e4270840d031109060f583b0822f051413a8116847310344dd401180220a920f5c40d13990706206868482bf085c06f413d84f6290c29f80d514960c6c2624135807a24c207ac21704d60e1c0ff40cb8506261a015c02b000502de2968589011502be1298347054e10fc5478495028a0b12012c46b01e9001e01280af01ae001a057c52713350096012800701ae02da012c135015e000c09e802501960a7c2658a230262249a065c0d50a7d0096057813d0006001c09a8293004a032c0af829f062613fc0e081d5845607520e0c07710e621bc23480d5015219d40a281c0819702bc09e8007026a057c000807701a60a4c012841300060a7c18980cb09fe05940f580a882bf0e3c161804b067a057415f815f08f506b61c78489009504f609a8413015e001c00181ad027a0c4c2668555047608e4434423b86b2019a11cc413059611842b8829c827b104c069829f019613fc054814502ca104c2668555062604f40ca8493089e0a741538027049a29f20d6c13b02f6064601e886082f7104c1c8407980f208e40254135815e001c09a833101af012415c80d714c5012602482b914c6021c15082df063d04d60018411026a13441944135882204ec268886d01a608ea057c58f015d00c6179803102f60642057c007131604d44c6841102fe264423484cd09ca039422880af084a0514153813f05420594120417f856e1644130837b06c904d64c584d1000d02de0d689ce80c30c3c1638a3280a702dc2c840078006014c4d88985132a01840bf89b1083a290c003886703ea04c44d240078822001a030c053136226542088003130a26a403089a5026a26ac06a829f098a13fc1dc4135826a26a2105c1bb124904d64d88411069228640a389ad0b8a10441bb8551099a166c1a4846b095609ac09a83f507920912030c06102ff26ac06a829f0996288c4924061924a059c030830f080a0a92030c92502ce104400180cb10ce05fc03540538006014c03081de83ef0c4c2af41df86260a4c07b83770aa207dc45641cb872221d2030c0530a4e014c0308003012b0c4c14980f7012a0ddc2a881f711410256266855506260b2c0e5829d03be009a030c09500a60a4c07b800304160c4c20e8a2707220a340ea82110b82193c0f182a704a601844eb420b86260ddc2a881f7083a289c0ea82110b8210ac45541d583aa082a0f5c145027a06542498449089e19d40f58670851b157c43841f580d6075613281fc800f001c06540958b1e014e0298993012a273a08dc147029a276204ac0031346046c4ea80d503aa2764173840d13b60b040b2812909b214240a28a8b0282287c0cc82a706120252021c2eb0085075633c838905ce06fe20689da8237046c4d1411f860a043c456411b8006051c4ec85a5081a276c16081650086132c524890680a7000c029899b08220246238889c80a7000c048816500a6262c07b82fb023e2722049c5d911fd014e001805301260a540b28411069209ec1bb8a0f144e15440f381be812f0f1c23880970cf1024e208800300a6024c0a3800301db11c445481bd054e036615180d786c60a82049c165028e0ddc2a880cb000611c4049806b04ca22a40de85af05f1024e159800280a710441a48a1903ea26340298987042e0752029c29f099605942088349022a11ac3f587e900a619e4490898f0ae6288c129834101b2035c1fe80ed005e046c1fa849909360b2416885f680a7024c029824113210a061bb855104f6289c0a3828081230a34048898b0663272406a820f853e132c107409180060244208835d09fe04fc0a284711496229a14ac29500050cae094886e852b19e420883c708e2025a048c98d082209ec1bb8a270aa202441408002812304fc0a28679012626440e1852b0be60242146c003051a0a5407b82fb85f60ca64da834914320c360dd892a86030ddc1f389ca85f724ac0b380cb10da01ac132807f11490ace1bb855104f6289c0f38870852b10440a3828f86ee154413d8a27000611c40f388a8851b09f44c5428183ce263a13ec00303eb051c0fa898e84830b1c295423b8692283c107ca23125507d620885a48387059c49041bf825227420d6c03d1265064e01e8926830b00f4497414d84a617fc198854b058e289c2e182a082630b2c2098576823303541fc824081c30b1c19840cb81a61312060c0cb094a04640b2808f08320994098409b898617d2046c0d306ba131427f8165051e111a03ac39708e6053407983a7037e06141aa84a108bd012e19e815d0586012a030c15d058202340564039828a0a9c2074003800600f4494402d8186001e18d84a6800b0d4430b4003800626fc00289c5000e0a942fa84c1071a00e44e14003818226240038003136626fc15082a5054e03844cc807302ca)) (q (ReplayFast.packedGroup 6 0x2b402581e080a70e641cb89bd0822285c47d851104de0474251404b80a2003c119849f06c900ce52d81bb124500ae00780610465008e11d817b10d100364c9898b0262261a003c007019e003200cc00700460036006800300ee00644de8933139e241c1898370803303dc043808c801b00ac00c800d01ee10440bf81be801b001c00c8077001a08ac18880b305d20d4c0e68226801b001c00c8077000608dc03d800300960034029853f026a0d2401984d3022a059413380930a55014e4e489cb02a62292006c04b0716014c29f8349013a084409a84b3001a024e06d82cf10c1014e1c58053139901ee4e7807580ea241a03bc0d7003100ae00c802b00f603dc03b8411037d01ee00c802b000601ec0468087120e24cc4e782cd097d021e1a48a1904d6021c2ba408d832626d2043c5b9059624aa03dc4d1003101e623c85b5031e04fa015c57b0ada0d4c03c827700560daa03cc0310ada15ec143844080ef0adc06c4053834212d404e886d1392084406d84b2805708d40294019803200ac0b1407586260f6a015c0190056000a038c26f03f900ae01e802704aa221200cc01904ba001a011c1710496050c070819b08ea011407f80e701910066001802b0032273c07b89c906ee296c4d48071136a085c011407186ee26a41ef82551149008e011892a803300ac00c89b113aa01c44de8217137a000c06c82a7065d01c64d88007000601d4206807113b501d623888ac803300ac001801908220ddc52d8063000e26ac03781a7058e05942958071135d006600c802b00ee000c06c82a700aa10440de81b9137101c601b80708033001c001801908220ddc52d83bb00c7082c4d2401980060f1c208867908e2006202ac41108e2229a01bc15d05ed00ae001802b006e273c07b8328806f00ac00180371362269420883491432082a01bc02b000600dc08d89bc806f000c0a3841101d900ae003802b139e24ac01b886d00ea059403c80d101c6106426d82c700aa018a03cc0c1139d01d6066812f01d202c2015c007005601dc4d8814713b2000c1f3858d00ea276c24b811e80ef0eec0034075870601c60078051066a088202dca5b061900ae015898480af038c2a884b11135010e0d382c704f100ae4c5827d1325001e0028527005600144cd80431342103400389971336000c531830f14a623da003c005000e00ac4cd84d100e9010e02f802b800a001c0158527132a000c4cd80431342103402b8997042e0d2450c848311ed015e142899a808726540018285132e10ac1b0899e80570014293802a808309ac0fe402b800a26744ca80071336051c4cf802b132e0534001401584d60f2a008c1ff021214ec153854f0b65001600280430022001c00a804101ca14fc02d858e808304e400840158022005400281d500050056003800500860044001858f002a012c20a8349141e0104195831302ca05440a1807b0389010620a808c802b012c0494005808600440038041000a01e400a89c9139a03540f580e5099a13144e5859b02ca125c0a88143038a065419140158086001c008801500ee015c02dc0d500b60ff40388239020a10344824071869213142698165075e119c070405b93ae240c206867280af0e2c02b807105620abc02d82e1036a0d440f7407793a626dc206834914320ae453182a1058e0b84100831f0422021c0f8401580060044021807701260394102809701aa0ff400a886910e609ac24b866d020619f200ac0d5011a08e410d8014812f275c438840d0119024e4e9886f011710341c840798006017c4e480e5139603540e988a4802b09ac063857e800b001c0088043008206b400289c9139a03540f58a17098a29840b281510286023409f80f9032a21b400a84a90716123c24b89ca800b0b8c00283ac8083262c03a898703ba0ae402082a080eb0b8c1d68053000b0a8400282af03dd010e0218011082a163c001839104760642021c0070022010c001807500f213444da81eb06ee154407289cb04d612dc4524075827608a405d886d00ea07ac1c8404389a2262a008c0430022163c20a813c80f706542548492808700440b18011000e163c001809701160c4c20a807b01260aa40d180431371022e20e8a270b0e022c0c2409780060e041e2847f012e0c4c20a8193008604d204bc381078a11fc239841503260ddc1738a5b01a20efc108864f052e0802049c41503ee275a03dc415072207d40c8404386ee2a2c2ab85c1147207ec03d40118086001c4c280111356035400182e7081a26bc21589ad01aa074c44f40119352051c4d680030126269404b840d135e11cc00882c705c215d40db854102ca132c52488f8812f000c50b854f04d612dc44f409385c601cc150813302ca121c47c822d038226ba021c003012e024c021898b1392272c12980af023226d2057c25305d60bfc2a983dc8087024c04b8007015e032c1428003029a010c4db40cb93a203540018285043e26e4206821713ae0fe40f282a705420b1c0ad8430815f000c4c78253131a0a1406540938006025c00380dd131609144da89cb012607ac057810f1149024e12983770aa2024a122c9cb060207ac23980b7141e101c43680d3018609060b280e18306050a06ec097000e03740708003051e0904122824f081a094c1d482c702c22412127c473070602dc00882c705c2) (ReplayFast.packedGroup 6 0xec00640418082278c49c890900da2774014800c80db24e44f1825d001a01b44f24041807a0102047c397004901060208936810b104416984be810705241b7407f88e6060a039c2710c0100de01e8936800700dc001406f807e0032035c18b0109015601d8944809324dc0498942808b053c0224019882213c2002c005017e006419c8242800b01540028049067227a202ac4430032090c024c0190742053c0d3804582de0112021c03b0005006602480050022006401bc03b126d00660088005006e010c00c8339122d0066008834f00320e740484019802207e401d896d069600644a14043800a021c01b8005082200ec4a1811d05ce0e4404780d510c609940358966806f00140fc806f006e00ec1a5403780de0e84021402981060c5c014402f8822103448f4005867200bc05f824300090066039813302ca041c06c40058672001400c801f91c200ec0194019800a006400f8055081a00dc48f4055805e0ec448e401f8032001405e802f022623b200cc00f003e001400c891f1222103423888828033007c002801900aa239200cc3990076006202ac41108e221ea002c00f000901460b380ce800b015400280bd127a00bc028898080ab0744017405192f603541ca4005803e00bc002805100fe26042068055113101fe1cc841106ee2a2c2a881e7028e01fa028c11d00a10016002802e819f10443424005873202fc01d8004811b1044067407f92fe25f420584711129007e00f856c805f01fc0178373006e023205ec03b002102e613785530b2e04b40be408d80fe0e840d3816b02de0234022c0b902aa0112046c07f0742069c0b2806f058e0dcc01780110076023420c8981062e02f2067c40d1301028601d894a80ff0ce403f80d70bcd01fe017807f019e00de15d823305b200da03fc27b144e285c2a781e703ba01fc260838d014200ec4cf407f802200ec03f88e2806f00dc160815d084d036615081d90411033e206841113d5027612a809c817b10341ed402f817a00ba066c25507fd00be1d2802e801f00dc00740cb83320c1a063c41503d502ee09080fe8167105411140b1872e051a057c4430605007e05d8399003d027e1148385013e165203fc26f00fe2222028c12312ad00be01780b1015e0142058c3a1034e05940378373058e014401d841912f500be268802e80630c5c20883da805f0ce4017839900a20c5c2f18031121a10440a3855f121500c618b817d0aa200ec071894c805f0dcc01880510732069c0b2806f058e0dcc01d80b1016609940f6822105460a9c276854d0a96154408a8a27005e287c07180c6805f00bc4ab40b180de0b1c1cc81a702ca00ec1b98211062e02c45148419018f051c4bf40b18832255a057c03b128d00c61d080308143238c49f837d129100c62b6801f8af60b7c0f681cd04ee0a1c00f8030813b0f7c1bb409781a600b204ac03b12bd024e1c88862812300ec4b6408d91da23cc29588f0810f00ec474407b84a6058416383a880ef00ec4ae407580762562031c39704fd0096138811d0049016e01d896480af04742b04055899212c201ac03f0b4d00b627e85090059005e00b8035024d014e01d8864801b003402a80410005009e1358a38801b01540c9800300aa001c0068053082600441d0845707b623da006c05500060044006800700ae009c1ce8291082a0f6c47d402781ee01d405f83a306f2009c07b805b032a0c4c287405b81aa08f40a1402781ee0e4443788a7004e093412a81a51355015e008800d000e11b402b898d095619440a180ad02ca098c4c8405580060044006800713160154031899b073e273c02d80e280c727241bc80f51352018c09c81ea80c703d44d4837701be154410881f3049a17fa02ac011136a262c00689c9000e015406a839d041e273a029c053137a0e844d14057930e0e744c9405593360e844da4033802208da011c00d002214fc4e44011800e00441cf8379004600cc206800f134100ce00383790342001c011803306f2103400789ae8067014401980230022001c00180f5073a0de400782388067008c0038379081a003c4c840238022000c003839d073e014401183b1002a265a011c0110006001c1ce805106f2015a008c003000e0154028800d004600cc1d08063137a103413589db02fe00444d840638822008a008c217002100ce20889a28047000c0118033002a26f2019c02300a2001c1bc80030692286401981a100c500ce01984711141008e02a800706f2000c1d080230742024202ac00700a2015406a837905ce01dc206800f13b501de02a811300a101564c9841100060144003837900aa015e4c3815f05c901564c98051001a001c1d08983068201544c2817f1322070c13140559326000c02b88f480a30034003837900a200340038379000601541ce8077081a003c4e94077802a26da02ac05513a9014e1cf839d132d01460d089aa8067085c1bb81b904d6296c15380a0804706844ca400d800e0e6c1cb8399006600344d18997000604c44cd400d800e0e5c01980030732003407b8023139e077c4d8823b0395008e1cb8399001a008c07b808680470e641cb89bd136a025401189a48067001c1cc83970736000c02889a3132e00cc0714051800e000c1cb837900a6014400789db00c3103400a40518006014c025c26b08220f2a007c051001e))) (q (q (ReplayFast.packedGroup 6 0x9c0b280b1005e007401280050286257c0068195062e12440148960804f00bc00b8005004e1a144734027816200bc00b801d000a257c206896100be009c4a780d10c9202da01ec0150039009e02f8005007a0e0c21d802700c60b8416d82308087132c05c4033802e009400e80050006004c00789df13c210341bb8551115e0334019401d808a0094001801d005f0094036401d803a015c00b401d803a0094036888e803b01840268025005e00740368968803b01841ae84ff009e005c02284e1009a00bc0238145015604340078157003a00941e2800d007607744b383cd022e010c1f48403056a097a023c025001a00ec4b489670282066c09f8157002e02fc0588863008e01940b94061881a0132027c04d0116005a026c00f004a003401d896a808b00140128075001900be13d8a43021e096424280ab08460ab200fc391002f005c027801e802f005c00fc025001a00fc0268005003e250401d8996803f00bc007801e805f10340174033804a00ca00ec07d003a0a8a021c3e907c60a2c0bc402f802a010a013c0b101b9007e05089a0802301140088397003e03ec033401f808a004400f80b1032e23ba00fc04509a2004412e831900c200940a0813f003206540b2840d092e009c13d8a17069213142c38a61141e02942478069018900460128011007601ac00f802f000a0054473406b804a021c008406987de0f4a00fc01f008b01a418c8013008901a600b809b008b01a418c80170a4601a418c8045002d01a6002819d0b6e009400c84e1067e23b2033c8f100762412030c145004f001418c840d092e0404013835d142e296c15384cb14c20a8c150830f058e12442468195028605940308203121d018601382a705420a8c1878491032a050c0b28497081a285c530848d058e0d74265810114b60014012801906be080c43e404f809e1302021c0431285015e009895080ab073c032806a80a310440c6404d80aa266a025c0cb01590126012806e807b022421d4037882a018201ac411140900ae012800280530e5c03f4027881a0d5a012c5f502b204fc0d98025016a009c051402582b2050409f8199008e061c0128046804f071c0328046804b10b40954013802601a400982b905460a841a682c703420e141c58379061e017c002801901ae0c7c008815105b60cdc199847d009a07c40a28211004a009c01580d5006e00d40144037815213f42a8824904ae025201ac40d119900ae0028076805309ec0c4802a804f00ec1964025840214ec2a08a190a9e132c1a48027004a0a24124891b04ae21fa013c241025100962068a008027026c00940218076024a009c1390026008420a80268043004c00c802112ca0d24507839110ee245408e805107c227fc4fc8397070a04ec0124021804200f447486730692035450c8967070a04ec4ac808f00e5008601e80bf0091004e00984150126008401480c6802700640378037142e153c025801301b200d412380d5049a019c4f9404b801a0cec15e84ec806f0064037806d10ca015c47540138026003201ac673122500c601e81a8805727dc52388c8804b00944f84027881a27f2010c40d1231007e00280808033007c00c802113c6008400c8003002e277400680290055008603880368033000c14980310055005e0108017004e00ac00c8027002e00c600285bc805724e40028934804f005c00140218526006600b8237006a005e12e8021002e009c008802b11e623a413580188057001447340178042005c04282c702e2050c1908145073e00ac070818f017600c200bc021005601b40258271015e0b1c15082a5054e0c3c30b810906860d6c10882150426085c10c800f00f2005c14980151456104412887e30fca0d9a00bc86312ce03ac00b40af887a2864007808d0691012e010802b00da035c4ab804b12a102160b88225028500c606480d1015213e450c843c805700ac0138021000a09744b1402b8056008401880108057009c010800512b1009e05e802180de0084475802100de00aa010c06d015e01bc0108965001a0c5c013840d08ee25ca010c06f00da25d4057802100de02144b284430166081c4484085810a02ba060c95b007626d2057c25d00de02bc0368974815f01bc036895b07420084037806d12ca02bc215897107ce038a057c06f00da259400680af062e0f6a049c40d12e50086037802104ba003401d80b306ee1544020c01312c9008601081e911d600ae01d88fe80430974010806f13e227d4208831507b5008612e8021008200aa010c25d004200ae01589ed13de104423783da805700f40388950804300ac060809313fe281413780e5081a12e41c7820d10f2008446c40e58cfe095c46c40c187420392049c06d12ca024c4b7897104de11ac12d402b805600f4038896c8057039c1c5820d07160e8421583c5082600ac1ae84ff01820344053810d07c60f9408881c9038e03f2073c03d08260d7427f80c101a2039c1778071111d039e038896881bf00fc0c940dd88e610dc0d7830880e701cc4b640db84da13b2010c4b709ba0082044c2db0111014e029886c81b309bc4894007807e001a067c03f01ed027e2088a02812702cc1a44091881a12e2030c41111b101061d08229093a15b42bd82e906a6027c117402b8742042c09b81d6800701040018011007600ac030893a80db) (ReplayFast.packedGroup 4 0x3cc070821102ca079401c823e8017002c00180150012005c04b8a8b03c608442e3400b802e0024069802d04ca15441234009804a0062001c025000600a400e8219002e034c004836f010606ac29b8541064a135c52184cb0016129c05380c305ea05dc20d819f001d002600b8029003a002427c84a7028a006c16b842e8037086401581e3064a0d2427c84a70036034c02e80c30a12136c1b4401b8836034c00d800b09b6135c28485370916030c10081b102ea11341768345004d002610c8017003a00a401581e301a628642638a0f0402002c00480c305da0d1402c8033013213ac17e4033800a1f62015c0d3043214b429a8a8b1432131c50784ff06ee080400580c3094e029c20d82ed068a01640bb844d033e0b54204814a8053007410c8017005609cc069864f061604242968345098e283c005848b01860bc402c817703621134013c2d502d213542b2401d84320074327801d04320a6c54a401d8532086414b856a802b037c00280c080230094006400f82960aac28d8518800b0014013802f002e004c0078954800b001400e80150022005c002803309c2009c017801d00f6003c4be808d016225e2013c40d007a0016013802f002e00cc002895d01aa003c1ca8960804f005c0138013003a00bc0028963129e1044238888c804f)) (q (ReplayFast.packedGroup 3 0x2e08e80431491001e00b8025000e00fc1d88022800f0ddc2a88025001a00ec00280408007001401880528003009400c800500060004067801e800700040018015004a0e740034001800a002400b802500020e4403680928003001400b80090002002c1c8809707da027c545821d03b600da005c0170012025c0018015073a10ac0008a8b0aa2002c002800f04a60c741ff89c8801f001401789708017001454589fb13f2087420f88ce800300140048017000600540008025017e0e64077800b0722025c00783ec801700140018015073210ac0778009002e000401280bf0016094c1c88097006a003e545812508e6) (q (ReplayFast.packedGroup 2 0xec2a880cd1121003e002809102ba05b2005c017004a0e74006800500762244475809d0016056c04940078006001c20a8025001a003c0028050801f00140038415004a00340108005000e1054012800d00b600140038415004a003400780db0a9a00ec50c84830422085c4b7806301e2012a007c0050301) (ReplayFast.packedGroup 1 0xb801300920044002836d000200240018007009200540028025001601b44b2400b8016001400b8025017e0154006800f06ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18281 : (runProg 6 (evenMask 217) (s18281,get4 s18281 0) p18281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h61 h69 h74 h75 h85 h89 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u61 (R u55 (R u49 Z2692 49) 55) 61)
  have u125 := (R u61 Z3105 61)
  have good : Claims4 f s18281 := ⟨⟨⟨⟨⟨⟨Z141,(R Z6324 u77 77),Z141,Z141⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7805 u101 101),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2866,Z5107⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R (R Z6896 u70 70) u71 71),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,(R u48 Z2050 48),(R u61 Z3108 61),Z5416⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),(R (R Z7076 u71 71) u77 77),(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,(R u112 Z2274 112),Z3498,Z5767⟩,⟨⟨(R u32 Z1432 32),(R Z7395 u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u113 Z2549 113),Z3793,Z5992⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6440,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1843,Z2962,Z5231⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6937 u70 70) u77 77),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z3205 u125 125),Z5565⟩,⟨⟨(R u85 Z1185 85),(R (R Z7293 u75 75) u77 77),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R (R (R Z2346 u77 77) u101 101) u125 125),Z3616,Z5809⟩,⟨⟨(R u32 Z1532 32),(R Z7420 u77 77),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2617 113),Z3831,(R Z6076 u70 70)⟩⟩,⟨⟨⟨(R u74 Z497 74),(R Z6608 u101 101),(R u74 Z497 74),(R u74 Z497 74)⟩,Z1869,Z2998,Z5303⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6996 u70 70),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u74 Z2180 74),(R u112 (R u96 Z3310 96) 112),Z5704⟩,⟨⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z7323 u75 75),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,(R u112 Z2390 112),Z3651,Z5831⟩,⟨⟨(R u96 Z1645 96),(R (R Z7462 u77 77) u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2679,Z3869,(R Z6152 u71 71)⟩⟩,⟨⟨⟨Z590,(R (R Z6764 u75 75) u77 77),Z590,Z590⟩,(R (R Z1974 u70 70) u101 101),(R Z3048 u121 121),Z5381⟩,⟨⟨Z1016,(R (R Z7054 u71 71) u75 75),Z1016,Z1016⟩,Z2227,Z3394,Z5742⟩,⟨⟨Z1351,(R Z7367 u75 75),Z1351,Z1351⟩,(R u112 Z2476 112),Z3719,Z5864⟩,⟨⟨(R (R Z1733 u33 33) u50 50),Z7536,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2781,Z4882,(R Z6284 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6342 u77 77),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R Z1812 u97 97),(R Z2891 u119 119),Z5147⟩,⟨⟨Z743,(R (R Z6919 u70 70) u75 75),Z743,Z743⟩,(R u112 Z2067 112),(R u61 Z3117 61),Z5480⟩,⟨⟨(R u85 Z1083 85),(R Z7088 u71 71),(R u85 Z1083 85),(R u85 Z1083 85)⟩,(R u112 Z2281 112),Z3505,Z5784⟩,⟨⟨(R u96 Z1446 96),(R (R Z7403 u77 77) u101 101),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u113 Z2553 113),Z3811,Z6008⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z6544,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1847,(R Z2970 u50 50),Z5253⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6941 u70 70) u77 77),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2144,Z3211,Z5577⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z7299 u75 75) u77 77) u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2361 48),Z3620,Z5813⟩,⟨⟨(R u96 Z1547 96),(R Z7446 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2646,Z3850,(R Z6096 u70 70)⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z6632,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3006,Z5309⟩,⟨⟨(R Z984 u81 81),(R Z7003 u70 70),(R Z984 u81 81),(R Z984 u81 81)⟩,Z2199,Z3326,Z5714⟩,⟨⟨(R Z1329 u25 25),(R Z7327 u75 75),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u48 Z2408 48),Z3660,Z5836⟩,⟨⟨(R u96 Z1649 96),(R Z7468 u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2748,Z3876,(R Z6238 u75 75)⟩⟩,⟨⟨⟨(R u9 Z619 9),(R Z6784 u77 77),(R u9 Z619 9),(R u9 Z619 9)⟩,Z1988,Z3054,Z5393⟩,⟨⟨Z1024,(R (R (R Z7060 u71 71) u75 75) u101 101),Z1024,Z1024⟩,(R Z2238 u75 75),Z3433,Z5746⟩,⟨⟨(R Z1383 u25 25),(R (R Z7372 u75 75) u101 101),(R Z1383 u25 25),(R Z1383 u25 25)⟩,(R u112 Z2480 112),Z3759,Z5869⟩,⟨⟨Z1749,(R Z7610 u101 101),Z1749,Z1749⟩,Z2785,Z4916,(R Z6293 u77 77)⟩⟩⟩,⟨⟨⟨⟨Z187,Z6384,Z187,Z187⟩,Z1818,(R u61 (R u49 Z2904 49) 61),Z5184⟩,⟨⟨Z777,(R (R Z6925 u70 70) u75 75),Z777,Z777⟩,(R u112 Z2076 112),(R u61 (R Z3130 u53 53) 61),Z5529⟩,⟨⟨(R Z1119 u21 21),(R Z7135 u71 71),(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R u61 Z2303 61),Z3515,Z5788⟩,⟨⟨(R u96 Z1457 96),(R Z7408 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2557 113),Z3821,(R (R Z6038 u70 70) u75 75)⟩⟩,⟨⟨⟨Z378,Z6564,Z378,Z378⟩,Z1854,Z2988,Z5267⟩,⟨⟨Z924,(R Z6961 u70 70),Z924,Z924⟩,Z2167,(R (R Z3261 u119 119) u125 125),Z5597⟩,⟨⟨(R u96 Z1236 96),(R (R Z7304 u75 75) u77 77),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2375 112),Z3637,Z5819⟩,⟨⟨(R u32 Z1577 32),(R Z7451 u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R Z2651 u50 50) u51 51),Z3856,(R Z6116 u71 71)⟩⟩,⟨⟨⟨(R u9 Z513 9),Z6656,(R u9 Z513 9),(R u9 Z513 9)⟩,Z1929,(R Z3021 u51 51),Z5362⟩,⟨⟨Z989,(R (R Z7011 u70 70) u101 101),Z989,Z989⟩,Z2208,Z3335,Z5723⟩,⟨⟨(R u89 (R u74 Z1336 74) 89),(R (R Z7354 u75 75) u101 101),(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,(R u112 Z2430 112),Z3668,Z5848⟩,⟨⟨(R u96 Z1653 96),(R Z7474 u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2755 u50 50) u53 53),Z4775,(R Z6260 u75 75)⟩⟩,⟨⟨⟨Z628,(R Z6788 u77 77),Z628,Z628⟩,(R u55 Z1996 55),Z3078,Z5403⟩,⟨⟨Z1034,(R (R Z7065 u71 71) u75 75),Z1034,Z1034⟩,(R u48 Z2249 48),Z3452,Z5750⟩,⟨⟨(R u89 Z1401 89),(R Z7378 u75 75),(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u112 Z2484 112),Z3763,(R Z5879 u70 70)⟩,⟨⟨(R (R Z1760 u66 66) u97 97),(R Z7769 u101 101),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u55 Z2797 55),Z5001,(R Z6312 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z6416,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1822,Z2947,Z5192⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6930 u70 70) u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u9 Z2093 9),(R u61 Z3166 61),Z5557⟩,⟨⟨Z1148,(R Z7155 u71 71),Z1148,Z1148⟩,(R (R Z2342 u101 101) u125 125),Z3569,Z5794⟩,⟨⟨(R u89 (R u85 Z1497 85) 89),(R (R Z7415 u77 77) u101 101),(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,(R u113 Z2604 113),Z3827,(R Z6062 u70 70)⟩⟩,⟨⟨⟨(R Z405 u70 70),Z6584,(R Z405 u70 70),(R Z405 u70 70)⟩,Z1860,(R Z2994 u121 121),Z5288⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6968 u70 70),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,(R u74 Z2171 74),(R u48 (R u32 Z3284 32) 48),Z5671⟩,⟨⟨(R u96 Z1247 96),(R Z7313 u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2385 112),Z3644,Z5827⟩,⟨⟨(R u96 Z1603 96),(R Z7456 u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2675,Z3862,(R Z6136 u71 71)⟩⟩,⟨⟨⟨Z522,Z6684,Z522,Z522⟩,Z1943,Z3032,Z5370⟩,⟨⟨Z998,(R Z7020 u70 70),Z998,Z998⟩,Z2217,Z3352,Z5731⟩,⟨⟨(R u89 (R u74 Z1341 74) 89),(R (R Z7362 u75 75) u101 101),(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,(R u112 Z2472 112),Z3708,Z5856⟩,⟨⟨(R u96 Z1657 96),(R Z7481 u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2774,Z4825,(R Z6267 u75 75)⟩⟩,⟨⟨⟨(R u9 Z637 9),Z6867,(R u9 Z637 9),(R u9 Z637 9)⟩,(R (R Z2028 u71 71) u119 119),Z3101,Z5411⟩,⟨⟨Z1039,(R (R Z7072 u71 71) u77 77),Z1039,Z1039⟩,(R u48 Z2260 48),Z3489,Z5763⟩,⟨⟨(R u32 Z1420 32),(R Z7385 u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u113 Z2506 113),Z3769,(R Z5956 u70 70)⟩,⟨⟨Z1765,(R Z7797 u101 101),Z1765,Z1765⟩,(R u55 (R (R Z2813 u51 51) u53 53) 55),Z5058,(R (R Z6320 u77 77) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,(R Z6328 u77 77),Z158,Z158⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7821,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2878,Z5137⟩,⟨⟨Z735,(R (R Z6899 u70 70) u71 71),Z735,Z735⟩,(R u112 Z2058 112),(R u61 Z3109 61),Z5417⟩,⟨⟨(R u85 Z1072 85),(R (R Z7077 u71 71) u77 77),(R u85 Z1072 85),(R u85 Z1072 85)⟩,(R u112 Z2275 112),Z3500,Z5778⟩,⟨⟨(R u96 Z1440 96),(R Z7398 u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2550 113),Z3794,Z5996⟩⟩,⟨⟨⟨Z308,Z6444,Z308,Z308⟩,Z1844,Z2965,Z5234⟩,⟨⟨Z883,(R (R (R Z6938 u70 70) u77 77) u101 101),Z883,Z883⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z3206 u125 125),Z5572⟩,⟨⟨(R (R Z1199 u71 71) u119 119),(R (R Z7294 u75 75) u77 77),(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,(R (R (R Z2347 u77 77) u101 101) u125 125),Z3617,Z5810⟩,⟨⟨(R u32 Z1534 32),(R Z7421 u77 77),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R Z2626 u119 119),Z3832,(R Z6080 u70 70)⟩⟩,⟨⟨⟨(R u74 Z501 74),(R Z6612 u101 101),(R u74 Z501 74),(R u74 Z501 74)⟩,Z1870,Z2999,Z5304⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6998 u70 70),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u74 Z2182 74),Z3318,Z5706⟩,⟨⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R Z7324 u75 75) u101 101),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,Z2401,Z3654,Z5832⟩,⟨⟨(R u96 Z1646 96),(R (R Z7463 u77 77) u101 101),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2680,Z3870,(R Z6160 u71 71)⟩⟩,⟨⟨⟨(R Z591 u10 10),(R (R Z6771 u75 75) u101 101),(R Z591 u10 10),(R Z591 u10 10)⟩,(R Z1976 u70 70),(R Z3049 u121 121),Z5386⟩,⟨⟨Z1018,(R (R Z7055 u71 71) u75 75),Z1018,Z1018⟩,Z2229,Z3395,Z5743⟩,⟨⟨(R u74 Z1353 74),(R Z7368 u75 75),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2477 112),Z3722,Z5865⟩,⟨⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7539 u101 101),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2782,Z4900,(R Z6285 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6364,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R (R Z1814 u67 67) u97 97),(R u49 Z2895 49),Z5160⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R (R Z6922 u70 70) u75 75),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,(R u112 Z2070 112),(R u61 Z3121 61),Z5505⟩,⟨⟨(R u85 (R u69 Z1084 69) 85),(R Z7102 u71 71),(R u85 (R u69 Z1084 69) 85),(R u85 (R u69 Z1084 69) 85)⟩,(R u112 Z2286 112),Z3506,Z5785⟩,⟨⟨(R u96 Z1450 96),(R Z7404 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u113 Z2554 113),Z3813,Z6012⟩⟩,⟨⟨⟨Z354,Z6548,Z354,Z354⟩,Z1848,(R Z2971 u50 50),Z5257⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6943 u70 70) u77 77),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R Z2159 u10 10),(R u61 (R u55 Z3222 55) 61),Z5580⟩,⟨⟨(R u32 Z1221 32),(R (R Z7300 u75 75) u77 77),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2362 48),Z3632,Z5814⟩,⟨⟨(R u96 Z1548 96),(R Z7447 u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2647,Z3852,(R (R Z6106 u71 71) u75 75)⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z6636,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3009,Z5312⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z7004 u70 70),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,Z2203,Z3328,Z5715⟩,⟨⟨(R (R Z1330 u10 10) u25 25),(R Z7329 u75 75),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,(R u48 Z2409 48),Z3661,Z5837⟩,⟨⟨(R u96 Z1650 96),(R Z7469 u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2749,Z3878,(R Z6240 u75 75)⟩⟩,⟨⟨⟨Z621,(R (R Z6785 u77 77) u101 101),Z621,Z621⟩,(R u55 Z1989 55),Z3074,Z5394⟩,⟨⟨Z1025,(R (R Z7061 u71 71) u75 75),Z1025,Z1025⟩,(R Z2240 u75 75),Z3434,Z5747⟩,⟨⟨(R u89 Z1388 89),(R (R Z7374 u75 75) u101 101),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2481 112),Z3760,Z5870⟩,⟨⟨Z1750,Z7630,Z1750,Z1750⟩,Z2786,Z4928,(R Z6295 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6392,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1819,(R u49 Z2907 49),Z5185⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6926 u70 70) u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2083,(R u61 (R Z3131 u53 53) 61),Z5538⟩,⟨⟨(R u85 Z1122 85),(R Z7138 u71 71),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u61 Z2312 61),Z3528,Z5789⟩,⟨⟨(R u96 Z1458 96),(R Z7409 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u113 Z2558 113),Z3823,(R (R Z6042 u70 70) u77 77)⟩⟩,⟨⟨⟨Z379,(R Z6572 u101 101),Z379,Z379⟩,Z1856,Z2991,Z5272⟩,⟨⟨Z927,(R Z6962 u70 70),Z927,Z927⟩,Z2168,Z3264,Z5624⟩,⟨⟨(R u96 Z1238 96),(R (R Z7305 u75 75) u77 77),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2376 112),Z3639,Z5823⟩,⟨⟨(R u96 Z1599 96),(R (R Z7453 u77 77) u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2652 u50 50) u51 51),Z3859,(R Z6120 u71 71)⟩⟩,⟨⟨⟨(R u9 Z515 9),Z6664,(R u9 Z515 9),(R u9 Z515 9)⟩,Z1930,(R Z3023 u51 51),Z5363⟩,⟨⟨Z992,(R Z7016 u70 70),Z992,Z992⟩,Z2209,Z3337,Z5724⟩,⟨⟨(R u89 Z1337 89),(R Z7355 u75 75),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u112 Z2432 112),Z3670,Z5849⟩,⟨⟨(R u96 Z1654 96),(R Z7476 u77 77),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2756 u50 50) u53 53),Z4779,(R (R Z6262 u75 75) u101 101)⟩⟩,⟨⟨⟨(R u9 Z630 9),(R Z6790 u77 77),(R u9 Z630 9),(R u9 Z630 9)⟩,(R u55 Z1997 55),Z3080,Z5408⟩,⟨⟨Z1036,(R (R Z7066 u71 71) u75 75),Z1036,Z1036⟩,(R u48 Z2254 48),Z3454,Z5751⟩,⟨⟨(R Z1411 u75 75),(R Z7380 u75 75),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u112 Z2485 112),Z3764,Z5930⟩,⟨⟨(R (R Z1761 u66 66) u97 97),Z7776,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u55 Z2807 55),Z5028,(R Z6314 u77 77)⟩⟩⟩,⟨⟨⟨⟨Z261,(R Z6420 u101 101),Z261,Z261⟩,Z1828,Z2956,Z5211⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6932 u70 70) u77 77),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u9 Z2099 9),(R u61 Z3167 61),Z5560⟩,⟨⟨(R u55 Z1166 55),(R Z7158 u71 71),(R u55 Z1166 55),(R u55 Z1166 55)⟩,(R (R Z2343 u77 77) u101 101),Z3579,Z5798⟩,⟨⟨(R u89 (R u85 Z1503 85) 89),(R Z7416 u77 77),(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,(R u113 Z2605 113),Z3828,(R Z6064 u70 70)⟩⟩,⟨⟨⟨(R u9 (R u1 Z417 1) 9),Z6592,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,Z1863,(R Z2995 u121 121),Z5291⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z6992 u70 70),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,(R u74 Z2172 74),(R u112 (R u96 Z3300 96) 112),Z5679⟩,⟨⟨(R u89 Z1281 89),(R Z7317 u75 75),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u112 Z2386 112),Z3645,Z5828⟩,⟨⟨(R u96 Z1605 96),(R Z7458 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2676,Z3863,(R (R Z6140 u71 71) u101 101)⟩⟩,⟨⟨⟨(R u9 Z524 9),Z6704,(R u9 Z524 9),(R u9 Z524 9)⟩,Z1962,Z3035,Z5371⟩,⟨⟨Z1005,(R Z7028 u70 70),Z1005,Z1005⟩,Z2218,Z3357,Z5733⟩,⟨⟨(R u89 Z1342 89),(R Z7363 u75 75),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u112 Z2473 112),Z3710,Z5859⟩,⟨⟨(R u96 Z1658 96),(R Z7486 u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2775,Z4848,(R Z6268 u75 75)⟩⟩,⟨⟨⟨Z671,(R (R (R Z6885 u70 70) u71 71) u75 75),Z671,Z671⟩,(R u48 Z2044 48),Z3103,Z5412⟩,⟨⟨Z1040,(R (R Z7073 u71 71) u77 77),Z1040,Z1040⟩,(R u48 Z2261 48),Z3491,Z5764⟩,⟨⟨(R u32 Z1425 32),(R Z7386 u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u113 Z2507 113),Z3771,(R Z5960 u71 71)⟩,⟨⟨Z1770,(R Z7798 u101 101),Z1770,Z1770⟩,Z2840,Z5062,(R Z6321 u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,(R Z6330 u77 77),Z159,Z159⟩,⟨Z1796,Z7825,Z1796,Z1796⟩,(R Z2887 u119 119),Z5143⟩,⟨⟨Z741,(R (R (R Z6917 u70 70) u75 75) u77 77),Z741,Z741⟩,(R u112 Z2061 112),(R u61 Z3111 61),Z5453⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),(R (R Z7079 u71 71) u77 77),(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,(R u112 Z2279 112),Z3501,Z5779⟩,⟨⟨(R u96 Z1444 96),(R Z7401 u77 77),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u113 Z2551 113),Z3799,(R Z6000 u101 101)⟩⟩,⟨⟨⟨Z309,Z6536,Z309,Z309⟩,Z1845,(R Z2967 u50 50),Z5242⟩,⟨⟨Z894,(R (R Z6939 u70 70) u77 77),Z894,Z894⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z3207 u125 125),Z5574⟩,⟨⟨(R u32 Z1215 32),(R (R Z7297 u75 75) u77 77),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2359 48),Z3618,Z5811⟩,⟨⟨(R u32 Z1535 32),(R Z7444 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2628,Z3842,(R Z6084 u70 70)⟩⟩,⟨⟨⟨(R u74 Z504 74),(R Z6620 u101 101),(R u74 Z504 74),(R u74 Z504 74)⟩,(R (R Z1892 u33 33) u53 53),Z3000,Z5305⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6999 u70 70),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z2183,Z3320,Z5707⟩,⟨⟨Z1307,(R Z7325 u75 75),Z1307,Z1307⟩,(R u48 Z2406 48),Z3656,Z5833⟩,⟨⟨(R u96 Z1647 96),(R (R Z7465 u77 77) u101 101),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 (R u85 Z2714 85) 113),Z3874,(R Z6164 u71 71)⟩⟩,⟨⟨⟨(R u74 Z605 74),(R Z6772 u75 75),(R u74 Z605 74),(R u74 Z605 74)⟩,Z1977,(R Z3051 u121 121),Z5388⟩,⟨⟨Z1019,(R (R Z7058 u71 71) u75 75),Z1019,Z1019⟩,Z2236,Z3397,Z5744⟩,⟨⟨Z1360,(R (R Z7370 u75 75) u101 101),Z1360,Z1360⟩,(R u112 Z2478 112),Z3724,Z5866⟩,⟨⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7550,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2783,Z4902,(R Z6287 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z6372 u101 101),Z184,Z184⟩,(R (R Z1815 u67 67) u97 97),(R u61 (R u49 Z2898 49) 61),Z5164⟩,⟨⟨(R (R Z774 u71 71) u77 77),(R (R Z6923 u70 70) u75 75),(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,(R u112 Z2073 112),(R u61 (R Z3126 u53 53) 61),Z5508⟩,⟨⟨Z1095,(R Z7105 u71 71),Z1095,Z1095⟩,(R u112 Z2287 112),Z3512,Z5786⟩,⟨⟨(R u96 Z1451 96),(R Z7405 u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2555 113),Z3816,Z6020⟩⟩,⟨⟨⟨Z366,Z6552,Z366,Z366⟩,Z1850,Z2984,Z5263⟩,⟨⟨Z920,(R (R Z6944 u70 70) u77 77),Z920,Z920⟩,(R Z2162 u10 10),(R u61 (R u55 Z3225 55) 61),Z5585⟩,⟨⟨(R u96 Z1229 96),(R (R Z7301 u75 75) u77 77),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2363 48),Z3633,Z5815⟩,⟨⟨(R u96 Z1549 96),(R Z7448 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2648,Z3854,(R (R Z6110 u71 71) u77 77)⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z6644,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,Z1924,Z3015,Z5326⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z7006 u70 70),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,Z2204,Z3331,Z5716⟩,⟨⟨(R Z1333 u10 10),(R Z7330 u75 75),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u112 Z2428 112),Z3663,Z5845⟩,⟨⟨(R u96 Z1651 96),(R Z7471 u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2750,Z3881,(R Z6244 u75 75)⟩⟩,⟨⟨⟨Z622,(R Z6786 u77 77),Z622,Z622⟩,Z1990,Z3075,Z5395⟩,⟨⟨Z1027,(R (R Z7062 u71 71) u75 75),Z1027,Z1027⟩,(R u48 Z2243 48),Z3436,Z5748⟩,⟨⟨(R u89 Z1390 89),(R (R Z7375 u75 75) u101 101),(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u112 Z2482 112),Z3761,Z5871⟩,⟨⟨Z1752,(R Z7741 u101 101),Z1752,Z1752⟩,(R u55 Z2795 55),Z4932,(R Z6300 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z6396,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1820,(R u61 (R u49 Z2910 49) 61),Z5186⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6927 u70 70) u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2086,Z3158,Z5541⟩,⟨⟨(R u85 Z1128 85),(R (R Z7145 u71 71) u101 101),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u61 Z2314 61),Z3564,Z5792⟩,⟨⟨Z1466,(R Z7413 u77 77),Z1466,Z1466⟩,Z2574,Z3824,(R (R Z6044 u70 70) u77 77)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z6576,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,Z1857,Z2992,Z5280⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z6964 u70 70),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(R u74 Z2169 74),(R u48 (R u32 Z3280 32) 48),Z5649⟩,⟨⟨(R u96 Z1244 96),(R Z7311 u75 75),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2377 112),Z3641,Z5824⟩,⟨⟨(R u96 Z1600 96),(R Z7454 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2664,Z3860,(R Z6130 u71 71)⟩⟩,⟨⟨⟨(R u9 Z516 9),Z6668,(R u9 Z516 9),(R u9 Z516 9)⟩,Z1931,(R Z3025 u51 51),Z5368⟩,⟨⟨Z993,(R Z7017 u70 70),Z993,Z993⟩,Z2212,Z3339,Z5727⟩,⟨⟨(R u89 Z1338 89),(R Z7359 u75 75),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2433 112),Z3703,Z5852⟩,⟨⟨(R u96 Z1655 96),(R Z7477 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z2757 u50 50) u53 53),Z4818,(R (R Z6264 u75 75) u101 101)⟩⟩,⟨⟨⟨(R u9 Z631 9),(R Z6791 u77 77),(R u9 Z631 9),(R u9 Z631 9)⟩,(R (R Z2024 u101 101) u119 119),Z3087,Z5409⟩,⟨⟨Z1037,(R (R Z7068 u71 71) u77 77),Z1037,Z1037⟩,(R u48 Z2255 48),Z3456,Z5757⟩,⟨⟨(R u32 Z1414 32),(R Z7381 u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2487 112),Z3765,Z5934⟩,⟨⟨(R (R Z1762 u66 66) u97 97),Z7780,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u55 (R (R Z2808 u51 51) u53 53) 55),Z5053,(R Z6316 u77 77)⟩⟩⟩,⟨⟨⟨⟨Z262,Z6428,Z262,Z262⟩,Z1834,Z2958,Z5217⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6933 u70 70) u77 77),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R Z2104 u33 33),Z3184,Z5561⟩,⟨⟨(R u55 Z1167 55),(R Z7161 u71 71),(R u55 Z1167 55),(R u55 Z1167 55)⟩,(R (R Z2344 u77 77) u125 125),Z3613,Z5801⟩,⟨⟨(R u32 Z1522 32),(R Z7417 u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2615 113),Z3829,(R (R Z6072 u70 70) u101 101)⟩⟩,⟨⟨⟨(R u9 (R u1 Z421 1) 9),Z6596,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,Z1865,(R Z2996 u121 121),Z5293⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z6994 u70 70),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,(R u74 Z2177 74),(R u112 (R u96 Z3306 96) 112),Z5692⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z7318 u75 75),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R u112 Z2387 112),Z3647,Z5829⟩,⟨⟨(R u32 Z1642 32),(R Z7459 u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2677,Z3866,(R Z6144 u71 71)⟩⟩,⟨⟨⟨(R u9 Z528 9),(R Z6726 u70 70),(R u9 Z528 9),(R u9 Z528 9)⟩,(R Z1971 u101 101),(R Z3046 u121 121),Z5372⟩,⟨⟨Z1014,(R Z7034 u70 70),Z1014,Z1014⟩,Z2223,Z3380,Z5738⟩,⟨⟨(R u89 (R u74 Z1343 74) 89),(R Z7364 u75 75),(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,(R u112 Z2474 112),Z3713,Z5862⟩,⟨⟨Z1712,Z7494,Z1712,Z1712⟩,Z2776,Z4875,(R Z6272 u75 75)⟩⟩,⟨⟨⟨(R Z694 u10 10),(R (R Z6892 u70 70) u71 71),(R Z694 u10 10),(R Z694 u10 10)⟩,(R u48 Z2045 48),Z3104,Z5413⟩,⟨⟨Z1041,(R (R (R Z7074 u71 71) u77 77) u101 101),Z1041,Z1041⟩,(R u112 Z2269 112),Z3495,Z5765⟩,⟨⟨(R u32 Z1426 32),(R Z7389 u75 75),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u113 Z2511 113),Z3773,(R Z5966 u75 75)⟩,⟨⟨(R (R Z1786 u33 33) u51 51),(R Z7800 u101 101),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u55 Z2841 55),Z5068,(R Z6322 u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,(R Z6332 u77 77),Z160,Z160⟩,⟨Z1799,Z7830,Z1799,Z1799⟩,(R Z2890 u119 119),Z5146⟩,⟨⟨Z742,(R (R Z6918 u70 70) u75 75),Z742,Z742⟩,(R u112 Z2064 112),(R u61 Z3115 61),Z5476⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),(R (R Z7080 u71 71) u77 77),(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,(R u112 Z2280 112),Z3503,Z5780⟩,⟨⟨(R u96 Z1445 96),(R Z7402 u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u113 Z2552 113),Z3810,Z6004⟩⟩,⟨⟨⟨Z310,(R Z6540 u101 101),Z310,Z310⟩,Z1846,(R Z2968 u50 50),Z5249⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6940 u70 70) u77 77),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2136,(R Z3208 u125 125),Z5576⟩,⟨⟨(R u32 Z1216 32),(R (R Z7298 u75 75) u77 77),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2360 48),Z3619,Z5812⟩,⟨⟨(R u96 Z1546 96),(R (R Z7445 u77 77) u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2645,Z3847,(R Z6092 u70 70)⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R Z6624 u101 101),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3005,Z5306⟩,⟨⟨Z967,(R Z7002 u70 70),Z967,Z967⟩,Z2189,Z3322,Z5713⟩,⟨⟨Z1325,(R Z7326 u75 75),Z1325,Z1325⟩,(R u48 Z2407 48),Z3658,Z5835⟩,⟨⟨(R u96 Z1648 96),(R (R Z7466 u77 77) u101 101),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2734,Z3875,(R (R Z6234 u75 75) u77 77)⟩⟩,⟨⟨⟨(R Z616 u75 75),(R Z6783 u77 77),(R Z616 u75 75),(R Z616 u75 75)⟩,(R u55 Z1980 55),Z3052,Z5389⟩,⟨⟨Z1022,(R (R Z7059 u71 71) u75 75),Z1022,Z1022⟩,(R Z2237 u75 75),Z3432,Z5745⟩,⟨⟨Z1380,(R (R Z7371 u75 75) u101 101),Z1380,Z1380⟩,(R u112 Z2479 112),Z3756,Z5867⟩,⟨⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7605 u101 101),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2784,Z4903,(R Z6288 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z186,Z6380,Z186,Z186⟩,(R (R Z1817 u67 67) u97 97),(R u49 Z2901 49),Z5183⟩,⟨⟨(R (R Z775 u71 71) u75 75),(R (R (R Z6924 u70 70) u75 75) u101 101),(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,(R u112 Z2074 112),(R u61 (R Z3127 u53 53) 61),Z5526⟩,⟨⟨Z1114,(R Z7128 u71 71),Z1114,Z1114⟩,Z2295,Z3514,Z5787⟩,⟨⟨(R u96 Z1452 96),(R Z7406 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u113 Z2556 113),Z3820,(R (R Z6032 u70 70) u71 71)⟩⟩,⟨⟨⟨Z377,Z6560,Z377,Z377⟩,Z1852,Z2985,Z5266⟩,⟨⟨Z922,(R Z6950 u70 70),Z922,Z922⟩,Z2164,(R Z3260 u125 125),Z5586⟩,⟨⟨(R u96 Z1232 96),(R (R Z7302 u75 75) u77 77),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2364 48),Z3635,Z5816⟩,⟨⟨(R u96 Z1558 96),(R Z7450 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2650 u50 50) u51 51),Z3855,(R (R Z6112 u71 71) u77 77)⟩⟩,⟨⟨⟨(R u74 (R Z511 u66 66) 74),Z6648,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,Z1925,Z3018,Z5351⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z7009 u70 70) u101 101),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,Z2205,Z3333,Z5720⟩,⟨⟨(R u89 Z1335 89),(R Z7353 u75 75),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u112 Z2429 112),Z3665,Z5846⟩,⟨⟨(R u96 Z1652 96),(R Z7472 u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2754,Z4759,(R Z6254 u75 75)⟩⟩,⟨⟨⟨(R u9 Z625 9),(R Z6787 u77 77),(R u9 Z625 9),(R u9 Z625 9)⟩,(R u55 Z1993 55),Z3077,Z5399⟩,⟨⟨Z1031,(R (R Z7063 u71 71) u75 75),Z1031,Z1031⟩,(R u48 Z2248 48),Z3437,Z5749⟩,⟨⟨(R u89 Z1397 89),(R Z7377 u75 75),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2483 112),Z3762,Z5872⟩,⟨⟨(R Z1759 u97 97),Z7752,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u55 Z2796 55),Z4993,(R Z6310 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z6412,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1821,Z2946,Z5189⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6929 u70 70) u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u9 Z2087 9),(R u61 Z3163 61),Z5554⟩,⟨⟨(R Z1147 u70 70),(R (R Z7150 u71 71) u101 101),(R Z1147 u70 70),(R Z1147 u70 70)⟩,(R u61 Z2315 61),Z3566,Z5793⟩,⟨⟨(R u61 Z1482 61),(R Z7414 u77 77),(R u61 Z1482 61),(R u61 Z1482 61)⟩,(R u113 Z2603 113),Z3825,(R Z6048 u70 70)⟩⟩,⟨⟨⟨(R Z404 u71 71),Z6580,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1859,(R Z2993 u121 121),Z5287⟩,⟨⟨(R Z931 u81 81),(R Z6966 u70 70),(R Z931 u81 81),(R Z931 u81 81)⟩,Z2170,(R u48 (R u32 Z3283 32) 48),Z5652⟩,⟨⟨(R u96 Z1245 96),(R (R Z7312 u75 75) u101 101),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2378 112),Z3642,Z5826⟩,⟨⟨(R u96 Z1602 96),(R Z7455 u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2670,Z3861,(R Z6132 u71 71)⟩⟩,⟨⟨⟨Z519,Z6680,Z519,Z519⟩,Z1934,Z3031,Z5369⟩,⟨⟨Z996,(R Z7019 u70 70),Z996,Z996⟩,Z2214,Z3351,Z5730⟩,⟨⟨(R u89 (R u74 Z1339 74) 89),(R Z7360 u75 75),(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,(R u48 Z2471 48),Z3704,Z5855⟩,⟨⟨(R u96 Z1656 96),(R Z7480 u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2759 u50 50) u53 53),Z4822,(R Z6266 u75 75)⟩⟩,⟨⟨⟨Z634,(R Z6856 u101 101),Z634,Z634⟩,(R (R (R Z2027 u71 71) u101 101) u119 119),Z3099,Z5410⟩,⟨⟨Z1038,(R (R Z7069 u71 71) u77 77),Z1038,Z1038⟩,(R u48 Z2259 48),Z3488,Z5760⟩,⟨⟨(R u32 Z1419 32),(R Z7383 u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z3767,Z5942⟩,⟨⟨(R (R Z1763 u66 66) u97 97),Z7782,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u55 (R (R Z2810 u51 51) u53 53) 55),Z5056,(R (R Z6318 u77 77) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z263,Z6432,Z263,Z263⟩,Z1839,Z2959,Z5227⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6936 u70 70) u77 77),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2110,Z3201,Z5564⟩,⟨⟨(R u85 Z1175 85),(R Z7170 u71 71),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R (R (R Z2345 u77 77) u101 101) u125 125),Z3615,Z5807⟩,⟨⟨(R u32 Z1530 32),(R Z7418 u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u113 Z2616 113),Z3830,(R Z6074 u70 70)⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),(R Z6604 u101 101),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,Z1866,(R Z2997 u121 121),Z5298⟩,⟨⟨Z936,(R Z6995 u70 70),Z936,Z936⟩,(R u74 Z2178 74),(R u112 (R u96 Z3309 96) 112),Z5697⟩,⟨⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z7322 u75 75),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,(R u112 Z2388 112),Z3649,Z5830⟩,⟨⟨(R u96 Z1644 96),(R (R Z7461 u77 77) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2678,Z3868,(R Z6148 u71 71)⟩⟩,⟨⟨⟨(R Z588 u10 10),(R Z6728 u70 70),(R Z588 u10 10),(R Z588 u10 10)⟩,(R (R Z1972 u70 70) u101 101),(R Z3047 u121 121),Z5374⟩,⟨⟨Z1015,(R (R (R Z7053 u71 71) u75 75) u77 77),Z1015,Z1015⟩,Z2226,Z3384,Z5741⟩,⟨⟨(R u74 Z1349 74),(R Z7365 u75 75),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u112 Z2475 112),Z3716,Z5863⟩,⟨⟨Z1723,Z7522,Z1723,Z1723⟩,Z2780,Z4878,(R Z6276 u75 75)⟩⟩,⟨⟨⟨(R Z697 u10 10),(R (R Z6895 u70 70) u71 71),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u48 Z2047 48),(R u61 Z3106 61),Z5414⟩,⟨⟨(R u85 Z1070 85),(R (R Z7075 u71 71) u77 77),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u112 Z2273 112),Z3496,Z5766⟩,⟨⟨(R u32 Z1431 32),(R Z7390 u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3774,(R Z5968 u75 75)⟩,⟨⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7801 u101 101),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u55 Z2843 55),Z5072,(R Z6323 u77 77)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18281 ok18281)
