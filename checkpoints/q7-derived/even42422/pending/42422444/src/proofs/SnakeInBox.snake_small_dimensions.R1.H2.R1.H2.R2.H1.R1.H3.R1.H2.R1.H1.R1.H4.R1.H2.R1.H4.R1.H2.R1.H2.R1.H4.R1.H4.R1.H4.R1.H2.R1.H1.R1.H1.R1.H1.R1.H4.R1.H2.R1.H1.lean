import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s39724 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 6862900443329807499280) (lf 8707908120375079010326) (lf 1138823)) (node (lf 25841409253391) (lf 9150512912042392404040) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044949476249747592) (lf 1157559257941311558) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66528037642313) (lf 1071986463082397804) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198697611) (lf 9298239963929923944478) (lf 9076870025646728658970) (lf 113811198697611)) (node (lf 64325524299827) (lf 9372081014206750490710) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191291231262545068174) (lf 11946491954) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 6567806580245934718990) (lf 2007157) (lf 2007157))) (node (node (lf 49481915793435) (lf 7600977387255553949740) (lf 7453250308979743342630) (lf 49481915793435)) (node (lf 16711622837) (lf 1157552657113350158) (lf 16711622837) (lf 16711622837)) (node (lf 119311441649815) (lf 1044950571398529106) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144052860663316666) (lf 129752707727386) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 95668787273862) (lf 7379535399074901999670) (lf 8707908131370195288106) (lf 95668787273862)) (node (lf 4228243487) (lf 97867541782578) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 93469495361578) (lf 6241869909) (lf 6241869909)) (node (lf 3359007) (lf 130857453863016) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110512261111943) (lf 9372080980121890029592) (lf 1071946881603321882) (lf 110512261111943)) (node (lf 131403384971431) (lf 9298276015816687157320) (lf 131403384971431) (lf 131403384971431)) (node (lf 119860459298954) (lf 1157555960211685458) (lf 119860459298954) (lf 119860459298954)) (node (lf 1117024664621220008) (lf 134149948997646) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 114908697059469) (lf 7600896320263237877800) (lf 891806195714146346) (lf 114908697059469)) (node (lf 65424767508519) (lf 1114241) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432137) (lf 747682209665957914) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982617780) (lf 7453376396575170412558) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1279072875734892573) (lf 7896026214343152943150) (lf 7748524314949199642662) (lf 1279072875734892573)) (node (lf 103916399648939) (lf 17248370730) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798001593970114710) (lf 909805199450259470) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872510601273245884) (lf 16778559610) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 97318121808009) (lf 9371900852629469298742) (lf 9224281861844227407922) (lf 97318121808009)) (node (lf 1564849) (lf 141303620075636) (lf 1564849) (lf 1564849)) (node (lf 16980353229) (lf 1044926382411153446) (lf 16980353229) (lf 16980353229)) (node (lf 3506491) (lf 9002704744784033169430) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13624270987) (lf 6862963501421172195358) (lf 8560054946807259938842) (lf 13624270987)) (node (lf 3288719377) (lf 9372062994310682837068) (lf 3288719377) (lf 3288719377)) (node (lf 1062970472097464460) (lf 1157560360137310318) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 6272586617472006963214) (lf 1957999) (lf 1957999))) (node (node (lf 47282624118807) (lf 7896134297435675148328) (lf 1107983375874834482) (lf 47282624118807)) (node (lf 135802102669479) (lf 1319052) (lf 135802102669479) (lf 135802102669479)) (node (lf 14631485651) (lf 129753379045484) (lf 14631485651) (lf 14631485651)) (node (lf 1144050661371592886) (lf 9002956941965119864846) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 87421577519247) (lf 7896134300734210031662) (lf 9002956955159259398182) (lf 87421577519247)) (node (lf 9224227824150620029098) (lf 1157533965952270358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398278219) (lf 15570403432) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204310388927) (lf 127554758180906) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 102816082665643) (lf 8855337977568157040698) (lf 9002956972751445442630) (lf 102816082665643)) (node (lf 696393) (lf 1157555957258895398) (lf 696393) (lf 696393)) (node (lf 14967038159) (lf 909824990659559474) (lf 14967038159) (lf 14967038159)) (node (lf 3539291) (lf 6567788570245471715350) (lf 3539291) (lf 3539291)))) (node (node (node (lf 918828892453707914) (lf 8043618172535514284062) (lf 9002902905366661087258) (lf 918828892453707914)) (node (lf 16174686377) (lf 9298122900026426048596) (lf 16174686377) (lf 16174686377)) (node (lf 61028197523471) (lf 675618018558132238) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946281) (lf 945846091231412238) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028833030774806) (lf 9150666016837537234984) (lf 1044950573277577298) (lf 10330573028833030774806)) (node (lf 9076653869361651826838) (lf 141303619879028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 891806193835098154) (lf 1761367) (lf 1761367)) (node (lf 9445854497302006923448) (lf 108861718052886) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319057) (lf 9150666020136072118318) (lf 8560181056392919564330) (lf 1319057)) (node (lf 12685107357) (lf 1157533966220705818) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066955) (lf 1071939184082403350) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 115462009143366) (lf 3482023) (lf 3482023))) (node (node (lf 130303739125925) (lf 9298122885732774887482) (lf 8781713139655863271498) (lf 130303739125925)) (node (lf 113263121064070) (lf 1157536166854606898) (lf 113263121064070) (lf 113263121064070)) (node (lf 2105565) (lf 945866981818122314) (lf 2105565) (lf 2105565)) (node (lf 3424633) (lf 7305712376390724501526) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 11208302727) (lf 9371765723749927010320) (lf 9076861016248450646038) (lf 11208302727)) (node (lf 61026049810447) (lf 8855392028460266979400) (lf 61026049810447) (lf 61026049810447)) (node (lf 1663051) (lf 1157552661139882058) (lf 1663051) (lf 1663051)) (node (lf 65978214719560) (lf 82472901722126) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 113811198828687) (lf 7379481348182792060968) (lf 765703207124287526) (lf 113811198828687)) (node (lf 134702591025331) (lf 9298276025712291807322) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436465225) (lf 15570370664) (lf 5436465225) (lf 5436465225)) (node (lf 68727329169461) (lf 8560054940210190172174) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120409073885339) (lf 8855392013067104190508) (lf 9002776811174164250662) (lf 120409073885339)) (node (lf 9150418326558640242840) (lf 1157560353694859278) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122609976631447) (lf 1126027459319251048) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727732084845) (lf 137449289236506) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 57727649128487) (lf 9150422830154240180278) (lf 9076861027243566923818) (lf 57727649128487)) (node (lf 12819325103) (lf 108862658060358) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 115459727917138) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 134156391448686) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110512261243017) (lf 9371765730346996776988) (lf 6272640667264605274138) (lf 110512261243017)) (node (lf 105015105872015) (lf 9298086866831360507980) (lf 105015105872015) (lf 105015105872015)) (node (lf 7315497035) (lf 1157562557281550418) (lf 7315497035) (lf 7315497035)) (node (lf 62129722466349) (lf 738672811790483470) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114910844559501) (lf 9297996775047603634216) (lf 1062942981554536490) (lf 114910844559501)) (node (lf 30239992635415) (lf 17248321672) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027399313) (lf 945840593270620186) (lf 14027399313) (lf 14027399313)) (node (lf 66528440148023) (lf 8781541969884674048014) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 846764701413228684) (lf 8043618181331607306286) (lf 9002902911963730853926) (lf 846764701413228684)) (node (lf 138001394393259) (lf 17248698450) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901657) (lf 1098956383800164366) (lf 8120901657) (lf 8120901657)) (node (lf 69827243663455) (lf 111061815083046) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 6789194545579406164104) (lf 9298122883533751631926) (lf 9224434984231558283314) (lf 6789194545579406164104)) (node (lf 1548465) (lf 141304022728826) (lf 1548465) (lf 1548465)) (node (lf 6376087631) (lf 1107976777194455078) (lf 6376087631) (lf 6376087631)) (node (lf 3473729) (lf 765702106673135638) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7453250302387237781643) (lf 7600842271570151194654) (lf 7305712378589747757082) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 9150548944137946316878) (lf 7583703085) (lf 7583703085)) (node (lf 61028331806795) (lf 1157562559697469558) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826438094895) (lf 7748326143371455447054) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118208171532423) (lf 9298086847040151207976) (lf 1044943976207810630) (lf 118208171532423)) (node (lf 135802505322675) (lf 11007000609) (lf 135802505322675) (lf 135802505322675)) (node (lf 6241820755) (lf 137449960439930) (lf 6241820755) (lf 6241820755)) (node (lf 66528440295513) (lf 8781695092272004923406) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7010483411371519295630) (lf 9298086850338686091310) (lf 9003056034351061729318) (lf 7010483411371519295630)) (node (lf 9224227823600260169882) (lf 1157554856673509398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626072694859) (lf 16509927542) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881518900173848766) (lf 135251339690026) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 102266259734699) (lf 8855355991966666555450) (lf 9224434995226674561094) (lf 102266259734699)) (node (lf 47834058006599) (lf 801734202965245994) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 1071954577245192242) (lf 14966972575) (lf 14966972575)) (node (lf 3490145) (lf 8781397859094644441110) (lf 3490145) (lf 3490145)))) (node (node (node (lf 43432789811215) (lf 7600959365160463040542) (lf 8707809043382299934746) (lf 43432789811215)) (node (lf 32439284441139) (lf 9298239993616737894484) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405666967751) (lf 801718808124735502) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991998988336) (lf 1098968478562287630) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 828750302635278472) (lf 9372062974519473537064) (lf 1108000968060878930) (lf 828750302635278472)) (node (lf 3825655849) (lf 1157509776159227918) (lf 3825655849) (lf 3825655849)) (node (lf 48934106488855) (lf 1125993374458789930) (lf 48934106488855) (lf 48934106488855)) (node (lf 69827377979451) (lf 129752439291926) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12148121765) (lf 9372080992216517935150) (lf 9076689890457726533674) (lf 12148121765)) (node (lf 16980091061) (lf 1157552657918656538) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356763) (lf 90170289389594) (lf 138003676356763) (lf 138003676356763)) (node (lf 3408145) (lf 137452242026566) (lf 3408145) (lf 3408145))) (node (node (lf 130304007577765) (lf 9298140900131284402234) (lf 9224471026222716846154) (lf 130304007577765)) (node (lf 5436416071) (lf 1157552659529269298) (lf 5436416071) (lf 5436416071)) (node (lf 1777825) (lf 1107996568403755082) (lf 1777825) (lf 1777825)) (node (lf 3375485) (lf 8781451902290172985366) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 13355835527) (lf 9371873810140984098832) (lf 747687708432056346) (lf 13355835527)) (node (lf 97318524510375) (lf 9150548940839411433544) (lf 97318524510375) (lf 97318524510375)) (node (lf 6040420427) (lf 1157560357721391178) (lf 6040420427) (lf 6040420427)) (node (lf 16712081641) (lf 93468018163726) (lf 16712081641) (lf 16712081641))) (node (node (lf 7600842271574581174410) (lf 9150368779262130241576) (lf 945847192219435046) (lf 7600842271574581174410)) (node (lf 846777897163571364) (lf 9372063014101892137072) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 7583965261) (lf 16509894774) (lf 7583965261) (lf 7583965261)) (node (lf 68177573347380) (lf 7453286324582622838798) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 120409073868939) (lf 9372026947921477763116) (lf 7453286337776762372134) (lf 120409073868939)) (node (lf 34638576115755) (lf 17248206870) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804653068487) (lf 9530605582) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792889672658288700) (lf 13288898630) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101716168335525) (lf 9150485880549023481910) (lf 7748524321546269409330) (lf 101716168335525)) (node (lf 12819292319) (lf 115459727441953) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 134151425589364) (lf 8389369885) (lf 8389369885)) (node (lf 3391789) (lf 137455463252086) (lf 3391789) (lf 3391789)))) (node (node (node (lf 900812294652502150) (lf 9371864809538799108124) (lf 7748380193164053757978) (lf 900812294652502150)) (node (lf 7010555477762724118670) (lf 8855401037858544992332) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082829) (lf 1157560359734657128) (lf 114912724082829) (lf 114912724082829)) (node (lf 61579966644268) (lf 7453160223793056235534) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 7674638256168252850312) (lf 7896107275837910876200) (lf 1125993376337838122) (lf 7674638256168252850312)) (node (lf 65424633159703) (lf 141300801273930) (lf 65424633159703) (lf 65424633159703)) (node (lf 49483795300435) (lf 1125984578365767706) (lf 49483795300435) (lf 49483795300435)) (node (lf 65978684325942) (lf 7748542316153569624078) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 1302559) (lf 7600959373956556062766) (lf 8560199068592405823526) (lf 1302559)) (node (lf 138001528610995) (lf 17248977012) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384921) (lf 10335911962) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186097745982) (lf 130853024677926) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8560118009301034123400) (lf 9150666024534118629430) (lf 7748542346939895201862) (lf 8560118009301034123400)) (node (lf 1515681) (lf 1157522971909570598) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 909820592613048362) (lf 6376054815) (lf 6376054815)) (node (lf 3539273) (lf 945846091768283158) (lf 3539273) (lf 3539273)))) (node (node (node (lf 112711552835723) (lf 6863008537417445982238) (lf 9002812833374113513498) (lf 112711552835723)) (node (lf 11879702701) (lf 9150566958536455831630) (lf 11879702701) (lf 11879702701)) (node (lf 52232104534087) (lf 11007000712) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507191861423) (lf 9002704740385986658318) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 963857191877664902) (lf 9298113868637915480104) (lf 1107994370991112262) (lf 963857191877664902)) (node (lf 105015642742935) (lf 141298653823018) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308438262711230546) (lf 909818393321357350) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 113643749955257345633878072) (lf 9003083042754686468110) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8191210140627843072142) (lf 9371900848231422787630) (lf 9076870032243798425638) (lf 8191210140627843072142)) (node (lf 4094074925) (lf 1157562553255018518) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608357357961290) (lf 747680010911137814) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056889) (lf 115460666966066) (lf 1056889) (lf 1056889))) (node (node (lf 1417261) (lf 8043708259921224646714) (lf 8560235117180634153034) (lf 1417261)) (node (lf 5771952199) (lf 1157540564364312618) (lf 5771952199) (lf 5771952199)) (node (lf 729169) (lf 909835985775837254) (lf 729169) (lf 729169)) (node (lf 3408241) (lf 6567806584643981230102) (lf 3408241) (lf 3408241)))) (node (node (node (lf 42884040622095) (lf 9298086841542593069086) (lf 9224317877447106904090) (lf 42884040622095)) (node (lf 102816619602099) (lf 8855419057754612645974) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717255) (lf 1071934785767456782) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107217) (lf 7305658328797149446158) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 972878685320454280) (lf 9371765739143089799212) (lf 1126029660221554796) (lf 972878685320454280)) (node (lf 8120639529) (lf 747675606019481614) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003799) (lf 1107983373995786290) (lf 65426781003799) (lf 65426781003799)) (node (lf 69277555056698) (lf 11007115290) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 3087335463) (lf 8855355988668131672116) (lf 8781559999676346351658) (lf 3087335463)) (node (lf 9298010295745849426076) (lf 1157559254988521498) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003407790235) (lf 891797398010511386) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408153) (lf 134153975529546) (lf 3408153) (lf 3408153))) (node (node (lf 6936768500368374268044) (lf 9372026955618059157562) (lf 9003083080138081812562) (lf 6936768500368374268044)) (node (lf 12101532535098593321030) (lf 1157560356110778418) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1941737) (lf 1098993767195508818) (lf 1941737) (lf 1941737)) (node (lf 3506557) (lf 8781541974282720559126) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 7305658333200028598407) (lf 9371729699350954491928) (lf 909817295017689114) (lf 7305658333200028598407)) (node (lf 131403519221927) (lf 9298140907827865796680) (lf 131403519221927) (lf 131403519221927)) (node (lf 120410416439435) (lf 1157552661676752978) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712016041) (lf 115458251046926) (lf 16712016041) (lf 16712016041))) (node (node (lf 10035389090458612408334) (lf 8855256902879259574312) (lf 1098969579550310438) (lf 10035389090458612408334)) (node (lf 1499191) (lf 141303619682337) (lf 1499191) (lf 1499191)) (node (lf 14027448525) (lf 801723206171246614) (lf 14027448525) (lf 14027448525)) (node (lf 16980549845) (lf 8781451897892126474254) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983818403978) (lf 9150395804158429397038) (lf 9002812839971183280166) (lf 981886983818403978)) (node (lf 67623924949019) (lf 11141390374) (lf 67623924949019) (lf 67623924949019)) (node (lf 8191327264458147414166) (lf 747675612864626702) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345131228) (lf 15839035500) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 128104984289447) (lf 7896134305132256542774) (lf 8560199075189475590194) (lf 128104984289447)) (node (lf 17114325151) (lf 127554355732584) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 801732002532704294) (lf 14832853149) (lf 14832853149)) (node (lf 3424565) (lf 6567734527049943171094) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11476770955) (lf 9372026939125384740892) (lf 9002758790178584969242) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 9150666036628746534988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062970472298815690) (lf 1157560360003092588) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16980484269) (lf 9076473702282449567758) (lf 16980484269) (lf 16980484269))) (node (node (lf 47830836387863) (lf 8855355982071061905448) (lf 1044932981091532850) (lf 47830836387863)) (node (lf 101717107957927) (lf 141303619846260) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410953392339) (lf 108862658117702) (lf 120410953392339) (lf 120410953392339)) (node (lf 139654621749462) (lf 9224281842053018107918) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 52231030431767) (lf 9371846805035894243374) (lf 9224281855247157641254) (lf 52231030431767)) (node (lf 138001260109995) (lf 747680010172940310) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711885001) (lf 11946524722) (lf 16711885001) (lf 16711885001)) (node (lf 140204578889919) (lf 97867943788586) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 31888924573739) (lf 9372080996614564446262) (lf 9076707920249398837318) (lf 31888924573739)) (node (lf 2105505) (lf 1157536166049300518) (lf 2105505) (lf 2105505)) (node (lf 14967070935) (lf 1098971776962953258) (lf 14967070935) (lf 14967070935)) (node (lf 3391829) (lf 1098968479099158550) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112711552966797) (lf 9150404802561591132190) (lf 7748524308352129875994) (lf 112711552966797)) (node (lf 11879686313) (lf 9298239990318203011150) (lf 11879686313) (lf 11879686313)) (node (lf 52232104534031) (lf 108861047504966) (lf 52232104534031) (lf 52232104534031)) (node (lf 131957436039342) (lf 765702106136264718) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 963870386419851398) (lf 8855419032465845207080) (lf 1071967772995338314) (lf 963870386419851398)) (node (lf 7010591510958326464662) (lf 141302814572648) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269854716114) (lf 1071947979906990118) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775456441) (lf 11007082518) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270353) (lf 9371909855430677545006) (lf 9076599818465178959914) (lf 270353)) (node (lf 8389107757) (lf 747682203089248282) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139091) (lf 909809597496770582) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105593) (lf 134152364916786) (lf 2105593) (lf 2105593))) (node (node (lf 97318390292645) (lf 9371873833230728282170) (lf 8707908148962381332554) (lf 97318390292645)) (node (lf 118210990497927) (lf 1157559256062263338) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827025) (lf 1071965572361470022) (lf 1827025) (lf 1827025)) (node (lf 3506545) (lf 8707628897198181531670) (lf 3506545) (lf 3506545)))) (node (node (node (lf 96216999387271) (lf 9298122870339612098590) (lf 9224416956638909235226) (lf 96216999387271)) (node (lf 12483723443) (lf 9150666042126304673878) (lf 12483723443) (lf 12483723443)) (node (lf 131406606491847) (lf 10335879194) (lf 131406606491847) (lf 131406606491847)) (node (lf 9445818464107210014928) (lf 8781397854696597929998) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 50031738724379) (lf 9297996777246626889772) (lf 1108019659758551156) (lf 50031738724379)) (node (lf 12416639129) (lf 1157522970298957838) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 1062958372838277190) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067032763) (lf 108861986488346) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 96218610196615) (lf 8855392017465150701620) (lf 8707809052178392956970) (lf 96218610196615)) (node (lf 8523341883) (lf 91270472015910) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029609626) (lf 1071941383105658906) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375389) (lf 129756465823826) (lf 3375389) (lf 3375389))) (node (node (lf 1433647) (lf 9298077857433082495048) (lf 9224435013918372233320) (lf 1433647)) (node (lf 119310502125705) (lf 1157552660871446598) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941669) (lf 1071984264059142248) (lf 1941669) (lf 1941669)) (node (lf 3441023) (lf 9002920917566147346454) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 1130630) (lf 7895918111459421437968) (lf 8781695096670051434518) (lf 1130630)) (node (lf 61026049810471) (lf 9298086864632337252424) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874296258696) (lf 1157560357452955718) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66528037642281) (lf 1108016359613055086) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938911367) (lf 9372026940224896368670) (lf 9076897047244492931098) (lf 96217938911367)) (node (lf 1387141674337476658) (lf 9150666044325327929434) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 8781650092566125297806) (lf 13288669254) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867093) (lf 7305676343195658960910) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 49481915809819) (lf 8855355984270085161004) (lf 7748398214159633039398) (lf 49481915809819)) (node (lf 12416524441) (lf 1157554856136638478) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415255) (lf 1071972169162801234) (lf 135804250415255) (lf 135804250415255)) (node (lf 138555311210682) (lf 130852219371546) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 100066833784966) (lf 7896044233139708969014) (lf 8781695107665167712298) (lf 100066833784966)) (node (lf 8523341871) (lf 141299190890546) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 97867541872690) (lf 6241869901) (lf 6241869901)) (node (lf 3408159) (lf 135255500439656) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92919001391241) (lf 9371657643955939688476) (lf 1098968479367594010) (lf 92919001391241)) (node (lf 105015105904783) (lf 9372062992111659581512) (lf 105015105904783) (lf 105015105904783)) (node (lf 119860593516682) (lf 1098993765584617505) (lf 119860593516682) (lf 119860593516682)) (node (lf 1941613) (lf 135249460641806) (lf 1941613) (lf 1941613))) (node (node (lf 97316511015049) (lf 8043618178033072422952) (lf 909820594223661098) (lf 97316511015049)) (node (lf 65424767508503) (lf 2105480) (lf 65424767508503) (lf 65424767508503)) (node (lf 16174948557) (lf 765696608175472666) (lf 16174948557) (lf 16174948557)) (node (lf 2023543) (lf 7748524301755060109326) (lf 2023543) (lf 2023543))) (node (node (lf 103914386186381) (lf 9150404811357684154414) (lf 8560181054193896308774) (lf 103914386186381)) (node (lf 103916399648923) (lf 17248436274) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401673) (lf 945833996469288974) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 93469628776486) (lf 2089087) (lf 2089087))) (node (node (lf 101716168319113) (lf 8043744286519220420662) (lf 9224317890641246437426) (lf 101716168319113)) (node (lf 1564833) (lf 135250937127030) (lf 1564833) (lf 1564833)) (node (lf 14832738461) (lf 1062940780920668198) (lf 14832738461) (lf 14832738461)) (node (lf 3375425) (lf 9076491721079005593622) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11476885643) (lf 8855211861385427648542) (lf 8707628899397204787226) (lf 11476885643)) (node (lf 7583703087) (lf 9372081008709192351820) (lf 7583703087) (lf 7583703087)) (node (lf 1062970472298815628) (lf 1157562559160598638) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 69826572574799) (lf 6567734522651896659982) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118208171548823) (lf 8043708250025619996712) (lf 1125997774384349234) (lf 118208171548823)) (node (lf 135802102669463) (lf 2105484) (lf 135802102669463) (lf 135802102669463)) (node (lf 1744981) (lf 130852890673262) (lf 1744981) (lf 1744981)) (node (lf 139654554370230) (lf 9076743918260092289038) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 122606218076311) (lf 8043708253324154880046) (lf 9224317884044176670758) (lf 122606218076311)) (node (lf 9224227824150620029082) (lf 1157536164975558678) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398212635) (lf 15838838892) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445881521099734106302) (lf 129753781469226) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 96218878664843) (lf 9150485882748046737466) (lf 8781695123058330501190) (lf 96218878664843)) (node (lf 696397) (lf 1157559255793827878) (lf 696397) (lf 696397)) (node (lf 17114587351) (lf 945853787678588978) (lf 17114587351) (lf 17114587351)) (node (lf 3408225) (lf 7305658333195195957270) (lf 3408225) (lf 3408225)))) (node (node (node (lf 918828892453732493) (lf 8855274911780210950174) (lf 9076689881661633511450) (lf 918828892453732493)) (node (lf 16174686353) (lf 9298140914424935563348) (lf 16174686353) (lf 16174686353)) (node (lf 100949364644900102929432590) (lf 90169484050446) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695761) (lf 1044925283033743374) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1261056277933719577) (lf 9298239969427482083368) (lf 1062964971787092050) (lf 1261056277933719577)) (node (lf 9076653868811560468630) (lf 141304022532218) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106587207) (lf 909820592344612906) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854496202495295672) (lf 111060741341206) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 99517413531813) (lf 9298239972726016966702) (lf 8707755008982864412714) (lf 99517413531813)) (node (lf 16980091067) (lf 1157536165243994138) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356819) (lf 1098960781846675478) (lf 138003676356819) (lf 138003676356819)) (node (lf 3514795) (lf 130855172161606) (lf 3514795) (lf 3514795))) (node (node (lf 103915460059277) (lf 9371909862027747311674) (lf 9003083075740035301450) (lf 103915460059277)) (node (lf 117661167575174) (lf 945853783786012705) (lf 117661167575174) (lf 117661167575174)) (node (lf 1810593) (lf 1044946173620453450) (lf 1810593) (lf 1810593)) (node (lf 3449251) (lf 7453286328980669349910) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 13355786375) (lf 7896044212248988041232) (lf 9003083047152732979222) (lf 13355786375)) (node (lf 61026049777679) (lf 9150539933640156676168) (lf 61026049777679) (lf 61026049777679)) (node (lf 50033081294923) (lf 1157554860163170378) (lf 50033081294923) (lf 50033081294923)) (node (lf 65978214719528) (lf 84671925010446) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 6420178585566483398790) (lf 7600842277067709333544) (lf 801732004143317030) (lf 6420178585566483398790)) (node (lf 103915996995749) (lf 9372063002007264231514) (lf 103915996995749) (lf 103915996995749)) (node (lf 7583965263) (lf 15838806124) (lf 7583965263) (lf 7583965263)) (node (lf 68177774944340) (lf 8707628892800135020558) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 102815008776331) (lf 9298122878036193493036) (lf 9076563787469136674854) (lf 102815008776331)) (node (lf 1531963) (lf 1157562552718147598) (lf 1531963) (lf 1531963)) (node (lf 135804116164807) (lf 1099009160089862254) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084829) (lf 11141414950) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10920940896786848227366) (lf 9297996782744185028662) (lf 9224434979833511772202) (lf 10920940896786848227366)) (node (lf 12819325087) (lf 141300533067846) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 127554355822696) (lf 8389369941) (lf 8389369941)) (node (lf 3424553) (lf 135255903092846) (lf 3424553) (lf 3424553)))) (node (node (node (lf 756688309946753158) (lf 8043618171436002656284) (lf 6567788572444494970906) (lf 756688309946753158)) (node (lf 131404458746023) (lf 8855392030659290234956) (lf 131404458746023) (lf 131404458746023)) (node (lf 7315529805) (lf 1157554862176436328) (lf 7315529805) (lf 7315529805)) (node (lf 68726792233005) (lf 6124994650483552600078) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114910844559497) (lf 9371783751342576058408) (lf 1071950180809293866) (lf 114910844559497)) (node (lf 65424633258023) (lf 141298385354790) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948497) (lf 1044919785072951322) (lf 16174948497) (lf 16174948497)) (node (lf 69826975031351) (lf 9002902898769591320590) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 990895282853224602) (lf 8855274920576303972398) (lf 9076689888258703278118) (lf 990895282853224602)) (node (lf 138001394393243) (lf 17248878696) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384981) (lf 1107963583054921742) (lf 14564384981) (lf 14564384981)) (node (lf 69827243663423) (lf 115459861659686) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 8560118009301034123428) (lf 9371909859828724056118) (lf 9003083062545895768114) (lf 8560118009301034123428)) (node (lf 1548449) (lf 765703206922960934) (lf 1548449) (lf 1548449)) (node (lf 8523604059) (lf 1125991175703969830) (lf 8523604059) (lf 8523604059)) (node (lf 3506497) (lf 801730903692165142) (lf 3506497) (lf 3506497)))) (node (node (node (lf 95117487743115) (lf 8855220868584682405918) (lf 7748434236359582302234) (lf 95117487743115)) (node (lf 3288670225) (lf 9298122896727891165262) (lf 3288670225) (lf 3288670225)) (node (lf 44535523139599) (lf 78074721927182) (lf 44535523139599) (lf 44535523139599)) (node (lf 69276749652014) (lf 8559982882616152113166) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 118209782210711) (lf 9371873823335123632168) (lf 1062958374717325382) (lf 118209782210711)) (node (lf 100617327796375) (lf 11007172748) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327672045651) (lf 765703205245239334) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440295481) (lf 9003056021156922195982) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8191075032088930599054) (lf 9371873826633658515502) (lf 9076843010646034153510) (lf 8191075032088930599054)) (node (lf 4094124085) (lf 1157555956185153558) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 16778363002) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105473) (lf 137450362978346) (lf 2105473) (lf 2105473))) (node (node (lf 95669055742090) (lf 9298077849736501100602) (lf 9003083073541012045894) (lf 95669055742090)) (node (lf 47284235075655) (lf 1157522972178006058) (lf 47284235075655) (lf 47284235075655)) (node (lf 17114587295) (lf 1098976175009464370) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 9002758787979561713686) (lf 3514795) (lf 3514795)))) (node (node (node (lf 43433863553039) (lf 9371864810638310735902) (lf 8781596019677272358938) (lf 43433863553039)) (node (lf 3624304691) (lf 9372026969911710318676) (lf 3624304691) (lf 3624304691)) (node (lf 114912858267791) (lf 891790800672309262) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991730552880) (lf 1107975677817045006) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 972865490711134344) (lf 9372080988917983051816) (lf 1126015366570393682) (lf 972865490711134344)) (node (lf 8120639543) (lf 90169483206670) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907539) (lf 891810591881609266) (lf 65427317907539) (lf 65427317907539)) (node (lf 68727731871803) (lf 134150485868566) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 98967590600869) (lf 9371765743541136310324) (lf 9224263843047671382058) (lf 98967590600869)) (node (lf 12684992669) (lf 1157554856941944858) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855819) (lf 747682209934393370) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440913) (lf 115462277578826) (lf 3440913) (lf 3440913))) (node (node (lf 103915460010125) (lf 9371927876426256826426) (lf 8781695129655400267858) (lf 103915460010125)) (node (lf 5973286983) (lf 1157554858552557618) (lf 5973286983) (lf 5973286983)) (node (lf 2105553) (lf 1044950571666964562) (lf 2105553) (lf 2105553)) (node (lf 3391869) (lf 9076599807470062682134) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 11208417415) (lf 9372026932528314974224) (lf 765702106941571098) (lf 11208417415)) (node (lf 97318524510351) (lf 9371909869724328706120) (lf 97318524510351) (lf 97318524510351)) (node (lf 6040436811) (lf 1157562556744679498) (lf 6040436811) (lf 6040436811)) (node (lf 16175145161) (lf 97866064740366) (lf 16175145161) (lf 16175145161))) (node (node (lf 7600842271574581174406) (lf 9371729708147047514152) (lf 1044926384021766182) (lf 7600842271574581174406)) (node (lf 9002857885867424759972) (lf 9372081028500401651824) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965257) (lf 16778330234) (lf 7583965257) (lf 7583965257)) (node (lf 16980582645) (lf 7748434229762512535566) (lf 16980582645) (lf 16980582645))) (node (node (lf 837756402579759242) (lf 9372080991117006307372) (lf 8560090982201348735014) (lf 837756402579759242)) (node (lf 67624193450027) (lf 1343521) (lf 67624193450027) (lf 67624193450027)) (node (lf 122609976533143) (lf 675618018826567694) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792886373586534460) (lf 13557334090) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 92919941079177) (lf 9298059833138968330294) (lf 8560181060790966075442) (lf 92919941079177)) (node (lf 17114325175) (lf 115459727827026) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 135250937217142) (lf 14832853205) (lf 14832853205)) (node (lf 3359023) (lf 738675011350642710) (lf 3359023) (lf 3359023)))) (node (node (node (lf 900812294652559497) (lf 9298086840443081441308) (lf 8560036932408750424090) (lf 900812294652559497)) (node (lf 8781505959783715651750) (lf 8855419052257054507084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629963) (lf 1157562558757945448) (lf 130306960629963) (lf 130306960629963)) (node (lf 68177036410924) (lf 8559964868217642598414) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 7674638256168252833928) (lf 8043681228427855724584) (lf 891810593760657458) (lf 7674638256168252833928)) (node (lf 93694038668630720082395158) (lf 141302814539880) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5772050515) (lf 91270472073254) (lf 5772050515) (lf 5772050515)) (node (lf 69277219209270) (lf 8560199055398266290190) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 17044242358287) (lf 7822320302841473335342) (lf 8781559997477323096102) (lf 17044242358287)) (node (lf 138001528610987) (lf 17248993398) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 1343628) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711701987074490430) (lf 134151559610406) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8560118009301034107016) (lf 9298239977124063477814) (lf 8560199086184591867974) (lf 8560118009301034107016)) (node (lf 2105529) (lf 891803990382395425) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 945849389632077866) (lf 8523604047) (lf 8523604047)) (node (lf 3391821) (lf 1044925283570614294) (lf 3391821) (lf 3391821)))) (node (node (node (lf 95118293082253) (lf 7379517371482252951582) (lf 9076599809669085937690) (lf 95118293082253)) (node (lf 11879702697) (lf 9298140911126400680014) (lf 11879702697) (lf 11879702697)) (node (lf 61028197556295) (lf 91268861460518) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773255855) (lf 9076491716680959082510) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 963870386419859607) (lf 8855401018067335692328) (lf 1126008769500627014) (lf 963870386419859607)) (node (lf 135802505322663) (lf 141300532871238) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771155) (lf 945847190340386854) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775554793) (lf 9076870019049658892302) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270367) (lf 8043744282121173909550) (lf 7453286339975785627690) (lf 270367)) (node (lf 4094074909) (lf 90170288513050) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357961242) (lf 765694409420652566) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056881) (lf 127555295051826) (lf 1056881) (lf 1056881))) (node (node (lf 59926672416811) (lf 8855364999165921312826) (lf 8781596046065551425610) (lf 59926672416811)) (node (lf 5772001351) (lf 1157552658992398378) (lf 5772001351) (lf 5772001351)) (node (lf 106390194915959185433296928) (lf 945864782794866758) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3441009) (lf 7305676347593705472022) (lf 3441009) (lf 3441009)))) (node (node (node (lf 42884040736783) (lf 9371873817837565493278) (lf 8707908122574102265882) (lf 42884040736783)) (node (lf 102266796671155) (lf 9150566962934502342742) (lf 102266796671155) (lf 102266796671155)) (node (lf 113813078204559) (lf 1107963582786486286) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107185) (lf 7453232281387094294542) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269787) (lf 7527109346167288709164) (lf 1099009161968910446) (lf 1269787)) (node (lf 8120639513) (lf 747675612126429198) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907479) (lf 1125997772505301042) (lf 65427317907479) (lf 65427317907479)) (node (lf 68177976049722) (lf 91269800181786) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 3624206375) (lf 9150503893848021368884) (lf 9002920928561263624234) (lf 3624206375)) (node (lf 4228341815) (lf 1157560354500165658) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 909811796520026138) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424537) (lf 135253487173706) (lf 3424537) (lf 3424537))) (node (node (lf 8707709976289488486564) (lf 9298276008120105762874) (lf 9076870056433054236754) (lf 8707709976289488486564)) (node (lf 128107132035271) (lf 1157562555134066738) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007273) (lf 1108000966450266194) (lf 2007273) (lf 2007273)) (node (lf 3359103) (lf 7748542320551616135190) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 92918464454791) (lf 9371765728147973521432) (lf 945846092036718618) (lf 92918464454791)) (node (lf 131403519221903) (lf 9371927884122838220872) (lf 131403519221903) (lf 131403519221903)) (node (lf 119860593524939) (lf 1157554860700041298) (lf 119860593524939) (lf 119860593524939)) (node (lf 15638012073) (lf 127552879132686) (lf 15638012073) (lf 15638012073))) (node (node (lf 1225023082331373585) (lf 9150404808059149271080) (lf 1107976778805067814) (lf 1225023082331373585)) (node (lf 31339772796967) (lf 141296774742030) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448521) (lf 891795198718820374) (lf 14027448521) (lf 14027448521)) (node (lf 16980549813) (lf 9002812826777043746830) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983952621706) (lf 9371756733043346669614) (lf 9076599816266155704358) (lf 981886983952621706)) (node (lf 67623924883483) (lf 17248337958) (lf 67623924883483) (lf 67623924883483)) (node (lf 9076798002144061571222) (lf 765690011374141454) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345131196) (lf 15973253230) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 101716168335497) (lf 8855364996966898057270) (lf 8781560004074392862770) (lf 101716168335497)) (node (lf 96718788214909369626001440) (lf 141302814769256) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832804045) (lf 891803995080278054) (lf 14832804045) (lf 14832804045)) (node (lf 3359031) (lf 7305604289999667413014) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13624254603) (lf 9372062967922403770396) (lf 9076545766473557393434) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 9298239989218691383372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990906280989769868) (lf 1157562559026380908) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15906480301) (lf 9224047654872394416142) (lf 15906480301) (lf 15906480301))) (node (node (lf 47832447000599) (lf 9150503887250951602216) (lf 1062947379601047602) (lf 47832447000599)) (node (lf 101717107957911) (lf 141303754063990) (lf 101717107957911) (lf 101717107957911)) (node (lf 119861130461395) (lf 111061681373258) (lf 119861130461395) (lf 119861130461395)) (node (lf 139654621749430) (lf 8560235084195285319694) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 86441664369572614550798358) (lf 8855355985369596788782) (lf 8560235097389424853030) (lf 86441664369572614550798358)) (node (lf 138001260109979) (lf 1157516373765963798) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564270233) (lf 13288702022) (lf 14564270233) (lf 14564270233)) (node (lf 140204578824415) (lf 108863060230186) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 3087368235) (lf 7527172404258653405242) (lf 9224281872839343685702) (lf 3087368235)) (node (lf 9445588753034933305504) (lf 1157540564095877158) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070927) (lf 1107978976217710634) (lf 14967070927) (lf 14967070927)) (node (lf 3539287) (lf 1107975678353915926) (lf 3539287) (lf 3539287)))) (node (node (node (lf 774704907479523466) (lf 9371765731446508404766) (lf 8560181047596826542106) (lf 774704907479523466)) (node (lf 11879686289) (lf 9372026966613175435342) (lf 11879686289) (lf 11879686289)) (node (lf 61028197556239) (lf 111060070760522) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144046262788145326) (lf 801730903155294222) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1253401) (lf 9150566937645734903848) (lf 1098989370759610442) (lf 1253401)) (node (lf 9076653869361651925158) (lf 141303083008108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134154915848402) (lf 1098969577671262246) (lf 134154915848402) (lf 134154915848402)) (node (lf 9445854497302812360920) (lf 91269531746326) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319071) (lf 8855419035764380090414) (lf 9224173771055123808298) (lf 1319071)) (node (lf 8389107741) (lf 1157516374034399258) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439131) (lf 945838394515800086) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105585) (lf 135251876560946) (lf 2105585) (lf 2105585))) (node (node (lf 97318390292621) (lf 7896161328929044070458) (lf 8781695125257353756746) (lf 97318390292621)) (node (lf 118211393151111) (lf 1157560355573907498) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105567) (lf 1098987170125742150) (lf 2105567) (lf 2105567)) (node (lf 3539313) (lf 8781415873493153955862) (lf 3539313) (lf 3539313)))) (node (node (node (lf 113809185431687) (lf 8855419026968287068190) (lf 8781713113267584204826) (lf 113809185431687)) (node (lf 12483739827) (lf 9372026971011221946454) (lf 12483739827) (lf 12483739827)) (node (lf 122609439662223) (lf 1343624) (lf 122609439662223) (lf 122609439662223)) (node (lf 9445818464107209818288) (lf 9002758783581515202574) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 50031738740763) (lf 9371783753541599313964) (lf 1126034058268065908) (lf 50031738740763)) (node (lf 16711622839) (lf 1157533965415399438) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415315) (lf 1098987169857306694) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578660539) (lf 111061009776666) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 100616656707719) (lf 9150666023434607001652) (lf 8781596028473365381162) (lf 100616656707719)) (node (lf 4228309039) (lf 141298385584166) (lf 4228309039) (lf 4228309039)) (node (lf 9224362949183415074970) (lf 1098962980869931034) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391773) (lf 130855977467986) (lf 3391773) (lf 3391773))) (node (node (lf 26941189349415) (lf 9371864833728054919240) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595147913) (lf 1157554859894734918) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007205) (lf 1099005861823414376) (lf 2007205) (lf 2007205)) (node (lf 3473791) (lf 9076707893861119770646) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 9597689991) (lf 8855220860888101011472) (lf 9003056025554968707094) (lf 9597689991)) (node (lf 34637770743823) (lf 9371873840927309676616) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262142083443769480) (lf 1157562556476244038) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 1108019658147938420) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124955783) (lf 9372062969021915398174) (lf 9224470999834437779482) (lf 113810124955783)) (node (lf 1387172460931514421) (lf 9298239996915272777818) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 8781650092566125265038) (lf 13557104714) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867061) (lf 7453250295785603809294) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 102814874558603) (lf 9150503889449974857772) (lf 8560054953404329705510) (lf 102814874558603)) (node (lf 16711622825) (lf 1157555955648282638) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631495) (lf 1098993766927073362) (lf 122609976631495) (lf 122609976631495)) (node (lf 139654822838458) (lf 134150754304026) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 100067236438150) (lf 8043618185729653817398) (lf 9076843012845057409066) (lf 100067236438150)) (node (lf 8523341855) (lf 108862657576993) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 108862658150470) (lf 8389369947) (lf 8389369947)) (node (lf 3473695) (lf 134156257230956) (lf 3473695) (lf 3473695)))) (node (node (node (lf 110511187435657) (lf 7527028272577902870556) (lf 1107975678622351386) (lf 110511187435657)) (node (lf 131404458746027) (lf 9372081006510169096264) (lf 131404458746027) (lf 131404458746027)) (node (lf 1679437) (lf 1157559258746617938) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 137448483930126) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 97316510998665) (lf 8855274917277769089064) (lf 945849391242690602) (lf 97316510998665)) (node (lf 34638307680295) (lf 11006967841) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027432081) (lf 801725405194502170) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511255) (lf 8560181040999756775438) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 121506572230797) (lf 7600896323561772761134) (lf 8707755006783841157158) (lf 121506572230797)) (node (lf 138001394393267) (lf 17248600134) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901717) (lf 1044913188271620110) (lf 8120901717) (lf 8120901717)) (node (lf 69827243729007) (lf 97867675353126) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 128104447385737) (lf 8855401025763917086774) (lf 8707908135768241799218) (lf 128104447385737)) (node (lf 2105535) (lf 141303754293366) (lf 2105535) (lf 2105535)) (node (lf 9298154428528259072156) (lf 1071947980175425574) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3408193) (lf 9224065673668950442006) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13624369291) (lf 9371720695450234617886) (lf 9002776804577094483994) (lf 13624369291)) (node (lf 3288703017) (lf 8043744299713359953998) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 1157560360539963508) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 7305604285601620901902) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782161559) (lf 8855364989270316662824) (lf 909835987386449990) (lf 118209782161559)) (node (lf 105015642841255) (lf 141297311645718) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385299) (lf 134151425556596) (lf 5973385299) (lf 5973385299)) (node (lf 2039929) (lf 9224317870850037137422) (lf 2039929) (lf 2039929))) (node (node (lf 105014032031887) (lf 8855364992568851546158) (lf 8707908129171172032550) (lf 105014032031887)) (node (lf 9224227824150619963546) (lf 1157540563022135318) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 67626206978075) (lf 15973056622) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445881521099733975230) (lf 130853293113386) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 102815948431499) (lf 9298059835337991585850) (lf 9003056051943247773766) (lf 102815948431499)) (node (lf 5637767240) (lf 1157560355305472038) (lf 5637767240) (lf 5637767240)) (node (lf 14967038111) (lf 1044932979480920114) (lf 14967038111) (lf 14967038111)) (node (lf 3440993) (lf 7453232285785140805654) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1171471) (lf 9297996769550045495326) (lf 8781559990880253329434) (lf 1171471)) (node (lf 8855234388183685070992) (lf 9371927890719907987540) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912858300615) (lf 747675612596191246) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695729) (lf 1062939681543258126) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715094462601) (lf 9372026945722454507560) (lf 1071972171041849426) (lf 101715094462601)) (node (lf 1515577) (lf 10805690382) (lf 1515577) (lf 1515577)) (node (lf 65426915254355) (lf 1044928581165973546) (lf 65426915254355) (lf 65426915254355)) (node (lf 2056315) (lf 115458787917846) (lf 2056315) (lf 2056315))) (node (node (lf 11611218085) (lf 9372026949020989390894) (lf 8781541985277836836906) (lf 11611218085)) (node (lf 12685058221) (lf 945844442769276954) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 1107967981101432854) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 134153707094086) (lf 3547567) (lf 3547567))) (node (node (lf 130303739125901) (lf 8855419042361449857082) (lf 9076870052035007725642) (lf 130303739125901)) (node (lf 117661570228358) (lf 1157540564901183538) (lf 117661570228358) (lf 117661570228358)) (node (lf 1777873) (lf 1071967771384725578) (lf 1777873) (lf 1777873)) (node (lf 3473785) (lf 8560090973405255712790) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 10134610055) (lf 9371864802941729341456) (lf 9076870023447705403414) (lf 10134610055)) (node (lf 91277957943850287122169870) (lf 9298113886230101524552) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 49483258363979) (lf 1157555959674814538) (lf 49483258363979) (lf 49483258363979)) (node (lf 61579698176040) (lf 11007016974) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 7600770206283894702214) (lf 7895990182247599030312) (lf 891803996690890790) (lf 7600770206283894702214)) (node (lf 134702859460787) (lf 9372081016405773746266) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436465169) (lf 15973023854) (lf 5436465169) (lf 5436465169)) (node (lf 68177774944308) (lf 9224137726864941989902) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 120407194820747) (lf 9298140892434703007788) (lf 9224137740059081523238) (lf 120407194820747)) (node (lf 33539064487979) (lf 10066599958) (lf 33539064487979) (lf 33539064487979)) (node (lf 118211661586583) (lf 1108019657879502964) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732019261) (lf 11409850410) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1333122668064800809) (lf 7896107283534492270646) (lf 9224480015829785559082) (lf 1333122668064800809)) (node (lf 17114325179) (lf 111061681578058) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 129753379078252) (lf 6241820701) (lf 6241820701)) (node (lf 3506473) (lf 137454926381166) (lf 3506473) (lf 3506473)))) (node (node (node (lf 900803498022609030) (lf 9297996768450533867548) (lf 7305658335394219212826) (lf 900803498022609030)) (node (lf 131403384938639) (lf 9298113888429124780108) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285802504266) (lf 1157555961688080488) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68177238007884) (lf 6272568603073497448462) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 7674566190327676371080) (lf 7600959370658021179432) (lf 1098971778573565994) (lf 7674566190327676371080)) (node (lf 65424633258007) (lf 141298653790250) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728595) (lf 1071941382837223450) (lf 1728595) (lf 1728595)) (node (lf 69277286588502) (lf 9076689875064563744782) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 8117414157133615939724) (lf 9297996778346138517550) (lf 9224263840848648126502) (lf 8117414157133615939724)) (node (lf 105015911276715) (lf 17248911468) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384969) (lf 1125977981564436494) (lf 14564384969) (lf 14564384969)) (node (lf 69826975227967) (lf 127554489745446) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 8560081976655523119240) (lf 9150566945342316298294) (lf 9076870038840868192306) (lf 8560081976655523119240)) (node (lf 2105533) (lf 1157518573862993958) (lf 2105533) (lf 2105533)) (node (lf 6376087583) (lf 801734201555959850) (lf 6376087583) (lf 6376087583)) (node (lf 3522881) (lf 891802896239738902) (lf 3522881) (lf 3522881)))) (node (node (node (lf 112709673787531) (lf 9297942726354516951070) (lf 8707664928194223816730) (lf 112709673787531)) (node (lf 7583703081) (lf 9371909873022863589454) (lf 7583703081) (lf 7583703081)) (node (lf 61028331806791) (lf 1147016) (lf 61028331806791) (lf 61028331806791)) (node (lf 61580100878382) (lf 8707556835206096961550) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 118209782145159) (lf 8855392010868080934952) (lf 1071965573972082758) (lf 118209782145159)) (node (lf 135801968418983) (lf 11007000705) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852433491) (lf 801732002264268838) (lf 7852433491) (lf 7852433491)) (node (lf 113643749955258445950812216) (lf 9076842997451894620174) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191210140627843104918) (lf 8855392014166615818286) (lf 8781713119864653971494) (lf 8191210140627843104918)) (node (lf 4094124077) (lf 1157559254720086038) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 693636815382593558) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056895) (lf 108863597101106) (lf 1056895) (lf 1056895))) (node (node (lf 102266125508746) (lf 9371864826031473524794) (lf 9076870049835984470086) (lf 102266125508746)) (node (lf 47284235075655) (lf 1157533967294447658) (lf 47284235075655) (lf 47284235075655)) (node (lf 778273) (lf 1107983374264221746) (lf 778273) (lf 778273)) (node (lf 3539297) (lf 9076545764274534137878) (lf 3539297) (lf 3539297)))) (node (node (node (lf 43433863667727) (lf 8855364983772758523934) (lf 9002956948562189631514) (lf 43433863667727)) (node (lf 3892740147) (lf 9298276022413756923988) (lf 3892740147) (lf 3892740147)) (node (lf 131405666967695) (lf 945833996200853518) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225898279994892218925104) (lf 1125990076326559758) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 972878685320454294) (lf 8855220876281263800364) (lf 1071984265669754984) (lf 972878685320454294)) (node (lf 3825639465) (lf 90169483993102) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003847) (lf 909824990391124018) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243499579) (lf 135249997512726) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1368103) (lf 8855274923874838855732) (lf 7748542331546732412970) (lf 1368103)) (node (lf 16980091053) (lf 1157555956453589018) (lf 16980091053) (lf 16980091053)) (node (lf 120410684874907) (lf 765696608443908122) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457297) (lf 127556905664586) (lf 3457297) (lf 3457297))) (node (node (lf 130304812884133) (lf 9150666026733141884986) (lf 8781713144053909782610) (lf 130304812884133)) (node (lf 7047028807) (lf 1157555958064201778) (lf 7047028807) (lf 7047028807)) (node (lf 1712289) (lf 1062964970176479314) (lf 1712289) (lf 1712289)) (node (lf 3416479) (lf 9224173760060007530518) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 13355901063) (lf 9372080975723843518480) (lf 801730903960600602) (lf 13355901063)) (node (lf 131403519221931) (lf 8855419050058031251528) (lf 131403519221931) (lf 131403519221931)) (node (lf 120410416455883) (lf 1044950569250865185) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175145129) (lf 108861181181966) (lf 16175145129) (lf 16175145129))) (node (node (lf 7600842271574514024582) (lf 8855247895680004816936) (lf 1062940782531280934) (lf 7600842271574514024582)) (node (lf 1098981675520925874) (lf 9372081032898448162936) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5436416017) (lf 90170020921366) (lf 5436416017) (lf 5436416017)) (node (lf 16712114389) (lf 8560090969007209201678) (lf 16712114389) (lf 16712114389))) (node (node (lf 981871590655615114) (lf 7600869301964008489006) (lf 8707664934791293583398) (lf 981871590655615114)) (node (lf 32439015923739) (lf 1343649) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804116066455) (lf 693632417336082446) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245805) (lf 14094205010) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 128104447402149) (lf 9371846809433940754486) (lf 8781541989675883348018) (lf 128104447402149)) (node (lf 12819226783) (lf 141301338374226) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 137449960472698) (lf 14832853197) (lf 14832853197)) (node (lf 3457327) (lf 6125012669280108625942) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597722763) (lf 7896161312436369653788) (lf 8707610884998695272474) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 9298140910026889052236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793849485) (lf 1157555961956515948) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980517101) (lf 8707538820807587446798) (lf 16980517101) (lf 16980517101))) (node (node (lf 1237015) (lf 9298059825442386935848) (lf 909824992270172210) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 141303082975340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6040485971) (lf 93469495328810) (lf 6040485971) (lf 6040485971)) (node (lf 136905775308983) (lf 9002920913168100835342) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 52228882915343) (lf 8855337970971087274030) (lf 9002920926362240368678) (lf 52228882915343)) (node (lf 138001528610971) (lf 17249026170) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885013) (lf 11141218342) (lf 16711885013) (lf 16711885013)) (node (lf 140204578889967) (lf 135251071254566) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1400875) (lf 9372026953419035902006) (lf 8781560015069509140550) (lf 1400875)) (node (lf 1450145) (lf 891803994342080550) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 1044928581434409002) (lf 6375989279) (lf 6375989279)) (node (lf 3490127) (lf 1062939682080129046) (lf 3490127) (lf 3490127)))) (node (node (node (lf 112710479126669) (lf 7527091324072197799966) (lf 9224173762259030786074) (lf 112710479126669)) (node (lf 11879702673) (lf 9371927887421373104206) (lf 11879702673) (lf 11879702673)) (node (lf 43435743043599) (lf 93467884716074) (lf 43435743043599) (lf 43435743043599)) (node (lf 139654084813006) (lf 9224065669270903930894) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 963870386017198214) (lf 9150548923247225389096) (lf 945866983428735050) (lf 963870386017198214)) (node (lf 135802505322647) (lf 141300801306698) (lf 135802505322647) (lf 135802505322647)) (node (lf 134705007206611) (lf 1044926382142717990) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775554745) (lf 9224443971639603740686) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 270365) (lf 8855401021365870575662) (lf 8707664936990316838954) (lf 270365)) (node (lf 8389107765) (lf 90170289299482) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357895706) (lf 801723206439682070) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105599) (lf 129754318340146) (lf 2105599) (lf 2105599))) (node (node (lf 59927477723179) (lf 9150512904345811009594) (lf 9002956974950468698186) (lf 59927477723179)) (node (lf 118211393167559) (lf 1157554858015686698) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827037) (lf 1044943974597197894) (lf 1827037) (lf 1827037)) (node (lf 3457393) (lf 7453250300183650320406) (lf 3457393) (lf 3457393)))) (node (node (node (lf 96216999387275) (lf 7896161313535881281566) (lf 8781695098869074690074) (lf 96216999387275)) (node (lf 102266796671155) (lf 9298140915524447191126) (lf 102266796671155) (lf 102266796671155)) (node (lf 131406606491851) (lf 1125977981296001038) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507192074417) (lf 7748380186566983991310) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 32437673631771) (lf 8043618180232095678508) (lf 1108016361223667822) (lf 32437673631771)) (node (lf 12416639157) (lf 1157516373229092878) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 909835985507401798) (lf 65426780905495) (lf 65426780905495)) (node (lf 69277487677498) (lf 93468823470106) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 3624255527) (lf 9371864822732938641460) (lf 9076707904856236048426) (lf 3624255527)) (node (lf 4228341807) (lf 1157562553523453978) (lf 4228341807) (lf 4228341807)) (node (lf 8191345281055680184474) (lf 945840593539055642) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490073) (lf 137452510462026) (lf 3490073) (lf 3490073))) (node (node (lf 8707709976289488486540) (lf 9372062984415078187066) (lf 8781713156148537688168) (lf 8707709976289488486540)) (node (lf 114912455614601) (lf 1157536168196784198) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908901) (lf 1126015364959780946) (lf 1908901) (lf 1908901)) (node (lf 3383707) (lf 8560199059796312801302) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 110510650499207) (lf 9371864807339775852568) (lf 1044925283839049754) (lf 110510650499207)) (node (lf 105015105904807) (lf 9298239987019668127816) (lf 105015105904807) (lf 105015105904807)) (node (lf 981897982156300426) (lf 1071972167417741345) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132506789159081) (lf 129751902421006) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 79724190736521) (lf 9371765736944066543656) (lf 1125991177314582566) (lf 79724190736521)) (node (lf 31339772796951) (lf 1114145) (lf 31339772796951) (lf 31339772796951)) (node (lf 16174948559) (lf 909809597228335126) (lf 16174948559) (lf 16174948559)) (node (lf 139104664330421) (lf 9076599803072016171022) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1286173) (lf 6863008546213539004462) (lf 9224173768856100552742) (lf 1286173)) (node (lf 94902964506261946789871642) (lf 11408850977) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9076770979996205891734) (lf 801718808393170958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513900345000124) (lf 16375906420) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128105521160359) (lf 9150512902146787754038) (lf 9002920932959310135346) (lf 128105521160359)) (node (lf 1564861) (lf 141303083204716) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 909818393589792806) (lf 16980353237) (lf 16980353237)) (node (lf 3359035) (lf 8559982887014198624278) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10403045515) (lf 9372080982320913285148) (lf 9224119719063502241818) (lf 10403045515)) (node (lf 3288719405) (lf 9372026965513663807564) (lf 3288719405) (lf 3288719405)) (node (lf 1062963875027697804) (lf 1099009158747635745) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104127393965) (lf 738675010813771790) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447049751) (lf 9298077839840896450600) (lf 1071954578855804978) (lf 47832447049751)) (node (lf 135802102669491) (lf 141304022499450) (lf 135802102669491) (lf 135802102669491)) (node (lf 14363033811) (lf 115459727884370) (lf 14363033811) (lf 14363033811)) (node (lf 1144050661371592886) (lf 8707809036785230168078) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 86441664369572614550798350) (lf 9298077843139431333934) (lf 8707809049979369701414) (lf 86441664369572614550798350)) (node (lf 138001260044443) (lf 1157518572789252118) (lf 138001260044443) (lf 138001260044443)) (node (lf 16711884953) (lf 13557137482) (lf 16711884953) (lf 16711884953)) (node (lf 140204578824383) (lf 111062083518506) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3892674603) (lf 7822320309438543102010) (lf 8560235114981610897478) (lf 3892674603)) (node (lf 5704884297) (lf 1157552658723962918) (lf 5704884297) (lf 5704884297)) (node (lf 17114587355) (lf 1125993374727225386) (lf 17114587355) (lf 17114587355)) (node (lf 3391835) (lf 1125990076863430678) (lf 3391835) (lf 3391835)))) (node (node (node (lf 918820095555379338) (lf 7600896314765679738910) (lf 8707755000186771390490) (lf 918820095555379338)) (node (lf 16174686381) (lf 9372062995410194464846) (lf 16174686381) (lf 16174686381)) (node (lf 61029271330887) (lf 130851280060526) (lf 61029271330887) (lf 61029271330887)) (node (lf 139654017433774) (lf 891802895702867982) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1261038684137005078) (lf 9298140890235679752232) (lf 1107996570014367818) (lf 1261038684137005078)) (node (lf 9076653869361651925142) (lf 141303217225838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134155184283858) (lf 1107976776926019622) (lf 134155184283858) (lf 134155184283858)) (node (lf 9445854497302812360888) (lf 93468555034646) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319069) (lf 9298140893534214635566) (lf 7453376411968333201450) (lf 1319069)) (node (lf 12685107381) (lf 1157518573057687578) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139083) (lf 1044917586318131222) (lf 138003542139083) (lf 138003542139083)) (node (lf 3416479) (lf 137450899849266) (lf 3416479) (lf 3416479))) (node (node (lf 103915460059301) (lf 8043744288718243676218) (lf 9003056054142271029322) (lf 103915460059301)) (node (lf 117661570236615) (lf 1157562554597195818) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810649) (lf 1107994369380499526) (lf 1810649) (lf 1810649)) (node (lf 3375481) (lf 9076563778673043652630) (lf 3375481) (lf 3375481)))) (node (node (node (lf 113811198713999) (lf 9371927861033094037534) (lf 9224434971037418749978) (lf 113811198713999)) (node (lf 1482805) (lf 9298276023513268551766) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 11141185574) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464106941382832) (lf 9076545759876487626766) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 31887850700827) (lf 7527172396562072010796) (lf 1126035157779693686) (lf 31887850700827)) (node (lf 12416622761) (lf 1157536164438687758) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748119) (lf 1107994369112064070) (lf 119311441748119) (lf 119311441748119)) (node (lf 139654890217690) (lf 115459056353306) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 100617059360903) (lf 9372026952319524274228) (lf 9002956957358282653738) (lf 100617059360903)) (node (lf 4228309023) (lf 141298654019626) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956382669815962) (lf 1125984578634203162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440925) (lf 135254024044626) (lf 3440925) (lf 3440925))) (node (node (lf 26941189349391) (lf 8043708267617806041160) (lf 26941189349391) (lf 26941189349391)) (node (lf 1044953874766045382) (lf 1157555959406379078) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 134156258181284) (lf 1108013061078171752) (lf 134156258181284) (lf 134156258181284)) (node (lf 3506559) (lf 9224281846451064619030) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 10134560903) (lf 9371729694952907980816) (lf 8781713111068560949270) (lf 10134560903)) (node (lf 61027123585067) (lf 7896161336625625464904) (lf 61027123585067) (lf 61027123585067)) (node (lf 1044953874766045320) (lf 1157540566511796298) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 66527500509225) (lf 1126035156169080950) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113811198697607) (lf 9372080983420424912926) (lf 9224480007033692536858) (lf 113811198697607)) (node (lf 101716973740197) (lf 9372026973210245202010) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465229) (lf 14093975634) (lf 5436465229) (lf 5436465229)) (node (lf 66528305913909) (lf 7748398200965493506062) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120407060603019) (lf 9371864818334892130348) (lf 8707628905994274553894) (lf 120407060603019)) (node (lf 16711622809) (lf 1157559254183215118) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068499) (lf 1071984263790706792) (lf 135804653068499) (lf 135804653068499)) (node (lf 2072701) (lf 135250265948186) (lf 2072701) (lf 2072701))) (node (node (lf 1384489) (lf 8855274924974350483510) (lf 9003074050948594499626) (lf 1384489)) (node (lf 12819325111) (lf 108862658322502) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 111061681406026) (lf 6241869853) (lf 6241869853)) (node (lf 3490079) (lf 137454792163436) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110512261177481) (lf 6862963500321660567580) (lf 1125990077131866138) (lf 110512261177481)) (node (lf 131403384971407) (lf 8855365009061525962828) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162635) (lf 1157560358258262098) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930605) (lf 5682272792713718054926) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697043081) (lf 9150422822457658785832) (lf 1044928583045021738) (lf 114908697043081)) (node (lf 65425170161715) (lf 11007172744) (lf 65425170161715) (lf 65425170161715)) (node (lf 16174948553) (lf 891797397742075930) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511223) (lf 8707754993589701623822) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 121508719730829) (lf 7896044228741662457902) (lf 8781541983078813581350) (lf 121508719730829)) (node (lf 103916399583387) (lf 17248632906) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901705) (lf 1071934786035892238) (lf 8120901705) (lf 8120901705)) (node (lf 69827243728959) (lf 108862791794726) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 128104984289417) (lf 9150548930943806783542) (lf 8781713126461723738162) (lf 128104984289417)) (node (lf 1548473) (lf 137449960644730) (lf 1548473) (lf 1548473)) (node (lf 6376087639) (lf 1098969577939697702) (lf 6376087639) (lf 6376087639)) (node (lf 3440961) (lf 747687708163620886) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13624500363) (lf 6862972508620426952734) (lf 9076563780872066908186) (lf 13624500363)) (node (lf 3288702993) (lf 8855401038958056620110) (lf 3288702993) (lf 3288702993)) (node (lf 44535523139655) (lf 1157562559563251828) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856700463) (lf 7453178238191565750286) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 100615985488007) (lf 9150512894450206359592) (lf 945864784405479494) (lf 100615985488007)) (node (lf 105015642841239) (lf 141297580081178) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327403610195) (lf 135250937184374) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528440393833) (lf 8707908115977032499214) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 122606218043535) (lf 9150512897748741242926) (lf 8781695105466144456742) (lf 122606218043535)) (node (lf 9224218816401005428890) (lf 1157552657650221078) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909905995) (lf 16375709812) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445881521099197104318) (lf 134151828045866) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 102816082649227) (lf 9371846811632964010042) (lf 8781713137456840015942) (lf 102816082649227)) (node (lf 1630279) (lf 1157562554328760358) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 1062947377990434866) (lf 17114587343) (lf 17114587343)) (node (lf 3473761) (lf 8560036930209727168534) (lf 3473761) (lf 3473761)))) (node (node (node (lf 25840603766799) (lf 9371783745845017919518) (lf 8560235090792355086362) (lf 25840603766799)) (node (lf 1466419) (lf 9150666041026793046100) (lf 1466419) (lf 1466419)) (node (lf 131405666967755) (lf 765690011105705998) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991999184944) (lf 1071946880798015502) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 119307280507017) (lf 9298275998224501112872) (lf 1098993768806121554) (lf 119307280507017)) (node (lf 3825655861) (lf 1157507577135939598) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254343) (lf 1071950178930245674) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827377979483) (lf 127553416003606) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12148088997) (lf 9372062977818008420398) (lf 9002902914162754109482) (lf 12148088997)) (node (lf 12685058205) (lf 1157540563290570778) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356811) (lf 1125982379610947606) (lf 138003676356811) (lf 138003676356811)) (node (lf 3383707) (lf 135253218738246) (lf 3383707) (lf 3383707))) (node (node (lf 97318390243469) (lf 9150566947541339553850) (lf 9076897073632771997770) (lf 97318390243469)) (node (lf 1646665) (lf 1044932977064558625) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 1098989369148997706) (lf 2105561) (lf 2105561)) (node (lf 3506553) (lf 8707664925995200561174) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 11208351879) (lf 9150512881256066826256) (lf 9224480004834669281302) (lf 11208351879)) (node (lf 91277957943850287122137102) (lf 8855401035659521736776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5235114059) (lf 1157559258209747018) (lf 5235114059) (lf 5235114059)) (node (lf 65977744687144) (lf 91268994875406) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 7600842263877932630150) (lf 8855220874082240544808) (lf 909818395200405542) (lf 7600842263877932630150)) (node (lf 134702322573477) (lf 9298276037806919712880) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448841) (lf 16375677044) (lf 5436448841) (lf 5436448841)) (node (lf 65978550091828) (lf 7305712371992677990414) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 120409073901723) (lf 9150666019036560490540) (lf 7305712385186817523750) (lf 120409073901723)) (node (lf 67624059232299) (lf 10067386390) (lf 67624059232299) (lf 67624059232299)) (node (lf 135804116164759) (lf 1126034056389017716) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672658419772) (lf 11946721330) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 97318121824421) (lf 8855337975369133785142) (lf 7453376416366379712562) (lf 97318121824421)) (node (lf 12819292335) (lf 141300801503306) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 130852890706030) (lf 8389369933) (lf 8389369933)) (node (lf 3522857) (lf 137455329034356) (lf 3522857) (lf 3522857)))) (node (node (node (lf 900812294115631238) (lf 9371783744745506291740) (lf 7453232287984164061210) (lf 900812294115631238)) (node (lf 131404458745999) (lf 9371900864724097204300) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323595) (lf 1157559260223012968) (lf 130306155323595) (lf 130306155323595)) (node (lf 68177238007852) (lf 6567716508253387145230) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 7674638256168252850316) (lf 7822320299542938452008) (lf 1107978977828323370) (lf 7674638256168252850316)) (node (lf 65425170161703) (lf 141300532838470) (lf 65425170161703) (lf 65425170161703)) (node (lf 50033618231379) (lf 1098962980601495578) (lf 50033618231379) (lf 50033618231379)) (node (lf 69277286588470) (lf 9224263827654508593166) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 990895282853224588) (lf 9371783754641110941742) (lf 7748542329347709157414) (lf 990895282853224588)) (node (lf 105015911276699) (lf 17248927854) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885015) (lf 10067476502) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186634616894) (lf 129753513033766) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8560118005452542083208) (lf 9298140897932261146678) (lf 9224480020227832070194) (lf 8560118005452542083208)) (node (lf 1515697) (lf 801731996492808225) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 891806194103533610) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 909817294749253654) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112710479093899) (lf 9371729702649489375262) (lf 8781451904489196240922) (lf 112710479093899)) (node (lf 7583703057) (lf 8855419053356566134862) (lf 7583703057) (lf 7583703057)) (node (lf 44535523106831) (lf 82472768438294) (lf 44535523106831) (lf 44535523106831)) (node (lf 69276682272814) (lf 8781343811501069385742) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 819742003801809030) (lf 9150539916047970631720) (lf 1098987171736354886) (lf 819742003801809030)) (node (lf 135801968418967) (lf 17248321676) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852499029) (lf 891803994811842598) (lf 7852499029) (lf 7852499029)) (node (lf 113643749955258445145505848) (lf 9224416950041839468558) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8191210140627843104910) (lf 9150539919346505515054) (lf 9003083055948826001446) (lf 8191210140627843104910)) (node (lf 8389107771) (lf 1157560354231730198) (lf 8389107771) (lf 8389107771)) (node (lf 67626072629275) (lf 90170020954134) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056893) (lf 111062620389426) (lf 1056893) (lf 1056893))) (node (node (lf 102266259726474) (lf 7896134307331279798330) (lf 9224444002425929318470) (lf 102266259726474)) (node (lf 5235081287) (lf 1157536166317735978) (lf 5235081287) (lf 5235081287)) (node (lf 761937) (lf 1125997772773736498) (lf 761937) (lf 761937)) (node (lf 3375473) (lf 9224119716864478986262) (lf 3375473) (lf 3375473)))) (node (node (node (lf 25290780835855) (lf 9150512888952648220702) (lf 9076743924857162055706) (lf 25290780835855)) (node (lf 3892756531) (lf 9372081013107238862932) (lf 3892756531) (lf 3892756531)) (node (lf 122609439695047) (lf 1044913188003184654) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507192107241) (lf 6567788565847425204238) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7969822190145161576584) (lf 9297942734051098345516) (lf 1126027461198299240) (lf 7969822190145161576584)) (node (lf 8120639541) (lf 141298251186190) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 1044932979212484658) (lf 47834326425623) (lf 47834326425623)) (node (lf 69277555056730) (lf 137449020801046) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 30239724216359) (lf 9150485879449511854132) (lf 8560199070791429079082) (lf 30239724216359)) (node (lf 16980091037) (lf 1098962979258638362) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855771) (lf 801725405462937626) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490065) (lf 130855440597066) (lf 3490065) (lf 3490065))) (node (node (lf 130303739076749) (lf 9298239979323086733370) (lf 9076861049233799479378) (lf 130303739076749)) (node (lf 7047094345) (lf 1157559256599134258) (lf 7047094345) (lf 7047094345)) (node (lf 9445732885817342951584) (lf 1071972169431236690) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473789) (lf 7453376400973216923670) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 13356032135) (lf 6862972505321892069400) (lf 891802896508174362) (lf 13356032135)) (node (lf 97318524477583) (lf 9150566955237920948296) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813212455051) (lf 1044950573076250706) (lf 113813212455051) (lf 113813212455051)) (node (lf 16712016073) (lf 111060204470286) (lf 16712016073) (lf 16712016073))) (node (node (lf 1187857) (lf 7379517376979811090472) (lf 1071947981786038310) (lf 1187857)) (node (lf 1098981675520925860) (lf 141303082745889) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7583965201) (lf 765694409152217110) (lf 7583965201) (lf 7583965201)) (node (lf 16712114357) (lf 8707664921597154050062) (lf 16712114357) (lf 16712114357))) (node (node (lf 981886983952629915) (lf 7822230230848925761582) (lf 8781451911086266007590) (lf 981886983952629915)) (node (lf 67623924949035) (lf 2105508) (lf 67623924949035) (lf 67623924949035)) (node (lf 9076798002144061571270) (lf 90169484083214) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067180221) (lf 15570600040) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 97318121824393) (lf 9371864823832450269238) (lf 7748542335944778924082) (lf 97318121824393)) (node (lf 17114325167) (lf 127554355527713) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 765703205513674790) (lf 16980353243) (lf 16980353243)) (node (lf 3391797) (lf 6272586621870053474326) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10403029131) (lf 9371927859933582409756) (lf 8781397861293667696666) (lf 10403029131)) (node (lf 8781505959783715651726) (lf 9371927886321861476428) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871693) (lf 1157559260491448428) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177933) (lf 8781325797102559870990) (lf 16175177933) (lf 16175177933))) (node (node (lf 30238650343447) (lf 9371846801737359360040) (lf 945853789289201714) (lf 30238650343447)) (node (lf 93696104730989123407757334) (lf 141303217193070) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6040502355) (lf 97867541839922) (lf 6040502355) (lf 6040502355)) (node (lf 140204310192311) (lf 9076707889463073259534) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 34636696838159) (lf 9150485876150976970798) (lf 9076707902657212792870) (lf 34636696838159)) (node (lf 102816351084699) (lf 141298251251734) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368537) (lf 11409653802) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889951) (lf 137450094542886) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 32438747504683) (lf 9372062982216054931510) (lf 9002920943954426413126) (lf 32438747504683)) (node (lf 2105521) (lf 1157533967026012198) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 1071950179198681130) (lf 8523603999) (lf 8523603999)) (node (lf 3539279) (lf 1071946881334886422) (lf 3539279) (lf 3539279)))) (node (node (node (lf 112711552868493) (lf 7896026205547059920926) (lf 7453376403172240179226) (lf 112711552868493)) (node (lf 16174686383) (lf 9150666037728258162766) (lf 16174686383) (lf 16174686383)) (node (lf 61029271330891) (lf 97865931227186) (lf 61029271330891) (lf 61029271330891)) (node (lf 139654084812974) (lf 747687707626749966) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 7896026205551489900678) (lf 9371909852132142661672) (lf 1044946175231066186) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 115458116829217) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269854716114) (lf 1062940780652232742) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775456473) (lf 9224480000436622770190) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270361) (lf 9150548926545760272430) (lf 8781451913285289263146) (lf 270361)) (node (lf 4094009373) (lf 141298251284506) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 891795198987255830) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105597) (lf 130853829984306) (lf 2105597) (lf 2105597))) (node (node (lf 1351139265865973805) (lf 9298086856935755857978) (lf 9076743951245441122378) (lf 1351139265865973805)) (node (lf 113812943986823) (lf 1157555957527330858) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827033) (lf 1062958373106712646) (lf 1827033) (lf 1827033)) (node (lf 3482023) (lf 8560054944608236683286) (lf 3482023) (lf 3482023)))) (node (node (node (lf 87420906365063) (lf 8043744273325080887326) (lf 9003056027753991962650) (lf 87420906365063)) (node (lf 12215287987) (lf 9371927891819419615318) (lf 12215287987) (lf 12215287987)) (node (lf 131405532717199) (lf 10067443734) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507191877809) (lf 8560036925811680657422) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50029859676187) (lf 8855274919476792344620) (lf 1126030759733182574) (lf 50029859676187)) (node (lf 12416639145) (lf 1157518572252381198) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038389123694614) (lf 945864782526431302) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204713140411) (lf 97866870046746) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 100617059377319) (lf 8855364995867386429492) (lf 8560235099588448108586) (lf 100617059377319)) (node (lf 4228341791) (lf 91270471270433) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675162) (lf 1044919785341386778) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522841) (lf 127557442535506) (lf 3522841) (lf 3522841))) (node (node (lf 8707709976289488437388) (lf 8855355999663247949896) (lf 9076861061328427384936) (lf 8707709976289488437388)) (node (lf 128107668906183) (lf 1157540566243360838) (lf 128107668906183) (lf 128107668906183)) (node (lf 2007277) (lf 1062977064804384872) (lf 2007277) (lf 2007277)) (node (lf 3408255) (lf 8781559988681230073878) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 92919001325703) (lf 9372026936926361485336) (lf 1062939682348564506) (lf 92919001325703)) (node (lf 96218744414351) (lf 9372026963314640552008) (lf 96218744414351) (lf 96218744414351)) (node (lf 113263389532298) (lf 1071972168693039186) (lf 113263389532298) (lf 113263389532298)) (node (lf 136904835670185) (lf 130851414065166) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97316511015053) (lf 7379535391378320605224) (lf 801734203166572586) (lf 97316511015053)) (node (lf 65424767508531) (lf 1319048) (lf 65424767508531) (lf 65424767508531)) (node (lf 14027448465) (lf 90170289356826) (lf 14027448465) (lf 14027448465)) (node (lf 16443416757) (lf 9224173755661961019406) (lf 16443416757) (lf 16443416757))) (node (node (lf 10478164998020239958042) (lf 7600878309163263246382) (lf 7453376409769309945894) (lf 10478164998020239958042)) (node (lf 94905178124558541550665754) (lf 11409825834) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061472918) (lf 891790800940744718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513899808129212) (lf 16510124150) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 128104447402121) (lf 9371873831031705026614) (lf 9076707909254282559538) (lf 128104447402121)) (node (lf 1564857) (lf 141303217422446) (lf 1564857) (lf 1564857)) (node (lf 14832803997) (lf 945847190608822310) (lf 14832803997) (lf 14832803997)) (node (lf 3391803) (lf 8781343815899115896854) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11476787339) (lf 6420241643651337650206) (lf 6567806586843004485658) (lf 11476787339)) (node (lf 3288719401) (lf 9298276018015710412876) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132620) (lf 1157559260625666158) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135039063399170220) (lf 6125012664882062114830) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 47282624069655) (lf 9371864816135868874792) (lf 1098976176620077106) (lf 47282624069655)) (node (lf 101717107859607) (lf 141296774774798) (lf 101717107859607) (lf 101717107859607)) (node (lf 14631469267) (lf 127554355789928) (lf 14631469267) (lf 14631469267)) (node (lf 136356019486902) (lf 8781596013080202592270) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 86441664369572614550765582) (lf 7822347324439237607470) (lf 8781596026274342125606) (lf 86441664369572614550765582)) (node (lf 7010609527555859234970) (lf 1157522970835828758) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1794139) (lf 14094008402) (lf 1794139) (lf 1794139)) (node (lf 140204310388959) (lf 115460130095146) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3892690987) (lf 8043681238323460374586) (lf 8781596043866528170054) (lf 3892690987)) (node (lf 630857) (lf 1157554857747251238) (lf 630857) (lf 630857)) (node (lf 14967070879) (lf 891810592150044722) (lf 14967070879) (lf 14967070879)) (node (lf 3490139) (lf 6272640665065582018582) (lf 3490139) (lf 3490139)))) (node (node (node (lf 918828891648401546) (lf 7896044219945569435678) (lf 8781541976481743814682) (lf 918828891648401546)) (node (lf 11879653521) (lf 9372081009808703979598) (lf 11879653521) (lf 11879653521)) (node (lf 52232104501263) (lf 9530572814) (lf 52232104501263) (lf 52232104501263)) (node (lf 1974385) (lf 909817294212382734) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028833030774806) (lf 9371927866530652176424) (lf 1126010968523882570) (lf 10330573028833030774806)) (node (lf 9076626847213796245654) (lf 134149814779937) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134155184308437) (lf 801734201287524394) (lf 134155184308437) (lf 134155184308437)) (node (lf 9445854497302812229816) (lf 97866601611286) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319065) (lf 9371927869829187059758) (lf 7748524317148222898218) (lf 1319065)) (node (lf 12685107373) (lf 1157522971104264218) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139035) (lf 1062931984827645974) (lf 138003542139035) (lf 138003542139035)) (node (lf 3449251) (lf 111063962566726) (lf 3449251) (lf 3449251))) (node (node (lf 95119232770189) (lf 9150548933142830039098) (lf 9224416983027188301898) (lf 95119232770189)) (node (lf 963883583378350214) (lf 1157533967831318578) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1810641) (lf 1126008767890014278) (lf 1810641) (lf 1810641)) (node (lf 3408249) (lf 9224137731262988501014) (lf 3408249) (lf 3408249)))) (node (node (node (lf 113810124955787) (lf 9150666011339979096094) (lf 9003083049351756234778) (lf 113810124955787)) (node (lf 64325255864371) (lf 9372062999808240975958) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092566125297862) (lf 11409621034) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445818463007429755056) (lf 9224119712466432475150) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 405355854314045467) (lf 7896107278036934131756) (lf 7305676356389798494246) (lf 405355854314045467)) (node (lf 12416622745) (lf 1157540562485264398) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 1126008767621578822) (lf 135804250415303) (lf 135804250415303)) (node (lf 139654890217658) (lf 127553684439066) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 100067236446375) (lf 9372080995515052818484) (lf 9076743933653255077930) (lf 100067236446375)) (node (lf 8523341879) (lf 97867541135393) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 91270472106022) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 137453047332946) (lf 3490077) (lf 3490077))) (node (node (lf 34637770743847) (lf 8855365006862502707272) (lf 34637770743847) (lf 34637770743847)) (node (lf 972891882211819656) (lf 1098987168514752545) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1908841) (lf 1126027459587686504) (lf 1908841) (lf 1908841)) (node (lf 3539327) (lf 8707809041183276679190) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p39724 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc4179889d0052206a98bd307156a30ac1fd87550eb626d498a86670fa61d7c3f08759136e1d2c2f385e10da21a0426f4667a60e1d543ad89b50e9617ac2f085db0cda199c248848b092e19044cb899f1012110c04e8484a62b0934127889d004e2022989c5e707720ecc0785311892e026a987c54f180d4c361aa8712a6170d6c2c886d10e261f7c984c7ed0fd54c16982896aa60f17dc98387550eb226dc3ab89b907660eb42fc829312d61a145d0530787660eb413b85f9052d4c160b18296a6071d943bb530196661b1c59552ff988e2f6418b8beea5fb179c1dc83b301da001c07852fb8bc20ee41d6812ea5f3010c00152f7875a0e948ff8342a5eb0cec13d52f3980a114c62152f1807a046a977c11100054bb619d8112a5d71d5c3aa86fd0ade47fa974c3b7074a005c0088230a5cf0aa40ba52e5876e0e94009800d04614b8e28683e4a5c300541f252df807a000a085c38b0216053a2c3c5870b4e4ac69588120a57f176c3aa92bea5bb0e942ed814e820b041400152db806e017a96cc36725af057409552d58eaa1d6c32b52d3897a15d2968c25103e919fe3ad84a70cfd4b3e15682b11b314b363ad867ea5972c5c58a83baa593105424052c78f4a0e6a962c6610c994b0e1008170a5574aac1cd52c187ae000a95fc65709094af61548f34a57700dc02d52a9a5521de295cc31704dd4ade3b287cca56b05dc16c52b38ebe1f82958c5d30ef61fb43e1428386e60a0a957c15d0b46016409647b98fda1ee23e4c7630f92174a956c5d709014a0617386ab07364a04955c7a325531fd43f952a3a1d6152c86f428386960b9c134839b25460a0a953c7ed0f2d4a960d8801708094a8e3cb87ed0f494a86198929f858a09ea565cacf15960eea94ec25906ca058c0f84ba7870e073a3cccba717520eea3bec121050a1df43f18798a537058c1b28292a5330d9412c83baa52f17e421c40e982be03a20a4c15b02912c6e22a83ce96332c6458d83ba8b4316843904bc997962f241dd52958e7a195a5d5cbab175a0eea949c017000549ce14c81f903092c8614c9272963f2c7c59083baa523166c26f528f82be03ba946c15b07160522945c4ef07a14a2628584c0a50f1fd43ce52858672073a941c7350d854a063a68732a4ff1d3c2c8839b02421e9493ec7ed0ef549ee3a9866b07361f543eb87a8a4f31d3c3a9862e8fa31fb43e852778072077c02d527580020f92939c30b04f524f63ad87570eaa297c3228a5891db1d5c476893ca48f080c1058af6914b17ac1dc83b700ae02ba44fc75b0eb2229c44f8601114947fe0b6875b0eae1d541db83a523fe491c37f83390caa195c1188081010e000a938c201037d498600180050361493e3ad875924c1491e8ff816d0eb61d643ab87550bc2176c92386fd0dfe490c32a86b90d760c2c2ba844509c20a64238826f07a62f7a923d1ff02da1d6c3ab87550bc2176c1dc83b3075a0e9416d86550cae1bf437f853f06160cfc113814f248e48fc5af8af9249e15d49368b3f249304cc0815247874a47fc3aa875b0cae0eb43ab86ff067e089c0b683b305b62fc48ff87550eb6195c0fc81752492491a937c5f5174949262ed83a50772053c8ff87570eaa1bfc18586fd0a7e1d6c32a924924db17ac2ed856b090249ae286801501b149a622a8412a4cf04c406c49b18eb61d6430286071361493e222856b08e2493c5f252618c0a181c53c524f97be481627683d2a3ff1d5c3aa86fd0eae1d5429f9205249e1bfc930833923fe308492f9265987e48be2fd8b9ea3ff05b4185922f17a247fc0df522f861648bc29f9209096a498e2668bd8a45f0c2c2fd922ea4c349842fd8b82a4c32f945f7925f899a12d24cdc6490c8a266a92ec7590eaa0a6415586bd1889496e27084b6a4b313b425b5257800e000a92ac68504d9494e34484b4a4a31d6c3ac8755136e26c4321899ca49f481429f87590eae1d5437f830b04de0a6415586bb24934924613524d9872492e2fc8ba4a4931d643ab826d096a09f426186a1245549161058174a457133462252058a7e05b43ab875507660e942b586ff061648ac19c924305b64814922807f04de491e1559240a48b491491f8c10a48b104c91f92339882114c601520582da0e941d9924305b614fc919807f240948ce5f68be10a7e48cc5f08bed240a104c222845b07ca004457c52338a7e179c2ed851f0826116c57c803f0826116c9198af8a4871d643aa83b3074a1ae435d850f05b149061548b4ea47f0aac137523d813a001491dc035011d48e63018c08a46f1aac4b352358d5648c63548a5c91df00d491948ed8eb61d5c47788eca4570c2c91592310a7e48245e7922917a948ce0088002a46317e4917d20916f948ae915922d8bf22e7a915cc0d0a7e30d4914c4290821489e14c8174a44b1d643aa850b0d71488e18a826ea44300d490fc09d011d01fe2f585db002a14341f280d9090601fc00148ef8eb61d5c314862b12c523b6477862511d948760068002a43700d490cc0050005485e01a8002922b1d643ab8915128e1a144a4521594aa191452752138d720b3c28c52118a1a1302907c45307a548365a582031679482e3ad87550442195a904c203037d481e5e98203185948165f68be117be480e2298412a4030b3435d51ff9842080c5dd51fd8bd6179c8fdc3d507f9) (ReplayFast.packedGroup 6 0x6c40481a88493004c00141638eb21d54520875b147a058c45f860300a62e6a0b1c05302c60edc1d981b30356002412443558c022e6a124c71300a6075e3c7800282c7014c38987550eb229043ab8a430eb628f41db83b3120e189c61586010c0627ec45f81b3004e047441892fb0eb61d5451e880d092e1c4c3ab8a43120e189c54b83590492014c3a5805f0fc2026c01c803b006e1da43e3875d0fd61c3a029c7130eaa1d64520875714861d6c51e8053117e180c0b189070c4e17d4615416382d21d643aa8a410eb628f402988bf0c061d5c52189750d0a17ec2fa8c2e80a71d543ac8a410eae290c3ad8a3d0e96014c4fd84930c02058c0b2890682c70924313835903ae19b43e8879080a71d543ab8a430eb628f40298027101a0564127849701361da43ae879106aa25d40b189070c4e0d640eb43558eaa014c014881d004e20343ac8a410eae290c342835480a71c4c3aa875914821d5c521875b147a014c342897502c61e923b8c5eb07720edc0318061006a02c2029c81b0eb21d545208757148617ac1dc83b70ee22034058803500a620c4030859106b6058c4ba82ef0efb05543be405390361c4c3aa875714861d6c51e80530f4b241c3138ab48ee3206c2f083b9075a025c3b8816300c6017c3cbc03702551dc63aa85e707720ecc4ba882906ab1d643aa8a410a520bbc3ab8a4306aa1d6c51e8497049e05643a585db07720e9414287970eba1da43b887a50132037c1cd8065016a04dc0a8886a90371c4c3ac875514821d5c521875b147a0edc1d983ad103617fc300860313f622fc4b5880d11e205644ca81f502c625d41aa89a10362482c5978661165926861778029103a14a40718285254e1dc24cfc5eb0bce0edc1d980212549265e00b81b0932b1d543ad8a3d0e261d5c52189070c4e2b6a478c7550eb229043ad8a3d103618044fd8603117e25ac3898757148617841dc83ad0d0a25d40b18907023a23c24b5c5eb07720edc01380b291e304bc418489d8eae1d541558c4910b71bfc19e91fe8fcb1f94368481b8bea2b623f7cbbf0f670b6c3afc2ab003d1c4e2fb87130eae1d6c3aa87591482290c51e85eb0bce17843d98683145e1d7c2f884d715b21b1c30089fb07fa48945d2475f8eae1d7c3ad81690c7d1ece3898ae08ebf1c4c3ab87550eb2290452189750bee1a1457047138eae1d6c31f86230eaa1d645208a43147a1d2c2f083b9075a07bc0f2875f0fc217c43d9897506aa0bbc2fb8bd9185e2a64300860313f622fc0138021101a093c24b809b0ed21db43ae87610fd61ea4389870f073616441898831025604144e647b38bee1d5c3ad863f03de1eca3f0c7590eaa29043ab8a4307660eb43408685052e25d23e9c77b0fda1dc23afc7590eaa29043ab8a430ebe1a1440d89748ebf1d5c3ad863f03de1d541db83b30be206cc45f87570eb618fc31187590eaa29045218a3d0e960bc412686030ebe014c418859106b64c2c38985d10fde19b43b087d48ebf1d643aa8a410eb628f4301824d05e2188c3a585e707720ecc40684970cda1f4c3af87e10da214a4414c0f11039206e3ab83b30eb618fc0f783ad0d020a5a404c00f01611f1e37287550eae290c2f085db075a0e941a28579139a1bac51b47b387660eb414b478f876e0eb40fb803903e5047608e81d10c4e018c56d4669955e0fb45594667801e000a279c3b707664982027c7650f1d007e027801f085b179c2f084de809f17cc34087550eb626d43ac89b7009e26543008527260e1d5c4dc85eb0bc230ac313862511e2265c221805700b22024414842d05e20bbc44e896b02c62e6a00fc7570eaa26e43ac89b713421a0c3ad89b5009e265430093070bd617841d983ad077a265c221801f0be630dc31388f100ae0164404882909e60bc417793051139007e2f085eb260e1d543ab89b90eb626d40278995077a265c221843900761d644db8601076e0ecc615862711e2015c02c8809105213cc17882f305de227440d896b02c606cc00f8002885b1d5c3aa89b906b616443ad89b5092e093c0ac8759136e1d2c1dc842c89e71d5c3aa89b906b616443ad89b5092e093c0ac8759136e1d2c1dc86830a4a10b636887df0fc21d743af877b0ed61f1408f80990ba603cc09a806525ba216a027c5eb0bce199c2ff84070eaa1d6c4da8759136e199c301889d0bfe4c1c3ab89b90e964c5498c8029004e206c40481570a52125c02789970b1e189404d87690ed61db43b7875d0ebe1d843b187b30ee61f1c3ec842d01c2174c3348457133e47f44d586bd09e630e2027c7550eb626d43ac89b70cce180c44e8027101200a440d802126324c5498385eb0bc2013c2214139808a000a027c7550eb626d424b8759136e14a40ab809b0ed21dac3b6875d0ebe1d843bd87730f521f1c07081391052013c0014139816a1d5c3aa89b90e96176c1dc83a50b220d6c2e9811f073604e4079814d10b5199e98387550eb626d43ab89b90bd6178433386270c4a23c44cb844300ae0164404882902b2093c2c8835b26221da43ae877b02414c4602b880902b24c42333d3070eaa1d644db875b136a1d5c4dc874b156a30ac1fd93150cce1f4c3af87e126324c5c4d086830a4a1b4298bc7550eb226dc9838ab5263230ac1fd875b136a4c5433387d30ebe1e2c98b8529103600a40c6889ca633)) (q (ReplayFast.packedGroup 6 0x2e63ab8755144a0ee42ed83a502a2221c4ba8821117e02e45a348bf8eb61d6431081a50eaa1d5c4ba88210bb60e941dc8151110e289459b80b982a61d5c3aa8759152a149c03b86010e96179c2ed82f301722a0428f86a312d61b3a455c4df14dd20de24282390eae1d5452f807712d2191c3ab875514be1d6c4b4865b00d62c12417c069153500763ad8759077217ac1db80b1003a006c3104099849e125c04c43558eb21d5435c40218eae1d542fd85f70be60d5448981d70eae1d543ac8a9500ee17ac2f38b2b0c02180c51288eb0042101a3b8c56d08410d563aa87570bf617cc3b18759152a0ee42f585e70bc20edc1d983ad105e0d5409580370006002c00483fd03561dc2417c7570eaa1d6454a85eb0bce0edc1d981b3080e1dc63b68b9a86ab1d8c2fd85f303a217dc2f585e10ee210e401d805b0eae1d543ac8a9500ee0d542fd85f30eae1d543ac8a9500ee009c475860317351dc60e887570eaa1d6454a807714861dc40318629185618043018a25004e23aa1aac3551449208e03b87570eaa17ac2f383b7076606cc20288eb117e28923cbc4b7184d1da60a082388ec71d6c3ab87970ed217ac2f0876281f303e441b882f01f6208a07cc0f910ce03dc4f5488396da19845b448398eae1d5437f481f88e6108a3efc7df103e0c6418d8bca903f2f7418a8bf2902703ec5ba47e18eae1d542f085db0dfe15e23efcb5d16ea0c5c5af47dd8eb61d5c3b4c76900a5058e21f816300a51e5e2fd87968fa701dc3ac875513ea180c45540f981f203d443e4797876e0eb42fb81f68f030c6c0de477f8eb61d5432a477b977a30c41558be88ed318fc0b1407780ee2b0a3b3c7570eaa1bf23b1c5f70885058e0b18ada8ebb00141ad4591808e000a1adc03f0005047e0b1805280ef1d543ad80770eb22a4408f881f05e614a43ab8a930bc20ee41d68003006e04ac41c859106b60aca26ccb690d8e2dca24ad301166112363ac875524010e062fa831d8be60a5a159c1570fa5090601b8002826f17ac1dc83b700fa02c205dc47d0ca902de01c800280f7061c0b840778eaa1d6c08f881f0002090405b8011001a003c03c807b12ca296c32d807716822cec5a5920d08a62d0c0e58057083d01de3aa875b0482047c40f80b700ee220c03d8a5b0b6a01e44b283810022001400782b30bfe0034032875915220bcc29481570eae2a4c3a585e107720eb405d86a30d9e1f743ef87670eba1e043bd813d01e604ac41c85910fc102de3aa87590eb62a4417985290e9617ac2ed83b9076e0ecc1d280b1000e002c004801d003605443b6862111062d1c5808bbd017602dc09b81330d46007c5b486cf05b21f743b3879d063a08c45e9820112c90c7613387570eaa1d6c54981b5066e27c41a7831c84971d6c3aa85eb257e196a0bcc75b0eaa0edc1d281790caa08e2123c5f5035109063aa875b102600043ac8a91023e207c179852902ae1d2c2f585e704821364246849514b6287c96080e315461dd400380090ec62c443f380bb0ed20ff2120c7550eb21d6c548811f103e0bcc29481570e960edc1d983a50482092c123896511ca24440bc80e315461dd4002800700161d8c1188b110fce077c05d81ab0ed31a8c2ff86ce89b31d543ad88130eb22a4408f881f05e614a40ab80e301361dcc3f1876a856717ac2f383b7076606c4202876881771d6c3aa85e70bb60ecc1d2851f05c229ec05d801e823f4bf44ba80b50eb61d542f085db07720edc1d983ad074a000c01c8035006e00ec3cb92dd1072220c26c82b3003e031453d85b1023e03dc07a8a8713e215e419f91ff059608c457a8bab12ca195c3bcc2091781047e3ab87550eb62a4c1ad859102aa1d2c1d683a5023e1de43bf87670ec61e043f8813b0e220ddc372834513e10ace3ab87550eb62a4c1ad859102aa1d2c2f085db06fa0acc08f87790efe1d9c3b187810fe204ec38885ad0dca15e454342b386fa1d543ac875b15220bac3ab8a9306b616443a585e10bb60eb41d280f701ea2a1c4f88579067e1b948ff82670e220acc3f4879b8fea1e6a26cc7550eb60ee496e88830eae2a4c3ac8a910bce17842ed83b3075a1a04341868514d625f426c8295132a036426082cb04e215e44f891ff01ea2d6a4cac7550eb60ee496e88830bd6176c25c850d150e120407b8a5b15d22d8c22a8b608f2f17841dc83ad0f2d25d61dc83b30bce03b24b5c0e30fce1f2c3ba4907920e0fb49038bbc920f2edc5e6820317f923c60208666917f181455948b78eb61d54116865690d72fe4604845318591fae16b86ba8fc30d6c09047c18d0a4c323b6c75b0eaa1db430087ea8edb1d6c3aa87e1143d1d863b0876c8ecb1d943e047d381c61f4c09048318eb61d5c3aa88870c4a220a414c2990d65207618c826e90131d643aa880890370ab400f480d8eb21d5435d48098a2a1ae23e3cbfb183613b461c41638eb61d5c3aa81630f8e2a4a3f7cbeb18720ecc1d287ee8fd7181c47247e18c0622da3e8c5190d711f1e31489128f4b1d5c3aa875b15260edc1d681f7122618a456d479185c209da0b1c75b0eaa058a3b4c75b0eb218843aa8a9111ca287c3038ab28e272fc49208bc482c71894315891080a7058c2f980528e1f0d0c0e7405380a61d543ab8a430eb229041d983ad052e25d43428b308cdb17ac1dc83b70766) (q (ReplayFast.packedGroup 6 0x28de3228a5692431d6c3aa8921128128be0ba899b003d28960fc8174943f1d643aa807714fe1804509499993321a9c52449fb8eb61d6453c86a7134927c65fb84f1168122363b6888d0c8a234a4ecc4ed09ea2d12469c75b11a5275e16580d8913307e40df471391322cec38982ad176127465fc8c3124b2306244fc76d0eb61d6444386e9113e27b430389c0910f1d6c3ac8757110d273661384ef169d234e469924f141d23a62ed85e70a3e2c2c5828b0116122bec573872509ea235a3b6c7590eaa01dc3b688e90c0a288a4dccc010bf62e2a446c75b0eb2223249bc6030c0a24da447c961111e181c49a49b78ada13024dac3a507660b6c5828af516122be43afc7250ebd25a64b48c3092af050406c48d78eb21d5403b8a7f0c06235a4aac141023522364ab888d0c0625524d0c6a704dd2656101817493231f543ad875513a619144ec498f853209ba44bc75b0eb2225c4d8898f0c06264244dcc4911ca2fca44cc71305560ac459f477b977a1dec0ba48978eb61d6444c889b0c02225a4c5c3b70766495c0d8498595f62c243ad87590bce176c573851f056213d44d389a50c0605ca3d9cbdb076e0e941d983ad17561ecc5e4495998222fd43aa85e70bb6244c5a1851f09ea2562463c92b0dd2258a462c7570eaa252c4a486e7082522b646288c70c0222b2474c7590eaa1db4474497f855209ba4bec7250c9d25d660285e70bb6147c5a884f5055a26622e7c7590eaa173a498c75b0eb2251c4a28601126125ae27a8b4692d330b45a38be910371c9440d49658bb6179c28f875b0eaa310c6248c0525e62d4427a8921949a191452345cf8b9e259435386a5124125963aa87590b9e007c3548958922700340a0809492230ecc1d282db0ef6007a486c4450825235630088d492030aac5f248eb94ea1ba453b48e5855605d2471c6ab0de922fe90e82e0915713841e94887951e238c3038a1c90db1d5c00f89850dce262a375c6ed0dd6008241ec82314aa1ba45294837863606fa415c4250821208e3ab875513a2276437389d690431c2436389f2902b1d54010895f0dd624ba402c643100a01a4425443f840206ea0b1c6e711f1047620485e1075a0ee409681630bd610fc2ed83a5068a15e44108815023a2b1c2a78ae2823b1d6c3ab811c904310242f085db0af21d5c5638ae30a9e1f9240acac706362b8a08ec9e5105604744f447e591ea1ba448647d58c92191c03b47a596da153c621478d96da0c6c62147898eb61d54439886d0c8a21223bbc7570dda1b9c49e89d7038e25223bac75b0eae1d545278a5314aa19143748943038e2742088c7570eaa1bfc08886fc8ee71804528476f8a9e10423b5c0530eb61d5c51386431202189c51447659262281432289fe8d9f096c05745d18b7a1d222e7c923246e255a201c11b098217140a844018802179420145b189324b222a9c4a10b2a17ba267c7530cd5125e25480ae825f0574097449183824b42077c0c505f2037a071c13b0aa61d943c440e18076107206fc53101d9026600280a3034200ba010c0210132001407040998eae1d543ac8a95077217ac1db8491016620540ac80e3016a4c4c41082f30a5202643f1877301bd038e3aa87570bd60edc1dc8491016620540ac8759152a179c1d980ef10420bcc29480990fc61dcc07140e186b6038204cc7550eae17ac1db83b9092202cc40a807702b20084032876b013103860708491804200d490c8aa281c317842f5849108760084020921901c112461db83ad0921124e6168203177903861db83ad01c212463ee81f50bf207c2070c5eb0042179c2f0843b08860384008847307c217c420340e18bf203820b1c5eb0bc20edc1d681f502c50bbe10f81ce856707c4127c43b0c7d00860108b1680472c1c58086c71611008601185f50eae1d543ac8a950042179c2f084df14de2cc424a84cd244a2ca2070c5eb0eae1d542f088230be2110c3d28a42817300ec02e402395461d5c3aa8759152a01dc2f585e7004617fc30083fd1449008e01180b905661d543ab82ef102a056407087cb0ede026a070c7550eae0bbc40a8023049e0acc05c8759152a01dc3a5878d0fb219ac32080e102da067c475818b85e2062a177c02301721d5c3aa8759152a009c01288eb10420bc40ab852901c61dd43e5878d03190ace3ab87550eb22a5403b83b90bd60edc2e885cf092e124440a8a43015e009c012805700aa23ac4108913107a0bc41ab82b2849f008c126c5eb0bce0ff205cc0770eae1d54126824f11d6009c40a402396561d543ab80b910421d6454a8a250a4e01dc24980210eb61d2c1d983ad0c42067c0d28023052e20544bf824f05de0384320866b0faa1f5c2d887e481c317ac2ed83b7074a20da05cc0b9016a1d5c3aa8759152a2894293875b0e96055c17980e10eea1f2c3f386d1099e18840d285b180421d5c3aa8759152a179c2f083b3075a0a5c26f897f0d0e29ba267c7570eaa1d6454a874b05e6289429380b9016a055c07087750f961f9c36786a300ee124c3bb87af0f620fc43e683b90bd6176c1d28b01099e174c2d8845f110e297c0a78481008a495a2d8cb010eae1d542f585e70bb616d42d885ad026a297c5408a8d16d212042b68516899f1d5c3aa8a250eb22a5429380b502ae0bcc070874b0eea1f2c3f386d10042179c2f084cf1155) (ReplayFast.packedGroup 6 0x195c0fc82470ef6195422285b0a60b1d543ad93018caa21de22283d2848f1d543ad86550cae07e4222920b0eb2091c35d86b9053213840ba83d3176d091e2f587550eb619542ed8657044e1204123804710ee482c2fa89b8a4631d6c3ac85eb0bce0edc1d981a907fe18824dcc3b707662aec92b81a8848f1d543ad8655088a482c1238bb7177a16c61f683ce848f179c2f08247168248c2123c7550eb6195c11385eb0caa176c2408047048e21dc2d884210a7e2a8c22284bd09c248c41e98c0513724bf60e68169171526e63ad87570616070431f8bfb0de61c244dc52318eaa1d6c32b921383f2489c13b45b18bb616c426084bf2426251413b52138bce17845a0c69f09bd21de3aa875b0caa176c32b8227048e2a8c90587570bce0ecc1d683a50a3e0b8426084bd04ee09ec29f85b10d3e0c2c0e0863f10ee2b862fa829690f313d41e948778d3e0ee496e8877049a261443c8b7324922d3a43cc5db0bce147c9308878930b0edc1d98167035521e63ab8bf918662da45a38c2f185604cc27a870910f121de1d983a505c22bd44c28b00848f1d643aa85e70bb6091c202d2130d75091e2f587550eb619542ed8657044e12040238aa307724b740fc844524160edc1d98ae110ee101455d9257048d2aee3ad87590bd6179c310925707fd101690587550eb61954222865703f20ee411392dd15462b8443b85eb0bb6120402384051537495c55d440583f221dc2f385db0a2e10145088a91176d284614c8a24880b17ac2f383b70766036400381b1080a284444bc8970ed921de2f385db0a2e17842bb89cd1536309c6248b4f16e604cc43b4ae195f62bfc9028b0895471d5c3aa8ae0953727341d983a505c2179c2ed851915362a8c5484a9b96c22d0454d813310ad2a8e551817493130e941d982db0eb2179c2ed87130a3e007c4c186a5131121ce5e683ed17a521be005800290232f141058c4080cf21cc0338810901f21bc033880e933b1d643aa899d2462007a4cec6a50d56267297dcc11118a312250bc7590eae28843738a16a5932ff43308bfaa54b276427a8661169148d6004800294031d643aa923507a527fe36386b0915b1d6c4568a010c0e180c4ff4a018eb61d6452b8605140149863b685e70bb60ecc1d2851f05c2225e44b88b0a49f138414c86bca48315b4211491f923e1d643aa894b0d4e251a91bc5eb0bc248562fc81df0885483600a8002a40f1d5c3aa92018ad61bf244bc6ab112d2516066800291171d6c3ac888b128e180c4a24bcb8ae247fa43bc54d10ed2eb64038069109d1fa644f876d0c861fa258bc75b0eb21d5c3aa89cf148e29345248a4b1182180c3748c329333266452648d591aa3102401c06b00da200a537c7570eaa29345258921184229bc6214ae98c8a3102545c9211656310a444c759111122b63ad87591159275603283a5076e08e42ed85eb090a179c28b8a5314ea118449048d391a62f6a450c5710df91fa644f87590eae1fa437488a10c062752522cc051516312249bcb171789227644e8bf291b72fe461884ed183122ce3ac88b29123495c55b488f95d229145fe4889911e24dc4488601111122ce46c88db0c0222ca595c7570eaa17842ed8a4d149627843748577066e273a3bcc7790402082c5eb47798ef22eb258bcbb709da2eea469cbd109da2f32458c75911a622c2588c70900412ba622d846117e92b8619c86fe95871c246004aa3856248145a24a9b976e0ac45a04a97818e000a545c4ed18512a162ed85eb00ca12146218bfd181a235422a89e091ab2ff42768c2091a71d64469924f11a9291622a8c0c94232fe49028c18940731045fe9259184122c64698a110c0622c2464c72517822fb46108c0d055623224fec725003e1db45de82b1168d26d64da930f16cd26d62a6854916c5237e3ac875500ee2a2c30188de935f181450b49a3984231045e085e70bb60ecc1d282e10a36268c5a548e1936a2c2a436c86d0dd623824d6c7590eaa1c943548a8a91c31d5c00f886d0dd226ba464c01f0eb215244d686a5096d22563ad875700ee2a1437489e48ff714fc25b47e99192181450147bf98021ccc5fd47738eda2d846028bfd0eb217ac2f085db0af211fc5fa854f11b2190c3b989fc8aa3154439787bf0f961ff2399c7090de51c2e3b6875b0eb21d2c1c187330fe61fec3fa87d70fd21e541068243047e221c44a88e10e121c2c3e049e3944a073a4a9c64502e922363ad8755111a2da460c854d12a629dc3228a708ecb1d6c3aa876493c31d5c3aa8a4b149a1b9c52248eb8eae1d5447586eb13c61b9c4f04a958a9629124d1c2b109e2268a549c29704ed27763ad87551882304461384530a922772546ca8d25e6304a548d20517752a36624920518512a1e39286f49507487428f411f9822302c392811e9503153c20949dda42a250a475c7570eaa23ac4ee4a7b896e308250ac54d096d23663ad8759142a2a0c30388d8911f1d6c3ac888e94f300344ab4a75874a0ecc16d875718862f046208bed18420aac276801f135229be37384b694d71c4c0ba8bc094bf0e941d982db0e2631045178bc494b748743894a53874a0ecc16d8bfd180a300c5db875f17bd290e0ba8bc493e32f0462088e517d9276662084f5169527364e689f1180527364ec89cc9483263c35e4a2f8eb628ba51eca5d128e)))) (q (q (ReplayFast.packedGroup 6 0x17842ed88d90d72138445992430d8215cc4aa883d0ed2308460687a5096d25563ac87550d721aec0b692430d82033497c92f691671d643aa88d90d760a644598043066e278a459c7590eaa236435c86bb09c20a6412386e502da09341e9888f10d622cc480c7d502e9236646c8a01048e23640b683a507660b6c2f585db08fe1b941db895512020f4c1e784e1133a0f9c53c8c41186208e4470820b1261240602185eb048e176c23f816d111e238452981f9122523660b683b3075a0e9446c827b04f20b844c28969008624040e6853f02d24c5c2fb829692d317ac12385db08fe1b940b685e10af2208c447886b049a4c6c4594955874a0ecc16d85eb0bb611fc3ad87590bce1c4c28f8a5f12d2007c392824d13b226344d28601134d222e97b82471136222a46cc2470bb61b940b685e1066e15e44aa84c1049a13841e9888f10d622cc2298c1115fa1c9401f84f30ed922ce2f085db0af21d6460687a5160a00fc27988b311b2180c4d74955848e05b453885e10dca176c2bc89b512aa223c4358a9708a6304457e8725007e13cc46f4a97848e2a5c58249558bce176c28b85eb048e11fc3728b2b11aa255446d4a718bc21b942ed85790bce147c26085db0bce147c2f086e50af217ac23f875b0eaa26d44e689a313c229dc3218a70a49f1d643aa924f07a6082c270931ca6434874242531fa3fe295619e88388ed30edc1d2804302361da40e749558eb61d643aa8a5514a2293c301864502e120f62f085db0dca15cc2f5824708fe208c447845317c22bf401f89550bc2176c37285730eaa26d45b188950632190c4f5482390461bac41e531d94822be24e9c0770eb61d5c4e9531b8eda190c44f53198e1230ba488c3d10c0a05ca41ec7570eaa20f23f7c077122219843f753178bd6091c2ed847f0eb61d5c44893171862304461c84530cc201dc4e9c9d30dd2296298bc5eb0bb611fc0b68725004201dc98b8c0910d630ac312840ca62f01dc3ac8755076e0ecc3308c0b08a629743638603186e232c2fd81aa94a705b452d8174940305b412391ff14a60e941d982db0bd6176c23f8a01182631249799315933a0f4a500c5e123fe176c2bc824702da4bdc1d283b305b60edc4368713140208e454bc03f24392806123816d074a0ecc16d92f70bc247fc2ed857910da4c4c2f5847f14a6073c01f88e1152e223c500531397da0aac620530b807e025254bc5e123fe176c2bc85eb08fe2dcc5848c11111e082c2a789429203010c1d983a5066e09ec08d8a9705c123265fe8c0317f23014964872500ed226e0b683a507660b6c2f385db0a2e0edc0fc823914f205b4985477b82da179c2ed8517048e47fc52988c903f21dec44d85db0bc247fc2bb816d074a0ecc16d875b0eb223ac436890116e6309c5f883190a9a279c4f2860302e129be97880830005274690e89cc9193176c2f085770bce145c1238755077217ac1d681cf007e011c01c848525ba2a3409689dd11d62354276872501f22d9a445c16d048e4bdc19e85e70bb6145c5298a7500860e941d982db11924c4c211853f021e2744445846111c229e4517c713145d222e0b68a530bce176c28b8a7526260e941d982db076e29bc4e6891301b22384003820b0362222a989c16d074a0ecc16d85e70bb6145c3ad85eb257e29e4988c713139a4c2c00f8645134923260b685e70bb6145c5298a75074a0ecc16d85eb08fe23245f98c49055628ba464c5e10bb615cc0b68a75074a0ecc16d89dd1192173c00f87d5120229ba5afc0070481091e5af824691431d5c3aa88a0848f482c5db87550eb6091c32a84450eb24c3e45586b8a60b1d643aa830b131e1aea5afc7550eb6195c5af82468d831d643aa85e70bb60ecc1d282d90a321b02927c7590eaa0f4c92781749303179c2ed85f51301091e3aa875b0cae089c9058247176e2f142f586550bb61204023844510f22cec92b8aaa93730fb41e249b7976e24dc1e94981898226e428f48858bea48c492b930a848f1d543ad8657130207e444285eb0eaa1d6c32a85db0cae089c2408247260a13844db85eb0eaa1d6c32a85db0cae089c2408981008e07e4905930b15361d543ad8657130207e4982890102e94c363ab8755067a2f2c380490189da2402985c71302e94c1e1d983ad0bea17cc913c29704f126062f587550eb619542ed8657044e12040238247066e073490583b3074a09ec170827902d2495c55442478bd61d543ad86550bb6195c1138481008e482c1238981128b1d643aa83b3074a1aec35c894505b127a64f3925513d126064c0920b244e17d45bd52278eaa1d6c32b81f902ea482c4c085eb0eaa1d6c32a85db0cae089c24085f52462011c12392570e252606123875524161d643ab89812486489c5dd93070d721bf427087faa60f490c5d88bbb16b62ef43ac85e10bb60eb41d28343178e15dc18c854d112a279c300824d137d489e3aa875b0cae26045afc1f915231d643aa89f5a44e1aea4c0c2470bd61d543ad86550bb6195c1138481088a482c1d983a505b627d45e28bb70eae1d544c086fd0ad62a424c0cb5b17622ef45db87590eaa17ac2f383ad074a0d0c5e3831907fa0fb44c089c70d4e270a4fac2470eaa1d6c32b81f9260e221660188e517bd20ee97b87590eaa0aac35586a916be20ec4fa80f511094c1e90587550eb6) (q (ReplayFast.packedGroup 6 0x277e33092a51871273e0f281cc931b2c2427a8ae690bf223c2298afc90171d5c3aa8a4b139e1ba452647a58eb21d542f585e7177a2f145dc872508a601dc52e860107fa2812034c70b048e179c2ed8bc1131a1e9402389e30e16091c5e08791131a1e9402386e5075a0e944fe8343039e087c0e685db0bd6121420f88a50772053c5828bed16da0c644ef885f139e01a440549fd808e091c2f585db2482199c24247a5848e2fb462086e50eb21d542f085db075a0e9460689fd0af20d0c5b687a5063227ac4d089e693fb091c2f585db08fe010c4b48b05111e0f4c4efc24913b125a61d983a5119225a416e498d8f222634023870b048e2f042f385db13be278e124851e93bf12f42618047048e30b43858bc10bd6176c3338485083e10944dc498d8f22091c3858bc10dca179c2f085db119609ec165851f098215e402189d9048e30b43858bc1039e09340bb88b09197179c2f085db066e15e4260851f00260b2c42dc1850fdf071c00147918f22216c3f7898d139a004c2c888ca931b1e4442d87ef1196011c2f385db0a2e091c2f589a7039e087c242898d13a31d5452684611602093450f49a7808e176c12385eb0616199c24284230a7e1bd44c6c7251612235e23083d28fdf179c2ed85170e160edc1d98bbd178a24dc39287ef11ae262e2fc81aa9197216c3c885e70bb6145c372870b048e1d643aa85eb0bc20edc1d983ad074a11fc2b988e912b2273446d883d0686010c54d872509da01dc603866108a6306c52e85f90c06232c92b81b292d3010c10f891292b317ac12385db08fe1b941d683a513c223ac44787d508a60d0c57e8c110086087c392895891d317842ed86e50ae6179c28b89371772114c4f0485b8f221c2c1238bc11842235442d804707660e94474824905b923a602382470bd6176c4648485111b1fec211485b98421efc606479190b61e4445f8047111a09244e6488d90b61e4445f80470bce176c28b86e5048e17ac44681cf043e09ec242817705962cac23088e8911b011c37282470bd617842ed83370aee108c2108485049a087c007888d0396059431d81d69193087c0078184917f179c2ed8517048e0ee42f5847f1136273400982cb030a036410f92dd113b0cdc13d489b8bc2176c37285730eaa27844758453066e30444da872514ed1e462f385db0a2e1c2c1db83b3177a2f1449b87250f22235c36381ab0bf62f0a42dc5e70bb6145c1238c2d188223543c886c724c91e4637287590eae1d542f085db14fa29fc37486e713be29cc3bdc3370aed1c2e3ab87550e161dec42d8c048ef71dec385931f0eb21d5435d82990d721384123887718851dee385816d048e0ecc1d2879105b61dec9758c4918862274445889b09c221da44dc0470e164bac619816d076e0ecc260856d049a4bdc44b81cd02ca06aa445c01f18861d6c2f585db08fe266c0ba477b91361dec98691fe8ef7091c3c888bf1192179c2ed851702da0e941d982db0e16244453c888b0ef523262f385db0a2e05b41d283b305b61d6c988489b917e179c2ed851702da0e941d9879105b61c2c12385eb08fe2324480889b14f224444aac043067a073a488ca4513aa2382480d1ff151923260b683a507660b6c51748bf8f221c2c12387570eaa310c44586fe8f2305b445f870b1546312446480470f2230cc126926124ae2af23c8c3b3074a26144c5879091931c2c551824718264bcc455824715461c2c60992f30bd6176c23f8c3302da1784260824d0af222b419b898504f122fe3858aa302da091c2f385db076e0ecc1d28517148a232402388bf008e1c2c5518c33048e05b42f585e10bb60cdc2bb8423090a093427988b09193091c546477384de1bac25b470b8eb21d5438588c90d760a643b98047048e2ff49228afb24322aba385c16d048e1d643aa870b12021aec35c92430532138443b89110dd629ea488c7590eaa240435d82990e16091c1378bec92031c2c3b9804702da091c1db83a51202073c0fc8a5304712406385877325ee222c2b689688e171dcc02387590eaa255435d829913c61d643aa89550d721aec2708299048e1c2c43b8c2c8e171d643aa89550d761ae427082990e1621de48083d28e171d643aa89550d7609c419b85e70d72176c167851909c20a643518773048e06d43ab8b4b16da093443b84b90d4230fc48883d3018205d40b980770b6604cc0c3870a90ef011c43b842292ab1dcc0238955061609ec50881ce92ab25544b4853f048e26344d38c2d150e30c24d7c3ed07a1269e0b68773008e262c126876d135e1c944d38461243a2c224d7c2471121269e12385eb0bb64c84456498d92aa25a429f816d048e179c2ed83b3074a147c17084bd04ee09344c2869f131a30b44fe8c30931b49846228733249925a63b98047048e17ac2f385db08461304541848492ab1dcc023816d048e0edc1d983a512aa0cdc45fc1cf04f622fc11c49558bb61dcc02386e5048e17ac2f085770846111424288b393a20f4a3b9c16d0eb21d544598bf511921ae4270877324862fdc3dfc549096d1dce459816d0ee609e44c2896900864bf23b9c8b3048e2fd45fc86e502da0edc1d9830b066e2d842a7824d0ee606ac2fd85f90f7d23265fc824717fa1b940b685eb0bce0edc1d98c0311921c9446cc5f903560ff43b648b38dca05b412387590eaa) (ReplayFast.packedGroup 6 0x1d5c044883b184e2fc45b985f30a9a0c644f4925c8f2f0e941d982db0bce176c28b87570e26273400f89a90e4a1b9c3cb475f89e600fc2ed80690bc21d7c2118577066e4c1a3afc445007e22ca279c2470bd6176c1d683a508fe1d7c46482ef0fd213cc4b4834289e70ee42ed83a509e51d7e2f085db0ae617ac123847f0bce145c1d983a5113629d416d875f178e2fcc62482ab11151d7e1d283b305b623a4498845318221d7c5f049318bce176c28b89e11046273453c92f6913717842ed85730bd6091c23f803f00ca179c28b885b0ed22914609894125e60cdc5378a8a8ed317842ed85730bd6091c23f85e70a2e23a444d89cd12621da441189b50faa114c0ba89ad182124c61858337136a1bd439292031821216e2f085db0ae6091c6218c21181a152454b89a28e17216c35d406980d22c92279c33705960532034c4f300d21d643aa86b90a1e13841238757077217ac2ed83a50e162a8c41c86fd24860cf42b5814d08fe1fa44fe8b05111e0f4a3f4c03f043e003c04a470b80d213cc3ac87550d72138438592431262287c3f488d716011fa62ed85eb048e13cc034870b2486287c24289310eb21d5435c84e10d760eb41d289b7008e49041a1824d039e05dc3f48a05115926de12389fc926301a4279870b24861d643aa86bb0532091c2f585db18862fb449882ef090a2c144db8047248220745b649b7981a223c13786eb08250bbe01f82ee92632fb43c4c30b04dd1c2e27980690eb21d5435c850f0e16091c1dc85eb0bb60edc1d2848d17822cec498848504722bd40a884610f1204cc5ad896b80860cdc0e749318e1600fc90c8aaa89e701a438587590eae1d542f385db09e61bf435d86b90a7e138428c82d7136d13ce03487590eaa179c2ed84f3126225aa4fec85f07a525ae1aa806892631fac28c44f3848e13cc03484050e160edc1d28bc1178e2ec4360823915ea118441e830b11561d643aa8a40907b20f4460c047039d13ce0348405075a0e9401f84f31182087c00788c9039e0b5c185834312d61114498496b8846043c04a4931853209bc5f28b3f118713bc1e948c1807e01a4202921d0d811dce3ac87550d760a643b944f380d21d643aa85e70bb613cc464885b85ae1f42279c5e10bb615cc2f5824708fe00fc385875b0eb22f045de8bc717762ee42a48453149e294430184f3118510163ac87550bce176c20240698eae1d544608931240224c442d88c1008e01a438582470bd6176c1db83b3075a0e945e389fd0686073c0e6821f090a107c91b879892632304023824712d6108c29f8a01140624c46188c191602284623092049263091c460804712d6108c29f8a01140624c44f1c46115fe49645844931848e2304023896b084614fc4f18a030bb6179c28b8b33049a24c2502c4611615280650f89e39182011c4b584230a7e1c2c49b89b7896e2eea4c6c26f17c925ae12388c110b6176c2f58485088a25ac4648047043e26340e7499984de2fc24c6c30b053209bc591496b8e1626da42dc8c1008e01a438582470bd6179c2ed8aa31892310c6198bc70cce12145858461049a24c428f82cb10b609ea460c0690e16091c3ab875510d226344608a1f10be266437e853f08262c9a42dc01310b524c63c8875b0eb222b44b58177124224c43528a369333304c20989658a7e232e45584c09183232c4c6870b00d221a42f582470bb611fc3ab875512ca217c460899913a30cf437f499d82fa000a4ccc0690bd6091c2ed847f0e1621a44c688cb12ca217c46087550eae17842ba86fc9183179c2ed85170eb61d646248c33148a1e445248921148e180c0bb88c092cb17ac12385db08fe1d5c3aa85e112d215d437e89418bd6176c23f8c1325e62672465c70b00d221a42f582470bb611fc2f38aa31892304c4cc92f3119609ec165851f16a2259427a894102ee2c5a4ccc069154631244c6870b10d217ac12385db08fe179c28b899910be2914545899d0f2205dc19b8b16933b176c2f085750bce145c6098c29148a2a545ba49998bce176c28b85eb048e11fc01f821f250a304c52292f315152636385806910d2091c3ab87551886303437e853f143e23669348b0490d3091c3ab875517822ee45e384530f4b1bf429f84128f2326743ac8755133101a612385eb0bb60eb41d286e50f2201a43d2804711b226344fe8343039e087c24282490bb6179c28f85eb07fa21a24c6c0690f4a23640238791048e17ac2f385db0cce121492089e30bb60e941dc814f049a21a400989d690d31d544e8886908c22c244c6872507da284a4e8cc31168e1c9427a89d090d3176c1d283b9029e25ac3928b0916e62d3c09983ed10d125ae3ac875500ee29743008a0491b31c2c2f585e7076e0ecc5de8bc50e4a01dc33088d9177d1e96034870b048e17ac2ed847f0f4a287c42f88ab0bc21b942ed8a110bd6091c23f80690f221c2c3d2896b143e217c4118a010af1287e01f8666942325ac38580690bd6091c2ed847f0f4a1b942f383ad074a0d0c02189e3048e01a438587910bd6176c23f87a512d61b941d683a5068625a442f8a01808609241e983b3074a0b744ce8c110826277e29f84c092d71c2c3c880690bd6091c2ed847f0f4a1b941dc85e70bc20eb41d288cb04f60b2c28f84c10af2010c3338151022604bc42f89d31016273c4ef896b1861))) (q (ReplayFast.packedGroup 6 0x74044806907660eb41d28789008e49041a181cf02f20b740bb8aba82f300743c480470112176c2f58247048612141d6866b074a49041a181cf0f2e05e4001479780d21d6c3ac85eb0bce18840c1800907fd1e2612382430f121c3e42f88ab0e1d1e4e1d683b3076e0e943cc470f811201a42f385e10be61c3a3c4c5db0bd6091c24280690eae17846218c0d160a223c2f885f3087230d461f84290e1228a23bdc5db0bd612146208b05111e1e42335c0890bb6007403485e70bc217cc33582cb0a3e1c3e26f84bc8cd701a42f985f507660eb45494243943e00760348247003a04ae5fe8c0518061c9401085f10be62b0c5fd401d8112091c2f585db076e0eb41d28243008e0074095848504724904387412b8486011c2f385db150602241218047003a1dec0959241075a0e941a181cf03f2296c1d283b305b6007c9288a430d4a1e4432189fa82570e9400e8243008e022403483ad0cd615b420a8343039e073403e83b90bc20edc1d6812b00ba17d42f881f68ef7007412180470112091c1d683a50cd615b41a189f10e4f07e40e7466b8486011c044898100d10076121804700d2091c1dc85eb0bce176c1db83b3074a17d49839231066e495c001851f05c2053400284850472007433585cf16122dcc5a7881108c204cc42445cf8f221f542e7466b98822c144ec87911006173a121c247048619ac470888f1156091c2f585db08fe0e941d982430cd60b6c470888f00d202241db8239119617842bc8043039e043c3c88a5f01b2001c2fa92308cd7091c1d283b7047217842ed866b12d615e2335c069011217cc2f385e101ad090e2f582470bb611fc03485ff036a179c2f0803f0ef61e242bc921d0a3e1fac6068c4118860e941d982db17824c4c00f872700ca1d2c53c879114d6276422389fb048619ac10687cf0fea1e4a3c4c77b007e17ac12385db08fe179c3c4879715061fae1d283b305b629e452f87130f22007c229872518251e5e2f582470bb611fc01f877b0f121e5c1d283b305b6179c1d6834310162a0c3f5480b9892304422988228fd71e442298c1317720aac4364797874a0ecc16d8bf117c2114c98a4789874a0ecc16d82471782310c9898bed10da0c2c91f8c408ef70224333c0690bce17842ed85f3260e0cdc2bc80d789be12fa044c7590eae1d542f385e10bb6022455180d710721bf435c86bb067a14642ba82d7008e251206bcb25048e17ac2ed877b008e1da43cb8485084614fc4f180891546035c14c86670f1220e23e8c30b0dfd199e5f8920517c9035e3cb85db074a0ee43bd8089008e17ac1238485084615c40a786670bce145c03483d3139a004c06b819f03051e5e0448aa30cce2324177829906161d9c29f899924b226323bdc5db01121d5c3aa85e10ef627442ba477b8ece022206bc3b90bce0ecc07880d68ccf179c2ed851701122a8c12385eb07660e9416d866717fa2f7c6018bb7055647fc00f930d08fe1e4492886430d4a27ea333c08915460e941d982db0bce176c28b82470bd6199c023877b090a108c5e58bc1178a2bd423087908ef71dec0448aa3074a0ecc16d85e70bb6145c53c91ff126e2eec3fd87668ef7199c0448aa3074a0ecc16d85e70bb6145c123875b139a1c4c00f89a50ef62f2c5e08bc51776190c902477b95461d5c3aa870106160cf48ff826f1761199e04486e5048e1d5c3aa886913a22402044c069011213ce2fa8b8a81131d64044875509e61fac2ed80890eb21d542f387d089e70224202806909e617cc02386c1048e17ac2f085db076e0ecc1d28667090a08e420f8423039e072c45285770616043c55d818725361da43bd84610faa05c457a477b8eb2493c57a8bb11786245449e9255101d1da61238b2e8ebf00342c844f38112091c33384f318862f1c3af8b0a89e7091c1d283b70cce08e404484050d820eb4279883d0686010c4a2475f84162a42333c089080a00fc4a244f3984230342a48249a4b60d52044c2470bd6176c1d983a501121214279875f0cce011c12482dd0ed2310c5f98c49161611844ba4769848e011c2ed85eb090a108c29f8a030bce145c1d983a505ba27344d3880b08c22be4584881b15cd199e2ed85eb048e12142f385170cce217c3b48c49148a25043c88921008626723b4c2470cce217c2f085db0ae617ac24285e70a2e0eb41d28959104627341a1801325f11d7e03484f30bea176c2f58247011212141dc85e1076e0eb41d2875f008e107c2118577066e07342f881f700b2044c001801302a11d7e2ed85eb048e12142f38517077217841d285730cce22fc42f8c4912821e4402183370596054408d46678bc2176c2b985e70a2e31045428b0489e7176c12380890bce145c03483b7075a0e9411c84f314ea2444470879713aa20f449b83430416010c44244f38112091c1d283b70472176c2f584850bc213cc02384230ef6073a279c089048e0e941db82390bb617ac24285e70a2e13cc6218a4510be2482279c5e10bb615cc0448247074a0edc11c85eb090a179c28b876913ba2a1442d4089807e199c2f385db0a2e091c3ad83b3074a1d7c53a82db01122f1c5f98c49148a0aac00f8953134902261d283b30ebe0b6c12385e70bb6145c53a84f3007e01a42f083ad0f2e00344ab85770686108441e81cd11d64abc49b842310da23ac00689570eb2) (q (ReplayFast.packedGroup 6 0x103c22289370d8e1ac4475829907ce4bd41f0800b199924de45f9118920312dc259853f120124c61858426920317ec214840f088a0d4415684cd1f950d4613786b306161c8c38086550e0e197c31642a78d520a9c4808f27120e1044207853f088a11543d48e6f06a24bd4363892185321ac23d4c089047607e418581be86a339bc73d830d851e234a153c6a9096612dc2a385411202241c2078445061a09bc13681bd037e0a9c14f835103a607e404487a908aa112c5da8bb312221e2426385d28f532bcc578820f0f2b1e543d449118bf644a2186c40f096e14fc185830d062208ec48849138e0e1c02488c4b70a82151c29f891308aa111c5798af11221244e25b85410a8e14fc5da8bb31ce2112c488c7030e0a109c3838723053e18b435686650d921eb2483c4b708160f4c7934901802a21b42fd8429081e11141f083e711d61b1c6d348eb8d5a1824391865f0ca91aa627684f10d52449c7e4886d1b4923a622283e48d5313c427686a91e4e23a42fd8fc11f96234c363842904fa1a3c25784108d5313c427684e111d609bc0df86a903f224047e1879d0fe923ae278830b120217ec7e586c7085223aa480c4ed11d23c9a475c4110a7e12bc345868f0e0e09a438087230d5d23a627080150bf60f941f1844507ce104c20784af10da369c471c6c70d16189430448e187ca2366222840e91a70cec13c48cb807a487245fc33b25ea22ce14c8426914b1c8c356489ba22e4bd481b488f975e4bd45ac488b8e0a197429f890c910b029401548738a9612da436c015048121a622a83d290bf14fc1aa411d836a047242dc37f2501038e0a980e282ab0554958458782aa161a402c64910091df600e890686a70d4c3be484982aa49fa0bcc6e502f11b0692186c0907b007443947ed808a49023ebc01d11a51f364fd80768f831d443e047cb85fa4a623e2c2f725691b463a886d082430554090472f8e9a1cba398c74d0e611b363a886cc8137056404d40dd82ae0372388c74f0e211ed63e587b48f0f1f2c3c347958fae1e523dec7ed0f791e7e3f6879e8ba71f342e947c38f8a174a3d5c7c30ba50e6e3d5839a8f531ea41cd45518e9e16ac37385850aa104ee0a9813a827b054c09e413f82a604fa2e8c7550ba11b3e0b086ce892f058424b40df82be037a248c35f092120ee00a92e28217056c08545a18eae168240dc7d5127902ce0b080b2815b058405640b182c202c2057c161015d04a60ae8128825b0574096415182b605420a6c15b029919f63ad867c8cf71d6c33d46798eb619e2078c15f01e103ae0af80ea81db057c07647218eae1c82371c7590dc51d263aa87488dc31d6437046df8eb21b7a36ec7590db91b6e3ac86da8297056c0a5414f82b6053a3a3c7550e8d1d163aa87448e871d543a1471f8eae1c7a38ec7570e391c6e3ab871a8e331d5c38c48118072273a077c15f01dd203e1b592ae9017011c2114803803a2f323fac65907ba197c3f9c3e70c111fae318840f0fc7197c22286588f5b0e6c2e992b70f591f3e30687af8cbe19623d1c3e50f3b111411ac429081d06360c690b511ca080415590d921aa397c91f830b046a109e35984b70e4614fc382423589c213b43b490c4831b063485d90b7046a2dfc5c081bb037e074c0ea8175055e0a841cd87a30f5a1fd43d7879d0f9a0c7c2a584b7096a104427584e50b12109c2e947a78a96104a3cbc39b063e4a1c3d14235840207fc0fd81f9217242f472d8235096e152c80a879705320ac47d5800d0282255c04480cf0a62170423e85168f2f2e045bf86b30d621b2c3c54791a02a02247d5478b8e4614fc2a387050e620c2c3f981bd0fea0754279c7a3073508d627084ed09e242cc11a8faa831b0634279478987361ebc3d644f38556438c2798174846b005411a44f3840239940fc82ab247e0c2c18a901f09e614fc11d8fb509e21acc391870489e712dc20984f1088a02247da418d89e606323bdc14101191da623e870f80220f92279c2ab247e13cc335c1b702e9199e01a809d00bd13ce91f830b055648a429f87050e461abc0b986030c5e0d563838702848f197c32b42439f5a405c11dc14125e108d623e83e4831b0aac91f830d062209ac0ba81fb02e62e5c5cc82ed07361e9c3f1878b0319035e13788e3096d022601e891280d308d41d0823a803b01a42fa8b8b0112035c3aa801d0eae1bf42b587690bd6091c2ed847f1546490c1d283550a1e0ee441c833d029a1fa427089fc825717d45cf40d781ae13cc03440d78eb200743aa80890d7601a412385eb0bb60eb41d2812b008e17cc121848d01ae12149208343133a073a06bc5e70bc20eb41d282ef068615b406b424380d2007409585f10bea17cc023835509c2091c2f585db076e0ecc1d683a524621d7424282390846073c29f830b173e1e641e9846116061ccc58341798bc2176c1d683a50af20d0c411412b803a04ac03485f5048e0d542708a1f13fa2e7a095c089003a199c921401d811201a43ab8755003a1bf429f856b0be204ac5fa922917f504ae00e80890eaa1d5c37e856b048e14fc97586e510d204ac009835b0e1e2364606412b8112007497587550eae1bf42b586e510d22a8c2f582470bb611fc29f85e707660e9428f82dd11921dec42f8791161249a4608401d80d2091c095866b0bb617ac1238243090a) (ReplayFast.packedGroup 6 0x284e502820103f221cc5098fad1cba405c11a84450111284e3ce83e10c261962502c20103f2138427687a31b0a397401a8235088a487c65c4a038cba14b439d851a8f2f109c18581bc8f230f4c439844508aa1e440fc8175037e0aac15782a117022dfc3cb466b8cd609ba3c8c65d0e461acc1558790928b25141e947f98da24acc3fc47918f22396a1bec07302ea104c1be82ab0562151c18f813b0f0e1e82500c20102e925d615782a10f5924864908975211a0f0625983c107a127f620584b692eb06343c5879d07c125a63cf92c692430634276908d09c20f8c3c5c3fb1965063632084ad0c46102437286a3054e0634490896913fa21cc3c589d114020a6497a8975001a3e4a500c9d113fa05d40b986b10402181c1e88fad001a39723c5c6410dca0ac406080bf0f1605d24fec4ed09e2274414280071971274600a89a5801632524b4c96910e622fc80e478b8d661ac425b8153070a0bcc0fd874d0f1525a627684f1219200547d949218c82188c20484ad0d461b940c6892110e617f477892f511a60cec14c869b0d661c8c37f492189c213b43d18d85085210442a58241202d1ffe358860702e50d3e29f8410853f03cc37285fb06fe1b1c332829f069d0dfe4d791ca853f075435886ad05321d341bf8731030a060c3fb87ff03f2061c3cf81bf0c160c7c313829f04d21e243468c3c869f06ec318834f03f2180449081848f5f13b47b14663837a18cc185835486eb25042148411081e151c2a0844507c20f9c2fd834f12ae1b1c7c4434f8cca49e40dd81bd0c6218cc0fc83750cc60d3c0c081870c1e1b1c36486cb187a1eb2188c937048e1ebc4ac81f903760c444b486c712b208b42fd84291eca278471049698d6225a44c6c299030e060a188c95903f206fc18581bb03aa074c1168873134612b435185fb12ae1d4436386c90d9626345b78e510852104420785470a82111422589a50f5a1aa41889050931b17ec18581d503a6268c25684290822103c2a38541088a269443686a91b962b7c694831113a11ebe276894113fa17ec2148411081e152c257844520c21ebc36381d10d1e263465349fd928213b42fd84290822103c25784450f5e07441208ddb0d8e1a3c4c68c5893f7064c0b549f18d8e1a3a4f0c455081d24de49b8f8093530c9413c4937848e26a44f089dd09da21cc4ac822d126d278612389a9135a27824f4c185030205144f1c2f705b927862fd89a912b212cc1168235099a471422a8eca935b13b44d649dda0b6276621489d58a96104219ac32b066926a64a089a893a3112c3d649cf83f206ea4dbc4a501610cd619a83ba935b09046ea49a990e63bfc4d184ad0d461e744d2886d1a81269e43987fd20ed26961f283e10a5a19fc28d873b0ca9268e10c8999831e06024c6c193130309f40b548b387220542123c2471e350fbe22a8878848f3c5c123800f002e004c004828510e625d445981f902fa06fc97a893107de254e85988691cb522ce4a981d3050a22cc4988981037d22ce1428873116625d24c0c6e50d661ac4391874d07061b2c32e844507a6104c5c2878a92a70a144398975037a0c2c4a949759c7a21a480b4953850a109c459c29925ea32dc1f7c2ad19290a1627684f11f59091e78b8247050a22cc4ac81f9045a06fc498829906e6060c0c389690d961b240c1818703aa074c25b87510a8e15044a9860d07da0fbc5c287ac92a71d444a949698d5a182c391865f0c52236432a4959830a060414c86b30e46197432b888b893a222a459c2471165251622286b30b9b1c8c32e42859e2e091c439828503a607544a281f9045a06fc18585cd1c7a2d4c5aa89570d921b2c214840f08221164225853f0a821c143d6872306e61aca4abc6b10532060c0c3860f0c160f9c31488d907c117360ea81d310e61b944ab85cd05324bd478745cd8d661ac43a683790d960c7c943879f09e61fdc2e6873092af0c2c0ea81d3062212dc2a38541096e14fc116842705320a7c0c181870e0a07e439186530d5a0f843a886c907ce18344a9c6630f5a054c0ac806f15d525160c2818105321acc391865d0cae11a4445c26125990a160de81bb061607e4445424789da13c44a08fad1b0a091c0fc81bf0616090480b83150d5242ca123c4ed12821fac0ea81d3170a13c47d68b89030a060414c82cb030e42cc123826b04de1b1c3658311258e4a9c14247eb837607e421487ea928313843d1488b802e222c0c288298e4620a2123c6af0c161c8c123493d802e0f92459c1bd03760c2c0fc88b2926f0f4c22a8e4a916722cc0c2490790e6104c480c4e111d1238e2a5890d07c1226e29f8702911f08b40c047e38376103c31881f90fc51ebe0dd863103f21eba354c2cb04f5131e0c381f903010a9e7978f2d1e160a9c26384b310e61aa23fec4cd0965131e27684f1085210442a58f95098e40b2332c66503a618c2354c5fb099a40e2263c4e1002a17ec1f183e507ce1114209840f0a9612bc4719038854f03cc35482a7098e445c44d88d305320a3c35886c7229d131e15386a9098e3f2415686b10d8e17ec8a744c7896e14fc6d2886d224e241c207844508aa1ea473c42a78d5203cc37282a7120224f479384290822103c2a38541088e12cc2fd89370d8e131c35886ad05321d341bf8731111e1f243fe493d8d520a9c48085fb0852))))) (q (q (q (ReplayFast.packedGroup 6 0x10442228457089214fc41d83e107ca191c1f384e10ea6190c35986ad05320dcc17581830b02067c64a82ad04f632da2c0cb97078a1e242c085250ba5290e3c581f9030a0a641a88a418852103c517c4450c9225d61f2895389c21aca3c5c4c706a210a42078411088a14fc4a981bf0f3a0c2c32386430f161304270850d0d660a6415882ab04f63eaa3c5d0930f160f824a9c40f08b611140fc82031cae35fc9108cb2898f0d4409e84c7218e13462298234898f04f44a9909106a210a411a844507c213441f384c721c1254e1a88203027a10a411a879d088a134487047a984f642da2a1c453082614fc26084e1241d06760ce903286a30d4478d44478b3a1c821a8c543088e0d440078017001232e44908c6286a31ea422385430c461a8c51785f3245214fc25f84c109c225d478889211482067c0c08183085208d41168299059611141a889529483314490b8c62945f28bc2618f1108520f143dbc3ed1e2d1ea622385430d461edc2f987a918f528de18a81be8f6f188c22385430bfa28bc34c87b70e06130418584e1037e07e44ac4a2f897e14fc9144a29897e12f427c882894271c0c37f83930ba125d625c852b0a3e175439d88e98e0a1bf41b187208ff30da439047b78a7e12e447484128f530fec0cf83e107c606040c184f90ca2188436fc2fb0dbd1e8e23483f307c1198e222846907aa104c203853f0a6612ea2a1c13d1e2913461f083fb19790fbe00780170026398486383ef1f61112e1f283e3088a0f9c20786290c110b8e0ba817303fe1acc35885270e620bc43fc42df85c60e7c16f44479e363c2c11a844b08aa111c2688429082214fc2d484450cc6074c0ea89d105560ac415082af0532139c29f8429098213841e883ed0f6e1ea42a1800d0f451ea697a87a91f55150e001803515922b346b4854312e91ede5768aeb0f5a49ec2c2862c889713447858429082214fc11a85a9088a112c866866303a607544e88b89170a0a6415782a105561e2485987b704f612fc18584c324e20f14244846293a3130427089d089a33c2c225813d21ca431c6c48a1309a232f2509c4e7046a1154730844717222e4c21484110a7e16a422287e31426074c0ea82b112ea3ec42a187a92035139e1f584e707a1284e22a8e61088a05d40fc922119792816155922289a3001400384d093ab0ab413748eb86161c123dcc2ad2445112e78587b908963c6a3dcc011002a002c631834f19291346730834f1f61112e2148235082216a429f8445027a0f841f383c50986160425f844507ca13841f083e717262e446c48cbd07f6438447586c70d92000c26880350f72398422587aa93a305d435985cd83f217322d6c5ad01c525960058cb292af1b1c475494585620aac717492188aa259493449138d3e17f2414c5590ac617ba121c7030e420e743a4419d862a444a0acc59d09bd04f6214813d02b2003c00b8009197227846314159848606742148411096613342628541046a114c222813d105205647884829846a112422b84530dca20a45c28b8921921eac3309309124120a611a844507c20f9c2638f16848f17cc8114243827a188c123819d096613342f98f1c833b04f427084ed09e210a4414819d050a08d4121844508b607e472e84110112152c80b4829885213b409e8623048e20a4866828513aa405c00986d117162e1c6c28037082214fc65c819f0302060c11582bf07760cd40918118905304f421484e1033b005c4704143833a0afc07880d10282050c24147f188a6103a263c6610f3a131c30647c3802e1b1c4ab4701882206ec0de86330a7e07e41858707030a20a438046d1843206640c0419d830603540ce80f08547152c25a413d88520a8c372813d1e36080c36888730822103c0dd81bf0a7e074c0ea830b0c8e1d4c32186b305560abc150831f250e2c4c27946d189e2138448989d111c1139615880c0854704f4372909716ee2de4214823508ae112427284111f4e150427884b3098a13343e187c925661fc449086610c861acc35682a30da12486318862d03aa1c42489c203081e114c1be8243881e10440df845b0a7e152c18582431cb91e76330864b082206fc31687230a7e0c2c48946478c5a192c38387230e0113962078411088a116c29f854b1cae1ea480843cd88a60f320c6c40f0c8e18c209ec6e50c82063478587eb03a60754272879d056205d410081ff02791e76037879d1c521e8e0028c948f3b00343c8c00718c51e1e00880151c5101be100806f24e1139627684e509e213ac4e8828517122e140068429046a3974208844b04021504335c97502e90d3e100837c85e70aac335418d831a2484179834f06fb0ac40ba434f8f460bcc3f581d503a619043728873037e0c2c037837d069e1e4422cc175053209ea1a7ce5d08520d3c121437d8f3a05661f083fb18f501be439837d02ea116415582af05420c7c3d0879f0f0e1fdc09d873100de1ab40ac8751258d1e8e17987eb03aa13b427081bf061625143d18e5d0852104429f854b0485251618584ed09c21b940ba829905560e6c22283e504f642ca1cdc4130a960df2179c7eb03aa074c10081ff140a2514158813d817e030435986b110e6055c17985b7027a1d343c3839a928b1fac502820103f207540e98a130dca1e444a283d3053221cc22292f51c7a35a491d809d193d) (ReplayFast.packedGroup 6 0x188c1ba9149085208d4222865d0cb20f941f087230cbe13841f3862d0d5a0dfe34183c486eb06044ac81930622138433183e2862319641f783e0833b39dc96f819c80f7053404a406f827a01bc188807b0bea47aa050c36504a20eea03dc31100de028409e81bb037e0744185837f227e10a4208853f00f60dd21bfc13d062201bc05081bb037e0c2c0e884290822340c29f819306eb05ac2fd827d0e0647c43838a468623131c18880a100f604f40378311014206fc18581bb03aa074c0e8862302d60dd42fd827d085208d4208853f0b521c0c38383690e4218b42bf875309160dfc5238c232382139c335437f8ea6305426791bd0fb2139c3e44375827a17ec0ea81d303a2188c0b584630e4610a411a8411088a14fc2d483e507c21c0c27083e70e0e0da439086ad0d660f14316857f0ea20bac14c82af055609ec292848b17c61eb2188c13d0bea01bc050813d06ea06ec79581930622340411a8cf70f9e11541168c6c862317ec68083111a090dd603780a1027a06ec0df81d10616188c0b585fb04fa0dd44d18181030608b4115829905ea0dfc231872308961abc3638ec1120e4702231c7050dfe165c3fc444b8e46194c4ba437f982e306421483bb08220da444d4375a276450436384290d1a217c20843118f861b1c270844a85e72d9c5b283ba854f08ac94a406f81420c4426382a703760bcc0df8f6303aa074c372894110e610a4208840f0a7e151c231837d00dd0a9e09e85f50c460a9c49b8375037e3d8c09e87af0bf624c414c8183030e0fb41bf839b8d8e183a188c13d0bea0e6c18880a105e5114634e870285e713b43728171037606fc38083d310e605d40e981d505e60c2c2288299055e0a8418f92870f3e1fdc39886ad0ea2181c279827b17cd0e6e18880a1027a290c1cd81bb037e07441858429082214fc03d816b04fa1c0c3838f650f431334348439b81420c4437281bb037e074c0ea839b03aa10a42078411088a14fc2a3854b07ca1384231c30b0dca1c1438187230e0e1acc31682af0556122c18f84630f6a1e821cdc1bf073605d422282b107ca13840374a478d8e1a32521c5fb0279280e25192cc862304f42fa8310914b178c2f6815d02c210e402e464d899a3cca1c1c28b13510d4621483508623188c18882a685c70b8c6cf40a1827a17d4050429f819e14c428b40a1870607e409e829f0c9a22945018201046a38642228c87244234fa04fd23b0142027c96686589407290c3e7890714051f3e31189590302061c3e74a43948608d422a8eba914b07e46e98235088a22940c0819319ed19368df8235088a11543268ebe948737ac6808235088a48823e7c235088a0f243e74a039b3e39d411a844505c5241e22a8234914b448410085411d451e5e0e881bc8a83488467b42e3a442334a14fc2e3053e15042768873135e41d22a0c9d920bd0a7e17181f90c461e5c14f82a7040215041e883d3088a229401e8089012a04c43c483ed200522961f68ec88a833aa411a803d088a022404a8ff102621e2214fc13d0c4624dc21484110a8e150414f47978f5e0b8e3118311054e07e41718797114a21cc3fa83d107a611141f68d77244232aa452c4ed13b21fd66b88235088a48846534797827a1a8c01e87f5114a0f441e98797088a02540448131028a1e2448388d325ea0a1c170490787da3f92452c7f5117e00f411a8445012a022409887970f123f823fac4ed09e21ec611a84450112326c9108d5685c7188c18882a704020b8c3d484ed07a221cc1f68e4a8f53276472242e38c460c4415382010f5238541e883d308a20fb4171479785560bcc3cb42e38dca1e2c3fe82e28f5308042768e148f170a6415592f51d291e2627884e48e0313b41e84383898e0e0a332c49d07c1131e2fa813c87e306540c0438383f20fc42638383227e080475f8235088a193668192211bdd0e0e1f884c7183e47ac60e842903f2061414c8181030e1b94208840f0cca16a422283e107ca0f9c270860f0e021acc36581d50706149e9558730898f07e409e86230d4617ec2938201098e3aec76082350d8e11143fa865d09c22292293c13d0bf6188c2148235088a0f841f286590cba0f9c270865f0e460f1435689590c5a1a0c8a043f18c46149c1f88375827a188c1ba89368a4f188c18883f1854e08040fc83f10a4e10a411a84450822152c7278cad244235e22e9c28f04ed149e09e86230d4617ec2638429046a11141f0841107ce152c1e284cd1ca1131e23e83e107ca196432e852d0cfe129c39d840704c2098c28d802b0186024a22bc54b120d0fc610081f9027a1a8c2148235088a0f841f383c5099a0fc470f803d011e323404e8d4487e317ec710847d01120f8450183e487df098433f43519b4e13341e284b307ce13841f1413d87e20d4409e83ef0a86131c0dd858108b6115c72e800f001a42341be8fac88af115c1be8786898f080c10484571cba003c8464457802e004472b43ef87de42441018175037e0a64155830b0f510fc622b84c706a2174c0dd81bf03a6075418584290f3a103c2088453089214fc5c28b890c8e190c26084bf09c2130c35986ad078a0dcc17585270f121ec41f845d386a2115c0fc82090852103c22284531cba36149108cb88b03103c314864c88af290c3c584c706a206ec0df81d303aa0c2c214879d081e)) (q (ReplayFast.packedGroup 6 0x2094497489b8d0a245a42fc3b707660eb41d292470fc62eaa424cbdd0e4a2f6a412c64312551fe6619872518611fde00b81a88feb176c1d2808f012600f4065814c892717c424947eb88a60f3a3f1c20904062bd23ecc20303751f46212863e8f9f064c3a947b5879e200a3cfc81b0eb60eb41d286450dce274c3cf8a4e8f5f1d5c4a4875512960eb41d286e90dce24944a1879fa5de0d12383c7d50eb61d643aa89610c86259a249c5eb25aa176c383847f0bce0ff43d7871109261d9660483ed17e9124e3d785e70bd60ff496a85db0e0e11fc388883d0cd21d6c3ab8493084a18fc0e8879f247a1d940dd44938bce17ac1fe92d50bb61c1c23f87af0e2220f433487570eaa124c3d887b5247a1d943e1c7d1037d1d962f385eb07fa4b542ed870708fe1ebc388883d04121d941f68b008f6b1ebc2f592d50bb61c1c23f87a88f6330141f68c328927179c2f583fd25aa176c383847f0f5e1c44334875b0bc2124c3b288c508b62bec91e843b00a6190c49d47658bce17ac1fe92d50bb61c1c23f87af17f21cc4388883d0cd20074104877d15f6064c3d844938bce17ac1fe92d50bb61c1c23f87af0e2220f4334801d08a60fb446284930eca08240c98b010f6348f415947afa5aa2cba159c75b0eae17ac2f083b7075a0aca383d2d50be21c1c2fc878b173e1ea62f385eb07fa1c443cfcad907da2b4a3c5c03b086e107a3b2c6690efa1d4e00481808e6322243ea88ac8e231d6c3aa87650faa24d432189388e0f176c2f592d5090a1c1c2fc80410d911c1e00e85eb0bce0ff438892d50bf21c1a388c5e70bd60ff42ed92d5090a007400785f90d951c1e0c086cb96f62e6c5cf8b7d04062222364c3b7076606cc91a81aa8d5b0bec37040ad800202bc056825f00611a362ee85d70a6e14c496946638b3e0d8409646478b2615e2318c0410005182e00b81848b0301a411b801704a6060a2a0c395029d1226299852b07b9109e330863086a31a9c305431f8ade12fa175c6c70c150b8e12a80b2831b04f42fa806f031a112c171842905d61e7475d92171bd50bae11a8453088a112c0fc82eb1d4615046e942e380de06342258429046a1114171879d1eed0b8e0fc820305c639d2175d273145d06361a882eb00de112c0c68429081e1044229854b0f5227743fa81f90f3906360c6806f063e160422283e509c221cc214879d1dfd0c7e0fc818505322902175c351084e01bc175818d063e160422984290f3a464c4d688be863f0bac03781f90852103c2298649063e0a6497a8f4c863f01bc225813d0d661abc27889ad0d8e1ec433142eb81e601bc372818d03a6075424481bf0b020c2c22283e509c227f4208879d0a7e191c3a986430d661ab414c837305d64bd418f8be712d11226037844b027a07e40c081870912000a213c351084e01bc09e85fb031a027c2c0845308521e744d687fd2389109e1a8806f0c821a8c0c6809f037e1604185844507ca138425b84270a7e0a6438281850b860e5c3a4409f83f206dc04f418d80de06ec214818c86a30d44346806f040606ec2c08453027a1b24214879d13b91b2610181bb0b0211142fd83e509c2269c25b840b0f391a364ec8ef286a301bc2258351040606ec2c084530d1a4b7c70a468d80de080c0dd8581088a06fc185844b07ca0f84270852d0d1a1fec382468d89c2190435187230b861d2432586b30a360e5c33080890f150d460378351046a114c7934351827a17ec12083508cd70bd416e46639d1e0c347554653871e0b722bfc3e707c5151e6b580351c7d139e1018170891303cc01b803d09123474330860b061a1b1c69444c78e224c2496344899a4a00f46bb444b88b608242c081ba888f0a640c14375a5be0904693406f827a17d403741ff931e060a0acca1307260564390406f80de07fa04fc98f030901be21484110a7e08d4222809f00de0dd426184be86eb0f141f383ed07c23d8a188c4e1098612f20ffc09f1f0105662ea8748813f04f42fa809f00de05640df830b0852104429f87050e061c8c383862d098212fc27084c30d5a18041e2419d898612ea0b7c56f098105660ac809f037606fc0e981d5061610a411a84110a7e1c0c383862d091605d414c827b055e0aac1508be724f5056604f806f027a188c2fd8429046a06fc208830b0a7e1c0c0ac838303fd0566222842906161c0c383862d0cbe19640ac845506ea06741168e95062a392a0acc30b0bf605bc6ea8dc5062a35dc2b7870302b213020b7c2411dfe0c547a94159897e13e40ac409f80de05bc04f41ff888e12fa0b7c44b03f607fc0fc813d0c4617ec21482350fc6104422281d50a7e16a432c865f0c5a1d3c2c2816f088a196432f81870622182c30686cb0d921b1c1f6848917fe1eb2225c13d0bf607e43118429046a1044222853f0cba130425f872309c2130c4ac86ad078a1b1c1f383ed07c244a21f7c3a9075e0a5204fc06f013e07e4100813d03f607fc31187eb03a2075421482350822111429f865d0cb21cf432f862d0e0e1c0c1ba816f02ce098496684a309560fbc13b829913a10fbe0da833f06c2018c6e28a051aed05be2fd84c1097e2744295816f0542137c2cd859f109220921bad2df0482349204fc06f027a07e42fd83750c46027c4ac84e10852277c208409f8c46448c6d0823508aa111404f8e7686eb) (q (ReplayFast.packedGroup 6 0x2ff2412c75b0eaa0edc1d28233046211dc32a448b875a0e9424547d19866481c60c892509661d643aa84e10d72236a245c83911420cfa0f8c5f90eb61d5c0f887d10c7d07c624585f1003a050c1db83ad03e21e2c2228823100620f41e7482383a2273a403c1930cd1122e2fc880709161d6c3ab81e5086e18fa40cc13300e5201e2fc81430f820edc1d2823708e61e2c24547d1886e122a3e0c75b0eaa11c432a47b385ba060a383c3b7074a004400b8238892b050c3ad87570eaa18fc0e086fe8287050c249c5f70bf22e820a1c5f10926050c2fc849525aa1d5c3aa83b707660eb41d28b9f16fa1ecc5d28b9b0d8e1c1c49c847315de08240df897d06161bfc3cc47b3892617e43ac8755244a1ae45ca87af89c21ff2398c5e70bc212e426b44b1899a12c20a1c143092b12542e7c1e50072072a24ac5f909170edc1d983ad074a2b2a0a1d2d50bd6179c2f085db076e0ecc24585f9092a173c3d781a90be2101c2fb84d70286120c42f8731124a22fa0a1c5f909261d543ab81430dfa17842ed85cf0aea0acc00882408f5f1d543ab81430dfa17842ed85cf0aea17e415985290925173e24a87550eae050c37e853f09160edc1d983ad074a4bac5dc85cf175512563aa875702861bf42fc82b30916124c96a85eb0bc2176c00b85f10bee09042ba9225000600d424184951271050e0a1879f8bf22ea22e7c75b0eae104c20887d502ad16160df87d50825122e96a922c82874b540a1922c82af055c0dd442d8dd606fa0a1c6e509264b543ad87570bd617842ed83a502861c94216848b0022005400b84830b0a054442f85cf0c8620144b18b090dce48942b9895a8b9f1b943ab85e10bb64bec4a492250dce15cc4a1448b885a050c37292d50bd6176c96f848309161f543cf448b8926050c2f592d50bb610b496f84830916161439286e50eb61d5c2f085cf0c86258c373895b0ae6043c91288051611173e2f592d50bb610b496f84830dca1eba245c7250dca17842ed848b0b6a190c41192fb244a15ca2dac75b0eae231a245c7d50c8a274a216c1430dca1d6c3ab83ad074a0d143f0842d0dd61b9c4f78645125910b63ab88950c8a226c494415783a21f420a1c1430dca124c96a83ad074a10b41a28157102a489437283a5075a0d142f585db090620ec0a8848b04e2182c00f858500cf019c57a8b0905622b9a2c2c5eb076e02bc0588529806e21ba245c5db074a05442f583b7076609dc14c82e1002e06041f083e509c2122c03380270161019e3aa8067175a252a033c7550faa019a245c6b31611055e37283a5075a10b41a2814309264b543aa85eb0bb60edc2e7827102ae004400a800b002e120c0a880b110be252c427882f100d055e2f085db0ae64b7c010849325aa188c3aa85eb0bce17842ed848312720f940ab851b059a217c120895f1236252c21d87630d0a014c2058c0e82af24e401080770eaa1d2c16580c50196217c40c884f12be246c4a581570a5216d42c287c109164c243d545cf8bc21b942ed857302860e941d6842d068a01dc24992d50eb21d542f585e70c161aec13b85cf0a360054465848310be24dc4af894b048210ec3d980530be2224c20592388b9f1b941d283ad085a0d143ac87550d76124c30592d50b9e205600892de8b9f178437285db0ae61d542f5848310be173c4af8c110a92309a216c14304f6050c2168493002e060496a85eb0bb609e43d988250fc220543ea8823242e120a412c493002e060412087b38eb61d5c2f585e108764a7431f442d8f6610b4372849325aa17ac2f085db07660e941708015104a080c40a85790ae620ec96f8482904b124c2168bb9129a2ee437287550bc2176c2b98bbb102a152442f89eb04760c6c5ad47b3885a050c37284930bc2176c91282cd0ae620543ea82030f2e2ee2216c4930eb21d545e7892f028609ec2168bd90bf62df2216c29917b62f3c3728681085a20945e885490f6520964a984bc8f671a043aa85e70bc2176c2b98bd109ae133453241438dca124c96a83b3075a0e94412893110921ecc2fb860b17b20b744ac82b30526050a498c825179e124c3ac8755125f489435c8bd109c21efa44dc6451261209637283ad074a0d0444d882512822032412cbf118220c5c49f882491370eb424992d507661a8c39285f7125e17e415982930286182c00f871300fe226a0a1c6e50bd6179c2f085db07660e9416d82dd002e226c41d850d09060f8c260803524ae15e40a184069137008437283ad074a0d043ac87550bd6179c2f085db09ae15cc44d87d51046120c11d895092b3005c2fa86e5075a0e941a087550bd6179c2f085db0302064c20383e107c6120c065850d0ae64bc44a8c7df136a27aa497c7250dca0eb41d283410eaa303c97f892e929b20ec2228796904b20943cb4941853225044a3d2b917c12506249880d0eaa1d6435c84e1053248943df92b917c924be497893f8faa1e5a49cc7070eb61d643aa8a3c926f1c1c3ac85eb0bb6120c42f8946926b24d449b8bcf132a2ee249bc93717ba26545e349378f7e2eec4ca8bd0926b303462187bf18411e5e3ad8757081e104c21286eb0f2e18fa48cc6c70e4a1aba44dc9191136253a48cc6830d122462498c6e912b9249660c84cd185d245e2668b28918b209449248bf8eb61d544a8894d0c8624fa412c75b0eaa) (ReplayFast.packedGroup 6 0x22a631486271395229e00e87df075a0e941a080bb0eb61d643ab8755138227144e389c31376189461c89a117d5226e3ac87550d72130420c80030f531d6c2f580150f3a004c00e8825257d0c7644d87a90d3e0c7244dc50d003a481c1d683a504f204e41a247a98bce178426f831d8006106425f40cda40e0edc1d983ad074a1dfc3f6883b019a08dc1a2827904f6226c16580c511460c741db83a50efe08dc4c285e70bd60ff43bf8003006200ec3d48ab691471dfc2f585e70bea059c1fe80310cd21c4455b489b8bce178444d40cda40e0e941d687ed068a09ec13c85e70bc2033444dcb4109791e76903801d0eb61d542f385db07660eb41d2800f001a2094170851f0cae13042b6834504f61c4c3ef8989003e261c574891c849b19042f585e10bb6102423f824d08a62e2c94b84290f39093632084090bd6176c23f86610bfe02ec340875b0eb21d5c52c8a570d0a25dc12688ad02ce17f244acc41244a30823cec0bb0eb61d5c40192c917fa28ec51387090faa1e7497948938eb61d5c314862b1439213e3ad875713ee189c4fc483989da12ca415c75317710f2e35283ca85271d5c3aa85e10bb60a4a406c01707c51f8615686b08f6b0ecc1d292250a1a0b723d2c30b131d1e7e2f585db2416087c241476d8012064c01846c1876e06d41d282330eb62f0c61f8429040624ea24ac3b707660f840058996887700441f042b3800a4b7a0f8c171177d055e0b88bc2817702ec4634143862e06fa05dc0bb02ae1ed205dc0bb0bf20acc0f885eb0bc210ec01c886f155102ee05d86c10bf217c41db83b30fc2482c0d587c507ce1db40a1875b0eb21d5c31f849503821e7c44f86e90c0a18044534767978647fc62346c182ae0acc3b38445081e17c43608bd28f0b1d5c3aa87a482af0acc3b3844502ad1d863b087848fc3050c15987070ece17ac0f885db0906020400147c587ce1d643ab88870c0a1804473476781760f9c0a1877f0e0e0f82159c5f10176050c1db83a5003a17e433482b30ece1dfc11b82330f87003c90b47678be202ec1f381f1028617ac2ed83b70766120403e8767010e06ac017476783e217ac2ed847f116e120205dc5f1017617e45cd46c18eb61d5c212863f03ca2b6235ec75b0eb2282c457819d8c06282205dc1f1033a02ec00e92250eaa1d6435c84e1164e124c3b385f9172a12dc2a48b348927007491285e10bb615cc52a857487af05dc35d40bb833a02ec1eb898f10190f5e0ce87590eaa1aec05d8267033a4c1441c87df0926050c1db83a507ae05dc3e2823b04610f5e05d819d260a20e424983d70f3d124e0ce80bb260a20e413381f102861d643aa85e10bb615cc3f092430d7605f412082b2817706742fb81f1028607e43ac87550bce17841db83ad074a02ec35e8341091a124c11986bb0efe0a6422284df097e14fc209817517711af60f881430eae1d541db83a50dfa14fc35e848d092608cc975877f121a2ee235ec3b707660eb41d287c3179102ee0ce81f102860edc1d983ad074a20e441580bb046612345f08893179102ee0ce883910561b040f881430eb21d542f085db0efe213c05d922502ee12342b98be50d7a2f842a483d51135213e3bf819d107220ac36085ff03e2050c2f585db076e0ecc240822d131520ae0a181f90eb21d545f9848d13ea2f1a360c8390bee07c40a187590eaa17ac2f085db07660eb41eb8573244a17e435c850f10561dfc240822d244e1b02415c1f107ae1f840a183b7074a08dc11987d3801e4b7a249c48d017610120abc14303f21d6c3ab8157081d06760ce849316691f0e0a181f90eae1d543e14493918e1d543ab86ff0616050c0fc8493037e1ed62fc8b7c8f2f2cf4165926c89271d543ab86fd0a7e20ac24a42938dfe1bf419d8574849f0cf4408419d833a093c14943d787ae1e5a127c5e70bd617fc1fe81b502864ba400186e503e21d6c3aa85e10bb60edc1d282b3006a00dc2fc82370af2195422283d5098226d42098b8e8177050c3ad8755076e0e9411980bb0461067614985ff0286067400e84931022093c0e192c100061dfc38347978fa61bac46f424f83e21d6c3ab85eb0bc2093a249c01d028617ac2f381c710de101a1ebc75b0eb21d5c1eb86eb0dce27bc4f9860311510f5e3ab889507ae180c46e86e911450f5e3ac875715121ba44f3419d85262f6c45f81f102861d6c3aa85eb0bb61b1c1eb872517ae19542228493045a12041ea81f1179e104c29f86e70a921a2c0ce8bd0892711141db83a50f2d0f5e36381430eb61d541db83a50d5e183c14c81870926195422283d70f2f08c423e87b487af1d543ad865503e2050c2f585db045a060c1eb848089270edc1d282370466003c0c142938f2e0edc1d983ad074a2c7c24986810dca07c40a1875b0eb21d5c3aa85e10bb60ecc1d685f924961b1c5108a230dd2285c4e1857903820cdc31f8293084a25bc34483c48f2f213c0a181b525d20f842228797118d0ace0f885f90565231e0f88b26909321245eb489b8eae1d544df8a1b0dd22862427c01d109e226c45fc5f717b1226e0f888930bee303a449c14303f21d6c3ab81bb037e0744375882b0c7d213e00e81f10eb61d544278c1117b61e5c22286552465213e0a181f90eb21d5c3aa86c71442288c37481bf003a0edc1d983ad074a2c7a417cc2d07da)))) (q (q (ReplayFast.packedGroup 6 0x2efa082c01f003a11cc1c092070046489407180cd0bb60e940a8875504961c9403b80210c4a189c384810500a62d345b88415026621f442286eb00ce219a125c01f003a11cc1c092070046489407180cd0bb60e940a884450eb61d5c5a78b730266092c6228709004222041dcc64500e50e061dc83748497007491285fb174a041601185f30bf61c9403b86611735038e05d8b0316162c243928077004219843848b010be62c1a011c01f0e0e16ac00f8707020a0dd4903875b0eaa008c32b8bd7160a1e3423980e28047092c00f8381083204141ba80bb076e0eb44128403004607cc3ee4023803e04141ba9207004611cc23b8c4316da2f5c18d80e2804717d42fd9207074a04141ba83ad068a1c1c05d87590eae2c0c585858f160e008c38489f28e0f092c00f8381083204141ba9207095a02ec3ac87550bd6179c1db83ad074a01943838771068a1dfc412823708e21f740f985f502d20ff413c800302fa002435d8669114d1f762f083ad25ae01823bfc3a5075a0d14032875b0eaa17ac32b92bf1042310a3b8c707070214fc0828375019a00743e08b4b24922db2383c065049602ec185858f003a1ea446087c103be1c1c0eb458f8616007c1c08419020a0dd406692070eb617ac1d983a50fbe209c13d82e1000605f400b92be8497007c1c084190a7e04141ba80cd240e0eb41d2858f00ca1dc41a28add08e2092c412877f0fbe267413d477f958a492456347718b1e01941c0853f020a0dd4066801d0f822d2c5b681330ee20c2c0814771803a48943e080cd01760edc1d983ad074a1ea446081f70e0e08e40b4816504f21eca2c7c01f0b1e16ae00e87c108e62c122c7c10506ea007c903858f0b5611dc55f45ab875a0e941a28c4317ae31043c687dc8b1f1d6c3aa85ab104a163a2d5c7550eb6100c2c7c65715b9100e3ac87550d760e0400f841913390e060828375003e033490380bb0bce176c1db83ad074a1084020803b008e13040fa8345070211c4125851f03f2209c0df8ad08703176c1d2814d16962db458281330efd0dd60228770820b007c20a841707020ee40328477020a02141ba4105822a046c0828005156d0ee62f5801f082a130420b80cd0eb61d643aa83b90bce176c1d281510806045408283db003a147c95f86bb02fa20921c0c01f082a0334903875b0eae1d542f585db075a0e940a68381003a0d142d58827100a019495f81f9037e2f745ae8b3d0266163a413c75b0eaa1f7c24688250cae1e345eb48058b56481c1c080e30eb21d5435d8299003a007c23b824b104a12341378af881c70e941d6801d068a038c62145ab870203342ed801f082a179c28f84c0870303342ed83a5029a007c20b8415240e0eb43e0847316962db4582813307021dfc2d583448eff310c3ab87550f522f5c3c6858f90c22194373886687031f0400f9207188612b444a841501760edc1d68067070207cc5eb878d0b1d0e0691b8b9e80cf02ec1d683a5068a48dc26083db03ad007e0669207075a0e943bf87ed07020d1400e8047244a107c41381c1246e2e7c49c85db074a053405d875b076e0ecc1d681f700ae02440eb801705c2007c5d286a70e4a266c5858805123d007e1d983a505c2019c00f4827803a1dfc2d5c5ab03951ea602381cc87031fb43bf9207104e0e043f187a900391f8e3ac8755076e0ecc1d683a517ae1f7c13d82990e22489435c848d1006138443b8baa8e2302ec5ea8bd71092210403b85f30cc22f4a1c0c827019a0e943f6877f240e0edc1d981b50fbe09e413d8381244a0b8400b83e10e2218c411b87cf11211c463bf85eb0bce0edc1d284070c36060431882368703481c3f681b50efe1e3406683b7074a0e0444d87e3111219a4388817d046522263ad87590bea48c40bd86208fc7226c3bf878d036a0edc1d28005001208dc3f18711112217d40b387b111120c6c5b4489b8bd6179c1fe85f511231e4c18d8b56870317ac2f383b3075a22441c083fc9123224441d80bb0bd617841db8443083e0104057802f02ce2b3a448c3a50efe02ec2f585e70bc20edc1d9928f1076110c20f8041046e228c567483b8076000a413c3a50efe0edc413831d107606d411988f1046d20ee413831d019a176c1d287ed029a1dfc05d85eb0bc20edc41d801d046608dc0078041011a107c221809d155920ee413831d0efe02ec383883b0b222f5241dc77f104e0c743839225240e20ec2fd859110832f744248b1117b120ee3bf8827063a1c1c91292070b222f6c5ee80bb0eaa1c9403b80210c4e2a1c47d853f0f1e108a413c77f240e12b462180e3104322543eec58f173d1ea602388c10b571c1c001458f817630d43ac87570bf617d461f88211859038e5cf80bb186a1d5c2f585e70bf617d461f83fd105e1c244e240cda40e0edc1d683a501c61dfc3f6883b003a0d1406687df025a08dc18e8add0076224218ec99111890336071883b003a0334096c0412439038e05a9207095a02ec3ad87570bd617842ed83ad074a226c286850f003a1ea418e834100060114020803b082e10643ef92bf029e4b4409687dd01c6007456785f50fbe0eb41d283410eb61d5c45489ef13ca47f445386e70f61038e47988f9104e23d4420858f0b561b9c07b838501c522a600e87df075a0e941a080bb0eae2b3c45485f518562fec8fe83ed114d) (q (ReplayFast.packedGroup 6 0x8207cc0f90e4a0084384813f040f17cc2fa8ba0827f01dc3308101020b17ec5cd410180ee0084330931881f3109c61886330be61c2462240cd80ce007c3ab8755019a1bf407c8c4902022ea207cc7550eae033437e801f0eb21ae42708ba90eaa1d5c37e8c290bf61ff462340cd81f20332080cc290eb61d642f385e10bf617d426b8c471866133433086c714cd033608280cd0a7e019c00f87570eaa17842ed85770dfe2f2c551810117a22eec185801f037e08244788afe82030c2c12581010bf62df425b81bf09da13c40fc8b8b166e2dec090c2cb0c150406185864105e60d440808b6911062dc426c82eb0c12061c1f387570eb21d6c54784b724a613844bd8271112d040625b81bf096a06f4081810109e213ac10482070b1a075409f878324fa04821a8c75b0eb21d5c5ec8bd30cc21b1c03b8a8f24a625ec1758609096e09c435589b085e717d492f8ba084972dcc5ed81b7188a49bc618866100ee040c08084b5037a0e142db84cb03aa1cbc9548120836f17ec5d24105819a14fc033801f0eae1d542f085db075a0e9407c85770dfe2f2c185833f003a04140db85f5170617d41378299172a12dc25a84e1099a1d9c00b81830c360f8a0dbc1b704de09b414c824b184e2eec60c8c25002e060c330818705d5092e3ad87590eae12dc25a824b0cc201dc3558c4524a61a1c547424b985e30c492986ab004106de5d88bf117ca2fa45f78017096e198436384e10afe1822082c5f3020a2ec45f88be517d2005c25b866109c201dc1f186a50fe504163ac875704de09b414c827d0d42130c25a8c271776306400b81830cc2061c1a8807681f3033429f801f008a22846148c49096e2914278920d16a1033629f801f0eb21d5435c84e100aa12dc61440558eb21d5435d86b909c214fc00f87570bce176c1d286ff1796228418580550a3205340668aa3091a20945ad8b3b24922bd4239804100220252066c5db074a05341db83b3075a122c16c80cd01f212dc57f924905e503e623987e8819b12dc5a240559012015400e848a80cf02ec59640558eb21d5416786ba804713c425b401f81762cb401185e70bc20154330801f0ada0e0425f92df09be00142f98ab2803f008c02a8661020a019c90383ad074a0d14066824b003e191407c8b570cc203e40db8ba10be62e6a0dbc3ad0eae1784384873301ee4b5c41640f98bea06fc5e9401fa40e008c03380550cc2033412583a5075a0d140828131003e02ec3aa83b700421894313870900a623ec20a81f303ea01642fd80f916e106a610481be819b481c1d28067075a0d1401186410fc60154330824b063616ac5b44055820a04c401180670c82007c22292070eb21d541d683a500ee01541a281a9083210540db87df0fc609ec06683750e4a0c6c5b0930f16e50dd60988055003e06a420c9207074a019c1d683450fbe09ec06684450eb21d54602930f0046176c2f5801f0c8212143ce8002819b0e9406683b3244a4a4c17041b780ee02ec3ad87590eae17ac2f383b7075a27bc4f689c90c5623dc0f981650bf617d40b4896d0d0a311c6178725113e311491283fc835304c402a8077070a06a490383a500ce0eb40988055068a01dc0118641003e1d6c1db922508e6212411b80e3041216d4495881312b506a625f84c1240e0e9403383ad068a033425684090bce17842ed851f0d4606a43ef8b4104f106a603b875b0eae27bc2a889e480ab019c0118641003e033490380bb0bd6179c2f085db076e0ecc1d683a5008a15b41ba811502360e0426084bf068211cc28f848d0886209402a808b09be00142f985fb07fe06a43654105803e03342ed83a5020a06dc2c783b900ce008c00f8445019a481c3ad87570bce176c1d683a511021ba4022856d02360e0443d84c1068211cc373851f091a30145a88bdd178e080c20146e98eb61d5c44083ad074a0d145ba86e910c5163e08280230c82163c44185ab8bea2d5a2c7c1b7004619142c78067003e033490380bb0eae17ac2f385e10bb60eb41d280450ada0dd408a811b070213041a084730a3e1234221882500b22134313883e8b1f007c06685db074a0ee20dbc10500ce008c320801f019a176c1d28077004218940298415082e06dc1dcc151029a021496f41b780ee008431280530c4e02ec3aa83b7075a21140f981f500b217d408a8882820b019c066920701761d542ed83b7075a0e94079814d068a041403b802110ce189c3ef88450b1e09e2082d207074a019c1d680f3068a03342ed814d0046190400f844501761d6c3ab83b7020a0ee444088630fbe1ba43f18279180a2d4420181b71086163e0b481f288071d6c42583d3104a13d42468c4887730e9407985db029a19043228661049620dc1d283ad068a1d5c3f18bd310ca17cc3848bd8849730cc2fa8ba8820b481c1d2806701e603342ed814d0046190400f84450eb60edc9128473109208dc07182090772212a033c023003e111406692070eb61d642ed83a5003a4894239815101c60e040828b5118922dd40998067077221fc35386a50181019e9038023003a489400f847301c603340828b5107022dd409980bb1876176c1d281510eaa01dc01088310c4e014c4228415101e019c07c4105803e00742398381240e008c91280e3019a011c22280bb020a2d245b5813300e6082c0018ab50012) (ReplayFast.packedGroup 6 0x604080c165173d015601080f9019a007c05d87570eaa179c2f083b7075a0e940f985fb0bea059426b8101036e1bf437f88a100aa14fc19f816324be30fa0b1c75b0eaa17ac2f385db074a1f0432a865708ee0ff428b8825029e1f4445889cd25ca275a080c0cd01f200841d683b7017607cc2fd85f502ca17842f3801f09ae092c0fa875b0eaa17ac2ed86e50202062c2bb87c10caa195c1fe8445104a058c28b82f3139a22c41e98bf885e74b94120424b817617ac2f38c35186e30ac3e084cd07fa2fec1f686bc836f17ac2f38c43188e30cc3e084cd07fa1ec435e41018bc200841d683b7017607cc2f3801f0bf6135c0b285f501f203343ad87550bd604040c587c10cae0ff46008bf9104a133438482f30d79062e3ad87590eae30fc61684cd0e1229a4536860311a104062f08021075a0edc05d81f30bce007c2fd84d702ca17d407c80cd0eb61d542f583c707fa040432b8c3f185a20bc26686bc8203179c2f58021075a0edc05d81f30bea0f1c1fe80f903ea00ec210842502ca17ec00f85db104a058c28b81010e12311461784ed11610406010804f83a218ca010c01f0eb61d54010804f0f82195432b801d1006111441281630fae0f4a02ac7570eaa015437e404f819a2cba010c0210f82033407c804f245e1ff461f404f819a00843e081b501f2007c3ac87550bd6179c2f083b7074a138435c8c4109e22d2c00a83e507c611cc5828237173e17ec2fa84d7187e30b420384cd0d8e1f3c3bc894e804306d4066801f0eb61d540108bfd0cae20940b1804f139a1d6c3aa80cd17fa195c0da92e510762b4a027c0f900421d6c3aa80cd17fa195c0fc8757037e0c2c5c586ff0bf6301460086eb096100860da80f9019a007c3ad87590eaa013c32b80210d72101424584e117da1dcc6214021819a1d6c3aa804f0cae007c01085e70bb6145c46a8101173e17ac2f385f507fa20bc47f4101817630d43ad85eb0bce189c5cf85f507fa20bc507404f804206d407c801f01761d6c2f585e70bc220940b189cf009e1f1c2768627174a17ec2fa83fd09ae48ac46d83ed1411013e06680bb0eb61d5402793011869013e2ed85e7003e06d441281630a2e03e42f585e1009e2e942fd85f507fa135c9158c3107da281a027c021139e189c3ad85db0bce007c0da882502c6145c3aa87cd02fa4c04066883b15b90086066801f0eb61d540108101009e195a080c1b50eae0eb41d28101080a122c5f6834118860c5c47c41018eae179c2ed851711aa242a027c9cf004306d4066801f01761d6c3ac87570eaa17ac2f385e1004204042fd85f507fa135c6168c2b124a283432b81d314da29a41f48669104a133c0c9816d0fb62344027818a820303343ad8755173617cc0808657173d04062f085e7003e135c0da80f901761d5c2ed8825020230dc26681630a2e1f1c53041638eb21d542f385db0e1504060fc85e10bce007c26b80f9019a1d6c3ab8755173e2e8432a84cd14d218a451684150dfa298c2168792804306d43ad87550bfe04040db86550cae1114412824b0bfe17ac2f383fd07da00843ac87570eaa288430188b502ee1aec0b18992849706d441285ff01f2007c2f585e70bc217ec26b83fd04960bce2ff88070f89092e01087590eae1d545108a0d0796180c91583d7116906de07c80cd003e1d5c2f585e70bc22e7c2fd84d707fa30fc41784cd141904062ff80cd01761d6c3ab87550bd6179c0db865712c630d45cf81010c5a0ff43be8892836f17fc0da85eb0bce209408081b702ee0ff444341b78eae1d643ad8a8f00421d5435d89b302c71a9c5d241018bfe1d6c3ab85eb0bce0ff450e8807110d03e600f80cd18421f045fb87550eb619542228b950bea16c460c40cd803e019c06680f906a203e4033801f020219841258c18820303e400f8101184a1d6c3ab85e70bc2135c48b8a688203007c17980f980ce040433081630c5a10940db80f90bf60e0207cc067019a03e40e8816302021984316842505d601dc3958729003e0dd21c0cacf0076108429f824886eb1d5c3ac875b151e179c2f084d714d2498c0e981d50b1214943a584cd08560ef454c87ad05e21832175c04705d506de0b180cd00ce040433080770e4a007c3ad87570bce17840db84d7245629a20dbc0670202198406680770e4a06da175c1cd0842081e185853f0de5058e06680670202198403b87250e12058c0db8c4482c7198403b86e7049104060668067020217cc0b187091661058e06680210e4a04042fa8ba5020217d4066801f0eb21d5435c84e10ee6058c2028b8282c703343aa87590d7213843b986bb053204042f980f903a20bac5f7848d02c6081c0ba42eb8eaa1d643d786b8840f07e440d847310be04fe02381ca82030334033801f0eb21d5409f86810e1204043928c310d721aec27082990ee62fa42468405177a49140ba8b0108e6206a09fc105185d03e6066806701f204fc066806701f20084384820681f3007c03380cd01f20bac60c86610c5e0d463848c2505e717ec5ca42eb803e03e4125c5f51729058e5de85f3178503e607c8163019a019c12486e70c65058e06687550eb203e435c84e1084a1fec37280bb0eae0edc1d683a50842011401d8047068a07d43f286eb02c503e6066806701f2092c39281b7188a1c249378c310cc218ba125c0770c4a))) (q (ReplayFast.packedGroup 6 0xedc1d28233004e0ff40b3899f0eae1d541d683e501c6023c3fa803d04ee0cfc37f8add0fbe0c72071c02100aa186c4cf81010006044403b802100aa179c30d85eb003a101c00f8167032617ec08f83b7074a08cc0b282f1030e2b74071885f020a116c48a8156823f008402a85e70c3617ac00e8407003e267c0c983fd07ca20241d983a50eb21d5435d82d9244a0a4c27082991269040601080550c36267c03b801f0092000a03bc01d00aa179c010861b0bd6101c013816505e217841d6806325b64b5a00ec3ad076e02ec00e81f3004201541d9861b0366009c178807725b62b3a03bc5e1003a0eb402a80210c3602ec1d983b7036607cc01382f1159e4b5c031401d804201541d983b70c3606cc013899f05e2007c05d85eb0bc2176c00e85fd00ee03343b18101244a000c01f80430906047c551857915ba2afc082845b15c61ddc3ba411f803a04042f5801f0bb6008402a861b133e0edc1d981ab036601dc001803f09060f94021922505e2009c06687570eaa0eb41d287b5030a071c37f8add157e041422d81790f31041605d811f1825040601083b300aa0edc30d81b3005206ac4cf801f0202000c246801d0bd6179c2ed83a5007e010c241814f07ca146c16580ce820300841d98055076e186c0d9801d00ee00a40d5899f003e1d643ab87550bd6179c2f085db075a0e94080803f0086120c2ba814f07ca1bf41a181c902ee1aec067851a8203008402a861b133e000a066c03900bd01de02a80210c3602ec4cf81d68043015400f802100ee05945c74077803e02ec0108c0b181a01540c385eb0bc2176c03b85f5252e30243308ad50c1a1d941a08ab080ef007c5c7802180aa007c05d85eb0bc20edc1d680210bea10e408081f3173e01dc000866d00be2b3a03bc0210bea0eb41db80bb020207cc06685eb003e178421c85f3085204ac1f08ba1085217d41d683b7017607cc2f5801f0bc210e403b85eb003e176c24185e1017610e402985f5075a0edc0f98acf006a0414322862711da01f402f412b8bd6176c23f812b0ed5040601085f5003e01540c385eb0bb6007408083e1090600fc0b181cb043e072c0fc85f502e22dea0b1c0210bea015400e81010176075a082c5eb003e178405d84390bea17cc1d983ad052e0922066c0bb004217d45ce407780a61d6c4818643081d008605d80210bf62e7401085fb173e03343308076819b04140104077804217ec2f5801f0bc202ec21c80cd085201da066c05501761e3c364407780aa0edc1d981ab0366007c3ad85eb0bb60e941798acf0cce120c11b876b0faa24ea010c055003e02ec2f585e1049a4a5c0b38021185a30ac61784290316014c1248163036d008602a824d02ce17ac00f85e1252e059405d8077019a30d4214824904961804010424b8eb21d5c51f86271209033603b8055049a17ac00f85e1252e05940c380bb049603341a88ada819b02ec3ac87550c1e1b1c61c86b909c20f345fd922501990d4605d85eb0bb60fb45fd8ab5068312543338482849701dc02a824d02ce17ac00f85e1252e198421482498eb61d643ab8a3b14721a144b840778bd6007c2f0824d252e015405d875b0eae30dc61f8ab90cc210a40c98077084e28ec42786c1107a125412484450495093602a80bb003e17ac2ed8b9d173e2e845cd824d092a120c1db83b3075a0e9456580350d910bce02a801f0bd6176c00e849509061e7c01f81ca85e3007c05d85eb0bc210e20dbc1b70ff1092e3c28c4684931c943738c45244a092461241b98eaa1d5c37f830b0dfa14fc2c2405580aa0edc1d983ad074a4b2a095cb8f08a62e2a07cc0170301019e00b818280ab015403340cd8ffa306a02ac01f0bea17ec02a80f9181219840668c09181e1d6c3ac87570bd6179c2f08a8f110e1b1c1fe8c11244a301c26b84cd14d1033600f85eb0bc24a5c2fd8c0f0bea302433080cd15aa1d6c3ac87570eaa18ac3848c130dfa1bfc185812b121e077c5e781b903f2080c4158ab08257007c2fa8c090bf6303c3ad87590eaa1b1c342868318221ae4398897902d22422066c75b0eb2033451c88b90d06181c1e240f98bd6007c2f092970bea17ec02a875b0eb21d5c3aa812b185e10a4029818b02c630c43928c330dfa06dc51d8a3901f21a943988a30836f1d543ab86fd0a7e190c206418b803e17d4435840e82c71d543ac86b909c217d42fd922518322494259412b8852198403b85eb003e178494b85f50bf61d6c3ac87550e96033451c88b905e2181c4fb812b1532058c51585250b16062c62286cd0d721f9c8fe8a270b6611243e4418b85e21c94396842706b20914263416389860f12095c75b0eb20dfc51c4055803e02ec3ac87570eaa17ac2f08c0d186a04ac616805518821ae45cf85fb252e30fc21480cd0e12310c37e86ff09261cc418580f917ae189c0de40f98eb61d6451c8683145503363ad87590eae28ec45e8603147d01560958c2d017630d400f8c0d0eb61d643ab85eb0bc210e42148b9f0bf630fc3638a3f117628e43138605120a0f140b4868912e5008642788fc803f033402a801d0f822e7c0108055003a1f040668163188602ec61a80f9003e179c2f085fb0bea135c0c54101876e0ecc00587f68043015400e87c1019a0404010416380aa00743e08021019a1d5c3aa86fd0dfe2f2c0e08bc1002e) (q (ReplayFast.packedGroup 6 0x1b7e13b86cd86ba09ea365c3af074e0bd40b585f903e91b26018802b0a5a12a409b452188c216c228ec5210bae1472360c2f704a605dc0d846bd8b96054235bc00701b11aae35b827b251a0e2c0a785090d551ade1c883d7029e1aae2df84c08d4f153425a46a58a6614ac1f14689802e15ec2bc85bb0a0a0f92343c6c30d7613fc37141ed8baa177c24141e983da07a4095468583ce07ac095467d8726170c35b87488ccb0104239841e8a4b1494332867c8cff19fc33292cc8d07003c447467988ee107a336c52f0db519a600982d10309199e27784b28c8b127433c46438012189c315c2f9030518a601c81df0399189e01584970ed9189638d87210baa165c3a487048c37101c1f146038c06186c22d8461231d186e8cd84552329183e1cc85cb029d18362cb871e817700244fd82f50175182627a80c08c073a6474784531d2101f612a807d015d17be2de86fb0e8917ae1cb838d1181179e1c78387118117862e385db87261d122dbc6550b6b19742d9c257259916ae220880b0b1f0f841f2842d8b7210b22c6c5c50a81162e19e81188b131ea40e5838904a604aa2c2c59f025d15fe295851e8aa717140a74551802e0f82292c4a70cf9145e29c86e289d7003c116818489b3145406a4441808e107a21ec4410bbe10f226bc6bb0d8614bc37144cf8b8e1d1a265c36100b5131e18180ce8963152420944958b821302202c03f043e003c20282ee892715ac260448d839e0d7c0e5448b830200040e5447f8442072a224c19f0ea510b629681628807005c201442b85f617dc371432986520732201c1810806073a084c36102124b5a202c1810807072c1c382f704b10ffe0e7825903950f5e1c880cb079b17140a843cb807207da12cc25906be04aa1dec3d509010eee0b0815f0012064c01543b982c2056c10f808a876f127432882570cf90ece1f6860c875b129c33c43a58b8a052a1c2c52b0703170409b437f8e6a1ae21bac6fb04f50d6632b865d111606021a8c56b08410d261c585bf021e05321a3c36b25ad0d0635a86de866b14bc370431d86ca0d7c1d3839d04f20b72179c50f09790a4e2e1829285e3024c04785c501960e4401e814c85270e4c35b8744849b073c0e5835f04b607da125c53d01d9092600a851507c9042e2e2810a83e314f437141d78442173a0e0c03903960e240e641b78bbe17742ea8001001e005c28c81b9036e16642cf84be837316542cd84be836f018402e825b0161028603989010181007600e80a083570074514418b803a20a20bcc01d0669058e00e855282af00743e54137803a17ba095c01d0775047e18b831b1ded04761a3839d0691044609982ad10ad041618581ce8203130c13e869081c70c5c13640cd801202ee0c98182810f0274016407f867a073203bc4f109650156307898d0d61014e21483c4804306f431586f2803f00f43bd401d8eb61d5c3aa85e10bb60e9400f801d0caa195c22281f900aa008437f8053182201dc23e922510122bf42b98151168601fc5e7808710322d8a043c043023501fe02a801f0eaa1d5c01086ff1826014c6088077003a1d6c32a847d0eb21aec14c8657076e0e940da8231091a251a03bc01f00aa014c608875b0eaa007432b81f90caa17ac2ed8481116e2a445dc4053803e015400e87550eb6014c03b920b179e005c3ab80210dfe304c32b81f9037e0c6c5b1824115a901de00f8055003a1d543ad865703f22ee403b88e517c101de00f8055177200743aa875b0cae00840fc845880a7015400f875500421d6c00e865703f219542f585db090222dc5dc817505320aac13d8be08043007c02a805300422f3c3aa830b0eb6007444c865680a7007c02a875b0eaa007432b81f90caa11143ac805315fa11f445b8bf5177205c40c383cf07ce18843b2405380aa007c2f585e1017610e43ad8755003a195c0328ad500a60704066875b0eaa007432b81c70bd6195400f85db00ee1202029c01f00aa2b541d683a500a609041a24021836a0cf4010407790de04da02ac7550eb6007432a8445081e02ec2148b2c80a71d6c3aa801d0cae195400f85eb0bb64ba4043848080431d543ab86ff06161bf429f875b003a195400f85e10bb60edc1d983ad074a47fc2ba802116ba0cfc5d588b7029e2bdc9248796804317843aa87570dfa007c2ed857523fe1bfc185853f0eb6007432b865507660e9490582271546124c5ad8af5029e0b6c924926d1675007602a80210c36267c03b92f900420bc402a801d0bce186c2f58407004e059403b80cd003e2b5400f807f00420bc402a801d02ca179c30d85eb080e009c03b80cd15ba17842ed85790326059c2fd818715c6014c05d8757185630bc5b487090852153c51a405381761d6c0298c3716e21984214854f1465014e029842901762b6a029c0bb00a60924330864503e101fe03b80550042186c00e85e70bd6101c0c983fd003e1d5c3aa85e10bb60ecc1d286fd0dfe2a8c19e849306160b6c97b857500fe2ec4389826e80ef007402a85e70042186c2f584070326267c00f85db076e0ecc1d683a501c6120c03b92df23fe2ee45e081b9175501de3aa87590042179c2f580550c3600741fe80e307aa1ae400f8077080e009c0b2899f05e21c4400185eb0bb6120c05d803d15ba047408240e380ee007402a85e70042186c2f584070326) (ReplayFast.packedGroup 6 0x1b8a4bac4ef10e525ce05e807292e3213c94686bd0e0925be78b85f11e3125b64b385f50bf640124b3cfb30be63ee23ebc42908220f0425787d6848f091c2fa8966848f091c80e49698bf63bc24aec95d0bea17ec8ee49678bf641da4b1c9630bf217dc8564963a15217ec8c34961899a0a8a4afc4ef1f71257686d85f321ad256e80a85f920991826099860892b311849624951a14a17ec8be494f9be217ec6c4414d8b920532455c4451155253639a870492132424361494b8bf634ca4a4c4cd0ccd0dae1b581cc928f0a043ca494386321cca4a0c02b092e00c249fc4cd1f0924ee12e92cc927313346a34937a00217e47d949358bf617cc6c54931853222d2497c4cd1e8d24b60c981fe9257080497341b1836205aa494c6091e3d24962b88422923f06fc04f81bc86ab14fc1aa8690923711dc2e5822708461bec32e491783f20df248ac171030e2604136490f830a0bdc0c0490d8e8a0d62485c25f11b52426391864e920b0aa40604903918601b6060806d02e923fe0c9868291fb07e497348fb89de0f0247cc7350cad23de18a81bc91eb111446148f38a7e12d2476c7fd1e39239e16081848a07140c1bf48df88c20f3a46ec3ed197d236e0c0818505ee06ca194c4e10651235616b818281d714c407548d1867207323d8c7b1005d231e074802a8b43168438148c584aa04aa45fc2cd119122f616686be8b6b1cd42da87109177089c0e548b9872a053245bc625142522d6110818481d303a4076853b005d1a4e34986fe80b7016c02f85a325ad22c62dd8646915b02c40314651802e1b9c0cf875303060d0432848a987ce138440648a78a1a0f8a451c03b086204dc232841e91430974131805e913f0cb413d838f039d226e19083650399225e211841f0b7216542bb489588de10c2449c05b136e0182180c3010dc522461f68c6e911b08640bf488186ce0d94440888c911f12fc44584c0911b0ea41b383650162016a445c52b09bd2226166817e910f0d941ae87a891070b3c97a47b3871e00720ccc3a1075e06643d9488180c2129402d4435870e04aa218c431086921fe0c289e3030121f61fa802c90ef0e1c43b487b8d8e1f8243bc3890c151c7637c871c90d713e435284bc8e3b0d8c38e4381884612641c044c780260afc263818290cf17542eb84de90cb177c2f284de90c71cd437e48618012060a42fc00910b7066c0c146358caa18d437e48579d064ae4757484f8b7e052a39fc5f10bae1cfc361842b0d7121367238e4f08a63912425c009048121267178e2d062a389a422c2f901d9210e25e8843098106de00481b6905f11a433886588ca30f5441783d50c421274328867a9087164c26f484186be018a41fc03b0b1d20f627d8136906300e40f1482f84ae188238cc5970e3120b634680ec9057074418587a890530d8c38d48278e6a1aea412c2210301208616682768b1f11c4211858f083d206e165827690271cd43e2480f884612642e3848490130c6c904480788461cde24c87c50e6e1212402c5930b361082206c4290819200e40187b51d81200e2668e188ff700ec2338431083d1fe61e987f7888a22323fac3ed07351fce19c8278870b0fb438043518ad60d441c284228fcf164c09b47e580160fec1f147e3866e09e226ec515002a0f8a26dc4dd0bba136a3efc4e1135d1f7627789ae8fb70a6427092828faf10a41e2823507920f023eace9108523a5a3e8c54909691f36137872782ea0c2c39347cb899a39a23e2c1a500761f1421047c985320ca639186c283c7078c19447c789de285221ac435026d10b621684228f8b10d447447c188e21b9a3dac4cd1c411e4e0ed82150395189e0c986268eaf1d3442d46eb870e1baa321c1930c8516260238588849b011c12644038806182a365c2f70d9506de00981b6835f003c3ab41ad835e0ebc0d64405880a13aa1dcc03f07711df600987928eab0e343be40cb8722032a2e5c03f0ea9056e020815a87330e642e546bd87321af20f8c30703e10d06297834080ff010c03f424b860e092a2f7c38d0bdd1ec618180ec8f3f127c057479d808e10823cdc35d052d1e661d083af05b115f619082128af715f42ea857a8f2f13d41e8479385ae06123c7c2cf04ed1e3612882308f0b3a9476484531d651e0e129838f02ee08c23bfc49b083d1df637d85bd0e8d015636380548ef719bc32b477988ee108a2f4c7250d65069601d84370841021e0b085e90bda057c0ad8005010e00ac0d283fc89e705840ae84f28eef152420844f38076016a15ac4f30f360ad215bc4f30f360ada3bac2cd04ee0b3439a87750d764a0c180852f0d2e2b843714775864a1c1c1b482748ee70bd4170477184a207da3b5c59925ad1d9e2668f1c868f16641a34765864609e23b1c32104f1186e397861a8a3316e428c475b85fe1d6629b80f08eaf087c0c040cb819617140a6425b84b602ca3aac227039d1d2e16b84ea8e63116c209472f87c6126c1f2449988421264211472d866e1ea22e5c5cb0e89084e111821302551ca613c82f504f50e1624c81b909820e1425f471386620b2413d47118e6a1952385c4ef096d056e0b0815b002211cc04646338e1218ca383c3250dfd01f624f807c81270bf417a81828123024400080928dd704ac19182dc8dd3044c2cc812e8dcf0fec00583e08d9f00ac01884a90d9d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44ac3f0898a92e325c43f090d103be37724b8c9710bf625ea4b8c4ad016a147407990d109e225c4088467b8bd6272c33d854d00463d9a2f5c5eb1397011c39bc0030012320a2f5c0470006238c00285eb13961a0426688e71b3612d429f89a10e6e202a4e5c8e7131525ee0ef8dda8d0f448c343897a9337085409545eb8bd61334353867a8bd7262c15485ea93172444846467ba25a19ec4bdc2a90c6d23ce73888e78552184a471cccf19723164154889783be18da430c7350a221c144e586fe904f005c5078683148a1f2e130867e8f830a4c1ac473986be0cfa38ac7150df91a4e7568ea50fc23aaa16cc00f043e0ee447382d88d0f43240ef8dd48bd718dc02380f304ce19ec50a817509c207e4460848d0bd60d0a33dd0d303be377a31bc0471365095e0ad84710e6a1c4432e825704620e7c1c783890d0e1a4c41345b388e21cd422087110cba128c31b85b28c27184c137465188e20f92309ca2302e90fde2fa8c7a83c723ec0f183f70c26005c00186210cf61f0401c85f518a118862f986508c270fdc0f186130c4213c415687390f8b04cc06047c193aa0c5463f46518be219423ccc19f10c11ce64ea830b05de17d472e43f78be6078c1fb84cd00ee17d478f467b8bea331a310c9d5062a17d485046138bea43421fbc1e30c42184c33d87390f120fdc89a4739a3ce13fc686467b8bea33143e087c48c2719ec00180470072184c6f3467b801617d466246218bfe262a267c01708ad078e2f981e30c42133a1fbc3f719b518864b086138bea0fdc66244ff8016115a267c1e30bfe25844c543f787f6002c47141e3899e078c1fb84ff0be217d42f989d7197513fe2fa908f0552361c65d886f0072488c85143f7899e078c2fa90c485b306bc10f8a5d07fd078e0f185f50be617c416c89d7002e25ec33d803b18a10b660f185f10bea02d413382d907ee0004005867a87ef18842fa8613000600ec6c08d7f1362363a16cc5e509fe0fdc36b86bf0d720dfc3cc873905b1184e23887110c260f82310c047252617c405a82670c4217d42c8800b008e19ee6288aa7114518862f284ff07ee1b5c35f837f0f32179c16cc2d90cf60bdc31047c5a15a42644d890f283c717cc2fa81e30e6a1f2c2668d8511e61f123e5c5f5219d1ebe84689932141078e2ff85f50be2078c387cd851972168601d923483c71f2c38784b50a7e423402384211b0a078c4bf830b0b411c3e84690cd13624282267c4cf0e1e17d486f85f30bea434c23886e70f5e13346874875862a33a23d7c471096a12cc29f84e124ea108a387c5f50be61ebc2f985f50bfe1c3c35387cb899a262a3d7c6a7099a436a387c4ad01e61c3c18c854d0f95133e52b8f8d14ae17d486f85f30bea21d48698f8f0f5e005c4068617099d21d643a899a8e1f010423988970e1d298e2668f708f971a9c92487ca82b70104239801102b5295e18c8a5693b739fc4d88e8c8e1f11cc387499ba16226c484e4875a1a620d484e89911cd920d6008899a81eb276c41a80f510e929868ae89d922c50f0627683c0832b06540c14a5f8a561afa52ec2d30452061252dc74d0e9e1bc252cc5f9231127e64fc83ce94af153450a8103017a09ba52ac5f91f0d294e277920e949b152c52684b494a3114c3d34a4f88a64812526c3c30821292e03e802e9493097c0584a4588fa1da4116899f07c214b44178406948712a420347278e4e48fa178c2f10cde283a520c3f907bd28fe1559244947b17e47a14a3b8556280251cc31524e128d62a68a8694670c648c54a318a92497a517c54b227128b626686a694571d2437e4a29863649c2513c5c30e8d289615591f2940f0ab4503415b87c2056c1f24985930a1ae23c4c4f1055a09bc3c480fb096d27ce101837c898b132426287ac885b14fc4f9441d8bbe176425085770839100e110840282b7056c239842d0cc9288e0fc830b118128868f2847d1d6d287623e86e694370c5c81e4a1985522072267c6bf0d72133c1f24a17871a1d22507c47d045a196225dc8050975282618c923e940f3e8c154903a93fb0c5418c90b093f311144fbc4250881262e4c585fb0bea47124fac5150ed127ce212879c926f24dc2f885f51f6927be28a86be90b70afc42d40d78632035a4f6d0990be6424a4f5c1f91399279e0ef89b293cb26447a249df944a173a4eec45b1389275e32885fc93a70a540b549d1862a06a24e7c5f91e5d0eee1dd8a9e939b116c96240a18532028223dc47b08d604da47ec8fd0b9d272e2cb85748a23144423c83e4939315c421049c78d361bfa4e2c20b2589270e21488e0938312b40c649bf8532209a451c8950ace1574451490b888a4b12328c6510fc90bc63b4847d045a13ac341899f12160bc24cfc76908fa08b4275868305e2009c1f040a183f20282470c4b309c22382411c7cf1046267a4ddc47d247926de0ef89b5855226ce51281ca93630c5490448958846225421049ad89fe0fe41f141e783ce0a544fd49a7855226523f0c6c709e21f824d0c53f0a9a204c896499f819a27ec14c899d84fa09aa4cdc47302b616aa4cbc3190205264e18a897e93230aa4922409f862a23dc04f81be931b082c050498ba19217cc867498986924c2a4c3c6c50e461ae24c2c6bf099f0e4c267497b87ee13fc1f145eb8bce17ac361497984c60984017497785f6) (ReplayFast.packedGroup 6 0x25ee26a84be886b0bd421a48d1801e085c4cc47b385ea23443d992848fff13b415587ff0e01226e01c889b0ec519a6115866892e30b5c009818292c707a4248492d9c923ac42a78ec4924b08944cd491b9236409c80d85492031246e951854f0a9a4352488c88b097d201640291432062153c8974805900a15342a4902e900b28bc81e4381900a0e02485c287057a09da3adc2cf0d85034e179850f059e1e3c35b875b01a5238e16686c28ee709ec3b98278912f407c384902286d7010c1b581128c9b1934795489585760bfc067487d8a3a146c29683e090b70e4413d41dd83ba0732108c18f04210536045814d011d215e2cf92d68db7098c057448b865a0ce43a2421183b2084424545398a721b6a1c0c52b07011f861008209227d1c3e2668f3e8d270804105915683c30aa405080b502da1c3c3f081e110b600ec44b80030d26006423b885711f6329c95c81e319fd215e47d8ce08d27216c0f082a90142486c43e88fb0d262804722469385520784387885b112e486c43e88fb10ae15c415481e10e1e216c44b921b10fa23ec3f088570bf617d44098a010d25215e500885690fb1c3c42d82a9112e078447d8f3a90b7078442d88fb18b1216e0f082a90142216c47d8d71008a48645008d1e90b7239c69b41e18fc21c3c15480a108e2056c0f0885b0076000c211800b0a7e31fc43e85fb0ae2497c657487d94024ae463a485b8fc21c3c0f0815b0552028442d47e1814221f43f0803b0006225400288fb19052256154870f014221f43f08897112a265447d92451d052256154870f014221f43f088971e8a23ec5008ea88fc3028415488e70fc2225462647e1808a01043f0489591ce0aa40018005112a26545008d26912b36dc9228d1a90fb0aa40ad88e710fa00ec001800b112a26545008c70912b339c9228c6690fb0aa442dc7e1008a000c0058c551402312a3f0cd6d14023452387c8fb01423c443878637807601146b441e188e20782042c085023507861548637101611040f081df0a7e165425b844309c212841ee46278012189a3abc5af0ead107624d841c8f8b00ec44a47af808e246a3c9c00b10f9021e01d80868c870ebc32142d9807e0b622d9c00710b5101601c8792877301144e441e3808a2492088c405001e0ee2050c8fb03c6044400b809f03c6044400b84570141095e4b08962814304442d981e304ae1ebc00b87c511de338c0508e848f8b005c22b8db08f5f095c2d990a30a96276485485f724be42b212bc11103c6005c00185b311e200ec6c08c551a3602860c987cf026602840c141e3949a078c12b8f2883c71f1418a825703c61ebc088803b0006002c0088c650352336423884230a7e12d426685fb19b51f1612b85b31e45095e4c987af0bf216cc12b89d91e85095e2d98f3d132604440f1803b0006002c2d98c7e83c716cc08881e30016004462a8c531256312a0f1c1e304ae29346ce42578b66264c5268db083c7078c08885b30f5e000c47180410f8a365c68c83150352369432884e1142a36ac2fd8da70fc2095c6d447c58222000c02085b30552242c32884e10f8a488c68d490b8552242c4958db702662632485cd1b1362349a471cda1132636d23d7c5b30f5e32d44c98cb28f5f04442d987af001620ec52688e291e7002c04e80350ed211f4046923d0b8a22e2471d08f21460aa44d8892b02ea436472f81f913751ebe6c089931afd16ce08880b504ce16cc00b800300721ebc6268039007e005c0c987cf0306087410886430c4e0b744d680ec8f5f04442d98017000600e469945b3822216cc3d788e30072000c00585f911e6276464548f383be00e44da8cd091c71ebc47189d90bf2350a471c5b31a791ebe2d981110f5e00e4001800b197632cc15489d9100f277c66047af8b661e265268d868b6704440f180470006002c39b878903be072c2fd85f903f21ebc9738cdb19ae13343f086a7096a337479b853f0b66202c4858cd88f5f078c9738cd48f13002c4738c528e6f011c387c0030bd7002c63d4111822217ac3878737149a33d48ae868780121a1a39bc111149a4312387c5eb02221c3c3c480390e6d1e266e88c590a9600240c9875d1a3e1cc44128dd88e1f17ac6c28cb9007248d233dc8c9035e0bbc16c838713c517ae088870f022217ac3d787890bf2298433d892b243623ca3c4ca4d1ba117ae2f581111a7600e40ef81cb03f24b9c387d11f12c2262a33dccf513b233e22f5c111218a42346c282a913be276486541118bd60444387867b000200ec6d78c590d0f0c54496467b82221c3c47885eb000600246708c59062a19ec67f868713aa33f2343c5fb19f6133425a853f1026201a33dc6a7099a17ec67d41118bd603cc05a8267095a19ec34390ff1b3642346678315243639c43c4851d05be44ac27882ad02224a344c14789807617ec89484cd096a14fc4d088068d0f17ac3438041007623cc4958dae8d0f17ac34388f31256238c3c4916891c719ec2f5868711e624ac4718daf0bf6459c26684b50a7e204c4c8916491e7264c74148e39cba24ac8504687800600144c98ce08cf717ac34380410cf51a1e343908d225a1a9c26689108d0f0aa442b892b143245aa33dcf270552000c0028ce1257233fa2f5c1e3016a099c02380031396238c00288f30bd60b7c33d868712f60aa44b8863692f7)) (q (ReplayFast.packedGroup 6 0x761cb8a73003a1d1c51387430bae22f42fa83a2803b09d43aa801d072e08cc37b8253042e17445368001002e203a2e8c39704ea08cc10b87230ba22b8400b8e15002e21347b14ae184ea0e5c119801d0dee094c536ca6d03062b2c0b5484d83f2005c004864f08b633d22e8c27506720e5c119801d0bf217ec2fa821706760954192830b03f21c8c2e889d714da0004004805b1896295c6a245d1878e17445708e4d1c96393c42692c495c3295c832890720f517462e88a5715c2474c48391ec95c322dc0df9170916f11543d345d18ba206fc74245d18ba23afc4b08ed08ba3114c3274275872e09d413c828b051e09ec16688b70e8509d61cb8a73043207a6095828b04f100761cb8a7304a204ac1b681e90d0a124400e8275059a1744381874284670c9419c812b046629ce15c8a72916f17e445b4adf8bca4ab240fc041103d2b7628585e28ec30f9439785bb0b261a9409b43578a16210a09dc5f32599026e04d8761027505561ab81548dd700ec375443586ba10d256dc03b06a1297e29a8a5e95b314d41bf453794e214dc42282fe95ab17e481a4ad386722b3613c8acd04f52b4625f84bd0aae13ec09b4acf8b921fb22d5c4710b552b3617a88c10f52179c00e4acb84e2284a501c2c105a61a123bec7350e2216dc33b8a028a830b5c3be854101b12b2682b803b1ae12b1e0238350958b00c401584a907f90e2e2148d5e822b04541c581189587196454c86549583143c35f40c98192046a55fc0150a2a0b5c06a81f10d7d162e02285710b150e062b6838109810c16287830505e52aee2868aba8bc7178c2604abd957a3fec28691b8957b142c2878fee8f8308843e088b4870315b402283809577130400a85e2957315ac25f49c784e2271a55bc4c107030e0425f43b1800210840dc83b0956b043c35580d28e5309e4394801c9567010c97a87b30fc5254e32e83e50e46254a558c26105ee04aa0a7c15116be053a557c6950a712ab61988705072609ea555c00100c12aa61ce83a9046d2a9e9688251073a08da551c255015d2a7e2dd848295370d0c08e838903952a661cb874494f735b453d8d7c84b30e1c12c498b84c6262a2cdc5bf029d0e2e1c58150894b166c250813680af129402b484186c2210254bc50709812a568408f9f056240da549c35d071204aa201c043080516260ec858902d52a462b8833d0e052a3e37a85cd037d2a3615692bc95170fb467548dd91ba32e243ac31910e92a2667583ed19dd2a1623481368f7b1ef40a74a839e3a1c2478c4a7f8ece3c5253eca7b1b9e0c546be4a7b86360c5c6b745a98852361a2aac5a9090e15524d5c93d0e5e16ec09b4999809600aa05cc0d101b214dc05c48a7801a0504068410f81a6143c12d810f0981171600a88a686d716fc2e284c0864f0c9c1b549878cc2192a0cdc197033604aa458c4bd116213024b1cd7d006a3952492c23521c5231622a84b091471fec2ae8136907f09ec13b887706ba04aa41ed0a31b0200ec4378cb480a3014446247e780a224923e2c05113310e0602883808f6701443d9477980a2258a21ac0510869100e028840288f7014423d46eb80a2228a371c0510f890d4602883508863014421846c980a220fa2c7c0510b1d15f6028857c8d0b0144342468b80a21baa0f4c05103d1186602886c88427014410943ff80a20ffa2c4c0510b11096602882588b5701442d5401d80a200720d5c0510355062e028818a82f301440bc416380a2058a0abc05102ad04de02881368257014409545ed88c609e22f1c05107ca16ec39784bd10d61f9a279c7090d16261c37744758d2a14d40f886e305860352182c01305ae060c35f8619060a1a5429a86e2876301442118499098211d441e425b859e09ea0b0c0410ef1015e02b825a82bf0b3c35b415d81a202e617c80f080a3057405c80510bda178c1d884f3088505762f685e301720ec421c40b981722b040b0815d00c6017401c815e817305840ae80b915810dd647182cd06e922962a882308cf3010433c463b8e4a26aa1ddc33904f50ed622d87a68757004c2c841f3841225f20b2c4810cb1057e58a816102be07cc0b2800107550ec62fc8b14875700ac54f41f3962a0eac1da85f903e50e8e2fd86e283e722940fa405180a217b42f192151629021e003859080a32b040e8805103e607bc1dd8a9f114a021c31d83b107560ed41d18b1e8c770ec41d583b507462b9421f8b1887770eec0f9c63b07560ed40f98437171918ee2f685e3081218ec21c44d9802a136253bc0050c6129d61c6834494e70a1c13b485b8716216a538c9cb01d901f603e80328d9b0b34366882094df130425f852b0b82147a536c2cd145d29ae38d87210ab2167425f4a698a3e210a532c17b02d50cd6370833514c314d425e4a5788c2193a522c3a9052d28be0c182530309288e0cb82170ea5278e00b82190302098432c471f8e3618344bd871e93bf195c23c874493af1d242e885c309810bfe17f8276939714c429b84bc9393153c92449bb8d76238c180c52f0601268629691fa93370c6c18b9014933314ac2ce8136931b00dc01d857885230e3c1c4839f073a09ec14847bd872203540a5466b84e219aa3d5c007019d155620585830f561ef42aa498b84aa196a462c38f1189041e08380028db70e3c5d344ab89561b6a4c1c3670b09) (q (ReplayFast.packedGroup 6 0x4a0c1bf82c30a2d2abe2fd8f0a9543280c0c14a7d85322422393c2ab0e4d1fa640587e906920bba53dc557026d26ae53e8a7b1b5a0c646de43bd8b820ef2084c59902111a96128825500b5164e2c986a513550c461f689b906220f42180c697060115060098540940f281c55040838ade020a3ffc4710ffd09d617b8274842f0bd410b4589875e16224ddc2cd13750d6e008835a8cf700fc33d4a07816a281a25dc471097526ae00b89aa9147159c451477987121de2178c00f05e11d0600387409493185c557466b870e19aa4d0c49b1341077619081dc933f003c4cf425985ee096221dc47d087518361b1860c894b14cc252471d8b2e1c724d6c00b1359009e254802714912bbe00982cb01a92bb6005859094572ab45154aeb916a088423f8181121e09640e74ae980d209540e08238893b127432e4ae78e6a135a572c52d095204da571d00b20fe02848f84ae185560ab47e44aa19f2a0aac7d14a178b86285a54ec7030b7a1bfa0f9c46103e52a1628583dc94db0b3c12d850f0eaa1b0a46ac5b90a3e17742bc47b387761ecc3f9472980860cdc4b5872903991cbe00a872e8c3f137400a82d711aa187c4f74a6185a60b040954a5d85120a3409544518ade0c7c469833b08a1291e2b5841a8977011c2858493130a11942ab84ba88cb11bc23281370a6a2b42513c6610c5922e610489588e9b04ac34286e1834205aa1e6c33715990e56113803f0396015c047414d866e09ca04ec005006a02740a6408d811a22e4047408380860cf44aa80030236020c1ca83cc8a7b3bac2668ee48a4f1d3429343078a7a0c1c3704a0da1260fb484649bd8406082c7164981a14a1334856470f8e1e24bc8be49339ea213347ac460d8df2183245ec013059621b21a0c37f0bee0d04941486d84ee203e407827a909b158455b442b87da1e5a1a0c5f10682298421548298d7e1aec1c68a26901f28bc0c2809315250d1e020835080bb01741a3805e8fff194400083dd094a107a3abc2cd25e91d1e005880d0052060a3a0c4fd01ce0352348c03b083d186e00692168ba311e4542445984f20c2c93844018e820b4c26b43f7a4e606fa141c00f14b908ce2a7922883f70fb458d410184560d641c9818481c331ec626807901c231fc0ef80390bea322423f8c8d0202087c62f85210505040601c81df0395038663d807901c2320c00b85f50202203439784070a6612f403c80e11906005c080880d127a313464385d1258103860708c9318f60f1c0fd8c870466320418b85fb0bea17e464784db1912100464584cd07da1c244de8829141908ce0808c7b00f229cc2fd8c8f099a20e464882cd11c609dc13d801d05160e34119888883f703840808c7b189a01e40fd8c810bf612f4260884310ce14d42c9898d0bea000c6448013135e31dc27a88bd192107ee0708c93020231ec18b85fb0bf213046478c8b03df14fc39940e198f611640f78c8f189a17fc1fb8c8307da0f3c22281fb190e133492f89b90a7e109420580e1190907ee0808c7b03f631321fbc10100f2313449e880d002e4b0424d861b007600dc2998c8518f206ac22b8c868203138463d810107ee320a080c0790202313400b850b190e000c2e8c03b006e321422b8c78820313842e8810118fd174663d8c4d00f200e42fa8c89135e0a0e9498c82820301e463d8c4d0202323414180170bf2000c90b8c8b0076317c2258c848507138414143f7935e1162080c1011916324463d83f719061f7c22cc5f519110fde03c8641189a005c3648003190a00dc2148c7900de1dbc64941018bf231ea03cc45900f20404270850d050504066268459020231ec0fdcadb03f6321203ccc4d08b2040463d8adb190a01e40fdc4c10a7e48a43a3407998ee313422c810115b6321403c8c7f18fa13840fd8c5f11de0a0e64183f7135e32220fdc4e104020df4648850b10d2320a080cc93020207be2fd8c7a820331ec63e807918fe04040e88c4d03de322c64787d9191a18cc2128429087e321433c8c5e820301e463f845918fa31ec5508a9d189a17ec2fa85f9191e32246458709020209f40b5818702e205cc273820103f60a0c62f86f1037a23bc0ea8c830eae26ba080c691148e130c64884bd09c2142c4d78c8280f3313401c8c7b03be116463e862903960c2c2fd85f903f2323c645800300f2324c384873302e214fc0c384bf020205aa22ccc7d18f63134643845918fe077c01c85fb0bf2072c0018c8f191607e403c8c930e1205c40c389810f4101e601c807f1062016c03c8255112602c42ef92d688b3321c63e8459190206d463d8c4d0ba2321401d81e1000631dc006801518be320c10085fb0bea06fc64784db1912100418b84cd24be1ffc1f68933192614fc648881300d1174663d85d10e8f17e464546f7811222ac53c45d188b23204626823513b231e42e88c8311f6115463b88cb18bd1746477886d18be24ac63b445998f631342fd8c8f0746323426684590532497c3fe853f1402317c0b088ef0bf232146418c8b079310a411a83c90789116663d85fb191e0e8c646827b0616497c0df853f0402317c0b08c850a92258464992f518f10e8e10181bf061611621cbc037023509d61708233831e04aa10bc2dd073a0a5200eca73072e09d400e821902562a4c1af821702ee05aa10bc01d04ea29cc10c8a9304ed) (ReplayFast.packedGroup 6 0x3a40e2803f008e1b3c13d82e11576031497084451b0e12c46c441a7965a188c027824d01ee02bc07486e500fa002c19a81cb039200fc023830b05f60f841f1844503da17042bc8483093e00bc0d38b2d0c46244c25f832109620bf43b78d74864337846b98de9146a379217ec42916590bee00580e9165a188c1fd8913042a2aec25f853f1a2e0e2c9248d68852735cc6ac92491a410856596826107ca138410a8a150f7e35ca130cb2d088a08542588d3c842b367c6f08d231bd627746f740f7864203da057ca5d001604ac57f82fd00620fec2fe407d80160cd42d5807d042a15ec1b280af049b0e741d0832d03ee0722057c00b049a098433f87e50dce0fec30a847d0f3e0a4c0578033074e037a130c00b0b560cd41d483af0cea09844bc867704c60fe421e85fd12261a6c015812901da169417d4365801616ac19a857b0bf61d740b3816905160a1c21e81c90252136c38d832d0b4a093409584ab0cee25e401583f901da0bee09b851308f24b8210ac07d0016178c28282590cba195c1ea821506ba0cb44bc8293801619fc09586150859085655d827b0ee6072410a839d02d207da12cc5db091609ea126c6570cb2171c3a2421584e217840e4817784ba195a057c335015e0bd4138812b01ef0d940e440af84f60d740958aff01ed01f60058335044a0854113807d015e2bfc15d80f7912a154c06a40af94ba04ac549828b04f617f400587e50dce0fec062879f005901f652e80af00fa0b84549827a80fb002c14382fd0bfa1f9437385c100fa146a057ca5d00161dcc2f18a930c7a2bfc14388890bfa02bc1fd80328197002c56e404f84f20c2c19a8b2d0c4616a402780cb02ee03dc023884d166214fc149824d1af61d749248d28849b09e413b80470396096459885570bf60bec12684d3108a00cc09b84a50efd03de06580f7066a2cb4214894b0ede35ea149cd630bf6353a07bcde70bf6361a065c04f04f20c2c59687330a7e2cc4372827709820a4c38486f10d6a16a414c833502ea1e7406582351ae5032e027827906162cb4399853f0982138419a85a90e121bc4372827705261ad414c81750f3a0f4c0b98187166212fc33180cb0642188c38f80e90b2603dc6e88abb07aa1b8207bc83301ee21c23cecb2d088a192432e880b1af2164c6f246e1801609e413b838715ba0b84216caff006105de13c832104ee0e1c15d812b085a013c55d83350dc20bec2618d85126a35a40bb83ed16091b8613c832104ee0e1c15d812b1b2210b60ec86e0809f16a419a82790616252c216804f0f3a35ec49c86a68f3b2cb4399854d0a9216446b9404f965a35d46f885930e121ccc6f0853f008e1e740e58425009d10b619a830b165a000400580070396074453a8d751be2164c3998633085a378253ac33514ea358c6bd87c71bb529d6596833506161ccc266854d1666199c6a648e38b22361a35ac0e904f20c2c35a887d9b4e17ec6bf46b5866a35ac59685930e66367429f854d008e2adc6cf45a984f20c8413b81c7242603a42d4886f1b3516a619a8d6b053216a46d486b50576354427a86090bd234641138da48d6b07e43f382131b4a3464230897c8b5307e459682bd0fce084c6d28d1908c24b1435a438b965a188c6a6838b0ede35622c9c54f0e6503a600480e90302065c43682c516021124596862309220b3445e85fd14ba09e44d4876506160c846a08d811a9e364c6ca8d6902ee164c2158d848b272cb431185e102b60d6468b81a91b1d05de59685a90ede361a074c8bd001221b415c817701d248d21c5c38b1ab103a624b884501d2179403a8aa28923002443682b9117a48d43e7819316561244145805101d112464fd849104f114c600b859280fb175c298852d00fa21f2444c00b07ea0f8424f803315fe037a3aac27904f61dcc17a839d052d1b3638b870686eb1b3425c88e306ea29d4444875496670cd419c8d710d4e377a598c047156d2cbe2a786f4965b350c2fc8d3296571f3c0c984969653000456e4b278dbe0a5a592c9cb108527be185826906a9183626c81f113dd0bee25f85f70be609e430682fa9647297457d4497800200c4015807504aa125a590c88b0b3e046258fc39d07520c9457c4b1994d60da44d44b17929a218c1928a6a962b138453c4b13866e172a588d27116422802585c4ed14292c2627085e88bc30a4c2f049df8256278c10c81811562277a444c221059a222445a827704f60bf4000832d07fd17862f083e4930712fc13c898302312c1e22a92048e530aac95c4711808a0d42338c3410e6a1c4427d86350ce2062a35acd7f0bea368219ac043113e1ca217dc4bd04ee1a8417d86b506690c063c782cf06012c164fc83c496070e24554833e812b003404a463d85fa2a4a1b6c36d0c7a1dc21a4c2f705fa09da02bc04702c219e423b85cb044e0d240e58057012111fe01c81df08fd2c060cd875295ff0be417f45478a8e00f401b8d1895fb0c2c29f9248907f0b3404946af8d8e1aba049c017145e20fc049827686031cd494183010d752bee4d48277057204aa57cc27b0e0609e41b482f502552bde3f4844510f12bd618d81a895e70aa4156909a8c570e940a585c907c90c0e181862a95e32bc48d1854f232d2bc62a5854d234119160c2890f11b60e8416e435586aa12d21d6c3ad0c8a0f8228bc51509ba)))) (q (q (ReplayFast.packedGroup 6 0x1ef2417cfbb0486331a304c2ab101e396430487bc901f011c3f7480d9a661eac050883b0ff232e400a8c948ff3002c0038fac8fdf13b43fc47ab8f561fbc3ffd21b18f51fbe3d587cb94ee31423d8d21b19711eae70687b10f5634cc3e590b7217232dc12187dd1f551f2e56987c196223c323decfa9048632d23d8ce0d0f5634cc3d890b7196e090c7d585f3129242fa3d8cf1516222b4c01d8cb524ae3ea42f989810ccd1eae6998f110f470d94070479f8bee29fa3cec20108c220623c9c4610416235c2708a7d0c251e165028df28efb19e423b877c8eff13bc09989048eef11844e245c38b8623a23b0c2b10c111c7e57481ca8a03002c28086f981ce11c233dc1a5086e1e2c40885cf03ca1be41db464f9d0e2814761402d805a31321b2c00b107502ce55c84930ad602ca121c007107502ce1b292890486167438180b30df90ffe01f88ba8797193c13d43879952392490d8d74833308840cc88b5121e0b741ce8387039e0f2c0e441af835e19ec464821f007e0afc16883fe8e3700e443746fb89de1efa1fbc31707ee4ae2376cf071dfe27fc78246e99f463e744ff8fa08d2b1a5482346e380120382370c45b09610c8600b843b141e0c84341424985ae0922364c98f0f311ae600b87c1104a22d4110880d0642178432b46b5a0f21b1c842469b814e1e4a34ad04113fe4112323cd790c8e32b2347cb190fe62b2c1dd4677853217a21f9c13707e611ea331c4bd0d2a0dfa328c4530961193e14c81728c8f486c72745bd8b7a10ca30ece550c3a32c231ec77707861f4231cc039080a226c44f812a8c3b486c6be461784b60b3c41442618a164a2445884bd0ec2191c00582608c2b09f43c740d38a1e034a28ac51509ba185c1bf45c9840606fc20986ed0c9d16ae01c92568b53266c0df458d85560ac47cc422595760b7c19c8abb044a1dcc509838f0c720722112c7b300020ce455d886b0ee60894556882f031511ee008847b07c5150619c80af0ee510b627085e281ab033c2c680d48493182c00b82490a2a10b400180810b9215022cad2a11645164e166886c8b1f133441c436b85960332069c4c1097a29b416780d325060daa1bac2cd06ea09ea2bbc383025511ee23d83e08acf219c323455d8a1a1da22aac2d70f31138e27185548aa715644bd43f5801604dc2e883f507c114d622d82348a63082c0b845138e6a0dfc29a843289a702940048197005500b63d8802c89731e1425c91db08aa470a25cc46108b646ca255c2ab05523fea253d19f125645d2045c1410115129618b927089471ba408d447b89f211ea24fc3151435122e1008e1288f315242a7904a88e31ef4068446988d211c4519904288e30c5c18a907c88d345548d4831b2099119e1668013101e206a232c3f5026d10f6266868e86d70dac32344338d7225dc361442d8a2a03621dbc3b70c7d10861d48238883b2b442b084be876f17c41db441b863209b220bc4170416082488044179ce6080c74242618bb20982203c5330a5a12f21fcc41f0842119c15b415d82ba036200fc00d003d0f1600583de875b11944c2439b89420ff21c5c00700610d962ea85d90bae16e42e086e304290b8e23480af04a609ec13c877313c60bd400b812b0f460e0c2fe425388d21bec19c86550cba129c33b843b1149090e4748a17048502ce129836480f7023405982e3074201ea17fc84505fe03b21b2c50b142d0bee25e853109810a4e944850b0a6212f2126c24d0b2107360e6824d0d9107360e6804505f5073669881cd04a60a4c2708a151a950a4e12984ad039a11c432883dd0002002c20e8423083e16542bb84430be20982129c253052600ec69f43218c3a1f2a17dc24d0b1d0a4e2c7800b04a6321a130c5d70b72101c1ee425384a611c424482610002108c2b084b90ffd094e0e684710526176417d83e1150a0004129841e85f717640e684710942129c20f86590caa49d42858a9885270a4c25f42b78ac229ea149c5610aae0a4a132c43304c90a4e09b84f909790996217813684c311c41f086510a0a12e4252841a84a7128c56141cd839a093600580e0839b1b244a581cc842b04dc22185b90835073623883e10ca214b40e68ab92522291a0e6c4710d9207341f083e71a7e24e41e241cd88e20f84328852d0d92109420d85670aba04dc1fa8c4c838b337c63482011999069e96881f504ba19620abc18f032204aa0a3c39b115227fa085cb39056d03de040841700910256020867902c211dc2ca8089012a051c2bb40ab815609ea057c33104f609e41c980ab938e118a03ecae32355013e3ae80f701562cb431180e90dca013c03e810b051a0a243b882910256094c0ab829904e20b8456681cd015e125a0abc00b01561fbc13d410b821609ec1ae832d04720ebc14b410b871e0bd4522823881ef02ac596862301d21b94027807d00161d745768167050e000c0e3849704f60a641c782e1015f03bc9708445015e0bf420740af9b3a34849228de481572cb431180e90dca013c03e800b066a03dc05785f50bf61d74576816702d20a1c1d6871b000610f40e48129061609c4196812b04ca02ac0ab83e507c2042c1f380250f5608542828ae5034e14fc2d284c300a634f20d3d2290525055e54f848310ce12fc13040af809e03dc59686230016093405783af034e000c02781570016) (q (ReplayFast.packedGroup 6 0xc2c1c6833f0e7221041ae816b004e1f3409989d51c451f3642a83bf10a51d563aa8e0f1c4638444f98e1e8eab2a343aa8f8b13223cd23aac7551de6280477a47558eaa28ec4f247559e62274479146b9957607fa356c0e10d5a3c2c706800b1e3e28ec05b8f0c8d5b038400582411de21c6c04f8f0c8d4336d46dc887b1b751a5642784c08cff00e44f344d5807226da036c06d01b7032c070406d957601b426a8e2f1c7638e406d80e10016040c71582ab1a264ae405b8e2c89ab036c03680e10016040c70784d5048219fc74f8e430a9e48a42fc8e968cff002c26a82410552382c40e8e2489ab02fc68e410383fe135206dce0d00db040c03680db1fda32640058d5504823e642a792290bf23f9a06dc06d0206038406d81ff1db6002c120867f201e3e8c18c854f245202dc9388a588cff1c6c33f8a3b1fbd19fe3948a091f2d036e697806d820601b407080db03fe3c9433f91af05621c6c500915a8cff002c120867f20a61c6c51491588cff002c120871b0562280481f854f249217e4914846883ff002c34a40db9a7201b608181ff01c202fc2fc800b04820aa42f180b709c209bc234806d046902fe00582a90bc605cc13584e1030e09f405f816b01b61b3a0ffc10303fe0384005867f1e6e1a560c987cf10de1a2e0c1838f05ba02ec18189988cff13546d541ff8206038433f868b1e6a002c0c98183053220740ff468b89aa36a233fc00b055a207433d82410cfe07fe00582410bea17ec2f180b709c207fc34a467f816e4ae4814467b9a6a135600581930c861f3c32981828207040c7d584d51f7a3eec3948c95001619ec5048ef08bc3325400580b71a9d13567d38fbd002e353c05b83f71f51040e08184d50bc242f4860837d84160df233dc2410006010c6c045e18552491478d44d59e1e051c7908d3304823bc409985e0828f005c4b2410382063c3c0a384d514763c320a3cf1f1a6600e439341039e1e051c0818f0a8cc70fdc6ca4103836a100c778813313fa275487e854f0205100e070884b1a65051e0a38f0d0bee3c2c2f986b8828f051c69b8cb5211242bc42581d7855a066677889fd04dd051e2018ef10266198c7858017033220940eb81871b22362c6c982ad028d198e33181990d71198e84e85e18a9e265a201c4030086259400145c585521f32171c5fb05c514ce355850d002a484406884bd0ab217ec26fc9cb09bd0d5e2fd867a8697143425e88430a661712176c48906ad08361a582ed0419145e2868015164a034226acfbb125642ba1b1c2b9058a1004095836915950a362fb8293002e21b417d84f90d5a0ae416285e10cc60ea4146867f04f20d8c35084d50a2d198e149801713bd15de4d185768ba304ac10c8b0083d30ae416289a30d1607a2171c6630cf508962a082250775094e55d84bf0356094c17185f90ea90a5e14b85f90ba121c636582e090d7005c0c281810532061c0a3477b863e1a96092888a8cab17e435c41ff83260c5c0ff45138a2612f22e8c30d0ade0cec58c87028a2f174432a43ad839a0eb208ac5d50229145628a851684a70cc4129461f955a2be22cbc3a90d49162630f8abe893717542cb44918bf21242200d2a115f5043e1d4858881a7043c06943bd89360ef21cfc39f08010fce1bc85e309f20fca2d7c2ad1039066600b8221116a0a4c2f0877b033104562ad8115097d165e2cb87c5097d149e6838f830bd2342208ac59f02290de62ad897a824b00dc2ea81250ab6045213fc2ab04d609bc4ff86af02e60a0413f83790b5e0624293484d91de35223cac7951a8120ce521808c905f23bc6f7455da32e3f8c8c7855d2335204e8d888ef1bc11e5690d8c88841b1e5410643f38a0a0fca235ca1d0dce0fec235480d84fa234a3d5cdb311de457a235c46b08f6142c0d585590b3a1e4e37e8a170e051e463b48abd1fe627d48eb477f843604aa3acc0a300551b5e64b921b1aa5114601f87b286ab31fc0058f3a85eb34dc626804310dd020e19e80430ade020c0b740c9899a0d52041c0830192000a14bc56f08a2234c97a833b0e060bd414b8717163102e600a92110a1a158c25e847101721d641cf859a8a03484428685630a02210a2a0c7b31652150236ac0b90979198e28586630a160d5c56c84bc8cf7142c9448357097a179454f8488893b1cd424e88f88b8f002c2e34609800e143c179847506fd171e435800b0bc614141fa40ab815609e22c5cf610e3634fa2b8c735129a0b5637f85970e41076e14c82c305aa26cc0ed812a880b029402d43b98fce0722042c085018f2b6c69940859e2a34cc20280c7010a232c90d8cb703c23252063c3b9018e078476c40c7880a031c78743b99a66101403fcb5f01c101661dc858b00b201fa202c4051de10e5682481cd209d078e27782a91205015e02b800d072902162b881e300820cec04292de818f01142b881e3018e171a1b6c3b912aa0db403f45c7867618242e387048c134bd419d88b30235031e2b892f50676000c063811a86db0db45484405895a10143ff8608872b11dc1ca86788c1312b43e584048a0717bc32b4405901a1eac69985031472140c30484048a07028441d87911c5110163bf882f0f261ef4418867b10661fec2028503259a17f447c81f90fce05d436a89be8a0717cc40988a30dae140c76c48339f6e090c66147938f26) (ReplayFast.packedGroup 6 0x2c448ba40f9805a00c401380db094d02fe8cf84ab0cfe37a205ccabb1ff502b6016806d004e0b8c7b9402d806201b401386a3017202fc55d85f903da17ec07c8335063a13e428283df04b216dc1ed83d505fe000c01c80ad005903e607c8b1105623f520f6c027017e00c40b686a3157601b42fc80af0ee60c2c11292711e7902fe01380bf15763b8a05fc03100da009c0f685fb017e46648ce8ced00160ac421689fe817f01b4158867f004e02fc62d41ed804e00c415880f994023cf205cc0f9004e01b405c81ed0532174c1a58ee283db00c40368027248a3fdc2fd834a81f3009c01882b1248a3dba05cc0271e9e03e401882ab147602e401381ed002a09d605b8d3c83db327438d8d588173009c05c40f98062009c07c834f22a6370438d8cec81f300c41588027147602e4036802701f2135462d40f980da002c05b80be817349148b84031804e00c405c8031004e0a4c7b940b9a26e2b740058cd08063009c0188f2900da03840f68490810729cc2bb4031810600c405c80271e5102e60138117017203e455d8fe281f31a8c0368655004e2aec7fe8ff51ff23f5418b83c481731a8c055c06d016a051a018c6a300da009c2fd8abb015644c416f9111226a3f14156803102de138443d40ab80da2aec35181468107009c04180ab1e52009c036801705f621b427082990bf60f2c2f486b123b61b1c8f140ab9576020c0138117097644cc7e29131222244d489c8725055a1aba041c0270d46045c05c80831e5201b41c1801714e60bec43692a10bf204ac33e827501f209440b5866b015502e6286816f0a0202e2041c02709763f1408b86a3004e44cc89882df222244d415686c70062020c0b78069082e19b44914031804e44c489a86c70d4601b477d813319a2002c3158859060e14e436e81a3006112ee351849b80da051e08180e0822f17ec036c11700da051a1ebcacd07ae2cc20a3cd1706ca318a036c11700da120c0a3849b0bd62b7224dcd9306ca331a241c6ab10b62b3c2b6921102a1051e0368117028e07342418f1b248a0a64588926b0bc23ea2241c1cd06fa3c6a0a3c117028e0f7641d8d3287af0c2c29f8a868797477c4ff91e8878b226443543bd9b0e00dc4378cba80db009c03681cd1e250d5e0dc813680db3c3c03681171e360d5c72b83bd0f0e164409c8add1cb238f45028e6a877b0aa44d386131cb10d5e1ab820b132205d415583bd002a20ec56e8d92877b3eec4d28adc86af051c41d8d7e84c70aa44d3897f0632184c72042538a164a2425d84bd0ac211041ee848902c501b67878e0d022e01b47908f1b002e164441d80030c6e0c640d48d3683570c5c0d44117804e3c4a036c06d1a65037e04f8fd480db009c56d8f12809f0c0c06f4027804e01b420481ab04a62aec1318c4d0196352c00584910006178c27c850505fe0fd402780490ab612fc2cf8117065e0c8c3a2887104ee0a1c09581a1005600c41de898a84c701b455d81ab0bf2009c2048297189a002c24880030a820122129c1ab0bf6009c20483d7189a094c26084bd10861594432840709060f12129c027081201b40d58357189a12441eb800b25f217ec1a584f90a0a0bfc1298137093606e42ad84bf0986167c08b832f064621c413b82870256068401586cf00620f9c131863f00a6350a08bc11704f5094e03681ab0bf6009c1a584f905fe14141eb8c4d0016124468885df10ca186425f81870a7e4bbc1e5825287af102403681ab07ae0d5c2fd80270d56145c6268d4b063a34bc2fa84e109220a342a785f92452350a1efc5df10ca15e425f43d78356009c036838307be0c7c2b7816f06764bd42c2811787ae045a1efc409035601b417185fb004e31340058003009217e434741ab9a66009e0708abb0356002c120806d15ba02dc20480270bea17ec0f6831d09c217e41ef8edb1c122c4476e43df851a0f7c7118e1b1c1e1394710428d851a3bca272c2b113fd0f7e09983df1e6a3e445148f4887bf13941aecf3704663cba18ec4c10ace12f2146cf0705621bb2129c7311e6107b600582fb10da29cc0c987cf058a03bc342816b00560a2c0284027801602dc7868ed9004e3c2c1ef8e0c804f002c03680b71e1a3b6456e8f1f04823bc40d582fb10da138427c8299058a0ae442284d302560c7434d80270c420a3478e89ff21de0c6c4e48e0c804f01b417d850509f204dc0dc800b10da0b140d58241016e08dc22480f90a4a009c25f87c512f618fc2fe402788121a240dc859903da018c01385508357002c120806d15ba02dc437835d0b8e17ec1c18533035617e412980af0a6e19ec1438167110a04aa33dc27704ea26640b541ab801609040368add016e0d742e385330bf606ac25f84c111162194433849b1455171e0058f0b1c1a3c341ef8abb1db10f7e56e834f1e3d06ae005806d081206ac2f284f9080e2a7c1ef41ab85fe06aa1aec00b05f621b445e92a109f20ae442284d302562c7c0d5c69b031501b606d806d01c2002c0d58f0f1eb634e405b86b904823ce4792835d1dbe17ec280435d869e384a0d5c0e1035634cc1ae80b5017e19ea1aecabb1a5d06ae070800b0d5a02dc35c81ab15763bb47048edb14763b720d5c06d01c21ab435c800b016e17d412080b5151a18ac16f87550bf6178c2e384e10a0a177c2ac81b90dda06ac3e287030dfa))) (q (ReplayFast.packedGroup 6 0x442a0a5c0270ed213840a58163004e00440f681c5242e36ea0f6c0270022485c6da41c5804e00443728b1d0c82485c13f8db882c744247df910510f6442a0a5c02700221da4282843b08fa154c572808d006a34da0a3c2a9257105164d88ef081bb03740a280f99932009c07c8d54828b03747ab8147028a03744f98f5a828f037479c414581ba046e0278f2481bb013c013801101ba046c7ed8fc9201a4b7c5028f9e8237009c00892df023504d60b7856f16420c7a08dc0dd009e046c7d18fcd13623f7208dc04f1db60aac4ca8edc81bb013c013801101ba4b7c7a2811b2102264c8a8411b9e8a009c0328ae102362814323411ba44640da06ec02700224b7c02780dd134e3cd44f980270f7223bc6b540dd81ba046a03dc41f103e1e2c2178561056e01ec27c8a408237038401380f9004e004421686a081bb013c013801101ba4b7c08d8f3513623c1a08dc9f3022f1ee4779406b804e004403540f9806a21ba06ec5fb1e19036e18a83c4819700440c981ff0f9e060c365822905b902b616e8145023502ae013801107e501ae03585e280db2054013406b8a0a13e4013846508f501a60ad8026809f009c008802d242e178c0278c4d00631f3c0c98497000500b601388ef1a65009e03680270062120c0358069005a009c0e680ad1e0501a6013824d00d200b405580ad019638fc7138e4113e6394a065c069015a00b401880cb1f2a2c447cb40cb81c202ac016802701663bcc1be8f06805b009c018848300da00b4035c50d002a484406884bd0bf6155c26f402d804e02ac03581cd1c3e02ac0358027039a00b45768c8c805b02ac0358027039a323401381cd005a02ac035806906ca352c7a2831b24e23cc2055c02d004e01b42859289097a17ec2ab83ad05d901ae070806b004e0d94688406b80da00c40348027039a01ac566804716622bb40848c4d03be1c7c93b406b80da17d4070802700d200b4018806d00160d946a58af50bf6352c079806b053209dc36f827b050e0d1453883a11282061c2988f2280d74914882910b12324422034c06d004e00c400b883b00bb124462640319576017401381cd00d201ac12980ad0062390471f8e431c4e269c7274031804e01740e68e1f00d6009c018825300d201740558e6f1d3e202474040ab80ba009c03580ad04a601a40558e2b1c5a212490440ab804e094c01889db04c6032c632406b8156017401381cd015a393c055805d015a390c71380691c7e009c03582631ca901ae055806900ba01ac0568e411c7e281c4ca40ab80ba01a401381cd00da02ac74c8e9d1cde251406d8e9f01ba17d474a40dd8e4a1abc2fd8e9a81b7017401381cd1d3201ac4ca8e808157017401381cd01b63b4c71b80ab004e073456d8d2681b70174034802701b60c6406e8e39247e38aa06ec31901e627541318e7c81b70174034806d01b639fc76b894513623a3433f8d2c81b7017401380bf95b63442055c5af1da90176013805d008e4834055802700ba094c0e683c7017e02b406d8395206e2a5430940db80ba009c05580ad017e094c06d8fa320a6264481d40db815602b405f80db1f2a163492240db815602b405f80db06fa40aa06dc05d004e02ac056806b017e01b44c881cd0172077c6b540bf804e0174129849a8157009c02e8253008e483402e806d004e073403580f300d202e40ef80ab017e35546b28319247e3b6a05fc0bf1b9a07346e4837d1b3102fe0e685af1b520aa49228e028173011c09f87a90712108454d40ab80d201740358f5d00d63e44035806d01563f3c155867f1acd02ae035806d055a02ac0358f36815719fc6a5406b958e009a034c06d0526051a02ec027039a00b402e8069157602aa034c027039a01ac02e802d01e6047405f8abb00d23f047e88fe910123fb2034cabb01e6142c05c86a3004e073403484ad078e036c18a80f9040205d4493884705320a6c09a86bf09ee1eec98180dd0496205a07ccfcf15ea3f2206dcc9706ca354a05fcabb005a03cc08e8027039a01ac02e82df017e3f047e88fed0d2620da05fc069017e0c5406d8fcd2412403206dca3b1db502fe7df8fdd1fb63f7c155820b06322472055c0ad1f4a3e647cf81ab1f2d01ae149801700ba009c036883b1576040c627405d804e02b40558293017e02d405680ab0a1602e401381cd005a0a4c034811d02664a2456e84bd0aae158400083ad150a12240b182b7095201ac02e89aa80d7211c42e806b100102e6307814907221b0a055c0ab01723d6c79a892b1e9102e601380ab015a02e405fc0db06ca3284651892b194902e609980bf004e073401680ab016a02b416f8069023a02e407c800b107636641a78dac81f333cc66681c519be0ac418d891c817302d416f80ad023a0ab407c8695017103e6013803b06ca21d4428814b109e11bc21140bf804e00b405580b5015a0b7c27c8505074a03e4000800b07b20f6c05f841f0862036a05fc133017e10c43e682b1055a333207cc02d004e02d405683a501560b7c41d80bf01b735ac6b7892b1ad902fe09980b9823a26ac96788508167002c09c40ad8702009a018c50b092500b608b8027039a01b425685f90165009e0138e1700da17d406d802d004e02e4056802d004e03e4018833504c23dca018c02700da00c401680f901b602d405f40f9805a00c407c80db004e) (q (ReplayFast.packedGroup 6 0x9c6cf40f980da03e406e414b804e0f1c3d540f9804e1d7447780eb1b3e009c1e387ab136220ba075c00b0f9e064c91a80750306020401580ef1279037603688ef0183009c6c4406d89fe01b2026c9ad001614441fa80270f9e064c12489a30bf608840c18a6100920b04501812713f62a4c1b4886109b6231c2bd804d0b4901b603680271ea101b627f806d01f203ac2fc89ad0182002c28883f50bbe17d4079802701ba39d475e9229028a24b206ec0dd1472009c1e3858b1e7d051601385fb0b6a14544308445061608d413782a91ffd03760138f2a818317e4013800b01ba39d475f89b1018103ae03680f9028a190401380eb04de3cac1558f7c81d717d400583150632052c075800b004e058c05b8df3129e2b5c13f4163963a45fc13f89508297002c0139103016e367a0a2c06d0bf2052a06ec027035a009c0058145016e071406e414b804e03e40b1814b03ae116c11a913d055647ba0ebca25227d071622d82351bd906b618a87e1037d052e0a58163804e002c73a864f016e348a0a5c0270016488c0a280b71a7d05168bc853522f503e6036800b0326060c07c82bf0582040a07cc7cf0016064c0c1838f053248d407980f9044204d6024811b8d0a045e4ce89fa81f31f3c005819303060e3c14c85f9246a09ac13e89fb03861a1455340eb804e37ac05b917681bb002c013917b016e37ba060cd23016e3a1a047c5f1124901b627f806b804e3c52034c03f114e29e417c86db05b5009e55d8026805b10a46d14027804e004456e802c80cf29840cd8066809f485c628402d804e2134070804f02da009c008802d242e17d403588150bf601b427080270022485c69782b11a8227fc6a3404f805a17d4013801125be037404780c1009e01a4668404f85f6138402740c1805a009c0089217011e037420480c109c2314c027c04f005a009c008882710da0a642fd852713fe342c2f48f8e811f03740138011009e00b490b808f18a503760138011009e00b490b849100d6000c0ad8d3d004e01942a385f906b901b601384c1097a0c742ab866510ca01b422140c18bf60c72035c04f004e004490b83830bf61d742f1806b0bf213e42ac8b1905fe1c0c198887104ee0a1c09581a10eb1023e1c18a7325422344095408d846a425203dc28904ed01b60138041004e004423987ed00f5013e027835b004d013e013808d00da023c0278a1d19e1013e047806d018245640468069233e013c88d8cf1235a46bc37384450b910306036808f011a0374678408f80da03e4060816300da3d5c04789f30181023e036915700da023406082b1011e456c0708b090fc90306036811a81570c5c18a8fa480db02340368027143a0382036c06d018202347a48027002203ac96f80aa81d7009c4778e02815717d40a2406d81820234155806d01d602ac95c8eee815701a401380110be2045c01e80ab026a0c2c77192090295045e08b8026829701bc80341178022281490b8d4c81d73b74036c08d00da023c2fa81d681bb009c23587e48183013c0608da911de009a060c04f1db6009c00892df011a013c06080eb004e045c01e80ab026a0c2c4ea40c1809e3c8a047c0270022178c23580e0811b009c00884ad078e037432081cd011a023c2ae8feb1fa2030496f8fed095a190401383c7039a157423e81ad1f3103063208fab0bf201bc7f3408f804e004496f808d01ba0734013847d009e023c060814b20a6467c0d691ae8297013c06e802708fa0734046808f0182052c8159111223a06b618d854f151d030601380110182485c6e640c18182058e013814b802211f4158891712a50306013876909c210ec1f3847d222603044ab91188183154c0358ccc811f3ce4046c0dd01820234047814b02c601b4013876909c2073423e84ad078e07143c8900f1f460c642a781430b9a1bd20b1c02700224b7c0b1814b055202340f680c082c70374060814b011a023c013876909c20aa491f92b90d620c5435a414b804e004496f808d011e030401380dd0ed2138421d83e708fa013c0b180270ed2141427c80eb087611f40088da9006a23cc419408f811a030401380dd0ed2141421d847d009e00440a581ad007a0de4572808f03f24b9c0ba82ab0286403a0d6c04f01ba030404681cd0bee052c01384ad078e06b41068791201e3e8c1199008841b0aac50292b91f4906b603281ac83db09bc95c8315210d06b6154826f25720c5430e414b804e004496f8edb029603ae24f89d4811b030401380dd009e004404692df01d6009c3b484e1035a3bb40e2c2ab247e0c5437441ad804e0aa43b484e104de0c54146417380de2cb2075c02700221da4270843b07ce11f40b192df01d5058e7e68fc712ae3f2a075c027002203ac90b8da8829736a44798cdc81d707343b484e10c820044075913100de45142fc909281d70ab413789ff062a40e2046c0dd004e00443b48505087611f402782df0bf6154c0358ae501d6023401a8c5081d7009c21d831f149203aa060c02700224b7c06040eb863e15bc013803d0ed2141421d847d002217ec1bc86990d3e01ac57280eb0e0606b40478309043605e2060c04f01ba052c0138b1d0ed21384320806502c603047cb8fdd14123f7a060c2a90182411c40e918c81830aa491f86b102e609ac3a880c102ea0ddc11f820c82c744347df90290b5e) (ReplayFast.packedGroup 6 0x11c65c8acd24ae1d741858fad24923972081c0db015a0214081811b9e4220247784103815a03240818a770fba148471482431a2d040e0428103196a332408d85b1088a1e2c628411b998216c42228441084a113422e8427144e07443a7870d027e1ea40fc857d02e2261c1728aa511ba062439584c51609040e2908c6281b702b40648f0f01b6040c19a90a682070e8c87640db81b643341f689af0fba1c042708fb721ea096c16783cd061629e485580f3a4e2399a06dc0db01e60cd485040f3997229dc5888e5c81b70f3406d8a77196a26bc3ee899509c20a6453c8c9481b7036c396896b04a208e42f382910299036e1d185211cb1032605680c901b642d486c83a3066a428a06dc0c90702036a06fd21b1a65036e86390e121ca036c2908e6081b732f400280de81933c4c05680c92166433486390170206397407990d1156a3eb49228b110532428406d827a82071ec43e540f3810a434c40483d72141032678a80ad1e1e021406480f30206399c81090f70006011c51490aa8207032441d85910746360207cc83b1b1d03ce064863081db39a47328e5901d71c2456682071661032606480ed197e40748768e63000e3ecc075879d214d03b678d85211c1903ae56680db95fa2cc2065c461041625f466340c9800a32fc0028cc3000a16c41d18445196a27dc18840ada11e02b453b8cb28183143c53684c0815b395c84690970a42424a040c4cf1de101f60218ef080db00f411d80ac80cf1524543404d85e20c82014c06d009a3bec014800b04823702026c067005201b4005804d00fa090400585fb010101f6005802900da01f2026c00b004e01348254081965a03e46e5407d8bf6256c07c9050809b09046e14029805201b477d800b048234f2018c06d00520ef477d40298016019c00185f500620134014806d00fa18f40408241007a34b451d8a011c0e17ec14c82a90c1a359a040c963040228ec5008143210e17ec14c82a90c1a3e9203ec031009a00a40058067000601b403e8081048200f4688408180620134014806700da34c403e88ef1c1501f62fa800b1476280493885fb05320aa4134830b019201f41208e050c1a358a03ed0830c1a3e82033c06d00ce34ca018c04d004e00a4036800b00fa000c04080311aea37d401e84a51a4500c6013800b000617d46ba8deb007a348c51d8df3135a17e46f689dd1bde17ec28883f50a2a00c418581c4810317d4013800b04820e1c8338201147641bc0a189ad20e217e483489dd20d614441fa85df028901f60138d8900da019e005805584823bc2026c04d0016090417a404d80da34c400580b71de900a60368055010200a400580ea8063157c4a64029935a01b4014804d11de288c141806700fa0e9c0058ef101da00c203ec03d2469013601489ad00da002c060804d048203cc00582411a65013621480290c4201b400580271de225a491a87cf009a07e447084cd20ee01f44e68e508183002c06d800b1de2064c0c18b2d0532280c08b408180aa0304040806d0eba002c96f8027207640a44b48103031a40e4402925e810323bc6998a1f11de002c91a87cf0326032c0188081030603141f2410395aa3bc2060c05500da002c06080eb82060904075842911c2133443e41039de217ec2fc9039206a03e626689c28183002c060824101f217e40c981030062060c062893d088a08d46a140f98016030497c800b0182090401380eb1b02364c0c6866281d7002c06dc24116590306036800b1de248d43e781930206060c2d982990182070c08b40c19de21f3c005819303060e3c14c813524690156036800b00aa036c005802701d603041208d9f001609042fd89ad0b1203ce018864301d9030600580030bea009c8188e490182419c02687cf13d641aa075c00b004e3bc406fc2411b1100a626e897105ae00a426c405580da002c02a80dba5be0194013838681833bc42fc906880ab002c06083e707f6015412080271a7d0156036800b004e3bc4818906f12d2419c2fc906d20d208d448080548183002c01383e1088a036c12080c10bf2037c11a913c81bf1f3c0c98a4a81b7002c1f1806d004e3bc481881930eda040c062818280db036c0368f4e81af03cc48d90df01ae437206dc06d01d601b406d80df0236002c07c80a101e63cf418a814b1e2617d491f86410d021ff40df826f09c2080414c83e50c1a28820a5cd5911e649c4718411b80da046c18a92091edd046e0368f3c81f303e42fd91731bce0c5493892171d6903e68518d87062a49c490d8e5e81bf037c0368f2881bf037c03680eb801609d206fc62100da03cc00580df133e037491a85f9032601240268101030607fc14c85b30235037e06d80a100da03cc00580dd01d6092406f40eb8016064c0c187cf246a03cc07580490062032c04080c5127903ae3e7800b0326060c1c792350bf600d40ff8aa9046e16cc0f340dd813e428a06dc02700da036c89791970016037401383c7062a49c44098eb081b703ac013806d232e009c4cf862123a203cc86a92350bf61f3c02691d50442475c06d916c81d701b40139197004e474c07580270016027c06e40eba25e009c00589b101bb45b405b8de080db037403688ef1a71037627f806d01ba03ac07c802711de0d6c0b181ad13ea052c18a81c592fe356a0d6c02711de0f1c3c287aa82c7))))) (q (q (q (ReplayFast.packedGroup 6 0x1a406e80cf00b20a24461828901ba34cc01c81db149a08d4778824f1e31076e7d79257197503fe50883cf21ba0efc2074059808e021402c908b246a32da02cc05901fe028433384cd12d2408a07fc04703fe03fc41881db044748d407041ff808e07b63f78f1e820b090c07040ff810a011c62892351afd033e03480cf218603fc32890b481ff396c2308d83020a090c65b40cf80d2033c14483cf077e103c78940cf91f6037403480cf01fe0a4c0edc1db1c523e9c16e861308c2082c14d41db808e000c0038c5118c611840a5c04707a632cc27081db0416242207fc0dd07563b62067c06901ba098406e8225019e284466340cf901e39aa034cf1501ba07fc03490b508a6033c07f810591863eaa07fc10501fe42d2082d0b508a60f1c3d38ef1067a2554177823b03f2422c2b4825902e9033e85a90c30a92497c85f814b08a61032034c1ff00d213bc3ee87fd14a62572034c1ff00d2033c0828faf08a616c40e7c4d1126d041606e8f1301ff114c526829f1de1033e0ff8069019e3ebc7de84530a9216c492f8966819f037401f80cf149a3bc40a08327241e138453c8299058609bc1098104819f00340ff80dd21be033c778891b06322854353841b24be09bc27084c905ce0d4c14c926701fd033e01f8141064e033c10981cf0f4a1bda067c141001a0b0c06780e5197501a60ff80dd00d20b6401f822308a62934778895503da07e413a8fba83db0f1c0a0833d12aa0c9c11d82130ad20f4c0f684e105f2229a111c22321b90b660d780dc81af293486e406983fe037413280d7007e0b6486e845307a613840348a4d1de10b6652782238e4e423a06bc21f05de0c2c13782990dee3bc452880d683ff03741e3840905be13bc0ff822321820b6402085f30ffa42fa111c03f0fdd07fe16f84ef01ba07840ff82d9135e1ff44f641ff85be028405a80dd078e1474111805903fe2bdc8124223816a037411188f50fd10b7e06e812d0eba325216ec9af0ffa259a134cad315663bc41dd829908a209a45288e5f248a423a134cad315663bc419c86a904d10b6e19a80dc844702d413382df15e60374277826f061623040fc822302ea1d0c84d863b213907de05c877103ee23041d0834285af2644848429f92aa0504193821307a60b0c58a429b89c229f2149c047073a0ea411c848c851b1ccc41586328513114c2308e5e84ff294c86e427591ca3e9a134ca511f5d016602c836c84c7098c735426184c23ec2132cfb11f76293c7d74263949e397a130c0470fde3eea12cc29903d9037606e8f1a81f3002407c40dd81ba3c32129c3192491092e65a8249a43634da114c2431b01079e11480e081bb079c2a180dc83cf3c4c0f380dd0492092c56d849304a6345a125c24b04920384706820904b23b6413088d709c213d426084bd106e40941ba8b11202109866ca902700761e7491a909c84b315b4260825389c2235a125c24904962b6c1a886371a2e27446c1424b8492092c7068253133606a2129d02713a2430a125c04501c20d4491a824b1e4206a418b8f0e849738a472d89a71cad092653b8c7a847f12fc2bf84c083cf3c4c06e812d03ce0924355824b24ae090c11f86371a2e2bd46ca424b98a2318c64f8adb15ea3322124c04524ae22f46318b111965079e112812d18a232dc6318adb03cd08fe060856b1572124c11f87930596206c263869d164d08fe042856b155a395c4eb88eb035108961218d3281bb3c6c78a80dd044908a60048592844b23ec76c421b9f5e38a46a780051075037678a80dd04362944778421b98f62d7c699414b8bee42ea06ecf1301ba081c63d40dd98f6090c06e8267078e052c233804108ce06240428d7e8297037463d824304361f2c6bf92570296345a10dc24305961e646c983851b15083652e827681bb31ec06e90a3040f090c69b40dd98f6081c10690b51de20c5406e9209211d037600380dc841b31ec1218d8318f6090c3e58d6913a2345a103cc7b000e04e478941ff9f2640540f0901083db00340a0829f14f1079e0d58cc883af2c4484741c58a1e13020d6c00f009d069618a9026831b0e0480941898c2e1e3c12d86d90da61e6a0b1ce2911be3eda0a6c0391b0d04d656d8d7e81b7053440840ad84ca0fe2020c0411e2101ee3d88d84808302b478980db008204d485c40419e16036c03d8f170fba058c0208e0c82c7383490e8ed880f701ec78f87b70e0101ee5888f0d159a01ec2fe8d33029b1e2c21b85cf034a079438e83b680f701ec31c8d32829700ec0428637145236520a2c4ef0fee230a03dc2bd00f5036e7878f1701b6424450683cf06221114212841f007635fa06dcf1501b616c41888445084a19e420f803b1a2d036e0798b1101b503ce1f689f90621036e2d88311088a109420f803b1a6d032606492491f6a1ccc7de40c9a04649247dc40ad815a032406d90c501e643641d190b481e7428c86c8cbb01e61d7472f40f3997611844618faf0b56361a06dc0c9015a036c07990c9010a43bc80e8cbf028a1f1c7d941458486362a079c0c901e642cc09accb70fba040e7d582431b0503ce06d80ad010a032408190cd204243dc0a290ab198604d404290f7063601040794145810a43dc8108047198604d692b87c71f6d040e06d80ad010a0324081901721a604d440490a0826b021486990170a9a) (ReplayFast.packedGroup 6 0x3bc2045c01f032e17c403682b3196901b62758683045a003c03682830e9623e439a8ab10ce6197438b88db088a1bfc1958ef1013a1e9c6c3406d89d60a64045806d24463bc2036ca23001e08b448784eb007a05e403680cf020e044a067c22d001e0502045c00f045a243c34181b3011619cc7788659088a033a01ac01f11e2065c10d800f045a0d6439a810110fe000c46580351de2046c6c3421b803e08b42248c7a828305044f4420b80ce43320ffc06721c907de0148c7a8337007c86341638336058a0cbca1f032e01340e7c0671e35065e0cb800f039e164c86990a101ae42cc27582992571073e0cb90c7032e42840cb88f121a2434c06b90c509d60a6495c90b305960a143df41979e2a065c3e988f1001e3bc400f874b1e26000c01a89751a9d065e78a824b0fa623c4007801f045a13ac7788299032e0b2c1628f13009e02740e786fb1b29073e7de8b0b1f75065e778922321822c2c861411b90e613b46c9408b8d0608b401e800f11b6191412f808a81ff1f0c1598c5081830c6413787c90de9020642b84be80cf1904060814d1e2a190407f80d700ce02045598ef108a2046c00581cf0a961cc405b8d168237190407f806701022acc0cb8ef108a232ec2a5873118c5020632080810236065c48d81cf0e6238320e7cf13032f1904033873701ad048609e90e880cf3c5478681db0c82019c09081971e2603fc70681cf1a65076e06f8c7a832f190406b80ff032e20fc78541979e16190406b806718f6002c07f88bd254221b40ed82b90752065c5808255118d076e32080ff06c621b20e7c45b0406104c29f854b00e63bc4098833b072d04863208067010a3c2c32081fe8237035c1ad80668103019c19a80fe80cf3c5406b80810236019c8588e5920261534398883c80cf019c04081211e15046e040811b1e421b84706411b8236428c06b80b31969048607f8b111c19046e033808101ae046c1de80ff01ae02cc5888c628237035c84780b31965020603380811e1a046c7854081902a035a033c0d703b6020407f80170b263c7c07f8121039e13c479080670bd20c2c14c82730c160a442c041cf9c521b847de408183b6035c04081cf01ad076e0ed81f703fe397c86f90a315ea3bc20ffc0d7002e0f720fbc0d7077a035c00b813882430b2c090858110ee0a4413941db81ae03fc0e780170b26056c86f90a321ba3bc448d831b150d073e00b92de82c700ac181812a829b009c78840ff81ae31ec01480ed86ca34ca008c011009d035e78880c99e36030600f854300b2037406087b315a60532060c0ff00b2099c06e83c70312010406080c90512397c8478faf041649144b988d6819317fc07f801f00b203740da8b31159a0cd429f830b02c617cc2f880d7019203b20b1ce6d01973ef492490268183037406085ab000e238a060c0dd003e01640b180c101fe062463180cb1965058e6ca814b8b56332207fc0dd0eba31ea06bd01f0e66091a02cc0591e3502e629f8ab680b33c3c06e805908a616c406b80b901fe052c26881631322424c2f8909482c7395c47e8e648297345c4c88d7e81ff038469980390006001c0e740b9807e1d7405c800281af114c0708009016e13442d880d680b3007c02c80dd158e3c4a02cc05908a613442d8896e81af362c2f88d8c81733144659800d192a1344154880680b33c3c06e818902c601646c3908f1cbe00e44c881da80b3037400f8163031207dc1e380470b220a4c0ff85b10296038406b8059017207440f280ff079e0efc76c8991212a18cc4f640d7803e03741e380d70be2362a0a5c00718c631446598a3f02963c7a0ffc189088a11843f68d1718c6090c07f41f79b2a437c736909d1992090c4c88fbc8313038400480b711c5058e06e803f00061d74006800f192a32dc65988e7197503fe72b8e3d1432086a06bc04700b20a4c0fb40898a9e480a034c53f09e501662b687ed09321254242401f9e363c54034805901ba007c3d98269007213bc9078d86803f007c034805901ba022416d8ef11236497c06b88c3149a3eba06bc26701ba0f1c229828921b622fc05ac5f30081022613284ef04fe0224011c91b00450226527833721be19dc13d401f80d2016406e83c7016a09a400f82cf113a3bc4526846704ce058a00fc01f04c60a2407f401f8112007c77880cfa40a035a00fc03f016a09a419b81410476044c29f859924be15cc2dd801f21b6293c87c4089816a09a4222845321be437427687fd21b6007c50a8ef0803f22743f1801f01120b1c12a8a5c80d3016403480cf08c203745698189159a0c2c1e6840904ce0f1c0ff80410be217cc4618fbd1f26153406441ff859a09dc414827d0d8a1a5c21e88c31f7106262048267078e119c0b1c1890081033e5088f1e80d3016403480dd15a639b42048267078e033c73583cd1c7a153492f8e690be6010473184670fba0fb40b140cf95a639b45668335061628d471e4069878e0164133840901ba23c402085ff15a601a41e685f3019e111446181891f7a3e4c516896c819f202c096853f24be257c25b406981ba01a40678445101e230c7dd40cf8ebe0372034c0dd00b2202c29f8ad3159a0c2c034921b1b262a1c6ca406999922a1c663405980d2016473080cf08c24354047c5b1011e4382067d0b71cc232f46c4824310763ec400482d680b3)) (q (ReplayFast.packedGroup 6 0xc5c0df820503fa0e040de826d04de404465981d51afe0b9c41d82430216065c1d8408d80462c44035802704ce01042ff80ad00ce427484a908f070227b4808831b0e6635fc29f83b1107501ae056845500d6023410080f5028608d487840f588aa0522035c45500d602b60338027095a02b4846820101ea434c1a086710a1e111406380f925ce42ca07cc02704020a5c40c901681eb08040a180f4815b019c0568341115619c2056c0670be2009c7858201124201040a190df125605d47de82990a1e0bcc560873f14be11d400080ac80cf009c033908d21a228ec07acb112165019e03380f9026603d40428921026a42d207ad09b212a04f407a413380ce050410081332182430c50081bf0562266c7d58d8316be32da0a4c2352175050607c8067213a422c84d9095062e241c4ea8d7f211e048e7d38243196503e607c85f1024602140138921008204d651d90dc8247424c2d889af08aa1384249908e81f317c407c80270082048c099c2011476050c87e4123804e283484783cf088a1e2c6bf40f980ce17c422a8027095a21a420784130b4e160c58d8a0d091e148c1008171087e49c40ba807305d209141a6837302a603ec05e87ad0b5a2e8c3948b8080cf019c4908b1101eb04d4847406780ce00c42f880f503ae2c447d38cb3048635fa07ac45500d72c44046406780ce2c4484e8b79213640443cb831b10f204cc92480fd0f020fac1f4845f0a8a0552033c9210702423c1a790dc8063099c01389210081008e70680231e2a0534011803100ce3c5445e892100d63eba033c06701ea00c2035c06b01c103d62018ef102660384004886d053224a2063cfb1004e3eb2033c1e70061008e01881e71c1a3c7c0a08031004623ec1e3806700260b2c0c1803f033e31ea01fcb070e020fb486b4023895a050401f8031018e008c07080f5001209046c384f10f7e365207ac0e10ff203d41208d4e804712b40a0803f1de2008c07087f901f23eb422b8fae81f300c407ac669059603d451784e1041a23b207ac2cb15de1d1c78840238282008c063c03f006222f495080f525ea0ae407085d1018e34ca07ac031007e4a8445e81411de20524070800910da0ae42e883a9064a26a42ca861f06d20d9c26d8767153a15d42ee851b01ea13c476c40679f5a2c1c7d7403f8192082c01a80670012090401f406783fe00d40048067204203e422b90d881ff22f4013856b15722b6c249823f14de14ac2ea85d90e7618d410a40c7806e234c091836925da1af438340b784823bea035c5a101d101162df815080633c3c7068189008a02dc063803101c206640cd83170d9203fc22a81fb150201ac6c5419b8062011405b80c701c2437c6ca884b1de227f407086c903f643ba0ccc0b71e1906260048c7a8223231479040ff8332437a063c0e1016e066c0048045027220ec4d5891e816f03840048045006203242c88111016e3bc46c38d9508aa2a0202ac73501fe12fa022c04500620154036c9211e25015606380459e2a00c40d6804501920384004879908921b441158189035e1cd42f8855514c201b438286ff0a7e15a41b78151022600dc6c38055082106be0d680451e2605e4018418980623bc445b8f12808b0624022822283131024070818903363bc418a86c8835b3c5c0a0803107da2c6c7894141828203820cdc5a11b0106661fb90a2832f14fc1294179960e3c7a0a0c5a11a6504861cd802e8223010c575410788c23dba07fc8630b3a23a2045c1c509821a9425f4031806242cc08381cd011503b60098240806300c478840cf8ef605ba035c84b1de100c6018806a80ab10a46c64031819e00c400b8c511976133c02a40cf81da073401a405981be06b2026ca1f003e033c02680272165013606780ff243636b407f80cf009a016406e822d0d0611240c390c1217204f485d85f70fea42fa07fccb7019f003c0d6921b0fa63bc404f8d36809b01347874093804e3d32026c01f004e013404984eb05321f4c0cc404d8222013202cc8f1216a03fc00f805909d60a6408888f1001e428c04f826f1de20c2c2b780cf25e1016600f88f1004e016208dc725062e1c24378405980b2431207fc093022223c42758299216a437c95c90a28127007c013804d80b2082a00fc197003e0134007811b107e024c07f83628237007c0ad80290359041e0148cb68117019c85e403f80ce363a01ac0671985007e0cb801f043e00fc94281ae803f007c083811b006a065c2f8877509d60a6434185f7058a08b4045872321d2438435790e6823700d479f8107003e00d40cb88f10eea435409090e2820f00d40cd40ff9446013a045c6570d9a2ac201ac01f032e00d4850800f0b26434447890c5027a432c10584eb117a0a642fb8285219e27fc2f890c8806b007c45e803511f63ea201ac0c9032e007c3ba80350f3e20e478f4035819223c43ba800f1e3e03243208f1900de3c4a00fcf15003e08b40458035032e42cc2fb90bf0b1e43043a588f91f5619bc3ee90b8811700d44788197003e42d484f8683045a003c045873506b2067c65b408ba1762704860401f806a007c8594035806a03fc778808b09d60a6491190a0811700d4105406d865605e4530885e806b23c40cb801f045a1a0c0c380350be201b4853808b11f2197c1d9408b8be2065c00f806d214642bc276808b10e6) (q (ReplayFast.packedGroup 6 0x242c0698a71035e17e40d641af9216009c1c187130e9a04ac2fa8167014a06bc2038032835b038490d81ad004e2c447578ea71c8a08cc75041ad8bf617d4070921b035906be342874d0256059c0528ac50002016a0d6c31d09c22c444d78e1a830f101c1cd40218636153c010876e81031dac0404171816a009c46a831c816b12fc43380b4821b009c53440e5865e09ea06ccd37189a0364014815b0166344410081bf062a34c206cc5f50bf231346a180d91a7634c46a0831501ca49c469e8a771a2103965268429062234fa06cc5fb05663444100843f094a49c4500817103a2352c18582990552061c0b58d2f07de001c4a0800301ca0a541b487030a7e15bc08680d909c212dc69f419b9df63db43ef816e833338542528f68832f08bc3bf418d9e7607347a241799e7e078476e415f87da33920a0c921028105561d4835f036102b64738b2d1ace358c0568d5c82a738cc09e8e348297077c01c889b0bea05ac0e081cb04ee0bdc3a686c08293175c2dc85bc802b005441d40f99faa10ac8ba40db81f249c418a80da82871cf407f41419d163a2409ec429062104d633082030fb24824273864b03a20c2c0c3872308c605aa099c9d904ad014e1f68053135d048e3c18ae6822323e424e893a8217102c4dc405380a612bc91441038e6a127432e8adf0902170421940ff85aa1c1207cd16322ca3a0c4ee916081b7417c722905d13ba416a065c77501fd02d6013823e811f189c011408d8c86008a02cc05900450136026802280cf17d4011401f803e008a018ce0d00463c2c01880671e2101f61b2802880cf073c033806d98f61c6c6994067839a1f040fb403f867617b2018c0311e2a008c785806702f200fc033811108aa032403692690e6a14fc2a58715129a3bc419d814880db019c08880c924d214fc4a6830b10d21f6c1374067807e0f1c01180b51e26078c0338d32807f023401f806b88aa103c1df8b1a80830ce42f6403f807e0214789403f8062008c01f804100da008c0358f0a80db424487584a5214901060188f150082011c0118d3300d60514091406b9a66010401f81e300cf31ec1218ed8808300c47898455011e12c4790403f878e00c4011803f0d46019c035806d0812010403e908b17022dfc85f90c3213e08040b881bf087e0c3c18982451292280417482b480fb17c403e80db1622427484a89490e12032c7d340dba16242a44a487091f52032e30a87a080fb426458890ac80db01b486190b50a92497c85f406d80da423c58890a280db1154258909d162242c2035c0cb2121019e01f83c70062008c0338f1500da102402085ff008e01f40358cb7028a040a035c335099a011c0a280db0d4e01aa06dcf93193e090c6b4407d808e42fc87d8335028a2b34811896d0616153425b82cf06521bd2036cf1500da133403e83352176241c85a407d923612d2036d0fb118a436a033c02300ce0f1c0854067804600c401f806708aa12c486190fb099a21a419a866709c23ef43ad8cc90c1e057a033c3c7216e0cd406d90d5123649a201fc031004600fc03680f900ce04cc84d90fd215e01f410088370c6d04ce27687fd21f61fbc585863680cf0f1c20480410bfe032432090911722439c87590e921c642946c48709140210fc01d806705420abc0e981d5088a113c93d841f084a18b207cc023078e00fc06dc409021501b601183c7007e10240208031008e17c40f6806c80fb05146638d9304863eea036d0e721d643a48718d8900ce111440584410a7e1094146406790f232f41218fb0807f00c403e8067007e163c06d403f807e435422a85f10b6201b206dd0d5120e438a01fc5f1007d032e85b8b11214901f687490dd118a43f2033c06721b501b658390e080cf2c1c8734031804e3c44011803100da0214785403180ce008c0368031019601f484e8613055201ae0358d9480fb01f403680310046019c06580c9008e2adc29f83810046164406d8613053234cc3fd841d14be0ada06dd0111966094c0038fa681970e04844901313fa25fc3de8d36806301f403680310812009c01180410bfe17cc06d8047156e14fc06590c3217642fc14683c3077e2c12065c381156a2b3418580cb0de603e4924889681b7019c786406b82963ef2018c5f70c46019c099803101b62cb2018c067004604cc2fb806b0062248485a8cbb1b0e00e40f285ab136a3eba018c0230be200c2099c5f1214e16c44908445026a428a035d089124201ac84740ad87da16c458284450786202c29f828c80fb019c04680ad0266248403e90fd21be430c023872680fb3c7c78782ab04de1c9c18c807c8267427c85890af055604cc851881d031904d63c58d36826711542d88235214e17c4854410b8be20102056c267011a008c03380271242010405685f30be23c4c5988acd0a7e0c2c7908a830de503e67da873312d902b649090af21460e0465a90130ec208a47d4408d80463c2a035c0db1afd019e01380d7029a008c056806700d603d404680f90402248485a81bf06160c544a6856f1de103e6490908e81eb15ac55c80550d32218a046c02300d62c4403380ad04ce009c046908f008215ac2f98b16811b02b4483909480d706d4011806b011a03d410080f90286437c1c0902713fa06fa07cd0c3216a0e042d440f580d602b403386a3213a2ddc8459095211e) (ReplayFast.packedGroup 6 0x642fa803f039a038407f803f14ee2c447118e1b070a385207fc0e1024a00fa00cc0370bea00fc0e6816d0e6a0c043be85ed07061c4c0a08277057a06bc00c80f99076313201fc5fb006e00fc099833901fe04d40a180f90e92189454e40f9806e00fc19c813301fe04d407c862904b60eec13c82bd02ce05a409581c904aa231c626414382660ce413c828702d20ee209ac393077504ce145876281f300043d9403f8bea17ec01f8f3d006600fc3878135006e3cfc0998ef51e8e3d047a4880d13e100fe01f81ad01c100fe09a80370706050c01f80f90296038207cc033162203e4090c1211a7d00fe97a833b02b200fa0a1c135036603840a1814b9622052c698921b1c15050e0708037070605b497a88d306760acc143814305c2001c5af81731382350a0d9c641026a00dc01980f91ef23df40378b11000a386209ac1351e7a00cc09a81b31e7e3bd44b08f46836700cc09a803711063cfc69b82411dba23ec1aa41af82561d340d0816b0ef2044209ac0e1026a06b65888d3d2436385a09ac1af01c206b40d981b5026a3c146a383b52436388209ac03724be152c78081351dfd06d678189611f1106ce01b92f505660a644ca81b19622387a0d7c0331ed603840d680331ef23ddc7bd8d3f2436277470c41ad806e0e0c2b88331028209dc15e812b01c206840b58251022105061438140830f0cc40a14175874635120b9cb111a55052e15189d9127d05062b8827115cd00de2fd8037006601840a5804701c22bb492b81411a7d052e01b8061066a00cc69f814b1a8e258469e414b9df63c245188f04828334bc0a28d3a80c3077c01c81dd066a227c0e5814b0b2e018201bc5fb028200dc0b9803b01c205d44378f3a82eb00dc0a0817501c205cc01d925700661c3c3338edc82eb050402041739a6e050601b81410f4605ca0a4d21b02922c4470a87b50ccd050601b8173028200ec07092572436052458881451c2905ce626803714ee04220a4cb111c11050601b80e1024b00cc53b8b111c3100de01b8f3d0bf600dc019870f024a1f447a54125806e01060198f3e806f17ec092804111de00dc5888e16806f01040928037028223bc5188b111c49049601b8041024a298c7af8f711eea25243538ee300fe3bea092c1251eca28c47b44125824a05067c78549245217e47c2412594621f5c52a4041806e34f46a38a311a9500de092804100663dfc0a08efd006e21bc6434141945223bc70c4125806601047b580331ec204942fa8f76824b00cc1f68b1b190e048690d8e1881f300cc64340419a7e00ce0208335006634dc0208033189a0acc08440e585161d92069c149152d0186143812a808300cc0138d3b008200cc2fd8d4680830394019868100c203e41c18ad30f660ce41dd87f3050e17e40208393025607640d081c9092e1f9c53880d30d1d03e6072803301f22b3459885f9061614fc6a587331a8503e601980e500c21d7469e868108120c7427088691a2103960198d370066009c69d806101ca00cc2fa8d4107da03e46a289af079e138422984931a7903e60198d4101f234f43ef849281f319040198b111a22001407c81731a9103e638985f901f104265888d1081f30e0c2fd890b0c12144c2838b17025629c42ac81a10c31039603085fb00662c446888a77063a17d427089af1a810186626803380c20cd42fd806101ca038490d8b5f006602d42b685f50bf2009c79d814101f101860b68061007604240a58acd03be04fc4438287065a084c3f3859704710426030802701ca038412185f502123cec072812480c317ec0708121029616ac0ef803905161ecc02d8081063a05c4053806109f6141c1ab40f981f245ba092cf491dba10ac7a0412181ca038490d80271e763cf44908e1081cb03941c080e5004e06d4070921b048617d40848b11035a3852084c03b1216042413d827905920a2c34284050255042648585f500762b6c2fd812102121a1426583448243242c2fa883b15b617ec00d81090d0a0d14145816a82130b241c684d681cb17e407081210bf62d7c90d8125111e1594019810d0bea009c56f85e50ade00dc0da816d087205d43b98745064604240eb8061050e24ec3c6827708b2196c14c80e482eb009c1d0832f259a09ec14c8393071e196c58880e582ea080c75481d3036100ce2fd8b5f243604944478037004e242c53880e50d0a17d40d78279051604ac0b380a500be061c01941af8646042409580a52575039616480e4824317e409041ad9c12386c2158e228243038490d802702422c4470a412181c206bc0d685f5070602040b681b303aa078c22c828704e204ac0eb812102ce02940dc843914e2128401941b38bf603840d781ad0706020490d81b5004e05b40ea81e30366138425e84c1108621942ac85ef080e272c56f843903ae0ebc1a4828704620e2c0b5865d03a21f640e941e384f609e43b982bb000e04ac0eb8167014a06e421c84a1005d06ce0ea80e1035a17d41c180810366048415d82710e9904860038383004e09dc3a082870256075c0b380a5024106ce0ea81b501c2486c0d781ad0bea0e0c04085fb004e05b405a85590ac617bc08685e515be10e40eb83af050e08c413b865d053206ca0ebc6850256029403141d5815e06b20e9ce3709ea3b4a0d9c1b1241e385a0d8ced31da227fc76441af81c2)))) (q (q (ReplayFast.packedGroup 6 0x48a057c0711c1e008c057813f819a0382057c0711c1e020c166802700460b2c14c813f015e064c00485f902823b3c7198ecd0f2e13d443c86b307ce17a42228723005e3b2469280a70b6d05060388e0f059a04fc1f681410f2e388a0a0c0711c1e0b2c704413f804e385209dc0bf024504d670d80191c2d04c6198832502ad02be6308c7318d610ac6374083804e385409180230bea020c70f80af08a616c470d40bf8bf6008a057c0bf1c2d020e09180230bf2020c09880af14e60e0c2e880e08263048c01185f5017e3acc2fc8ec70c82009c692847f02063a2476686e300dd020e09180230bf202fc4d7831109c203840b78193001248d404689a3021e060c024808305321f54135827d13f607ac0258162824b17ec2fc80ce824701cc707411f917a047a090c013134619a409582bf0cd2055c0c1411f80461d2c026410f84560fc40804103804617d42fd81030432047c4b8810e823f008c0c88122821f17d408785fb0e6a04441d382c10ae24a0c0c186bb067e06dc297872110c615bc28c41118e6a2b9c342816b086a118a087c3a104560a9c1cf849d0275001e00384fd0df1042650f8022820b011c1114085802a0212046c2110326002441292350072010c046808f0f9e060c10e81c3038e04ac4fd836914261c0c4b8882c81ff001c27e80d081f735041c28d48813b0054064803107fe089c07d80ff013a23e424e81110cea04ec02a8611031613ec1bf409d802a0324018822712aa172c19980150062172c1858227247e00c46c98cc70c36027207fc015019200c411389551de2293478a406d80da0424082801500620d6c07f406d802a01b207fc01501fe035a084c01501ad03fe00a803106b6089c2e580ff061610a491f90d10e6a236432e4105802a00c41ad83ff03ca361207fc03106b6432a07dc015019200c41ff81e5007d036e00a8d8a812b00548504057844e172c3d7805708ee058404a80051311036600a8d34819f15ac01384c1157214ac28f85d50b8502b600a8f0c811715b4045409b83b600c203bd21b01c1006e00d8073802a00c2038c0151c19006e00d803f802a34ca00dd21b002a31ea00cc3ed0b621fac22a8e1e802b17ec00c816d002a006c01f81cd00e2077c0e08073027d01c600a801b007e2bb4626403f8032006c01480e0806f0f1c01b401b80ee006c00a80191e9a00e401f85c50b563b8201fc0771906006e00a81df013604fc0fc87a90616245400c80150136077c3d4816d003600fc2fa8f5307da3d449458edf0486320200dc5f503be1ea400d80708137005401c81df0bf2006404d8f55136a3ba42d58c8a8137005401c81df000618a40e5830b03f2026c00a81df1229026e00c8f4f120e384c0028c8080ef34ec03b809b002a23ec62680871a5d026e03b801901c234e469f8015010e17d456380ac80ef313469d80771a7a17d42fc8d4300a6350203bc0150eba34f469f89211a2101ce0ad823907de043a038c3a7110e055201fc04707022b1c54d401b907618a40ef888706c205ac00d9276806f31340148d3a802b006401b803f00e2009c79c80d9002a05e2038c03f006e006479c8f3b01b201c4082817880e33d1c2fc8f4300762b6c7a58071088a16c42fa8f4080e31fb42118ef50a7e250a01fc037003217d401f80d900e600ec038809700ee038443782431dc101de0f08076812f29dc070407181c229dc12180710dca025c7048ee51dd62c345878ee70a7a49c43fe925f0b6226e418a84e2812f23ec03bc2a914023862039c037003200fc06c8adb01c201c653b824300e20aa470484a51ddd01c695c8a011c4900fe01b8019007e00ec0388f51190221bc1218f4d028a3b7a038c01915b60e047ae811f190206fc53b848a806f01c479e8071003200dc3878f471e7e31fc0148f3b0bf23d0c1e487fc806f01c401b80271e7617e47a1842918fe278490d8e1080e301c404b807700e63dac7b88e17099a1294500927113de3dd204bc07700e2025c01385f51c2e3d7c25292711eea0c540cd4097803201c47a7407781c2001490b803680e700647a74071806e006403b80e10052486c04b80711c2a280493882a9062a3b845af8ef880e317d42fc80711c3a10a440189b91c3501c6100843f140249c4934886908aa278458d92c305520a9418a85a700e201cc24782450135025e00c8e13040210fc500927103a23d3414c926910d211544f084e100e201cc2128097026203ec05e92db0d6e3e6203bc037004e03842fc85f5243601dc067810901fe385451d8a0124e2036c15483151f3618248314109806e038403b921b004e17e42fa819901ff248470e84290622386a067d21b004e2d7c0208199124238940a3815280ef486c01380191c2624847a6404196be033a01fc0191a7100de00c80d91a7100662fc801880670a1c3658276803300dc01f8ad30bf600fc019801901fe01043878f4900ee3b741038c7e8083010407fc0e101fe00fc53b8365021103fe070812501fd006600c8037007e17d409080e1026a3d147a18f411e761ddc53b8e10826b26b43758d36824300fc01b85f5003200cc0708141024204d4092c03f003205d4121814882433de47bb812504063d844ac8120828329dc0d84135935a056c3758108824b26b43758d3e803300fc09280330c82006479f870f09663d24276818c824b) (q (ReplayFast.packedGroup 6 0xb2060c5dd0af20272016c0c1021a00b402c812504fa0504070412581c209ac0c98009088d0436016826700b20304084c0e101fb064c00492350d161f3a060c02d04ce0164060803f189a035e00481930f9e060c3658652818300b4626800900b2064c0c182c1246a1f3c538849680c309ac13e8061037502f62fa805881571684070408d807e009c79d4085804e035a030c1d113f500b6055808d00c200b405580fd010a005401f80bd12fe069406040fd807e00542b6803102c20372060c015216202f6154801514324ae480940ab821a35fc01f810d1b2e02ac086802d017a0c5c6d281a91c1e29dc62940bd881204cc79b8e0f0e2236944e88d6a815717e4016810d00c204240558f37062e04942fd83810bea3ccc1378da101c626bc2d883110502138427480bd090e296c6b580c10b0e03f2092c10d00c24ae41568da8821b3c2c070921b1c1e00b441d8adb1e6e018408482670bf2043418b85f50bf606a479981491e5e3cc40f783b0821b00fc7914109804e3c9a016c02d010f009c097402d821200b4086803f1996486c043410d807e00b46cb8109805a00fc056402d80c200b400a8031055209bc18a8155056631ea016c1090c82041c030802d1e663ca44908e0f021a3bc41598cb2821b0c5447b81bf04de09b45bc8b77047a0dec107829d128d00b608481071e5201842fc85f51242383c016921b021a0c5447b826f04da27540e8829904fa36a40b581a309ae2b9c3918b2f1e6d00b666a802d0621043690d82b31ad5042679481090a863362084c5431242383c90d8da480c3018407040c7802a0322030c10d002a3b6c0638109021a053409a8193001217e40c1829900c23b8c055c0f5024901861338061027202ac137414d802a3f247fb85a11ac1043602c810c826b00fc09a8fa88213042401f80271fa604d402c8fbf0dae38b44de8a3f248a235c52b8fdd05320ca209ac03f018e3f5400a8fbf0b42354a084c0c7004e04247f78135002a3b6c2d08d56826b0534084c641019205640638009026a29dc09c8109041206fc46b80ab09c2124a09ac0c70012027c77d884b1ab104ce79483471e6d042600a8e311c1e168468940c7821a3b64063803f0bf217d407081930012060c14c81331fae35749118241021104ce188806b05fa486c0a9410d82b23b62063c4ad018e009c01f8fd31936355c004884b013e3e6a063cedb002a031a084c5f51f3901860308fe2820f17ec04d403f807e00dc00a87ff006100fe01f803681d732ec90d8d86811b00540a64047804e019c7474043806e00540e740398bb2179408640198032041c09a4037806e1b8c0754037800604242fd80eb143e08440238039008605cc110821d038604cc01b8175011e27ec04680cd04fa0a640778b2502de09ac7a7416f84d605ba0bac039189900de0758173043a04cc01c8047006d04ce0758109042229cc099812a82e7042407580390f9e31320b7c603082611e4578905482130424075416d801a4be2085ccb3243635fa075caaf02da03ac79540f380d6383a075cf3301e6011c7948f0b01d6133492f810b0b6103ce793816d01e63caa0b6c0271e4e011c79481190eba31f2016c429005a041690d8cd6810f04647944047820a021c1c08046820b04147854087810e0414795409d8bba223a038cea51d8e01c47254087820a038478580870bea02720b1c5fb1e6502760798f2702b21f74796408d811a008a003c5d7000d01b604e806c82b70e740c34159802a3b6a0aac0151de104865328188823f048408f4151802a3ca2079c35b006203cc0a8824d1e5105460a883350bf63ccc4b08d6a82a310240148c5281e700e44378c7c817320d401440a1935e16c4270845309263ca2030c3f71ff9007641082cd0039011e0238223002a093405c80f3205a448400a8d9b199e01841218edb0142443a079c0f3017200542fd83ed0c9a2c12079c01501d717d479640b9802a17ec79985f90bea011c0a880f3228a40cc66a80eb010e29dc8898fc71c1e02e412940f3849a00540798f2682a32b1c00a8f36825f3c9c03dc01500f601ca07dc0fb1a7d01160008013001e128c02281510baa04ba0a5d1b7236646e48d886c7087905267928f351e5a13d443d414780363ca20a1cccb0486365a02ac56f00a904664908e0e8227044c46788cd0c0222ba089c11314ce181450541138c0e0672022c119008a044a0a0c00903262a844fd413b839a00a200ec195051e26ec00e8184824729cc0048193015f022414588c7019a29cc0288180811329cc13b89fb09220b143424071815e01c401880151c1e022491a81230bf6388418c87330a7e108c22283cf0bea2242091c13b1c2d0226018800100e204ec0448083002a383c0918eb90632247c13789311d09048e00080151c1e01c404f812280e304ec0338e9100e200ec68e407180e2383c91a806718d104ee033813b1cb6020c033813b1d3e022400a8e0f1a3a11fc0108e80827702bc2a78319006217ec3998e20815f020c7124089810602bc70b808909a23b52044c0af1c2e38342fd8e210112153c4a1408980ce020c74f80891d3102be057813b1c41048e023803b1a3502be01880831c3e389403380151c1e17d4057881d053204fa057ce950e121984513862f084a07441758e8107da0c6c41b86f10c920f3a033c0af00ce) (ReplayFast.packedGroup 6 0xb464c802d004e2a2c3cb40018dc6017c022800f009a0064092803f0006000401c8065009208b447f887f0daa0e641ac4001801e0134022805f048200040844065803204940804001801e01343e18019023e19a40f5859b01a21a3400089fb02b9017e0228125001e01342fd8719003200fc01385b900be1b8c0018241131a047446a8599023e07ac000837080bf0114070800f009a006401f88ff001248d401c8048808b003c026803f0ac2155c02280e10012064c2d086190306031406b405b804e003c54483d119d50116007856d0ac223c402685fb008a004c5928470808b003c026803f005a1b8c41d80d718ad00f6007804d00320494087890c8073003c02682410032268c2fd87d30072064c047818301de2c9201cc24118990006007804d003200f427580cd02ce060c00085fb002600e462685fb001e0fbc05881691126220402f805b0b460e0494b403d801e01342fd83ef0032009c10b801305a217d40b3804f007a1a0c0708941158a053c07f403d8bae1424421400f8032049401381e7117a01c416282b9007a0e04083806503d20394000800f025604540338271008a1a1401c888f0872159496d88a10151019e00c81e7117a00f4032807103d205f415c8001001e045416280e50256041c13c812104ba140c4474065880600f600c806500461a0c0838189024a00f42fe4065803222f40f3808104f2019403388f10d06041c098817080cb019405f8081011222f403882c5057209e40f380b50bde020c200812b02e20d7c09080f88107020403880190432268c0bb8120810301c41628019117a0ae40f3812505160a3c2e8812b0bea08644d180010102032c55b80390ac2176c2db8657082a22846264081803201c416282b9051604ac0f388bd13460a3c2e88081024a29ac138817102d21c0c01c8559252e2aac6264071803213ac13b86df00460a1c038822b02ce05fa038c4eb0046055c446812a80330064042404f818a2c92023c03f1b2d00f60cf804e803317d400c803d012600640138f630106021c038803d00320234023802314e606a4185827904f64a7c14582cb025629c426980e0811b01dc043408b804e36fa043c03d0032009c6df80830032009c6c2849118b1020e00c808680e30064046403d803201c401e80270f8634ea038c03d005a006401380710c36366a038c015010900f600c803d00e601c40418125007e009c04591630a6a457456d8dae8117020c039802d024a009c1048a3701164494816844b0e223ca2045c083024a009c009808b20ba09046eb408b804e112c04580b71ba1022e013871115920d42038c02d0032049401f802722ca471c89383050026473403791b515b6376201ec02d0032009c01f803d22ca473c038801307ed01c600d9126807b0064013803f007a01c404a90fe80e300fc0138e83024a458c01680130a6a457441d8dae807b00f418b802701c606ac13e9209037a383c01881d113f631aa01ec02d024a009c8e48eaf089646ec6ef824319fd006601f801900e200f40639104807b006401f8071230600f4050803f0f863a24045916f0b42057c46f408b807e1f0c4838e8880e300f400c8125004e022c01680ab00261f0c41d824100e2027e035809e8157032400c80151e59022e01e8019014200fc00d80ab228e03742fd808b09a23ca2045cadb1e6e335490d8e0f03e62bd48a5808b206502ae06480191ea622f401e80ab019f212c07040ab807a17ec0f380cf015605c2067ca730bf6079c092829725422b6c58c8383117a1a140ab816b010200e405a855915964a5c555886c807b00f400c8097005a0c1406d8da0812f006c6e281e71b4100f600c8dfd007a17ec064403d803237e4050803f1b6a37ec04b8dc5019e37fc0f987250e12349437786f10a7e0c2c18d8d77007a260a067c019003636846e28df9014213440678de2812f00646fd8df9014200fc6da8027005a046c6ff8097062a35dc38888cb097208d46f14097803200fc6da8df903521e54692401980320284074809701da006c6cc40ed81da031c6d240ed820a22e40764105807e031c6cb409780320fb4050803f012e36dc46f83111a3631542148a771b61025e0748019014204146e488b909a2347404b8dc0820b028400c802d0026351445c8d1109a2025c69087d3013f027c77d40e981420064074813d003636740f38de907da1e5c6ac8c5b06d6361a074c0a10032025c082801b00ce22e46d280e918b9033e0f388bd019d04161f6803f1b6e13446d8809711be019a076c0c7021a383a00cc0c901da01dc082801310760062082c0ed00ee038401f800903261d4c0c1838f046e09541d788c681db01dc00a83ed1c1e237c79840a1824a032400a80a101da04bc6d1914d0a420414033412f824a04bc03387c31a8504be29081251c02248405591e081db02840648015024a00fc8c091f51bee45143e181e700ce47dc0f9892123f22b6c8ec40a181920054092803f014246048d28df7228a00b400980ed013e41ca050c0c9014204940978dc7234e1f0c2908e96825f00b409280e11a86186c2d08019803216c2050c015024a00fc88a914d220e04bc0508f3680b31f3c02c40cf824a0d1c05f80ce825f0054092914d021a06ac70741258bf2026a054c25501520592086c02d0c36031c0868f291b4a0bf43f8410d825a))) (q (ReplayFast.packedGroup 6 0x231c12a82370276001400a824110760504088827d04d606fc499800d08d2199c0058e92802b125c55185e51089003e000803f0bf6136c00885f9246a064c2fa800f01ae1f3c0668497071e03bc07380130e5e24f401481cd016611bc20c80f715522c0c31281290b4a04da009c00101f60012007c003000217ec00885f50bf2136c0c9800900fa003c3b6802f03e2029c05292cd006624cc0898f5280230dac091400f8012090491a81930bea003c053804b004a0ff405d80cd13f606042eb852d00a211c41458216801f002412081930bea00ac29d83fd0736177c3e780cd06060e3c34289fb25b2018a006cfe71c5e241c7f1400b8002000c483809f232d001e04d800b000e054400a80791a6a00ec1b28243000a05140ac400b8136002c00780151a6a0384006921b01e60012007c001000e005479b800f06760c34799864d0022001407085291a69004692f806b0cce14fc707823b1db5003e00a816312c23bca005c09b000e026c0058151002a003c35380d900763bcc070807f10de007476d400f8002026c00a85fb0c99002e00a80070a9248a44e740078002005479540038002000c01b8015000e002c00780310032486c0aa87891b11003e01b8015002600c2005c001001600dc00a8cbc801700dc00a80310002003c01b80150022099c01b8015000a006c65d8a4d193d001e0018007006e005401880c9000a02e40018037002a00d4003c007000200dc00a803100ae03ac0008037002a00c40108037002a01b4018835b000a29340aa800b19921524385816d1929002e01b801501be00c2003c037002a00c465b921b1b05000e0708003049200c2001c00b243600540018007000a0f0447d801f1c1e3b6c035814302a1007e90d8007000a000c2fa81930b4217e400f897122ea46140299188803f001c0028fd51fb2241c716400b802a000c00380050782365c6dd819312e223ec6a94007804e008c005800701c212442fc87cf019a04ec00f8dac802f124401440078016005c41d80e1000e01f2005c027002a365c01380150bf63ccc0018ccb001609041b2902912c23ca2013c031004723bc69b401f95520a649688116800f001c79e401d8cce0016788801d000a005402e8d9a803b3d34002801f002a366c0198c58800b000400e8cf7000200740119191000a007c00482410d0e4162011c00514e6008c004819306d602ba011c00119ee007600e85fb000a3d944b08ef91096320a00fc0231e750076070807b0002009c0168f290012007c011915d0bf600cc8c7801d011209f40a540338002208c00f402d80023c9c00f85a10922000400f85a10f9e03340fc8299005a36fc0008061003d00b60118dae804f009c05e8f26804f01cc05e8a77028d008e03d8036804332f490d8d88803703245898cb680330cdc2e5804280270004007c05700850036070807d1a69001e05680010006001c791801f001a24bc0078f4b0a9248a451e400f800200347a3801f0eae234c7a4827d0bea27c47a0400d800217ec00f400780023cf477a8a4d1e7d000e79f8001800600040188015000e003479485f51e5a0c442d88d35084a1114348400d800e00040018031002a0462003c0270002000c0188005802a3c9a001c01b0002042c03b8001024a368c001802d000201dc003800d0032190409688cb1e520014214802108223cdc29f806f038a36a2003c001008d00160008d6a800701dc00985f5000200640708a770bf6003c79482b300ee049401f8429000600cc1458197000a04ac0ad80071e6d00162fd80050146068404c802b118e2c944d080c30121003e000801901c229dc2fd8f29056601dc092803f004e17d40098003001e00cc0ad83830256068404c816b080e069c23683fc802700040928da2801f000479b8429000f00043b78d6a80073664000c0070f8600040038107004601141698a030bea034c0098039031e05ec0ab8003008200f40038045007205ec41d8001001e0064092803f004e040a01cc0130002006400381070046011450185f501a60b04169800f024a00e40b583a900822204088803c802700041828045058229c400c8007020e008c2fa80d305a6004c09280270012064c2d08ac509a604440604045827e008a01ec007131a00f42604041800e177c09381b9115900f60038107131a244201cc2c11406274a009c0cf000f0004182802d001e0064003822d00b2315a003c00f004600640038001060a00b401f812501ea17ec02a8049246a315a003c001060a00b4092800f1b8e001c01185fb00020c14016800f1b96373c00985f5012d004e00089af062213841e180690981001e0008305005a003c0454001801e01342fa80e10002003c02685fb007e002491a87cf0326035c24b804f03050006070800f009a1f0c00085fb004e00240c9804101fa060c003804f15890006007804d0bf600fc0138001002600240c981830982027456280c501fa035a009c001001e01342fd80190072004c3348003008a017c2848745097e00f401d88650032049401384810b6d00f601c801300be142401e8001097e003c02680190cd21d1427e84e1008a047c1d385fb024a00fc013886501e216dc240813900b6035414c89ab04dd017e00084c0808b00042608019045a00e42848013007900e6007802d004e3d34007802d19e200e40168cee8073) (q (ReplayFast.packedGroup 1 0x486c47880170bea004a001d235032600244b887cf00ea231a000c003007e000400885f9246a064c2fa80090bf6003c4b887cf019a07e414c838f0582) (ReplayFast.packedGroup 0 0x1c04d80e1007e17e4000921b00060ebc1d381f50175000e00080030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39724 : (runProg 6 (evenMask 217) (s39724,get4 s39724 0) p39724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 10] [15] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h50 h51 h53 h57 h73 h74 h98 h114
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u34 (R u2 (R u1 Z39 1) 2) 34)
  have u6 := (R u34 (R u2 (R u1 Z42 1) 2) 34)
  have u10 := (R u34 (R u2 (R u1 Z44 1) 2) 34)
  have u18 := (R u34 (R u2 (R u1 Z45 1) 2) 34)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s39724 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4773,Z7383,(R u65 Z24 65)⟩,⟨Z1160,Z5765,Z1160,Z1160⟩,⟨(R Z1867 u98 98),Z6592,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2645,(R Z7027 u6 6),Z2645,Z2645⟩⟩,⟨⟨Z342,Z5308,Z7484,Z342⟩,⟨Z1314,Z5862,Z1314,Z1314⟩,⟨Z2025,(R (R (R Z6753 u4 4) u10 10) u74 74),Z2025,Z2025⟩,⟨Z2946,Z7107,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5473,Z7570,(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1452 96),Z6148,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2224,(R Z6863 u4 4),Z2224,Z2224⟩,⟨(R Z3155 u117 117),(R (R Z7197 u10 10) u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5653,Z7673,(R (R Z985 u81 81) u115 115)⟩,⟨(R u32 Z1580 32),(R Z6359 u18 18),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),(R (R Z6947 u6 6) u18 18),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3460,(R (R Z7279 u10 10) u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z177,Z5056,(R Z7407 u18 18),Z177⟩,⟨Z1187,Z5786,Z1187,Z1187⟩,⟨(R (R Z1922 u97 97) u117 117),Z6640,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R Z2679 u115 115),(R (R Z7050 u10 10) u74 74),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z383,Z5365,(R Z7503 u18 18),Z383⟩,⟨Z1369,(R (R (R Z5963 u4 4) u10 10) u74 74),Z1369,Z1369⟩,⟨(R u112 Z2067 112),(R Z6780 u4 4),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2995 u121 121),Z7137,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z5526,Z7598,(R (R Z697 u6 6) u10 10)⟩,⟨Z1497,(R (R Z6188 u10 10) u74 74),Z1497,Z1497⟩,⟨Z2241,(R Z6893 u6 6),Z2241,Z2241⟩,⟨Z3210,(R (R (R Z7214 u10 10) u18 18) u74 74),Z3210,Z3210⟩⟩,⟨⟨Z1027,Z5692,Z7711,Z1027⟩,⟨(R u96 Z1645 96),(R Z6392 u18 18),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2388 112),(R Z6965 u6 6),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3595,Z7304,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5211,Z7428,(R u65 Z233 65)⟩,⟨(R u32 Z1209 32),Z5815,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1975 u98 98),Z6696,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2787,Z7070,Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5391,(R Z7520 u18 18),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1395,(R (R (R Z6034 u6 6) u10 10) u74 74),Z1395,Z1395⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6801 u4 4) u18 18),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R Z3050 u115 115),Z7155,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z761,Z5560,Z7615,Z761⟩,⟨Z1514,Z6260,Z1514,Z1514⟩,⟨Z2300,(R (R (R Z6911 u6 6) u10 10) u74 74),Z2300,Z2300⟩,⟨Z3255,(R (R Z7232 u10 10) u74 74),Z3255,Z3255⟩⟩,⟨⟨Z1070,Z5713,Z7779,Z1070⟩,⟨(R u34 (R u2 Z1727 2) 34),Z6436,(R u34 (R u2 Z1727 2) 34),(R u34 (R u2 Z1727 2) 34)⟩,⟨(R u112 Z2432 112),(R Z6984 u6 6),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3741,Z7321,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5263,Z7458,(R Z298 u66 66)⟩,⟨(R u96 Z1245 96),Z5841,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1996,(R Z6732 u4 4),Z1996,Z1996⟩,⟨Z2841,(R Z7088 u18 18),Z2841,Z2841⟩⟩,⟨⟨(R Z590 u4 4),Z5412,(R Z7546 u18 18),(R Z590 u4 4)⟩,⟨Z1411,(R Z6092 u6 6),Z1411,Z1411⟩,⟨Z2189,(R Z6820 u4 4),Z2189,Z2189⟩,⟨Z3103,(R (R Z7179 u10 10) u74 74),Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5581,Z7654,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1548 96),Z6316,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2332,(R Z6928 u6 6),Z2332,Z2332⟩,⟨Z3335,(R (R Z7258 u10 10) u74 74),Z3335,Z3335⟩⟩,⟨⟨Z1128,Z5741,Z7808,Z1128⟩,⟨(R (R Z1814 u97 97) u115 115),Z6504,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2479 112),(R Z7009 u6 6),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3860,Z7344,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4848,Z7390,(R u65 Z117 65)⟩,⟨Z1164,Z5770,Z1164,Z1164⟩,⟨Z1871,Z6608,Z1871,Z1871⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7037 u10 10) u74 74),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z346,Z5330,(R Z7489 u18 18),Z346⟩,⟨Z1337,Z5866,Z1337,Z1337⟩,⟨(R u48 Z2035 48),(R (R (R Z6758 u4 4) u10 10) u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2965,Z7112,Z2965,Z2965⟩⟩,⟨⟨Z654,Z5490,Z7575,Z654⟩,⟨Z1463,Z6164,Z1463,Z1463⟩,⟨Z2228,(R Z6873 u4 4),Z2228,Z2228⟩,⟨Z3163,(R (R Z7201 u10 10) u74 74),Z3163,Z3163⟩⟩,⟨⟨Z996,Z5660,Z7680,Z996⟩,⟨(R u96 Z1600 96),(R Z6367 u18 18),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),(R (R Z6952 u6 6) u18 18),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3467,(R (R Z7287 u10 10) u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z187,Z5137,Z7411,Z187⟩,⟨Z1191,Z5794,Z1191,Z1191⟩,⟨(R u34 Z1930 34),Z6652,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2750,(R Z7054 u18 18),Z2750,Z2750⟩⟩,⟨⟨Z395,Z5371,(R Z7507 u18 18),Z395⟩,⟨Z1374,(R (R Z5976 u4 4) u18 18),Z1374,Z1374⟩,⟨(R u112 Z2074 112),(R Z6786 u4 4),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3009,Z7141,Z3009,Z3009⟩⟩,⟨⟨(R Z718 u74 74),Z5537,Z7602,(R Z718 u74 74)⟩,⟨Z1501,(R (R Z6208 u10 10) u74 74),Z1501,Z1501⟩,⟨(R u48 Z2261 48),(R Z6898 u6 6),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3225,(R (R Z7219 u10 10) u74 74),Z3225,Z3225⟩⟩,⟨⟨Z1036,Z5696,Z7726,Z1036⟩,⟨(R u96 Z1649 96),(R Z6400 u18 18),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2403 48),(R Z6969 u6 6),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3617,(R Z7308 u18 18),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z244,Z5227,Z7435,Z244⟩,⟨(R u32 Z1216 32),Z5825,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1980,Z6712,Z1980,Z1980⟩,⟨Z2807,Z7075,Z2807,Z2807⟩⟩,⟨⟨Z556,Z5395,(R Z7533 u18 18),Z556⟩,⟨Z1399,(R (R Z6045 u6 6) u18 18),Z1399,Z1399⟩,⟨(R u34 Z2141 34),(R (R Z6805 u4 4) u18 18),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3060,Z7159,Z3060,Z3060⟩⟩,⟨⟨Z771,Z5564,Z7620,Z771⟩,⟨Z1518,Z6276,Z1518,Z1518⟩,⟨Z2312,(R (R (R Z6915 u6 6) u10 10) u74 74),Z2312,Z2312⟩,⟨Z3262,(R (R Z7236 u10 10) u74 74),Z3262,Z3262⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5721,Z7790,(R (R Z1090 u81 81) u117 117)⟩,⟨Z1770,Z6450,Z1770,Z1770⟩,⟨(R u112 Z2436 112),(R Z6988 u6 6),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3762,Z7328,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z309,Z5269,Z7469,Z309⟩,⟨Z1255,Z5848,Z1255,Z1255⟩,⟨Z2009,(R Z6737 u4 4),Z2009,Z2009⟩,⟨Z2864,(R Z7092 u18 18),Z2864,Z2864⟩⟩,⟨⟨(R Z612 u74 74),Z5416,(R Z7550 u18 18),(R Z612 u74 74)⟩,⟨(R u32 Z1418 32),Z6112,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2198,(R Z6828 u4 4),Z2198,Z2198⟩,⟨Z3109,(R (R Z7183 u10 10) u74 74),Z3109,Z3109⟩⟩,⟨⟨(R u114 Z927 114),Z5586,Z7658,(R u114 Z927 114)⟩,⟨(R u96 Z1558 96),Z6328,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2337,(R (R Z6932 u6 6) u18 18),Z2337,Z2337⟩,⟨Z3393,(R (R Z7264 u10 10) u74 74),Z3393,Z3393⟩⟩,⟨⟨Z1134,Z5745,Z7816,Z1134⟩,⟨(R u34 Z1819 34),Z6512,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u112 Z2483 112),(R Z7014 u6 6),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3873,Z7349,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4882,(R Z7398 u18 18),(R u65 Z127 65)⟩,⟨Z1175,Z5776,Z1175,Z1175⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6624,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u114 Z2665 114),(R (R Z7041 u10 10) u74 74),(R u114 Z2665 114),(R u114 Z2665 114)⟩⟩,⟨⟨Z350,Z5337,(R Z7494 u18 18),Z350⟩,⟨(R Z1354 u74 74),Z5870,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u48 Z2044 48),(R (R (R Z6762 u4 4) u10 10) u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7120,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z664,Z5505,Z7580,Z664⟩,⟨Z1477,(R (R Z6172 u10 10) u74 74),Z1477,Z1477⟩,⟨Z2232,(R (R (R Z6884 u6 6) u10 10) u74 74),Z2232,Z2232⟩,⟨Z3181,(R (R (R Z7206 u10 10) u18 18) u74 74),Z3181,Z3181⟩⟩,⟨⟨Z1017,Z5669,Z7698,Z1017⟩,⟨(R u96 Z1604 96),(R Z6373 u18 18),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),(R (R Z6956 u6 6) u18 18),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3528,(R (R Z7292 u10 10) u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5164,Z7416,(R Z191 u66 66)⟩,⟨Z1195,Z5803,Z1195,Z1195⟩,⟨Z1954,Z6668,Z1954,Z1954⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7060,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z404,Z5376,(R Z7511 u18 18),Z404⟩,⟨Z1380,(R Z6000 u4 4),Z1380,Z1380⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6792 u4 4),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7145,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z724,Z5543,Z7606,Z724⟩,⟨Z1505,(R (R Z6224 u10 10) u74 74),Z1505,Z1505⟩,⟨(R u112 Z2275 112),(R (R (R Z6902 u6 6) u10 10) u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3235,(R (R Z7223 u10 10) u74 74),Z3235,Z3235⟩⟩,⟨⟨Z1040,Z5702,Z7769,Z1040⟩,⟨(R u96 Z1653 96),Z6408,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),(R Z6974 u6 6),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3660,(R Z7313 u18 18),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z283,Z5247,Z7441,Z283⟩,⟨(R u96 Z1229 96),Z5829,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1988,(R (R (R Z6717 u4 4) u6 6) u18 18),Z1988,Z1988⟩,⟨Z2823,Z7079,Z2823,Z2823⟩⟩,⟨⟨(R Z560 u73 73),Z5401,(R Z7537 u18 18),(R Z560 u73 73)⟩,⟨Z1403,(R Z6056 u6 6),Z1403,Z1403⟩,⟨(R Z2159 u10 10),(R Z6810 u4 4),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3078,Z7167,Z3078,Z3078⟩⟩,⟨⟨Z775,Z5571,Z7628,Z775⟩,⟨(R u32 Z1530 32),Z6292,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2316,(R Z6919 u6 6),Z2316,Z2316⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7241 u10 10) u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1095,Z5727,Z7797,Z1095⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6468,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2465 48),(R Z7001 u6 6),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3827,Z7332,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5290,Z7473,(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1281,Z5853,Z1281,Z1281⟩,⟨Z2015,(R Z6744 u4 4),Z2015,Z2015⟩,⟨Z2869,Z7098,Z2869,Z2869⟩⟩,⟨⟨(R Z617 u74 74),Z5453,(R Z7560 u18 18),(R Z617 u74 74)⟩,⟨(R u32 Z1431 32),Z6117,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2205,(R Z6837 u4 4),Z2205,Z2205⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z7188 u10 10) u18 18) u74 74),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5621,Z7663,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1570,Z6340,Z1570,Z1570⟩,⟨Z2341,(R Z6937 u6 6),Z2341,Z2341⟩,⟨Z3433,(R (R Z7269 u10 10) u74 74),Z3433,Z3433⟩⟩,⟨⟨Z1142,Z5749,Z7827,Z1142⟩,⟨(R Z1843 u4 4),Z6528,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u114 (R u113 Z2549 113) 114),(R Z7019 u6 6),(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,⟨Z3878,Z7366,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨Z139,Z4978,(R Z7403 u18 18),Z139⟩,⟨Z1181,Z5781,Z1181,Z1181⟩,⟨Z1912,Z6632,Z1912,Z1912⟩,⟨(R u114 Z2669 114),(R (R Z7046 u10 10) u74 74),(R u114 Z2669 114),(R u114 Z2669 114)⟩⟩,⟨⟨(R Z377 u6 6),Z5359,(R Z7498 u18 18),(R Z377 u6 6)⟩,⟨Z1360,Z5942,Z1360,Z1360⟩,⟨(R u112 Z2058 112),(R Z6768 u4 4),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u114 Z2989 114),Z7124,(R u114 Z2989 114),(R u114 Z2989 114)⟩⟩,⟨⟨(R Z669 u73 73),Z5518,Z7585,(R Z669 u73 73)⟩,⟨Z1485,(R (R Z6182 u10 10) u74 74),Z1485,Z1485⟩,⟨Z2237,(R Z6888 u6 6),Z2237,Z2237⟩,⟨Z3205,(R (R (R Z7210 u10 10) u18 18) u74 74),Z3205,Z3205⟩⟩,⟨⟨Z1022,Z5681,Z7706,Z1022⟩,⟨(R u96 Z1608 96),(R Z6379 u18 18),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),(R Z6960 u6 6),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3566,Z7296,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5189,Z7420,(R u65 Z226 65)⟩,⟨Z1199,Z5811,Z1199,Z1199⟩,⟨(R Z1971 u98 98),Z6684,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u114 Z2778 114),Z7066,(R u114 Z2778 114),(R u114 Z2778 114)⟩⟩,⟨⟨Z519,Z5386,(R Z7516 u18 18),Z519⟩,⟨Z1388,(R Z6020 u4 4),Z1388,Z1388⟩,⟨Z2110,(R (R Z6797 u4 4) u18 18),Z2110,Z2110⟩,⟨(R (R Z3046 u115 115) u121 121),Z7151,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z743,Z5550,Z7611,Z743⟩,⟨Z1510,Z6243,Z1510,Z1510⟩,⟨(R u112 Z2285 112),(R (R (R Z6906 u6 6) u10 10) u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3250,(R (R Z7227 u10 10) u74 74),Z3250,Z3250⟩⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5707,Z7774,(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1657 96),Z6420,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2428 112),(R Z6979 u6 6),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3708,(R Z7317 u18 18),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z293,Z5255,Z7454,Z293⟩,⟨(R u96 Z1238 96),Z5833,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1992,(R (R Z6722 u4 4) u6 6),Z1992,Z1992⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7083 u18 18),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R Z564 u73 73),Z5408,(R Z7542 u18 18),(R Z564 u73 73)⟩,⟨Z1407,(R Z6080 u6 6),Z1407,Z1407⟩,⟨(R Z2185 u74 74),(R Z6814 u4 4),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3087,(R (R (R Z7174 u10 10) u18 18) u74 74),Z3087,Z3087⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5576,Z7641,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1534 32),Z6297,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2327,(R Z6924 u6 6),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7245 u10 10) u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1122,Z5731,Z7803,Z1122⟩,⟨Z1800,Z6484,Z1800,Z1800⟩,⟨(R u112 Z2474 112),(R Z7005 u6 6),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3831,Z7338,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z332,Z5301,Z7478,Z332⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5857,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2020,(R (R (R Z6749 u4 4) u10 10) u74 74),Z2020,Z2020⟩,⟨Z2887,Z7103,Z2887,Z2887⟩⟩,⟨⟨Z628,Z5462,(R Z7564 u18 18),Z628⟩,⟨(R u96 Z1445 96),Z6128,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,(R Z6851 u4 4),Z2217,Z2217⟩,⟨Z3141,(R (R Z7193 u10 10) u74 74),Z3141,Z3141⟩⟩,⟨⟨Z968,Z5634,Z7668,Z968⟩,⟨(R u32 Z1576 32),(R Z6351 u18 18),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2345,(R Z6942 u6 6),Z2345,Z2345⟩,⟨Z3451,(R (R Z7273 u10 10) u74 74),Z3451,Z3451⟩⟩,⟨⟨Z1148,Z5759,Z7836,Z1148⟩,⟨Z1853,Z6580,Z1853,Z1853⟩,⟨(R u114 (R u113 Z2555 113) 114),(R Z7023 u6 6),(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,⟨Z3883,Z7374,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z4778,Z7384,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z1161,Z5766,Z1161,Z1161⟩,⟨(R Z1868 u98 98),Z6596,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2646,(R Z7032 u6 6),Z2646,Z2646⟩⟩,⟨⟨Z343,Z5309,Z7486,Z343⟩,⟨(R (R Z1328 u10 10) u18 18),Z5863,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨Z2027,(R (R (R Z6755 u4 4) u10 10) u74 74),Z2027,Z2027⟩,⟨Z2958,Z7109,Z2958,Z2958⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5477,Z7571,(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1456 96),Z6152,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2225,(R Z6865 u4 4),Z2225,Z2225⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7198 u10 10) u74 74),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5657,Z7674,(R (R Z986 u81 81) u115 115)⟩,⟨(R u32 Z1581 32),(R Z6360 u18 18),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),(R (R Z6948 u6 6) u18 18),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3462,(R (R Z7281 u10 10) u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z184,Z5072,(R Z7408 u18 18),Z184⟩,⟨Z1188,Z5787,Z1188,Z1188⟩,⟨(R (R Z1923 u97 97) u117 117),Z6641,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2734,(R (R Z7051 u10 10) u74 74),Z2734,Z2734⟩⟩,⟨⟨Z385,Z5368,(R Z7504 u18 18),Z385⟩,⟨Z1370,(R (R (R Z5964 u4 4) u10 10) u74 74),Z1370,Z1370⟩,⟨(R u112 Z2070 112),(R Z6781 u4 4),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2999,Z7138,Z2999,Z2999⟩⟩,⟨⟨Z705,Z5529,Z7599,Z705⟩,⟨Z1498,(R (R Z6192 u10 10) u74 74),Z1498,Z1498⟩,⟨(R u48 Z2247 48),(R Z6894 u6 6),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3211,(R (R Z7215 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z1029,Z5693,Z7717,Z1029⟩,⟨(R u96 Z1646 96),(R Z6395 u18 18),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2389 112),(R Z6966 u6 6),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3614,Z7305,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5218,Z7429,(R u65 Z237 65)⟩,⟨(R u32 Z1210 32),Z5816,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1976 u98 98),Z6700,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2795,Z7071,Z2795,Z2795⟩⟩,⟨⟨Z545,Z5392,(R Z7521 u18 18),Z545⟩,⟨Z1396,(R (R (R Z6036 u6 6) u10 10) u74 74),Z1396,Z1396⟩,⟨Z2136,(R (R Z6802 u4 4) u18 18),Z2136,Z2136⟩,⟨(R (R Z3051 u115 115) u121 121),Z7156,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z763,Z5561,Z7617,Z763⟩,⟨Z1515,Z6264,Z1515,Z1515⟩,⟨Z2304,(R (R (R Z6912 u6 6) u10 10) u74 74),Z2304,Z2304⟩,⟨Z3259,(R (R Z7233 u10 10) u74 74),Z3259,Z3259⟩⟩,⟨⟨Z1071,Z5714,Z7783,Z1071⟩,⟨(R u34 (R u2 Z1730 2) 34),Z6440,(R u34 (R u2 Z1730 2) 34),(R u34 (R u2 Z1730 2) 34)⟩,⟨(R u112 Z2433 112),(R Z6985 u6 6),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3759,Z7323,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5264,Z7459,(R Z299 u66 66)⟩,⟨(R u96 Z1247 96),Z5845,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2002,(R (R Z6734 u4 4) u18 18),Z2002,Z2002⟩,⟨Z2852,(R Z7089 u18 18),Z2852,Z2852⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z5413,(R Z7547 u18 18),(R (R Z591 u4 4) u10 10)⟩,⟨Z1412,(R Z6100 u6 6),Z1412,Z1412⟩,⟨Z2191,(R Z6821 u4 4),Z2191,Z2191⟩,⟨Z3104,(R (R Z7180 u10 10) u74 74),Z3104,Z3104⟩⟩,⟨⟨Z920,Z5582,Z7655,Z920⟩,⟨(R u96 Z1549 96),Z6320,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2333,(R Z6929 u6 6),Z2333,Z2333⟩,⟨Z3337,(R (R Z7261 u10 10) u74 74),Z3337,Z3337⟩⟩,⟨⟨Z1129,Z5742,Z7812,Z1129⟩,⟨(R (R Z1815 u97 97) u115 115),Z6505,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u112 Z2480 112),(R Z7010 u6 6),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3861,Z7345,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4853,Z7392,(R u65 Z118 65)⟩,⟨Z1167,Z5771,Z1167,Z1167⟩,⟨Z1873,Z6612,Z1873,Z1873⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7038 u10 10) u74 74),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z347,Z5332,(R Z7490 u18 18),Z347⟩,⟨Z1338,Z5867,Z1338,Z1338⟩,⟨(R u48 Z2038 48),(R (R (R Z6759 u4 4) u10 10) u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7113,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z658,Z5497,Z7576,Z658⟩,⟨Z1466,Z6168,Z1466,Z1466⟩,⟨Z2229,(R Z6878 u4 4),Z2229,Z2229⟩,⟨Z3164,(R (R (R Z7202 u10 10) u18 18) u74 74),Z3164,Z3164⟩⟩,⟨⟨(R Z1014 u4 4),Z5661,Z7681,(R Z1014 u4 4)⟩,⟨(R u96 Z1601 96),(R Z6368 u18 18),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),(R (R Z6953 u6 6) u18 18),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3510,(R (R Z7288 u10 10) u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5143,Z7412,(R Z188 u66 66)⟩,⟨Z1192,Z5798,Z1192,Z1192⟩,⟨(R u34 Z1936 34),Z6656,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2754,Z7055,Z2754,Z2754⟩⟩,⟨⟨Z398,Z5372,(R Z7508 u18 18),Z398⟩,⟨Z1375,(R Z5980 u4 4),Z1375,Z1375⟩,⟨(R u112 Z2076 112),(R Z6787 u4 4),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3018,Z7142,Z3018,Z3018⟩⟩,⟨⟨(R Z720 u74 74),Z5538,Z7603,(R Z720 u74 74)⟩,⟨Z1502,(R (R Z6212 u10 10) u74 74),Z1502,Z1502⟩,⟨(R u112 Z2269 112),(R Z6899 u6 6),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3226,(R (R Z7220 u10 10) u74 74),Z3226,Z3226⟩⟩,⟨⟨Z1037,Z5697,Z7727,Z1037⟩,⟨(R u96 Z1650 96),Z6402,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2404 48),(R Z6970 u6 6),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3618,(R Z7309 u18 18),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z276,Z5231,Z7437,Z276⟩,⟨(R u32 Z1218 32),Z5826,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1981,(R (R Z6713 u4 4) u6 6),Z1981,Z1981⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7076,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z557,Z5396,(R Z7534 u18 18),Z557⟩,⟨Z1400,(R (R Z6046 u6 6) u18 18),Z1400,Z1400⟩,⟨Z2142,(R Z6806 u4 4),Z2142,Z2142⟩,⟨Z3061,Z7160,Z3061,Z3061⟩⟩,⟨⟨Z772,Z5565,Z7621,Z772⟩,⟨(R u32 Z1520 32),Z6280,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2313,(R (R (R Z6916 u6 6) u10 10) u74 74),Z2313,Z2313⟩,⟨Z3264,(R (R Z7237 u10 10) u74 74),Z3264,Z3264⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5723,Z7791,(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6452,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2437 112),(R Z6989 u6 6),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3763,Z7329,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z310,Z5284,Z7470,Z310⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5849,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2010,(R Z6739 u4 4),Z2010,Z2010⟩,⟨Z2865,(R Z7093 u18 18),Z2865,Z2865⟩⟩,⟨⟨(R Z613 u74 74),Z5417,(R Z7551 u18 18),(R Z613 u74 74)⟩,⟨(R u32 Z1420 32),(R Z6113 u18 18),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2201,(R Z6830 u4 4),Z2201,Z2201⟩,⟨Z3115,(R (R Z7185 u10 10) u74 74),Z3115,Z3115⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5597,Z7659,(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1559 96),Z6332,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2338,(R Z6933 u6 6),Z2338,Z2338⟩,⟨Z3394,(R (R Z7265 u10 10) u74 74),Z3394,Z3394⟩⟩,⟨⟨Z1138,Z5746,Z7819,Z1138⟩,⟨(R u34 Z1820 34),Z6516,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u112 Z2484 112),(R Z7016 u6 6),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3874,Z7351,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4900,(R Z7399 u18 18),(R u65 Z128 65)⟩,⟨Z1177,Z5778,Z1177,Z1177⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6628,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u114 Z2666 114),(R (R Z7042 u10 10) u74 74),(R u114 Z2666 114),(R u114 Z2666 114)⟩⟩,⟨⟨Z351,Z5339,(R Z7495 u18 18),Z351⟩,⟨Z1355,Z5871,Z1355,Z1355⟩,⟨(R u48 Z2047 48),(R (R (R Z6763 u4 4) u10 10) u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u114 Z2983 114),Z7121,(R u114 Z2983 114),(R u114 Z2983 114)⟩⟩,⟨⟨(R Z665 u73 73),Z5508,Z7582,(R Z665 u73 73)⟩,⟨Z1481,(R (R (R Z6177 u10 10) u18 18) u74 74),Z1481,Z1481⟩,⟨Z2233,(R Z6885 u6 6),Z2233,Z2233⟩,⟨Z3184,(R (R (R Z7207 u10 10) u18 18) u74 74),Z3184,Z3184⟩⟩,⟨⟨Z1018,Z5670,Z7699,Z1018⟩,⟨(R u96 Z1605 96),(R Z6375 u18 18),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),(R (R Z6957 u6 6) u18 18),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3536,(R Z7293 u18 18),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5170,Z7417,(R Z193 u66 66)⟩,⟨Z1196,Z5807,Z1196,Z1196⟩,⟨Z1958,Z6672,Z1958,Z1958⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7062,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z405,Z5377,(R Z7513 u18 18),Z405⟩,⟨Z1381,(R Z6008 u4 4),Z1381,Z1381⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z6793 u4 4) u18 18),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7146,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z735,Z5544,Z7608,Z735⟩,⟨Z1507,(R (R Z6228 u10 10) u74 74),Z1507,Z1507⟩,⟨(R u112 Z2279 112),(R (R (R (R Z6903 u6 6) u10 10) u18 18) u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3236,(R (R Z7224 u10 10) u74 74),Z3236,Z3236⟩⟩,⟨⟨Z1041,Z5703,Z7770,Z1041⟩,⟨(R u96 Z1654 96),Z6413,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),(R Z6975 u6 6),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3672,(R Z7314 u18 18),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z287,Z5248,Z7442,Z287⟩,⟨(R u96 Z1232 96),Z5830,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1989,(R (R Z6718 u4 4) u6 6),Z1989,Z1989⟩,⟨Z2833,Z7080,Z2833,Z2833⟩⟩,⟨⟨(R Z561 u73 73),Z5404,(R Z7538 u18 18),(R Z561 u73 73)⟩,⟨Z1404,(R Z6068 u6 6),Z1404,Z1404⟩,⟨Z2165,(R Z6811 u4 4),Z2165,Z2165⟩,⟨Z3080,Z7168,Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5572,Z7635,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1531 32),(R Z6293 u18 18),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2318,(R Z6920 u6 6),Z2318,Z2318⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7242 u10 10) u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1099,Z5728,Z7799,Z1099⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6472,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2471 48),(R Z7002 u6 6),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3828,Z7334,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5291,Z7474,(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5854,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2016,(R Z6746 u4 4),Z2016,Z2016⟩,⟨Z2870,Z7099,Z2870,Z2870⟩⟩,⟨⟨Z618,Z5455,(R Z7561 u18 18),Z618⟩,⟨(R u32 Z1432 32),Z6119,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2208,(R Z6838 u4 4),Z2208,Z2208⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R Z7189 u10 10) u74 74),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5622,Z7664,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1573 32),Z6344,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2342,(R Z6938 u6 6),Z2342,Z2342⟩,⟨Z3434,(R (R Z7270 u10 10) u74 74),Z3434,Z3434⟩⟩,⟨⟨Z1143,Z5750,Z7828,Z1143⟩,⟨Z1850,Z6532,Z1850,Z1850⟩,⟨(R u114 (R u113 Z2550 113) 114),(R Z7020 u6 6),(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,⟨Z3880,Z7370,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨Z173,Z5001,(R Z7404 u18 18),Z173⟩,⟨Z1184,Z5782,Z1184,Z1184⟩,⟨(R (R Z1918 u97 97) u117 117),Z6636,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u114 Z2670 114),(R (R Z7047 u10 10) u74 74),(R u114 Z2670 114),(R u114 Z2670 114)⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z5360,(R Z7499 u18 18),(R (R Z379 u4 4) u6 6)⟩,⟨Z1362,(R Z5960 u4 4),Z1362,Z1362⟩,⟨(R u112 Z2061 112),(R Z6770 u4 4),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u114 Z2990 114),Z7125,(R u114 Z2990 114),(R u114 Z2990 114)⟩⟩,⟨⟨(R Z670 u73 73),Z5520,Z7586,(R Z670 u73 73)⟩,⟨Z1486,(R (R Z6184 u10 10) u74 74),Z1486,Z1486⟩,⟨Z2238,(R Z6889 u6 6),Z2238,Z2238⟩,⟨Z3206,(R (R (R Z7211 u10 10) u18 18) u74 74),Z3206,Z3206⟩⟩,⟨⟨Z1023,Z5683,Z7708,Z1023⟩,⟨(R u32 Z1642 32),(R Z6380 u18 18),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2385 112),(R Z6962 u6 6),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3572,Z7298,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5191,Z7421,(R u65 Z227 65)⟩,⟨Z1200,Z5812,Z1200,Z1200⟩,⟨(R Z1972 u98 98),Z6688,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u114 Z2779 114),Z7067,(R u114 Z2779 114),(R u114 Z2779 114)⟩⟩,⟨⟨Z522,Z5387,(R Z7517 u18 18),Z522⟩,⟨Z1389,(R Z6024 u4 4),Z1389,Z1389⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z6798 u4 4) u18 18),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z3047 u115 115) u121 121),Z7152,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z747,Z5555,Z7612,Z747⟩,⟨Z1511,Z6244,Z1511,Z1511⟩,⟨(R u112 Z2286 112),(R (R (R Z6908 u6 6) u10 10) u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3251,(R (R Z7229 u10 10) u74 74),Z3251,Z3251⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5708,Z7775,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1658 96),Z6424,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2429 112),(R Z6980 u6 6),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3724,(R Z7318 u18 18),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5257,Z7455,(R Z294 u66 66)⟩,⟨(R u96 Z1241 96),Z5834,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1993,(R (R Z6723 u4 4) u6 6),Z1993,Z1993⟩,⟨(R Z2838 u115 115),(R Z7084 u18 18),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z565,Z5409,(R Z7543 u18 18),Z565⟩,⟨Z1408,(R Z6084 u6 6),Z1408,Z1408⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z6815 u4 4),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3099,(R (R Z7175 u10 10) u74 74),Z3099,Z3099⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5577,Z7642,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1535 32),Z6300,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2328,(R Z6925 u6 6),Z2328,Z2328⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7246 u10 10) u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1124,Z5732,Z7804,Z1124⟩,⟨Z1809,Z6488,Z1809,Z1809⟩,⟨(R u112 Z2475 112),(R Z7006 u6 6),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3832,Z7339,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z333,Z5303,Z7479,Z333⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5859,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2021,(R (R (R (R Z6750 u4 4) u10 10) u18 18) u74 74),Z2021,Z2021⟩,⟨Z2890,Z7104,Z2890,Z2890⟩⟩,⟨⟨Z634,Z5463,(R Z7565 u18 18),Z634⟩,⟨(R u96 Z1446 96),Z6136,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2218,(R Z6853 u4 4),Z2218,Z2218⟩,⟨Z3147,(R (R Z7194 u10 10) u74 74),Z3147,Z3147⟩⟩,⟨⟨Z970,Z5647,Z7669,Z970⟩,⟨(R u32 Z1577 32),(R Z6352 u18 18),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2346,(R Z6943 u6 6),Z2346,Z2346⟩,⟨Z3452,(R (R Z7274 u10 10) u74 74),Z3452,Z3452⟩⟩,⟨⟨Z1149,Z5760,Z1149,Z1149⟩,⟨Z1854,Z6584,Z1854,Z1854⟩,⟨(R u114 (R u113 Z2557 113) 114),(R Z7024 u6 6),(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,⟨Z3884,Z7375,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z4822,Z7385,(R u65 Z115 65)⟩,⟨Z1162,Z5767,Z1162,Z1162⟩,⟨Z1869,Z6600,Z1869,Z1869⟩,⟨Z2647,(R Z7034 u6 6),Z2647,Z2647⟩⟩,⟨⟨Z344,Z5311,Z7487,Z344⟩,⟨(R (R Z1333 u10 10) u18 18),Z5864,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨Z2028,(R (R (R Z6756 u4 4) u10 10) u74 74),Z2028,Z2028⟩,⟨Z2959,Z7110,Z2959,Z2959⟩⟩,⟨⟨Z652,Z5478,Z7572,Z652⟩,⟨(R u96 Z1457 96),Z6156,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2226,(R Z6866 u4 4),Z2226,Z2226⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7199 u10 10) u74 74),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5658,Z7676,(R (R Z988 u81 81) u115 115)⟩,⟨(R u32 Z1582 32),(R Z6365 u18 18),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),(R (R Z6950 u6 6) u18 18),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3464,(R (R Z7284 u10 10) u74 74),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z185,Z5079,(R Z7409 u18 18),Z185⟩,⟨Z1189,Z5788,Z1189,Z1189⟩,⟨Z1924,Z6644,Z1924,Z1924⟩,⟨Z2748,(R (R Z7052 u10 10) u74 74),Z2748,Z2748⟩⟩,⟨⟨Z391,Z5369,(R Z7505 u18 18),Z391⟩,⟨Z1371,(R (R Z5973 u4 4) u18 18),Z1371,Z1371⟩,⟨(R u112 Z2071 112),(R Z6782 u4 4),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3005,Z7139,Z3005,Z3005⟩⟩,⟨⟨Z706,Z5534,Z7600,Z706⟩,⟨Z1499,(R (R Z6200 u10 10) u74 74),Z1499,Z1499⟩,⟨(R u48 Z2254 48),(R Z6895 u6 6),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3222,(R (R Z7216 u10 10) u74 74),Z3222,Z3222⟩⟩,⟨⟨Z1031,Z5694,Z7718,Z1031⟩,⟨(R u96 Z1647 96),(R Z6396 u18 18),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2399,(R Z6967 u6 6),Z2399,Z2399⟩,⟨Z3615,Z7306,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5221,Z7431,(R u65 Z238 65)⟩,⟨(R u32 Z1212 32),Z5823,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1977,Z6704,Z1977,Z1977⟩,⟨Z2796,Z7073,Z2796,Z2796⟩⟩,⟨⟨Z548,Z5393,(R Z7531 u18 18),Z548⟩,⟨Z1397,(R Z6040 u6 6),Z1397,Z1397⟩,⟨(R u34 Z2138 34),(R (R Z6803 u4 4) u18 18),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3052,Z7157,Z3052,Z3052⟩⟩,⟨⟨Z764,Z5562,Z7618,Z764⟩,⟨Z1516,Z6268,Z1516,Z1516⟩,⟨Z2305,(R (R (R Z6913 u6 6) u10 10) u74 74),Z2305,Z2305⟩,⟨Z3260,(R (R Z7234 u10 10) u74 74),Z3260,Z3260⟩⟩,⟨⟨Z1076,Z5715,Z7784,Z1076⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),Z6444,(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2434 112),(R Z6986 u6 6),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3760,Z7324,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z300,Z5266,Z7464,Z300⟩,⟨Z1250,Z5846,Z1250,Z1250⟩,⟨Z2004,(R Z6735 u4 4),Z2004,Z2004⟩,⟨Z2853,(R Z7090 u18 18),Z2853,Z2853⟩⟩,⟨⟨Z599,Z5414,(R Z7548 u18 18),Z599⟩,⟨Z1413,(R (R Z6102 u10 10) u74 74),Z1413,Z1413⟩,⟨Z2192,(R Z6823 u4 4),Z2192,Z2192⟩,⟨Z3105,(R (R Z7181 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u114 Z922 114),Z5583,Z7656,(R u114 Z922 114)⟩,⟨(R u96 Z1556 96),Z6322,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2334,(R Z6930 u6 6),Z2334,Z2334⟩,⟨Z3339,(R (R Z7262 u10 10) u74 74),Z3339,Z3339⟩⟩,⟨⟨Z1131,Z5743,Z7813,Z1131⟩,⟨(R (R Z1817 u97 97) u115 115),Z6508,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u112 Z2481 112),(R Z7012 u6 6),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3862,Z7347,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4875,Z7393,(R u65 Z125 65)⟩,⟨Z1172,Z5772,Z1172,Z1172⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6616,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z7039 u10 10) u18 18) u74 74),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z348,Z5334,(R Z7492 u18 18),Z348⟩,⟨Z1340,Z5868,Z1340,Z1340⟩,⟨(R u48 Z2039 48),(R (R (R Z6760 u4 4) u10 10) u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7117,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z659,Z5501,Z7577,Z659⟩,⟨Z1471,(R (R Z6169 u10 10) u74 74),Z1471,Z1471⟩,⟨Z2230,(R Z6881 u4 4),Z2230,Z2230⟩,⟨Z3167,(R (R (R Z7203 u10 10) u18 18) u74 74),Z3167,Z3167⟩⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5666,Z7687,(R (R Z1015 u4 4) u18 18)⟩,⟨(R u96 Z1602 96),(R Z6370 u18 18),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),(R (R Z6954 u6 6) u18 18),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3514,(R (R Z7289 u10 10) u74 74),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5146,Z7414,(R Z189 u66 66)⟩,⟨Z1193,Z5800,Z1193,Z1193⟩,⟨(R Z1948 u6 6),Z6660,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7056,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z401,Z5374,(R Z7509 u18 18),Z401⟩,⟨Z1376,(R Z5984 u4 4),Z1376,Z1376⟩,⟨Z2083,(R Z6789 u4 4),Z2083,Z2083⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7143,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z721,Z5540,Z7604,Z721⟩,⟨Z1503,(R (R Z6216 u10 10) u74 74),Z1503,Z1503⟩,⟨(R u112 Z2273 112),(R Z6900 u6 6),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3229,(R (R Z7221 u10 10) u74 74),Z3229,Z3229⟩⟩,⟨⟨Z1038,Z5699,Z7728,Z1038⟩,⟨(R u96 Z1651 96),Z6404,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2405 48),(R Z6971 u6 6),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3619,(R Z7311 u18 18),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z277,Z5233,Z7439,Z277⟩,⟨(R u32 Z1219 32),Z5827,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1983,(R (R (R (R Z6714 u4 4) u6 6) u10 10) u74 74),Z1983,Z1983⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7077,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z558,Z5399,(R Z7535 u18 18),Z558⟩,⟨Z1401,(R (R Z6047 u6 6) u18 18),Z1401,Z1401⟩,⟨(R u34 Z2144 34),(R Z6807 u4 4),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3075,Z7161,Z3075,Z3075⟩⟩,⟨⟨Z773,Z5568,Z7623,Z773⟩,⟨(R u32 Z1521 32),Z6284,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,(R Z6917 u6 6),Z2314,Z2314⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7239 u10 10) u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5724,Z7792,(R (R Z1093 u81 81) u117 117)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z6460,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2460 48),(R Z6990 u6 6),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3764,Z7330,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z320,Z5288,Z7471,Z320⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5850,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2013,(R Z6741 u4 4),Z2013,Z2013⟩,⟨Z2866,(R Z7094 u18 18),Z2866,Z2866⟩⟩,⟨⟨(R Z614 u74 74),Z5427,(R Z7553 u18 18),(R Z614 u74 74)⟩,⟨(R u32 Z1424 32),(R Z6115 u18 18),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2203,(R Z6831 u4 4),Z2203,Z2203⟩,⟨Z3121,(R (R Z7186 u10 10) u74 74),Z3121,Z3121⟩⟩,⟨⟨Z936,Z5604,Z7660,Z936⟩,⟨(R u96 Z1560 96),Z6336,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2339,(R Z6934 u6 6),Z2339,Z2339⟩,⟨Z3395,(R (R Z7266 u10 10) u74 74),Z3395,Z3395⟩⟩,⟨⟨Z1139,Z5747,Z7823,Z1139⟩,⟨(R u34 Z1821 34),Z6520,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u112 Z2485 112),(R Z7017 u6 6),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3875,Z7352,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4903,(R Z7400 u18 18),(R u65 Z129 65)⟩,⟨Z1178,Z5779,Z1178,Z1178⟩,⟨Z1899,Z6629,Z1899,Z1899⟩,⟨(R u114 Z2667 114),(R (R Z7044 u10 10) u74 74),(R u114 Z2667 114),(R u114 Z2667 114)⟩⟩,⟨⟨Z352,Z5348,(R Z7496 u18 18),Z352⟩,⟨(R Z1356 u74 74),Z5872,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u48 Z2048 48),(R (R Z6765 u4 4) u18 18),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u114 Z2986 114),Z7122,(R u114 Z2986 114),(R u114 Z2986 114)⟩⟩,⟨⟨(R Z666 u73 73),Z5513,Z7583,(R Z666 u73 73)⟩,⟨Z1483,(R (R (R Z6178 u10 10) u18 18) u74 74),Z1483,Z1483⟩,⟨Z2235,(R Z6886 u6 6),Z2235,Z2235⟩,⟨Z3189,(R (R (R Z7208 u10 10) u18 18) u74 74),Z3189,Z3189⟩⟩,⟨⟨Z1019,Z5671,Z7701,Z1019⟩,⟨(R u96 Z1606 96),(R Z6376 u18 18),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),(R (R Z6958 u6 6) u18 18),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3540,Z7294,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5172,Z7418,(R u65 Z221 65)⟩,⟨Z1197,Z5809,Z1197,Z1197⟩,⟨Z1959,Z6676,Z1959,Z1959⟩,⟨(R u114 Z2771 114),Z7063,(R u114 Z2771 114),(R u114 Z2771 114)⟩⟩,⟨⟨Z512,Z5380,(R Z7514 u18 18),Z512⟩,⟨Z1383,(R Z6012 u4 4),Z1383,Z1383⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z6794 u4 4) u18 18),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3035,Z7149,Z3035,Z3035⟩⟩,⟨⟨Z739,Z5547,Z7609,Z739⟩,⟨Z1508,(R (R Z6232 u10 10) u74 74),Z1508,Z1508⟩,⟨(R u112 Z2280 112),(R (R (R Z6904 u6 6) u10 10) u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3248,(R (R Z7225 u10 10) u74 74),Z3248,Z3248⟩⟩,⟨⟨Z1042,Z5704,Z7772,Z1042⟩,⟨(R u96 Z1655 96),Z6415,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),(R Z6976 u6 6),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3686,(R Z7315 u18 18),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z288,Z5249,Z7443,Z288⟩,⟨(R u96 Z1235 96),Z5831,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1990,(R (R Z6719 u4 4) u6 6),Z1990,Z1990⟩,⟨(R (R Z2834 u115 115) u117 117),Z7081,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R Z562 u73 73),Z5405,(R Z7539 u18 18),(R Z562 u73 73)⟩,⟨Z1405,(R Z6072 u6 6),Z1405,Z1405⟩,⟨Z2168,(R Z6812 u4 4),Z2168,Z2168⟩,⟨Z3082,Z7169,Z3082,Z3082⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5573,Z7638,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1532 32),(R Z6295 u18 18),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2319,(R Z6921 u6 6),Z2319,Z2319⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7243 u10 10) u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1104,Z5729,Z7800,Z1104⟩,⟨Z1796,Z6476,Z1796,Z1796⟩,⟨(R u112 Z2472 112),(R Z7003 u6 6),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3829,Z7335,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z329,Z5292,Z7475,Z329⟩,⟨(R (R Z1302 u81 81) u121 121),Z5855,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2017,(R Z6747 u4 4),Z2017,Z2017⟩,⟨Z2873,Z7100,Z2873,Z2873⟩⟩,⟨⟨Z621,Z5459,(R Z7562 u18 18),Z621⟩,⟨(R u96 Z1440 96),Z6120,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2209,(R Z6848 u4 4),Z2209,Z2209⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R Z7190 u10 10) u74 74),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5624,Z7665,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1574 32),Z6348,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2343,(R Z6939 u6 6),Z2343,Z2343⟩,⟨Z3437,(R (R Z7271 u10 10) u74 74),Z3437,Z3437⟩⟩,⟨⟨Z1145,Z5751,Z7833,Z1145⟩,⟨Z1851,Z6572,Z1851,Z1851⟩,⟨(R u114 (R u113 Z2552 113) 114),(R Z7021 u6 6),(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,⟨Z3881,Z7371,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨Z174,Z5028,(R Z7405 u18 18),Z174⟩,⟨Z1185,Z5784,Z1185,Z1185⟩,⟨(R Z1919 u97 97),Z6637,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2673,(R (R Z7048 u10 10) u74 74),Z2673,Z2673⟩⟩,⟨⟨Z380,Z5362,(R Z7500 u18 18),Z380⟩,⟨Z1363,(R (R (R Z5961 u4 4) u10 10) u74 74),Z1363,Z1363⟩,⟨(R u112 Z2064 112),(R Z6771 u4 4),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2991,Z7126,Z2991,Z2991⟩⟩,⟨⟨Z671,Z5521,Z7587,Z671⟩,⟨Z1487,(R (R Z6185 u10 10) u74 74),Z1487,Z1487⟩,⟨Z2239,(R Z6890 u6 6),Z2239,Z2239⟩,⟨Z3207,(R (R (R Z7212 u10 10) u18 18) u74 74),Z3207,Z3207⟩⟩,⟨⟨Z1024,Z5684,Z7709,Z1024⟩,⟨(R u96 Z1643 96),(R Z6384 u18 18),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2386 112),(R Z6963 u6 6),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3589,Z7301,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5192,Z7422,(R u65 Z231 65)⟩,⟨(R u32 Z1203 32),Z5813,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1973 u98 98),Z6689,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2780,(R Z7068 u18 18),Z2780,Z2780⟩⟩,⟨⟨Z531,Z5388,(R Z7518 u18 18),Z531⟩,⟨Z1390,(R Z6028 u4 4),Z1390,Z1390⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z6799 u4 4) u18 18),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R Z3048 u121 121),Z7153,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z748,Z5557,Z7613,Z748⟩,⟨Z1512,Z6248,Z1512,Z1512⟩,⟨(R u112 Z2287 112),(R (R (R Z6909 u6 6) u10 10) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3252,(R (R Z7230 u10 10) u74 74),Z3252,Z3252⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5710,Z7776,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u34 Z1723 34),Z6428,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2430 112),(R Z6981 u6 6),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3735,(R Z7319 u18 18),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5260,Z7456,(R Z295 u66 66)⟩,⟨(R u96 Z1242 96),Z5836,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1994,(R (R Z6727 u4 4) u6 6),Z1994,Z1994⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7086 u18 18),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z5410,(R Z7544 u18 18),(R (R Z586 u4 4) u10 10)⟩,⟨Z1409,(R Z6088 u6 6),Z1409,Z1409⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z6816 u4 4),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3100,(R (R Z7176 u10 10) u74 74),Z3100,Z3100⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5579,Z7652,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1546 96),Z6304,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2329,(R Z6926 u6 6),Z2329,Z2329⟩,⟨Z3331,(R (R Z7247 u10 10) u74 74),Z3331,Z3331⟩⟩,⟨⟨Z1126,Z5738,Z7805,Z1126⟩,⟨(R (R Z1812 u97 97) u115 115),Z6492,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2477 112),(R Z7007 u6 6),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3858,Z7341,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z336,Z5306,Z7482,Z336⟩,⟨Z1307,Z5860,Z1307,Z1307⟩,⟨Z2022,(R (R (R Z6751 u4 4) u10 10) u74 74),Z2022,Z2022⟩,⟨Z2891,Z7105,Z2891,Z2891⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5464,(R Z7566 u18 18),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1450 96),Z6140,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2219,(R Z6854 u4 4),Z2219,Z2219⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7195 u10 10) u74 74),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z979,Z5649,Z7670,Z979⟩,⟨(R u32 Z1578 32),(R Z6356 u18 18),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2347,(R Z6945 u6 6),Z2347,Z2347⟩,⟨Z3454,(R (R Z7276 u10 10) u74 74),Z3454,Z3454⟩⟩,⟨⟨Z1151,Z5763,Z1151,Z1151⟩,⟨(R Z1865 u98 98),Z6588,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u114 (R Z2574 u98 98) 114),(R Z7025 u6 6),(R u114 (R Z2574 u98 98) 114),(R u114 (R Z2574 u98 98) 114)⟩,⟨Z3885,Z7376,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z116 65),Z4825,Z7388,(R u65 Z116 65)⟩,⟨Z1163,Z5768,Z1163,Z1163⟩,⟨(R Z1870 u98 98),Z6604,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2648,(R Z7036 u6 6),Z2648,Z2648⟩⟩,⟨⟨Z345,Z5312,Z7488,Z345⟩,⟨Z1335,Z5865,Z1335,Z1335⟩,⟨(R u48 Z2032 48),(R (R (R Z6757 u4 4) u10 10) u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2962,Z7111,Z2962,Z2962⟩⟩,⟨⟨Z653,Z5480,Z7573,Z653⟩,⟨(R u96 Z1458 96),Z6160,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2227,(R Z6870 u4 4),Z2227,Z2227⟩,⟨Z3158,(R (R Z7200 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨Z989,Z5659,Z7679,Z989⟩,⟨(R u96 Z1599 96),(R Z6366 u18 18),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),(R (R Z6951 u6 6) u18 18),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3465,(R (R Z7286 u10 10) u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z186,Z5091,(R Z7410 u18 18),Z186⟩,⟨Z1190,Z5792,Z1190,Z1190⟩,⟨Z1927,Z6648,Z1927,Z1927⟩,⟨Z2749,Z7053,Z2749,Z2749⟩⟩,⟨⟨Z392,Z5370,(R Z7506 u18 18),Z392⟩,⟨Z1373,(R (R Z5974 u4 4) u18 18),Z1373,Z1373⟩,⟨(R u112 Z2073 112),(R Z6784 u4 4),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3006,Z7140,Z3006,Z3006⟩⟩,⟨⟨Z717,Z5536,Z7601,Z717⟩,⟨Z1500,(R (R Z6204 u10 10) u74 74),Z1500,Z1500⟩,⟨(R u48 Z2259 48),(R Z6897 u6 6),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3224,(R (R Z7218 u10 10) u74 74),Z3224,Z3224⟩⟩,⟨⟨Z1034,Z5695,Z7723,Z1034⟩,⟨(R u96 Z1648 96),(R Z6398 u18 18),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2402 48),(R Z6968 u6 6),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3616,(R Z7307 u18 18),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5224,Z7432,(R u65 Z239 65)⟩,⟨(R u32 Z1215 32),Z5824,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1978,Z6708,Z1978,Z1978⟩,⟨Z2797,Z7074,Z2797,Z2797⟩⟩,⟨⟨Z555,Z5394,(R Z7532 u18 18),Z555⟩,⟨Z1398,(R Z6044 u6 6),Z1398,Z1398⟩,⟨Z2139,(R (R Z6804 u4 4) u18 18),Z2139,Z2139⟩,⟨Z3054,Z7158,Z3054,Z3054⟩⟩,⟨⟨Z768,Z5563,Z7619,Z768⟩,⟨Z1517,Z6272,Z1517,Z1517⟩,⟨Z2306,(R (R (R Z6914 u6 6) u10 10) u74 74),Z2306,Z2306⟩,⟨Z3261,(R (R Z7235 u10 10) u74 74),Z3261,Z3261⟩⟩,⟨⟨Z1082,Z5716,Z7787,Z1082⟩,⟨Z1765,Z6448,Z1765,Z1765⟩,⟨(R u112 Z2435 112),(R Z6987 u6 6),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3761,Z7326,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z308,Z5267,Z7468,Z308⟩,⟨Z1254,Z5847,Z1254,Z1254⟩,⟨Z2006,(R Z6736 u4 4),Z2006,Z2006⟩,⟨Z2862,(R Z7091 u18 18),Z2862,Z2862⟩⟩,⟨⟨Z600,Z5415,(R Z7549 u18 18),Z600⟩,⟨(R u32 Z1414 32),Z6108,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2197,(R Z6825 u4 4),Z2197,Z2197⟩,⟨Z3108,(R (R Z7182 u10 10) u74 74),Z3108,Z3108⟩⟩,⟨⟨(R u114 Z924 114),Z5585,Z7657,(R u114 Z924 114)⟩,⟨(R u96 Z1557 96),Z6324,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2335,(R Z6931 u6 6),Z2335,Z2335⟩,⟨Z3341,(R (R Z7263 u10 10) u74 74),Z3341,Z3341⟩⟩,⟨⟨Z1133,Z5744,Z7815,Z1133⟩,⟨Z1818,Z6509,Z1818,Z1818⟩,⟨(R u112 Z2482 112),(R Z7013 u6 6),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3863,Z7348,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4880,Z7397,(R u65 Z126 65)⟩,⟨Z1173,Z5775,Z1173,Z1173⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6620,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7040 u10 10) u74 74),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z349,Z5336,(R Z7493 u18 18),Z349⟩,⟨Z1342,Z5869,Z1342,Z1342⟩,⟨(R u48 Z2041 48),(R (R (R Z6761 u4 4) u10 10) u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7119,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z660,Z5503,Z7579,Z660⟩,⟨Z1475,(R (R Z6171 u10 10) u74 74),Z1475,Z1475⟩,⟨Z2231,(R Z6882 u4 4),Z2231,Z2231⟩,⟨Z3180,(R (R (R Z7204 u10 10) u18 18) u74 74),Z3180,Z3180⟩⟩,⟨⟨Z1016,Z5668,Z7697,Z1016⟩,⟨(R u96 Z1603 96),(R Z6372 u18 18),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R (R Z6955 u6 6) u18 18),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3515,(R (R Z7291 u10 10) u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5147,Z7415,(R Z190 u66 66)⟩,⟨Z1194,Z5801,Z1194,Z1194⟩,⟨Z1953,Z6664,Z1953,Z1953⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7057,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z403,Z5375,(R Z7510 u18 18),Z403⟩,⟨Z1378,(R Z5996 u4 4),Z1378,Z1378⟩,⟨Z2084,(R Z6790 u4 4),Z2084,Z2084⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7144,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z723 u74 74),Z5541,Z7605,(R Z723 u74 74)⟩,⟨Z1504,(R (R Z6220 u10 10) u74 74),Z1504,Z1504⟩,⟨(R u112 Z2274 112),(R (R (R Z6901 u6 6) u10 10) u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3234,(R (R Z7222 u10 10) u74 74),Z3234,Z3234⟩⟩,⟨⟨Z1039,Z5700,Z7732,Z1039⟩,⟨(R u96 Z1652 96),Z6405,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),(R Z6973 u6 6),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3620,(R Z7312 u18 18),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z282,Z5234,Z7440,Z282⟩,⟨(R u32 Z1221 32),Z5828,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1984,(R (R Z6715 u4 4) u6 6),Z1984,Z1984⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7078,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z559 u73 73),Z5400,(R Z7536 u18 18),(R Z559 u73 73)⟩,⟨Z1402,(R (R Z6048 u6 6) u18 18),Z1402,Z1402⟩,⟨(R u34 Z2153 34),(R Z6809 u4 4),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3077,Z7162,Z3077,Z3077⟩⟩,⟨⟨Z774,Z5569,Z7627,Z774⟩,⟨(R u32 Z1523 32),Z6288,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2315,(R (R Z6918 u6 6) u18 18),Z2315,Z2315⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7240 u10 10) u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5726,Z7793,(R (R Z1094 u81 81) u117 117)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6464,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2462 48),(R Z6991 u6 6),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3826,Z7331,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5289,Z7472,(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5852,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2014,(R Z6742 u4 4),Z2014,Z2014⟩,⟨Z2867,Z7096,Z2867,Z2867⟩⟩,⟨⟨Z616,Z5429,(R Z7556 u18 18),Z616⟩,⟨(R u32 Z1426 32),(R Z6116 u18 18),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2204,(R Z6833 u4 4),Z2204,Z2204⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R Z7187 u10 10) u74 74),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z941,Z5614,Z7661,Z941⟩,⟨(R u96 Z1561 96),Z6337,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2340,(R Z6935 u6 6),Z2340,Z2340⟩,⟨Z3397,(R (R Z7268 u10 10) u74 74),Z3397,Z3397⟩⟩,⟨⟨Z1140,Z5748,Z7825,Z1140⟩,⟨(R u34 Z1830 34),Z6524,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u112 Z2487 112),(R Z7018 u6 6),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3877,Z7362,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4968,(R Z7402 u18 18),(R u65 Z130 65)⟩,⟨Z1180,Z5780,Z1180,Z1180⟩,⟨Z1901,Z6630,Z1901,Z1901⟩,⟨(R u114 Z2668 114),(R (R Z7045 u10 10) u74 74),(R u114 Z2668 114),(R u114 Z2668 114)⟩⟩,⟨⟨Z353,Z5353,(R Z7497 u18 18),Z353⟩,⟨(R Z1359 u74 74),Z5934,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2050 48),(R Z6767 u4 4),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u114 Z2987 114),Z7123,(R u114 Z2987 114),(R u114 Z2987 114)⟩⟩,⟨⟨(R Z667 u73 73),Z5514,Z7584,(R Z667 u73 73)⟩,⟨Z1484,(R (R (R Z6180 u10 10) u18 18) u74 74),Z1484,Z1484⟩,⟨Z2236,(R (R Z6887 u6 6) u18 18),Z2236,Z2236⟩,⟨Z3193,(R (R (R Z7209 u10 10) u18 18) u74 74),Z3193,Z3193⟩⟩,⟨⟨Z1021,Z5679,Z7705,Z1021⟩,⟨(R u96 Z1607 96),(R Z6377 u18 18),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),(R Z6959 u6 6),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3564,Z7295,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5186,Z7419,(R u65 Z225 65)⟩,⟨Z1198,Z5810,Z1198,Z1198⟩,⟨Z1960,Z6680,Z1960,Z1960⟩,⟨(R u114 Z2772 114),Z7064,(R u114 Z2772 114),(R u114 Z2772 114)⟩⟩,⟨⟨Z518,Z5381,(R Z7515 u18 18),Z518⟩,⟨Z1385,(R Z6016 u4 4),Z1385,Z1385⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z6795 u4 4) u18 18),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3044,Z7150,Z3044,Z3044⟩⟩,⟨⟨Z741,Z5548,Z7610,Z741⟩,⟨Z1509,(R Z6240 u18 18),Z1509,Z1509⟩,⟨(R u112 Z2281 112),(R (R (R Z6905 u6 6) u10 10) u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3249,(R (R Z7226 u10 10) u74 74),Z3249,Z3249⟩⟩,⟨⟨Z1044,Z5706,Z7773,Z1044⟩,⟨(R u96 Z1656 96),Z6416,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),(R Z6978 u6 6),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3688,(R Z7316 u18 18),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z289,Z5252,Z7453,Z289⟩,⟨(R u96 Z1236 96),Z5832,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1991,(R (R Z6720 u4 4) u6 6),Z1991,Z1991⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7082 u18 18),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z563,Z5407,(R Z7540 u18 18),Z563⟩,⟨Z1406,(R Z6073 u6 6),Z1406,Z1406⟩,⟨(R Z2183 u98 98),(R Z6813 u4 4),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3086,Z7172,Z3086,Z3086⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5574,Z7639,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1533 32),(R Z6296 u18 18),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,(R Z6923 u6 6),Z2326,Z2326⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7244 u10 10) u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z1121 u6 6) u18 18),Z5730,Z7801,(R (R Z1121 u6 6) u18 18)⟩,⟨Z1798,Z6480,Z1798,Z1798⟩,⟨(R u112 Z2473 112),(R Z7004 u6 6),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3830,Z7337,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z331,Z5298,Z7476,Z331⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5856,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2019,(R (R (R Z6748 u4 4) u10 10) u74 74),Z2019,Z2019⟩,⟨Z2876,Z7101,Z2876,Z2876⟩⟩,⟨⟨Z622,Z5460,(R Z7563 u18 18),Z622⟩,⟨(R u96 Z1444 96),Z6124,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2215,(R Z6849 u4 4),Z2215,Z2215⟩,⟨Z3135,(R (R Z7191 u10 10) u74 74),Z3135,Z3135⟩⟩,⟨⟨Z967,Z5628,Z7667,Z967⟩,⟨(R u32 Z1575 32),(R Z6349 u18 18),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2344,(R Z6940 u6 6),Z2344,Z2344⟩,⟨Z3439,(R (R Z7272 u10 10) u74 74),Z3439,Z3439⟩⟩,⟨⟨Z1147,Z5757,Z7835,Z1147⟩,⟨Z1852,Z6576,Z1852,Z1852⟩,⟨(R u114 (R u113 Z2553 113) 114),(R Z7022 u6 6),(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,⟨Z3882,Z7373,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨Z175,Z5053,(R Z7406 u18 18),Z175⟩,⟨Z1186,Z5785,Z1186,Z1186⟩,⟨(R (R Z1920 u97 97) u117 117),Z6639,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2674,(R (R Z7049 u10 10) u74 74),Z2674,Z2674⟩⟩,⟨⟨Z382,Z5363,(R Z7501 u18 18),Z382⟩,⟨Z1364,(R (R (R Z5962 u4 4) u10 10) u74 74),Z1364,Z1364⟩,⟨(R u112 Z2065 112),(R (R Z6779 u4 4) u18 18),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u114 Z2992 114),Z7127,(R u114 Z2992 114),(R u114 Z2992 114)⟩⟩,⟨⟨(R Z695 u6 6),Z5524,Z7597,(R Z695 u6 6)⟩,⟨Z1489,(R (R Z6186 u10 10) u74 74),Z1489,Z1489⟩,⟨Z2240,(R Z6892 u6 6),Z2240,Z2240⟩,⟨Z3208,(R (R (R Z7213 u10 10) u18 18) u74 74),Z3208,Z3208⟩⟩,⟨⟨Z1025,Z5686,Z7710,Z1025⟩,⟨(R u96 Z1644 96),(R Z6388 u18 18),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2387 112),(R Z6964 u6 6),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3591,Z7303,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5208,Z7423,(R u65 Z232 65)⟩,⟨(R u32 Z1206 32),Z5814,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1974,Z6692,Z1974,Z1974⟩,⟨(R Z2784 u117 117),Z7069,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5389,(R Z7519 u18 18),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1394,(R Z6032 u6 6),Z1394,Z1394⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6800 u4 4) u18 18),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R (R Z3049 u115 115) u121 121),Z7154,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z749,Z5559,Z7614,Z749⟩,⟨Z1513,Z6252,Z1513,Z1513⟩,⟨Z2295,(R (R (R Z6910 u6 6) u10 10) u74 74),Z2295,Z2295⟩,⟨Z3254,(R (R Z7231 u10 10) u74 74),Z3254,Z3254⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5712,Z7778,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u34 (R u2 Z1725 2) 34),Z6432,(R u34 (R u2 Z1725 2) 34),(R u34 (R u2 Z1725 2) 34)⟩,⟨(R u112 Z2431 112),(R Z6983 u6 6),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3739,Z7320,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5262,Z7457,(R Z296 u66 66)⟩,⟨(R u96 Z1244 96),Z5837,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1995,(R (R (R Z6731 u4 4) u10 10) u74 74),Z1995,Z1995⟩,⟨Z2840,(R Z7087 u18 18),Z2840,Z2840⟩⟩,⟨⟨(R Z588 u10 10),Z5411,(R Z7545 u18 18),(R Z588 u10 10)⟩,⟨Z1410,(R Z6089 u6 6),Z1410,Z1410⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6818 u4 4),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3101,(R (R Z7177 u10 10) u74 74),Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5580,Z7653,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1547 96),Z6308,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2331,(R Z6927 u6 6),Z2331,Z2331⟩,⟨Z3333,(R (R Z7257 u10 10) u74 74),Z3333,Z3333⟩⟩,⟨⟨Z1127,Z5740,Z7807,Z1127⟩,⟨(R Z1813 u97 97),Z6500,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2478 112),(R Z7008 u6 6),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3859,Z7342,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z341,Z5307,Z7483,Z341⟩,⟨Z1311,Z5861,Z1311,Z1311⟩,⟨Z2024,(R (R (R Z6752 u4 4) u10 10) u74 74),Z2024,Z2024⟩,⟨Z2892,Z7106,Z2892,Z2892⟩⟩,⟨⟨(R (R Z641 u9 9) u141 141),Z5467,Z7569,(R (R Z641 u9 9) u141 141)⟩,⟨(R u96 Z1451 96),Z6144,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2223,(R Z6855 u4 4),Z2223,Z2223⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7196 u10 10) u74 74),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5652,Z7671,(R (R Z984 u81 81) u115 115)⟩,⟨(R u32 Z1579 32),(R Z6357 u18 18),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2348,(R (R Z6946 u6 6) u18 18),Z2348,Z2348⟩,⟨Z3456,(R (R Z7277 u10 10) u74 74),Z3456,Z3456⟩⟩,⟨⟨Z1159,Z5764,Z1159,Z1159⟩,⟨(R Z1866 u98 98),Z6589,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2628,(R Z7026 u6 6),Z2628,Z2628⟩,⟨Z3886,Z7378,Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39724 ok39724)
