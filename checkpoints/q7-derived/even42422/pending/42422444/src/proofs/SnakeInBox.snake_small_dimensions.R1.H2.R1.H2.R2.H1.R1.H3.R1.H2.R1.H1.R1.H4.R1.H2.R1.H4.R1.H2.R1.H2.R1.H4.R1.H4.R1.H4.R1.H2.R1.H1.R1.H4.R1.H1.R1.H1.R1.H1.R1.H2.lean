import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s31318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837759151358033948) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 9371900838335818137628) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 1062926485793112076) (lf 1679437) (lf 1679437)) (node (lf 69827377979483) (lf 9224254827052323602458) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 24740152582149) (lf 927836092177694764) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879702701) (lf 7896107283534492270646) (lf 11879702701) (lf 11879702701)) (node (lf 12544200348022960848916) (lf 8560172033800502018062) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3375377) (lf 129753513033766) (lf 3375377) (lf 3375377))) (node (node (lf 46731190542357) (lf 927851485340483656) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416524441) (lf 7748299118475156291592) (lf 12416524441) (lf 12416524441)) (node (lf 1761439) (lf 130851816718356) (lf 1761439) (lf 1761439)) (node (lf 3162439) (lf 14093828178) (lf 3162439) (lf 3162439))) (node (node (lf 8043618171440365453450) (lf 9297942718657935556624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548465) (lf 8707754990291166740488) (lf 1548465) (lf 1548465)) (node (lf 1080994218401956012) (lf 909809593067388950) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3416479) (lf 9224317901636362715206) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 878294296917508126) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160329) (lf 9297978755151535980574) (lf 128105521160329) (lf 128105521160329)) (node (lf 129756131049612) (lf 675618012786769934) (lf 129756131049612) (lf 129756131049612)) (node (lf 2072701) (lf 7231871364596804927524) (lf 2072701) (lf 2072701))) (node (node (lf 774704907479523466) (lf 927837191689322542) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 33538661834789) (lf 9298122900026426048596) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134423) (lf 8707908115977032499214) (lf 14430134423) (lf 14430134423)) (node (lf 3490073) (lf 8781541983078813581350) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 981896879892283468) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 675614718815289352) (lf 4094124077) (lf 4094124077)) (node (lf 15638257863) (lf 9224254823753788719124) (lf 15638257863) (lf 15638257863)) (node (lf 3359055) (lf 1062957271447273522) (lf 3359055) (lf 3359055))) (node (node (lf 34636696870935) (lf 7895918115857467949080) (lf 34636696870935) (lf 34636696870935)) (node (lf 112163609419970) (lf 78074720927756) (lf 112163609419970) (lf 112163609419970)) (node (lf 9372026984762366017742) (lf 7748542320551616135190) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 756694357259911184) (lf 8781713156148537688168) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 40133852274697) (lf 981874339568369694) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739076749) (lf 9371765736944066543656) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197967) (lf 8560027918612425900046) (lf 13893197967) (lf 13893197967)) (node (lf 140204511707326) (lf 11006820388) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 113809185431691) (lf 954862087988478004) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339772796967) (lf 14093533217) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 8781325800401094754324) (lf 67626072694859) (lf 67626072694859)) (node (lf 3309861) (lf 13288128562) (lf 3309861) (lf 3309861))) (node (node (lf 963870386419851410) (lf 1080980469741125716) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12684992669) (lf 7231871349203642138632) (lf 12684992669) (lf 12684992669)) (node (lf 136904835915977) (lf 6125012669280108625942) (lf 136904835915977) (lf 136904835915977)) (node (lf 3514795) (lf 1044950569250865202) (lf 3514795) (lf 3514795))) (node (node (lf 270353) (lf 8855337958876459368472) (lf 270353) (lf 270353)) (node (lf 1035945575865442498) (lf 90169349013516) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1085498367919587504) (lf 7748371185964799000602) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1135014318145765392))) (node (node (node (lf 1006739467) (lf 927833893154439208) (lf 1006739467) (lf 1006739467)) (node (lf 855780697969049742) (lf 6862999537914772619308) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1728595) (lf 129751902421006) (lf 1728595) (lf 1728595)) (node (lf 3416479) (lf 909817292601770020) (lf 3416479) (lf 3416479))) (node (node (lf 82209907429036952849055752) (lf 981884785264377910) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655861) (lf 5534662808028219293704) (lf 3825655861) (lf 3825655861)) (node (lf 6241869909) (lf 9224110708565712601108) (lf 6241869909) (lf 6241869909)) (node (lf 3359031) (lf 111063962566726) (lf 3359031) (lf 3359031))) (node (node (lf 32437673631771) (lf 1144052854756982908) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 891787497708077064) (lf 12819325087) (lf 12819325087)) (node (lf 1126030764565946570) (lf 8560036930209727168534) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3457393) (lf 8781541999571487998020) (lf 3457393) (lf 3457393))) (node (node (lf 10846928735012546469894) (lf 8043555121041219354652) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 127556839325832) (lf 129751768203276) (lf 127556839325832) (lf 127556839325832)) (node (lf 16913465524) (lf 129752707727386) (lf 16913465524) (lf 16913465524)) (lf 963859940656201752)))) (node (node (node (node (lf 1204363) (lf 918841536836894748) (lf 1204363) (lf 1204363)) (node (lf 97318121824421) (lf 9297915704756752678942) (lf 97318121824421) (lf 97318121824421)) (node (lf 59929625469003) (lf 81373390077966) (lf 59929625469003) (lf 59929625469003)) (node (lf 69827243499579) (lf 9224263834251578359834) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 42334217805837) (lf 963877534184423468) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 7896161326730020814902) (lf 11879686313) (lf 11879686313)) (node (lf 14295916693) (lf 8781541969884674048014) (lf 14295916693) (lf 14295916693)) (node (lf 3522833) (lf 882796790993535014) (lf 3522833) (lf 3522833))) (node (node (lf 10182981059645284720644) (lf 963880284506996808) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1531963) (lf 9224038644374604775432) (lf 1531963) (lf 1531963)) (node (lf 1144034166482518174) (lf 891794094777843732) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3293511) (lf 15570223208) (lf 3293511) (lf 3293511))) (node (node (lf 85837127663781805736280084) (lf 9298086833846011674640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 7748542312855034740744) (lf 1630403) (lf 1630403)) (node (lf 69826572574799) (lf 1071939182068645910) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539325) (lf 1126008766682021958) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1006706695) (lf 810737553727979550) (lf 1006706695) (lf 1006706695)) (node (lf 8560118005452542083208) (lf 8855392005370522796062) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535523106831) (lf 8781325797102559870990) (lf 44535523106831) (lf 44535523106831)) (node (lf 14020102025498287898684) (lf 8707610890496253411364) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1171471) (lf 963877534318641198) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 9298239994716249522262) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973401685) (lf 1071934784559497230) (lf 5973401685) (lf 5973401685)) (node (lf 3375389) (lf 8781559997477323096102) (lf 3375389) (lf 3375389))) (node (node (lf 47832447049751) (lf 1144026466477916236) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 8559982879317617229832) (lf 4094074909) (lf 4094074909)) (node (lf 15503777959) (lf 891794097999233044) (lf 15503777959) (lf 15503777959)) (node (lf 3424597) (lf 909835981346619442) (lf 3424597) (lf 3424597))) (node (node (lf 10551816850933027094542) (lf 7895963151853741735960) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 47834058006599) (lf 6051198665889813790732) (lf 47834058006599) (lf 47834058006599)) (node (lf 9372026984762097385646) (lf 8560235088593331830806) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 810737552788455440) (lf 1126027458379694184) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 79791760605864921497911300) (lf 1135014319085289502) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062946280693858444) (lf 7896134297435675148328) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131405532684431) (lf 747675606824828942) (lf 131405532684431) (lf 131405532684431)) (node (lf 1056881) (lf 909817289648783396) (lf 1056881) (lf 1056881))) (node (node (lf 113810124955787) (lf 1135006073083625524) (lf 113810124955787) (lf 113810124955787)) (node (lf 65424633258023) (lf 107760058925089) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696388745191374874) (lf 693635709831168020) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3227943) (lf 15838576690) (lf 3227943) (lf 3227943))) (node (node (lf 84628054252200188107210772) (lf 1080981569252753494) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341815) (lf 747672312853348360) (lf 4228341815) (lf 4228341815)) (node (lf 132506789159081) (lf 6125057705276382412822) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309929) (lf 1126015363751493682) (lf 3309929) (lf 3309929))) (node (node (lf 29140078370853) (lf 6715326497336932417564) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 9224110704167666089996) (lf 57729259987013) (lf 57729259987013)) (node (lf 1007735) (lf 7305658335394219212826) (lf 1007735) (lf 1007735)) (lf 756694357796782104))) (node (node (node (lf 5033287691) (lf 1080956280485314600) (lf 5033287691) (lf 5033287691)) (node (lf 1071961176664227982) (lf 7822239238048180518958) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211795902611) (lf 882783596854001678) (lf 118211795902611) (lf 118211795902611)) (node (lf 3547567) (lf 8707908128071660404772) (lf 3547567) (lf 3547567))) (node (node (lf 96766755192972) (lf 1135014320695902262) (lf 96766755192972) (lf 96766755192972)) (node (lf 3825639465) (lf 639585917232857096) (lf 3825639465) (lf 3825639465)) (node (lf 6241820749) (lf 7305658332095684329492) (lf 6241820749) (lf 6241820749)) (node (lf 3375425) (lf 130855172161606) (lf 3375425) (lf 3375425))) (node (node (lf 50031738740763) (lf 7600743184681767469072) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325175) (lf 1062924286098292744) (lf 17114325175) (lf 17114325175)) (node (lf 62129722466349) (lf 10066739222) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539315) (lf 9224281871739832057924) (lf 3539315) (lf 3539315))) (node (node (lf 100617059377319) (lf 8043591149838238384156) (lf 100617059377319) (lf 100617059377319)) (node (lf 50032947060747) (lf 882782497342373900) (lf 50032947060747) (lf 50032947060747)) (node (lf 69827109511255) (lf 882790193923768346) (lf 69827109511255) (lf 69827109511255)) (lf 1134996726496591896)))) (node (node (node (node (lf 1597587) (lf 963859940924637212) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 6715398556030482104350) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344827939109294114947140) (lf 7453151216593801478158) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139105067163835) (lf 8707908122574102265882) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 112709673787531) (lf 1144008874291871788) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174686377) (lf 9298086864632337252424) (lf 16174686377) (lf 16174686377)) (node (lf 48934106488855) (lf 8707773007988211138574) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211543) (lf 1044926379994791974) (lf 3211543) (lf 3211543))) (node (node (lf 99516339658901) (lf 1135017068199903304) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001394393243) (lf 675614714251886600) (lf 138001394393243) (lf 138001394393243)) (node (lf 729169) (lf 1071938082557018132) (lf 729169) (lf 729169)) (node (lf 3162443) (lf 137454792163436) (lf 3162443) (lf 3162443))) (node (node (lf 103914386137229) (lf 6715317487938654404632) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 8781596009781667708936) (lf 46734412161093) (lf 46734412161093)) (node (lf 1648386740367253582) (lf 7748515298953851863062) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3441023) (lf 1044946172144058442) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1543626759) (lf 900827138461597726) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723173) (lf 9372026940224896368670) (lf 59927477723173) (lf 59927477723173)) (node (lf 61028197523471) (lf 84671925010446) (lf 61028197523471) (lf 61028197523471)) (node (lf 2089087) (lf 11006263332) (lf 2089087) (lf 2089087))) (node (node (lf 25840603750411) (lf 1135002774548742190) (lf 25840603750411) (lf 25840603750411)) (node (lf 12416622757) (lf 675618018088370190) (lf 12416622757) (lf 12416622757)) (node (lf 5973385289) (lf 6124994653782087483412) (lf 5973385289) (lf 5973385289)) (node (lf 3359007) (lf 9224317884044176670758) (lf 3359007) (lf 3359007))) (node (node (lf 10256777044239291965446) (lf 981897979403911246) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107741) (lf 7231862342004387381256) (lf 8389107741) (lf 8389107741)) (node (lf 66528037642281) (lf 909808496508747796) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391835) (lf 1071965570347876402) (lf 3391835) (lf 3391835))) (node (node (lf 10671579279) (lf 6715425574329711493144) (lf 10671579279) (lf 10671579279)) (node (lf 1468220762355195910) (lf 7748299120674179547148) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 62129856913457) (lf 9224416954439885979670) (lf 62129856913457) (lf 62129856913457)) (lf 918823943845543952))) (node (node (node (lf 110512261177481) (lf 878297596123529256) (lf 110512261177481) (lf 110512261177481)) (node (lf 34637770711055) (lf 9298113868637915480104) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436465225) (lf 8781397854696597929998) (lf 5436465225) (lf 5436465225)) (node (lf 3227907) (lf 1071946878650040356) (lf 3227907) (lf 3227907))) (node (node (lf 927828394321764490) (lf 900827140072210486) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 93696104730989123407855638) (lf 6051162634893771505672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569883) (lf 90169885884436) (lf 14698569883) (lf 14698569883)) (node (lf 3424553) (lf 108864805060676) (lf 3424553) (lf 3424553))) (node (node (lf 101715094462601) (lf 1144031964036055126) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309039) (lf 111059801817096) (lf 4228309039) (lf 4228309039)) (node (lf 1117020816129196200) (lf 7748371183765775745046) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3309933) (lf 1126027458379579442) (lf 3309933) (lf 3309933))) (node (node (lf 1315079681447600132) (lf 6715371533333206204444) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 99135754527527676485877768) (lf 8707610877302113878028) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1007667) (lf 747682208457998362) (lf 1007667) (lf 1007667)) (lf 819744752580083736))) (node (node (node (lf 13624254603) (lf 1144006675268616232) (lf 13624254603) (lf 13624254603)) (node (lf 3288719377) (lf 9371873826633658515502) (lf 3288719377) (lf 3288719377)) (node (lf 8043744303020015894674) (lf 1044913185855258638) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293449) (lf 1071946879187402788) (lf 3293449) (lf 3293449))) (node (node (lf 10403094675) (lf 927843788759089210) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 639585921796259848) (lf 8120639513) (lf 8120639513)) (node (lf 6241755165) (lf 9224119715764967358484) (lf 6241755165) (lf 6241755165)) (node (lf 3506497) (lf 127556905664586) (lf 3506497) (lf 3506497))) (node (node (lf 102815008792731) (lf 7895909104260166680592) (lf 102815008792731) (lf 102815008792731)) (node (lf 9371806279240076607646) (lf 7305793433487435923464) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1639371844329504812) (lf 115458787917846) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3449251) (lf 1062957272118689860) (lf 3449251) (lf 3449251))) (node (node (lf 1035927981531652258) (lf 9371765730346996776988) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1486237360156401674) (lf 1071933684510507020) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 69826975031351) (lf 1044919782925025306) (lf 69826975031351) (lf 69826975031351)) (lf 878288799225069596)))) (node (node (node (node (lf 2483101701) (lf 1080971123422527516) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 8043591150937750011934) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886871693) (lf 666610818095415310) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144052860663447770) (lf 1071941381629263898) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 95118293082253) (lf 900815593925050414) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 9298122896727891165262) (lf 3959873587) (lf 3959873587)) (node (lf 65426780905495) (lf 8560235084195285319694) (lf 65426780905495) (lf 65426780905495)) (node (lf 3375385) (lf 1125991174495420454) (lf 3375385) (lf 3375385))) (node (node (lf 810733705035423890) (lf 927853684363739212) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 137451571470490) (lf 7748308125674411048968) (lf 137451571470490) (lf 137451571470490)) (node (lf 1892515) (lf 7453367392674450538516) (lf 1892515) (lf 1892515)) (node (lf 3293515) (lf 891820483057057842) (lf 3293515) (lf 3293515))) (node (node (lf 103364630364300) (lf 6641539518842936737816) (lf 103364630364300) (lf 103364630364300)) (node (lf 1459208065542299652) (lf 1044909888260341768) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 140203907735783) (lf 8560181045397803286550) (lf 140203907735783) (lf 140203907735783)) (node (lf 734170311808974864) (lf 1044950570190569554) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 4764917767) (lf 954852741804097566) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577765) (lf 9371729708147047514152) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 90169483231246) (lf 13893198023) (lf 13893198023)) (node (lf 14093889002893308969022) (lf 115459727441956) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 43433863667727) (lf 837768497676632116) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058197) (lf 747687706754334756) (lf 12685058197) (lf 12685058197)) (node (lf 5973286937) (lf 7305586274501646270484) (lf 5973286937) (lf 5973286937)) (node (lf 3490079) (lf 1071947978699030566) (lf 3490079) (lf 3490079))) (node (node (lf 819742003801809042) (lf 1144027565989544014) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091067) (lf 8781388844198808289288) (lf 16980091067) (lf 16980091067)) (node (lf 1621357445551554600) (lf 1044916485330108436) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3408225) (lf 1044946171204288562) (lf 3408225) (lf 3408225))) (node (node (lf 855771350710796430) (lf 7896026202248525037592) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023109831) (lf 675616913275142156) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507192107241) (lf 1071939182606008342) (lf 132507192107241) (lf 132507192107241)) (lf 963877532305375248))) (node (node (node (lf 109962438246537) (lf 900812295390167080) (lf 109962438246537) (lf 109962438246537)) (node (lf 131403519221903) (lf 9298239969427482083368) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965261) (lf 108861181181966) (lf 7583965261) (lf 7583965261)) (node (lf 3293443) (lf 882795694837497892) (lf 3293443) (lf 3293443))) (node (node (lf 1187857) (lf 927848737836482614) (lf 1187857) (lf 1187857)) (node (lf 104465954168982) (lf 7748263089678137262088) (lf 104465954168982) (lf 104465954168982)) (node (lf 120410684874907) (lf 7748371182666264117268) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277107) (lf 129755526299716) (lf 3277107) (lf 3277107))) (node (node (lf 101165338640532) (lf 1135039058432458864) (lf 101165338640532) (lf 101165338640532)) (node (lf 8523341871) (lf 130851011411976) (lf 8523341871) (lf 8523341871)) (node (lf 15906726091) (lf 747680004871340054) (lf 15906726091) (lf 15906726091)) (node (lf 3285391) (lf 1126030756914511922) (lf 3285391) (lf 3285391))) (node (node (lf 98967322140834) (lf 9297915703657241051164) (lf 98967322140834) (lf 98967322140834)) (node (lf 128106595131529) (lf 108861046964236) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980582581) (lf 108861986488346) (lf 16980582581) (lf 16980582581)) (lf 900827138058944536))) (node (node (node (lf 909811796654784651) (lf 837764099630121004) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 7583703085) (lf 9371909855430677545006) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 1125977980355887118) (lf 1744981) (lf 1744981)) (node (lf 3326221) (lf 108862791794726) (lf 3326221) (lf 3326221))) (node (node (lf 14161240211) (lf 1080966176089964602) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 81372987424776) (lf 16711622839) (lf 16711622839)) (node (lf 2089179) (lf 111060607123476) (lf 2089179) (lf 2089179)) (node (lf 3195205) (lf 137452510462026) (lf 3195205) (lf 3195205))) (node (node (lf 120409073885339) (lf 7379454313390888255504) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564861) (lf 9224254817156718952456) (lf 1564861) (lf 1564861)) (node (lf 132507057627309) (lf 10067296278) (lf 132507057627309) (lf 132507057627309)) (node (lf 3187075) (lf 8560199086184591867974) (lf 3187075) (lf 3187075))) (node (node (lf 22542605918217) (lf 9298077833243826683932) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043708269824413548682) (lf 882782500697964556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13872528070709319761976) (lf 1125984577425653786) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 878297595318222876))))) (node (node (node (node (node (lf 90117) (lf 900809546141335580) (lf 90117) (lf 90117)) (node (lf 57727112224777) (lf 6715371534432717832222) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132458688581) (lf 1125976880844816396) (lf 51132458688581) (lf 51132458688581)) (node (lf 69827377979451) (lf 7453376403172240179226) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 24740957921293) (lf 927848737165393964) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702697) (lf 7822347328837284118582) (lf 11879702697) (lf 11879702697)) (node (lf 12544200349672429617172) (lf 8707745986390446866446) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3440913) (lf 130853024677926) (lf 3440913) (lf 3440913))) (node (node (lf 46732801155093) (lf 954873083104755784) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622825) (lf 8559955857719852957704) (lf 16711622825) (lf 16711622825)) (node (lf 2089167) (lf 9933078548) (lf 2089167) (lf 2089167)) (node (lf 3211591) (lf 137453047332946) (lf 3211591) (lf 3211591))) (node (node (lf 8043618172539877081226) (lf 9297978747454954586128) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515697) (lf 8781541966586139164680) (lf 1515697) (lf 1515697)) (node (lf 1135037413930401964) (lf 945838390623223830) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3441021) (lf 8781695123058330501190) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2483200005) (lf 774708756708950046) (lf 2483200005) (lf 2483200005)) (node (lf 6789194545579406164104) (lf 7896107270340352737310) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 129756131000460) (lf 7231799294908138962958) (lf 129756131000460) (lf 129756131000460)) (node (lf 14020102025499227553884) (lf 7305658340891777351716) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 918820095555379338) (lf 927848737299611694) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 33538661834773) (lf 9298239993616737894484) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211661586583) (lf 8781695092272004923406) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522841) (lf 891803993603883046) (lf 3522841) (lf 3522841))) (node (node (lf 30238650343447) (lf 1080976071694614604) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124061) (lf 9224047651573859532808) (lf 4094124061) (lf 4094124061)) (node (lf 15638257831) (lf 7453376399873705295892) (lf 15638257831) (lf 15638257831)) (node (lf 3408207) (lf 1071964470836232242) (lf 3408207) (lf 3408207))) (node (node (lf 34636696870927) (lf 9297870665461944008728) (lf 34636696870927) (lf 34636696870927)) (node (lf 116561655931074) (lf 639588116256112652) (lf 116561655931074) (lf 116561655931074)) (node (lf 9372026984762366017710) (lf 8560199059796312801302) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 878294295977984016) (lf 1062977063327989864) (lf 878294295977984016) (lf 878294295977984016)))) (node (node (node (lf 40134926016521) (lf 1080953531370700830) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304812884109) (lf 8855337967672552390696) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532717199) (lf 8781388847497343172622) (lf 131405532717199) (lf 131405532717199)) (node (lf 1056895) (lf 137449960325156) (lf 1056895) (lf 1056895))) (node (node (lf 96217938927759) (lf 963869287243235380) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772796951) (lf 14093918290) (lf 31339772796951) (lf 31339772796951)) (node (lf 50033349713947) (lf 675621315885056020) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326245) (lf 13556596786) (lf 3326245) (lf 3326245))) (node (node (lf 1253401) (lf 1135023665269669972) (lf 1253401) (lf 1253401)) (node (lf 16980091053) (lf 7305658325498614562824) (lf 16980091053) (lf 16980091053)) (node (lf 136904835915945) (lf 84672461881366) (lf 136904835915945) (lf 136904835915945)) (node (lf 3539297) (lf 1062964968028782642) (lf 3539297) (lf 3539297))) (node (node (lf 1351843) (lf 7896134288639582126104) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 7231862344203410636812) (lf 1646665) (lf 1646665)) (node (lf 132507124990128) (lf 9224110711864247484442) (lf 132507124990128) (lf 132507124990128)) (lf 1144003925214478352))) (node (node (node (lf 1812045835) (lf 954855490918711336) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176731410598) (lf 8855256905078282829868) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 50033618231379) (lf 130851414065166) (lf 50033618231379) (lf 50033618231379)) (node (lf 3449251) (lf 9224281854147646013476) (lf 3449251) (lf 3449251))) (node (node (lf 79724190736521) (lf 1080963977066709046) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655849) (lf 6051171642093026263048) (lf 3825655849) (lf 3825655849)) (node (lf 6241869901) (lf 91269397528596) (lf 6241869901) (lf 6241869901)) (node (lf 3424567) (lf 115462009143366) (lf 3424567) (lf 3424567))) (node (node (lf 50029859676187) (lf 1144052856904466556) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325179) (lf 909801896485994504) (lf 17114325179) (lf 17114325179)) (node (lf 1941613) (lf 8781397859094644441110) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 891820486278299716) (lf 3482023) (lf 3482023))) (node (node (lf 1324083581899038726) (lf 7822203199355556839452) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 127556839309448) (lf 130851279847436) (lf 127556839309448) (lf 127556839309448)) (node (lf 16644735156) (lf 130852219371546) (lf 16644735156) (lf 16644735156)) (lf 963877532842246168)))) (node (node (node (node (lf 1335435) (lf 927831143905607708) (lf 1335435) (lf 1335435)) (node (lf 101716168335525) (lf 6420241643651337650206) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710733) (lf 666610813532012558) (lf 59928551710733) (lf 59928551710733)) (node (lf 140204713140443) (lf 909811795043631130) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 81000834017446539126980612) (lf 981879287706239020) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 9298113876334496874550) (lf 11879686289) (lf 11879686289)) (node (lf 14295802005) (lf 891790799464349710) (lf 14295802005) (lf 14295802005)) (node (lf 3178773) (lf 891803990382493734) (lf 3178773) (lf 3178773))) (node (node (lf 10182981059645553156100) (lf 981894680869027912) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 33539064487963) (lf 6051207670890045292552) (lf 33539064487963) (lf 33539064487963)) (node (lf 761945) (lf 909808493555761172) (lf 761945) (lf 761945)) (node (lf 3342663) (lf 137454523727976) (lf 3342663) (lf 3342663))) (node (node (lf 85837127663781805736230924) (lf 9298122862643030704144) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 8560199052099731406856) (lf 1663171) (lf 1663171)) (node (lf 69826572574767) (lf 82471291338774) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359103) (lf 8560235117180634153034) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1543577607) (lf 819744752982736926) (lf 1543577607) (lf 1543577607)) (node (lf 8560118009301034123400) (lf 9298113863140357341214) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 61028197556295) (lf 675618017350172686) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980599021) (lf 8781397866791225835556) (lf 16980599021) (lf 16980599021))) (node (node (lf 25840603766799) (lf 981880387217866798) (lf 25840603766799) (lf 25840603766799)) (node (lf 11363464596172608782356) (lf 9372081014206750490710) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5973401673) (lf 9224443971639603740686) (lf 5973401673) (lf 5973401673)) (node (lf 3391773) (lf 909818392113397798) (lf 3391773) (lf 3391773))) (node (node (lf 10256632915856673923078) (lf 954876381639639118) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8389107765) (lf 6125057697579801018376) (lf 8389107765) (lf 8389107765)) (node (lf 1071984270166769830) (lf 7748542319452104507412) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3359063) (lf 945864778902454322) (lf 3359063) (lf 3359063))) (node (node (lf 87421577519247) (lf 7895981166252251250712) (lf 87421577519247) (lf 87421577519247)) (node (lf 1468220762757857351) (lf 81373255860236) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9372022478413690945710) (lf 945838393039405078) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 819744752043212816) (lf 1071986461606002796) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 79791760605869319544422404) (lf 1144003926154002462) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062952877965025420) (lf 9298086847040151207976) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16040714383) (lf 7305658328797149446158) (lf 16040714383) (lf 16040714383)) (node (lf 3162371) (lf 945846087204618276) (lf 3162371) (lf 3162371))) (node (node (lf 113811198697611) (lf 1144013272338382900) (lf 113811198697611) (lf 113811198697611)) (node (lf 65424633258007) (lf 115456640434209) (lf 65424633258007) (lf 65424633258007)) (node (lf 12765696388745191309338) (lf 693635714394570772) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3260711) (lf 15972810802) (lf 3260711) (lf 3260711))) (node (node (lf 84628054252200188107210760) (lf 1117010366271782998) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341807) (lf 9127215112) (lf 4228341807) (lf 4228341807)) (node (lf 136904835670185) (lf 738672805616582678) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178861) (lf 1062977062656868402) (lf 3178861) (lf 3178861))) (node (node (lf 24741763391493) (lf 7822131141761518780444) (lf 24741763391493) (lf 24741763391493)) (node (lf 40136939708425) (lf 91268860657676) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 7453232287984164061210) (lf 974931) (lf 974931)) (lf 774708756306296856))) (node (node (node (lf 5033385995) (lf 1116985077504344104) (lf 5033385995) (lf 5033385995)) (node (lf 1450033) (lf 9298059828740921819182) (lf 1450033) (lf 1450033)) (node (lf 120410819158163) (lf 891790796242960398) (lf 120410819158163) (lf 120410819158163)) (node (lf 3178761) (lf 8781695104366632828964) (lf 3178761) (lf 3178761))) (node (node (lf 96766755192968) (lf 1144014371850010678) (lf 96766755192968) (lf 96766755192968)) (node (lf 3825639449) (lf 7305550239107557474312) (lf 3825639449) (lf 3825639449)) (node (lf 8389369941) (lf 7748380189865518874644) (lf 8389369941) (lf 8389369941)) (node (lf 3408193) (lf 13288521798) (lf 3408193) (lf 3408193))) (node (node (lf 10404368998033204142090) (lf 7822104113566684741648) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819226783) (lf 1071931485487251464) (lf 12819226783) (lf 12819226783)) (node (lf 68726792233005) (lf 107762206408726) (lf 68726792233005) (lf 68726792233005)) (node (lf 3252619) (lf 8781596042767016542276) (lf 3252619) (lf 3252619))) (node (node (lf 127005875364007) (lf 7379517370382741323804) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081278475) (lf 909804095509250060) (lf 50033081278475) (lf 50033081278475)) (node (lf 69827109511223) (lf 891797393312727066) (lf 69827109511223) (lf 69827109511223)) (lf 1135014318682636312)))) (node (node (node (node (lf 106663500726410) (lf 963877533110681628) (lf 106663500726410) (lf 106663500726410)) (node (lf 128104447402121) (lf 6715425577628246376478) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114897932) (lf 7748299121773691174926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139105067032763) (lf 1044919783864991770) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 95118293049483) (lf 810743601377476654) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174686353) (lf 9298122893429356281928) (lf 16174686353) (lf 16174686353)) (node (lf 65426781003847) (lf 8781559984283183562766) (lf 65426781003847) (lf 65426781003847)) (node (lf 3277079) (lf 1062940778772709414) (lf 3277079) (lf 3277079))) (node (node (lf 117108525703317) (lf 1135017070347386952) (lf 117108525703317) (lf 117108525703317)) (node (lf 138001528610971) (lf 7231799291609604079624) (lf 138001528610971) (lf 138001528610971)) (node (lf 12987084339227268874272) (lf 81371779710996) (lf 12987084339227268874272) (lf 12987084339227268874272)) (node (lf 3195211) (lf 15972876398) (lf 3195211) (lf 3195211))) (node (node (lf 846763051944411276) (lf 7895909108658213191704) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 42336097181701) (lf 945830696458010632) (lf 42336097181701) (lf 42336097181701)) (node (lf 1648379043718479918) (lf 882787998256103446) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3473791) (lf 8781713139655863271498) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2617368583) (lf 918823944785068062) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 6715398561528040243240) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322785372643846045710) (lf 693632411296284686) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 69827243729007) (lf 107763145932836) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 43432789794827) (lf 1135014320159031342) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416622741) (lf 747678910661312532) (lf 12416622741) (lf 12416622741)) (node (lf 8120901717) (lf 82473304375316) (lf 8120901717) (lf 8120901717)) (node (lf 3408159) (lf 8781695105466144456742) (lf 3408159) (lf 3408159))) (node (node (lf 118207768879251) (lf 1080977171206242382) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685107381) (lf 7305649318299359805448) (lf 12685107381) (lf 12685107381)) (node (lf 62129453998121) (lf 8560235087493820203028) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490139) (lf 108859570569266) (lf 3490139) (lf 3490139))) (node (node (lf 12819095707) (lf 7896017195049270280216) (lf 12819095707) (lf 12819095707)) (node (lf 1468220762757849094) (lf 666609718583787532) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 111225898279995991998988336) (lf 8781713111068560949270) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 927831143100301328))) (node (node (node (lf 110512261243017) (lf 810740302842593320) (lf 110512261243017) (lf 110512261243017)) (node (lf 61027123585063) (lf 9371900844932887904296) (lf 61027123585063) (lf 61027123585063)) (node (lf 7583965263) (lf 747675611388231694) (lf 7583965263) (lf 7583965263)) (node (lf 3252619) (lf 90167872733220) (lf 3252619) (lf 3252619))) (node (node (lf 927837190414786698) (lf 918834390481076278) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 93696104730989123407757334) (lf 76974940848136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16846119115) (lf 738671706104954900) (lf 16846119115) (lf 16846119115)) (node (lf 3522857) (lf 111063828348996) (lf 3522857) (lf 3522857))) (node (node (lf 101715094446217) (lf 1135026963804553306) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309023) (lf 115457848393736) (lf 4228309023) (lf 4228309023)) (node (lf 1117024664621220008) (lf 8781388851895389683734) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3342701) (lf 1071986461069115442) (lf 3342701) (lf 3342701))) (node (node (lf 99517413531813) (lf 7379454319987958022172) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147973) (lf 747674511876603916) (lf 128106595147973) (lf 128106595147973)) (node (lf 679987) (lf 9224119719063502241818) (lf 679987) (lf 679987)) (lf 837759151089598488))) (node (node (node (lf 10403045515) (lf 783720904101576748) (lf 10403045515) (lf 10403045515)) (node (lf 7583703087) (lf 9298113871936450363438) (lf 7583703087) (lf 7583703087)) (node (lf 963886882651390098) (lf 1062927584633176078) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3326217) (lf 1125990074984349732) (lf 3326217) (lf 3326217))) (node (node (lf 14161191059) (lf 954865386523361338) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 5534689829625983565832) (lf 12416639157) (lf 12416639157)) (node (lf 8389369885) (lf 9932521492) (lf 8389369885) (lf 8389369885)) (node (lf 3522881) (lf 129755928952906) (lf 3522881) (lf 3522881))) (node (node (lf 120407194837147) (lf 8855139796094808195088) (lf 120407194837147) (lf 120407194837147)) (node (lf 1056831) (lf 7453367386077380771848) (lf 1056831) (lf 1056831)) (node (lf 1639378441399271468) (lf 127553416003606) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3473785) (lf 1071964471373447236) (lf 3473785) (lf 3473785))) (node (node (lf 1384489) (lf 7896107269240841109532) (lf 1384489) (lf 1384489)) (node (lf 1486237360290619402) (lf 76973733199884) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2039929) (lf 1062934181702942746) (lf 2039929) (lf 2039929)) (lf 756694358065217564)))) (node (node (node (node (lf 4630585349) (lf 1134996726765027356) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160357) (lf 7379517371482252951582) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886822541) (lf 9224038647673139658766) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144052860663447738) (lf 1125984577426210842) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 112710479126669) (lf 900827139535339566) (lf 112710479126669) (lf 112710479126669)) (node (lf 1378133375436881971) (lf 9371909873022863589454) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 12618104419557713788950) (lf 8781596013080202592270) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3408153) (lf 7453367402570055188518) (lf 3408153) (lf 3408153))) (node (node (lf 954848893111279762) (lf 954875282128011340) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 137451705688218) (lf 8559964864919107715080) (lf 137451705688218) (lf 137451705688218)) (node (lf 1925283) (lf 7748515297854340235284) (lf 1925283) (lf 1925283)) (node (lf 3342667) (lf 909834881834975282) (lf 3342667) (lf 3342667))) (node (node (lf 103364630315148) (lf 6862900447727854010392) (lf 103364630315148) (lf 103364630315148)) (node (lf 1459212463588810756) (lf 1071931486024613896) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 140203907735727) (lf 8707754997987748134934) (lf 140203907735727) (lf 140203907735727)) (node (lf 878285499884830736) (lf 1062964968700084306) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 4765048839) (lf 954870333990141982) (lf 4765048839) (lf 4765048839)) (node (lf 130304007577741) (lf 7822239234749645635624) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532717255) (lf 738668407570071566) (lf 131405532717255) (lf 131405532717255)) (node (lf 17114816751) (lf 127554355527716) (lf 17114816751) (lf 17114816751))) (node (node (lf 81605370651179753903570950) (lf 900818892459933748) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12148056213) (lf 409633) (lf 12148056213) (lf 12148056213)) (node (lf 8120901657) (lf 7453160227091591118868) (lf 8120901657) (lf 8120901657)) (node (lf 3522847) (lf 9224443984833743274022) (lf 3522847) (lf 3522847))) (node (node (lf 963857191877664914) (lf 963886879429279828) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12685058221) (lf 738665113598590984) (lf 12685058221) (lf 12685058221)) (node (lf 1621361843598065704) (lf 1062930883839623188) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3440993) (lf 1071967769371164722) (lf 3440993) (lf 3440993))) (node (node (lf 270367) (lf 9297978751853001097240) (lf 270367) (lf 270367)) (node (lf 963883583378350274) (lf 8707538819708075819020) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 132507192107185) (lf 1125982378402955286) (lf 132507192107185) (lf 132507192107185)) (lf 981874338628845584))) (node (node (node (lf 109962438312073) (lf 900827139132686376) (lf 109962438312073) (lf 109962438312073)) (node (lf 105015105872015) (lf 9372026945722454507560) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965257) (lf 111060204470286) (lf 7583965257) (lf 7583965257)) (node (lf 3318163) (lf 891802894092255268) (lf 3318163) (lf 3318163))) (node (node (lf 9346855575561) (lf 954863187500105782) (lf 9346855575561) (lf 9346855575561)) (node (lf 101167352037526) (lf 630578722541502472) (lf 101167352037526) (lf 101167352037526)) (node (lf 138003407855771) (lf 8560027921910960783380) (lf 138003407855771) (lf 138003407855771)) (node (lf 3309875) (lf 130855037943876) (lf 3309875) (lf 3309875))) (node (node (lf 101165338640520) (lf 1135039060579942512) (lf 101165338640520) (lf 101165338640520)) (node (lf 8523341855) (lf 9127772168) (lf 8523341855) (lf 8523341855)) (node (lf 16846282987) (lf 7305658333195195957270) (lf 16846282987) (lf 16846282987)) (node (lf 3309935) (lf 137447141720114) (lf 3309935) (lf 3309935))) (node (node (lf 98967590576290) (lf 9371702679952213475356) (lf 98967590576290) (lf 98967590576290)) (node (lf 127556839325892) (lf 111060070252556) (lf 127556839325892) (lf 127556839325892)) (node (lf 16711852213) (lf 111061009776666) (lf 16711852213) (lf 16711852213)) (lf 918823944382414872))) (node (node (node (lf 1155085) (lf 900814494413422636) (lf 1155085) (lf 1155085)) (node (lf 3288670225) (lf 9298239972726016966702) (lf 3288670225) (lf 3288670225)) (node (lf 48933972369429) (lf 7305793436785970806798) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211535) (lf 111061815083046) (lf 3211535) (lf 3211535))) (node (node (lf 945840594210685075) (lf 1116994973108994106) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12416622761) (lf 666607514997129224) (lf 12416622761) (lf 12416622761)) (node (lf 1794207) (lf 115458653700116) (lf 1794207) (lf 1794207)) (node (lf 3227973) (lf 127557442535506) (lf 3227973) (lf 3227973))) (node (node (lf 120409073901723) (lf 7600815242275805528080) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564857) (lf 7453376393276635529224) (lf 1564857) (lf 1564857)) (node (lf 139104127393965) (lf 137449020801046) (lf 139104127393965) (lf 139104127393965)) (node (lf 3219847) (lf 909835984299442246) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241189) (lf 7896134290838605381660) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634004080183119200394) (lf 9224254819355742208012) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016057) (lf 7453367395972985421850) (lf 16712016057) (lf 16712016057)) (lf 810737553593761820))))) (node (node (node (node (node (lf 90119) (lf 900827138327379996) (lf 90119) (lf 90119)) (node (lf 89462576903014139050622984) (lf 7822176178857304195102) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 59928551710789) (lf 5534689832924518449166) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727731871803) (lf 7748524308352129875994) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 42333143965709) (lf 954857689941966892) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702673) (lf 9298086854736732602422) (lf 11879702673) (lf 11879702673)) (node (lf 14295916741) (lf 882783600209592334) (lf 14295916741) (lf 14295916741)) (node (lf 3457297) (lf 11141038118) (lf 3457297) (lf 3457297))) (node (node (lf 46732801187861) (lf 954873085252239432) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622809) (lf 8781316786604770230280) (lf 16711622809) (lf 16711622809)) (node (lf 1695903) (lf 137448886583316) (lf 1695903) (lf 1695903)) (node (lf 3227975) (lf 129757942218856) (lf 3227975) (lf 3227975))) (node (node (lf 1286173) (lf 7822320286348798918672) (lf 1286173) (lf 1286173)) (node (lf 104466222612656) (lf 891787500929466376) (lf 104466222612656) (lf 104466222612656)) (node (lf 1135039063399170220) (lf 1044917583901769750) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3473789) (lf 1044943973120802886) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630683653) (lf 878296495940796446) (lf 4630683653) (lf 4630683653)) (node (lf 8560118009301034123428) (lf 9371873817837565493278) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 7305586271203111387150) (lf 1695823) (lf 1695823)) (node (lf 14020102025499227422780) (lf 7453232293481722200100) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 918828891648401546) (lf 954858789453594670) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 29140480991253) (lf 9372026969911710318676) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430036119) (lf 1044913186795225102) (lf 14430036119) (lf 14430036119)) (node (lf 3277083) (lf 9224263840848648126502) (lf 3277083) (lf 3277083))) (node (node (lf 47830836387863) (lf 1135019267223158860) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107771) (lf 6125012661583527231496) (lf 8389107771) (lf 8389107771)) (node (lf 16040911047) (lf 7748524305053594992660) (lf 16040911047) (lf 16040911047)) (node (lf 3457359) (lf 107760058925106) (lf 3457359) (lf 3457359))) (node (node (lf 10551816850933027127318) (lf 9371657641756916432920) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 116561924366530) (lf 7453124193896525578252) (lf 116561924366530) (lf 116561924366530)) (node (lf 8855513644349823500462) (lf 909809596020375574) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 774708755769425936) (lf 9224435013918372233320) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 40134926082057) (lf 1116982328389730334) (lf 40134926082057) (lf 40134926082057)) (node (lf 846773498580074636) (lf 9298059825442386935848) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714439) (lf 738668412133474318) (lf 16040714439) (lf 16040714439)) (node (lf 1056893) (lf 882795691481907236) (lf 1056893) (lf 1056893))) (node (node (lf 113810124972175) (lf 981883685752750132) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638307680295) (lf 15972966510) (lf 34638307680295) (lf 34638307680295)) (node (lf 67626072694811) (lf 6125012668180596998164) (lf 67626072694811) (lf 67626072694811)) (node (lf 3162407) (lf 14093533234) (lf 3162407) (lf 3162407))) (node (node (lf 13745439023113) (lf 1135023667417153620) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091037) (lf 8560036922513145774088) (lf 16980091037) (lf 16980091037)) (node (lf 136905372803273) (lf 693636809342795798) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178857) (lf 1071972167417741362) (lf 3178857) (lf 3178857))) (node (node (lf 1368227) (lf 6346391615862070296604) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 7453223273088327909388) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507124957360) (lf 91269800181786) (lf 132507124957360) (lf 132507124957360)) (lf 734172511369134104))) (node (node (node (lf 5033271307) (lf 963862690173468712) (lf 5033271307) (lf 5033271307)) (node (lf 1071953480082833550) (lf 8043618180232095678508) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6107603027) (lf 9530425358) (lf 6107603027) (lf 6107603027)) (node (lf 3482023) (lf 945846089620799524) (lf 3482023) (lf 3482023))) (node (node (lf 97316511015049) (lf 1116992774085738550) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825655833) (lf 6124958618387998687240) (lf 3825655833) (lf 3825655833)) (node (lf 8389369947) (lf 747678905359712276) (lf 8389369947) (lf 8389369947)) (node (lf 3391803) (lf 127556637229126) (lf 3391803) (lf 3391803))) (node (node (lf 32437539397643) (lf 5829855753602429288464) (lf 32437539397643) (lf 32437539397643)) (node (lf 12819292335) (lf 945830694041829384) (lf 12819292335) (lf 12819292335)) (node (lf 68727060930637) (lf 747680009434742806) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506545) (lf 7748542345840383574084) (lf 3506545) (lf 3506545))) (node (node (lf 1324087979945549830) (lf 7895990175650529263644) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1663051) (lf 9396207628) (lf 1663051) (lf 1663051)) (node (lf 16913170612) (lf 10335731738) (lf 16913170612) (lf 16913170612)) (lf 981874339165716504)))) (node (node (node (node (lf 1597579) (lf 927848736091652124) (lf 1597579) (lf 1597579)) (node (lf 92919941079177) (lf 6862963501421172195358) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 7231790287708884205582) (lf 44535388872717) (lf 44535388872717)) (node (lf 140204713140411) (lf 9224281848650087874586) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 81000834017453136196747268) (lf 1080958479508570156) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16174686381) (lf 9371900852629469298742) (lf 16174686381) (lf 16174686381)) (node (lf 117112082825364) (lf 7748542316153569624078) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195157) (lf 909818389160411174) (lf 3195157) (lf 3195157))) (node (node (lf 99516071190675) (lf 1080973872671359048) (lf 99516071190675) (lf 99516071190675)) (node (lf 67623924949019) (lf 6124994647185017716744) (lf 67623924949019) (lf 67623924949019)) (node (lf 761937) (lf 945837291111596052) (lf 761937) (lf 761937)) (node (lf 3490121) (lf 130857722298476) (lf 3490121) (lf 3490121))) (node (node (lf 86322065875085) (lf 9298239956233342550032) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 8781559980984648679432) (lf 1728707) (lf 1728707)) (node (lf 62129856700463) (lf 1125982378402398230) (lf 62129856700463) (lf 62129856700463)) (node (lf 3383707) (lf 8707809069770579001418) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617319431) (lf 837759151492251678) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 9298122870339612098590) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 9224047654872394416142) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980598973) (lf 747687706016137252) (lf 16980598973) (lf 16980598973))) (node (node (lf 43432789811215) (lf 1080959579020197934) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363464596172608667668) (lf 666609719321985036) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8120901719) (lf 1125977980356444174) (lf 8120901719) (lf 8120901719)) (node (lf 3440925) (lf 9224281855247157641254) (lf 3440925) (lf 3440925))) (node (node (lf 10256777031044749778950) (lf 954876383787122766) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4094009373) (lf 90169080578056) (lf 4094009373) (lf 4094009373)) (node (lf 1908841) (lf 8560199058696801173524) (lf 1908841) (lf 1908841)) (node (lf 3424599) (lf 1044943972181000242) (lf 3424599) (lf 3424599))) (node (node (lf 10671579287) (lf 8855211858086892765208) (lf 10671579287) (lf 10671579287)) (node (lf 12027664488512367419398) (lf 666609714020384780) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1974385) (lf 9224317875248083648534) (lf 1974385) (lf 1974385)) (node (lf 837759150552727568) (lf 1126029657402949740) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 92919001391241) (lf 774711505823563816) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062952877763625100) (lf 9371873823335123632168) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1071970524325265550) (lf 7453232281387094294542) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 3195139) (lf 1044925280483164196) (lf 3195139) (lf 3195139))) (node (node (lf 113811198828687) (lf 837769597188259894) (lf 113811198828687) (lf 113811198828687)) (node (lf 34638307581975) (lf 5239505895649074839560) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569931) (lf 9224065672569438814228) (lf 14698569931) (lf 14698569931)) (node (lf 3309863) (lf 966706) (lf 3309863) (lf 3309863))) (node (node (lf 84628054252200188107194376) (lf 1135024764781297750) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341791) (lf 107761266884616) (lf 4228341791) (lf 4228341791)) (node (lf 1117024664621465768) (lf 7305649325995941199894) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3195245) (lf 1071984262045827122) (lf 3195245) (lf 3195245))) (node (node (lf 1315075283132653572) (lf 7895918118056491204636) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 57729259986953) (lf 747674507313201164) (lf 57729259986953) (lf 57729259986953)) (node (lf 974899) (lf 7748380193164053757978) (lf 974899) (lf 974899)) (lf 783715955561054232))) (node (node (node (lf 9597722763) (lf 1134999476013858856) (lf 9597722763) (lf 9597722763)) (node (lf 3288719405) (lf 8855364992568851546158) (lf 3288719405) (lf 3288719405)) (node (lf 120410953375891) (lf 909805195020877838) (lf 120410953375891) (lf 120410953375891)) (node (lf 3211529) (lf 1044925281423130660) (lf 3211529) (lf 3211529))) (node (node (lf 96766755176584) (lf 900822190994817082) (lf 96766755176584) (lf 96766755176584)) (node (lf 8120639541) (lf 7748272096877392019464) (lf 8120639541) (lf 8120639541)) (node (lf 6241820701) (lf 8560036929110215540756) (lf 6241820701) (lf 6241820701)) (node (lf 3440961) (lf 137452242026566) (lf 3440961) (lf 3440961))) (node (node (lf 10404369013426366930954) (lf 7895891089861657165840) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 17114325167) (lf 74774709944328) (lf 17114325167) (lf 17114325167)) (node (lf 1639378441600868428) (lf 108861718052886) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3375481) (lf 945863681806843972) (lf 3375481) (lf 3375481))) (node (node (lf 1035923583082487970) (lf 7822239228152575868956) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 12175256455500821782538) (lf 945832893065084940) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 66528440148023) (lf 909811792090644506) (lf 66528440148023) (lf 66528440148023)) (lf 1144003925751349272)))) (node (node (node (node (lf 872488965) (lf 981874339434151964) (lf 872488965) (lf 872488965)) (node (lf 97318121808009) (lf 6862999530218191224862) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886871749) (lf 8559955861018387841038) (lf 130305886871749) (lf 130305886871749)) (node (lf 140204578660539) (lf 9224416956638909235226) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 112710479093899) (lf 819750800632234030) (lf 112710479093899) (lf 112710479093899)) (node (lf 32439284441139) (lf 9298239987019668127816) (lf 32439284441139) (lf 32439284441139)) (node (lf 47834326425623) (lf 909805197973864462) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293463) (lf 1071947978161668134) (lf 3293463) (lf 3293463))) (node (node (lf 117110136316053) (lf 1144024267454660680) (lf 117110136316053) (lf 117110136316053)) (node (lf 104466222637210) (lf 7305586267904576503816) (lf 104466222637210) (lf 104466222637210)) (node (lf 1925351) (lf 1125981278890770452) (lf 1925351) (lf 1925351)) (node (lf 3244363) (lf 137454926381166) (lf 3244363) (lf 3244363))) (node (node (lf 86321998758028) (lf 6198817661073102192664) (lf 86321998758028) (lf 86321998758028)) (node (lf 46734143692805) (lf 9224317867551502254088) (lf 46734143692805) (lf 46734143692805)) (node (lf 1648386740299874350) (lf 7453376400973216923670) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3506559) (lf 1071967769908330570) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4764852231) (lf 918841536971112478) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865974057410572) (lf 7822203205952626606120) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 12322920481182758551566) (lf 693632415859687438) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 14093889002893577470014) (lf 108862657576996) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 43433863536651) (lf 1144009973803499566) (lf 43433863536651) (lf 43433863536651)) (node (lf 103915996881045) (lf 81372518465556) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385241) (lf 675621311321653268) (lf 5973385241) (lf 5973385241)) (node (lf 3440927) (lf 1044926380934758438) (lf 3440927) (lf 3440927))) (node (node (lf 100615985504407) (lf 1135020366734786638) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107373) (lf 7748371176069194350600) (lf 12685107373) (lf 12685107373)) (node (lf 66527500509225) (lf 945837293527777300) (lf 66527500509225) (lf 66527500509225)) (node (lf 3318163) (lf 1126008766681628722) (lf 3318163) (lf 3318163))) (node (node (lf 10671546511) (lf 7379517368183718068248) (lf 10671546511) (lf 10671546511)) (node (lf 127007486189767) (lf 9224038646573628030988) (lf 127007486189767) (lf 127007486189767)) (node (lf 111225898279995991730552880) (lf 1062931983351250966) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 954852740864573456))) (node (node (node (lf 92369178460297) (lf 819747502097350696) (lf 92369178460297) (lf 92369178460297)) (node (lf 61026049777679) (lf 9298122875837170237480) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465169) (lf 9529868302) (lf 5436465169) (lf 5436465169)) (node (lf 3260675) (lf 1125990074983792676) (lf 3260675) (lf 3260675))) (node (node (lf 927837191354318991) (lf 918841538581725238) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 855785096552431766) (lf 630578717978099720) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16846119067) (lf 7231862348601457147924) (lf 16846119067) (lf 16846119067)) (node (lf 3457325) (lf 115461874925636) (lf 3457325) (lf 3457325))) (node (node (lf 828746454143238280) (lf 1144034163059310682) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341879) (lf 127552476479496) (lf 8523341879) (lf 8523341879)) (node (lf 16040960235) (lf 738672810179985430) (lf 16040960235) (lf 16040960235)) (node (lf 3211631) (lf 129750291808306) (lf 3211631) (lf 3211631))) (node (node (lf 810742502202319010) (lf 7600815248872875294748) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 110514274869385) (lf 9395650572) (lf 110514274869385) (lf 110514274869385)) (node (lf 1666398940255895602) (lf 10335174682) (lf 1666398940255895602) (lf 1666398940255895602)) (lf 878304192119652376))) (node (node (node (lf 13624270987) (lf 810742501865848876) (lf 13624270987) (lf 13624270987)) (node (lf 3288703017) (lf 9371900848231422787630) (lf 3288703017) (lf 3288703017)) (node (lf 981901281160872082) (lf 1071934784022134798) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178765) (lf 11140481062) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 963872585778118714) (lf 10403111059) (lf 10403111059)) (node (lf 12416639145) (lf 6051198663690790535176) (lf 12416639145) (lf 12416639145)) (node (lf 1794263) (lf 107762072190996) (lf 1794263) (lf 1794263)) (node (lf 3547567) (lf 130855440597066) (lf 3547567) (lf 3547567))) (node (node (lf 120407060603027) (lf 6198817656675055681552) (lf 120407060603027) (lf 120407060603027)) (node (lf 401441) (lf 7748515291257270468616) (lf 401441) (lf 401441)) (node (lf 139104396091597) (lf 129752439291926) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506553) (lf 1126007667170394180) (lf 3506553) (lf 3506553))) (node (node (lf 26940786663461) (lf 9371846795140289593372) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314784459) (lf 1125976880844259340) (lf 129207314784459) (lf 129207314784459)) (node (lf 13872528070710259417144) (lf 1071941381091901466) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 774708756574732316)))) (node (node (node (node (lf 1409392645) (lf 1144003926019784732) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 7600878300367170224158) (lf 128104447385737) (lf 128104447385737)) (node (lf 129756131049668) (lf 6124994650483552600078) (lf 129756131049668) (lf 129756131049668)) (node (lf 1135045110511911098) (lf 91270471270436) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 112711552868493) (lf 918829992434565166) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 9298239990318203011150) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713690646) (lf 945833994992893966) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3424537) (lf 882796794349125670) (lf 3424537) (lf 3424537))) (node (node (lf 954862087250813074) (lf 963882481382768716) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1548349) (lf 8707538817509052563464) (lf 1548349) (lf 1548349)) (node (lf 128658297077922) (lf 8781532965983954173972) (lf 128658297077922) (lf 128658297077922)) (node (lf 3391821) (lf 945863679390810162) (lf 3391821) (lf 3391821))) (node (node (lf 1302559) (lf 7379409281792660979736) (lf 1302559) (lf 1302559)) (node (lf 1459212463857246212) (lf 1125974681821560840) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 132507191861423) (lf 8781541974282720559126) (lf 132507191861423) (lf 132507191861423)) (node (lf 734172510832263184) (lf 1071972167954841682) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 1122313) (lf 963859941058854942) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 7896026211044618059816) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 7453223274187839537166) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204578824383) (lf 129753378816036) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 81605370723237347941498886) (lf 918833290969448500) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 846777897163456660) (lf 1056818) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1794139) (lf 7748308132271480815636) (lf 1794139) (lf 1794139)) (node (lf 3178789) (lf 1125991174495977510) (lf 3178789) (lf 3178789))) (node (node (lf 963870386017198226) (lf 963886881576763476) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685058205) (lf 91268592222216) (lf 12685058205) (lf 12685058205)) (node (lf 136905372803303) (lf 1071938083094380564) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473761) (lf 111058593857586) (lf 3473761) (lf 3473761))) (node (node (lf 270365) (lf 9371765728147973521432) (lf 270365) (lf 270365)) (node (lf 1035941177416278210) (lf 84671790792716) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 132507057856689) (lf 90170288537626) (lf 132507057856689) (lf 132507057856689)) (lf 1080953530431176720))) (node (node (node (lf 900812294652559497) (lf 918826693899681832) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 131403384938639) (lf 9372080988917983051816) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436416017) (lf 115458251046926) (lf 5436416017) (lf 5436416017)) (node (lf 3326211) (lf 7748542328248197529636) (lf 3326211) (lf 3326211))) (node (node (lf 82209907429036952849072140) (lf 963870386754863158) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 104465886920854) (lf 9224002615577585745928) (lf 104465886920854) (lf 104465886920854)) (node (lf 138003407790235) (lf 8781388850795878055956) (lf 138003407790235) (lf 138003407790235)) (node (lf 3391797) (lf 13154304068) (lf 3391797) (lf 3391797))) (node (node (lf 101165338624136) (lf 1144046257687216240) (lf 101165338624136) (lf 101165338624136)) (node (lf 12819325111) (lf 137448081276936) (lf 12819325111) (lf 12819325111)) (node (lf 16040943819) (lf 7453232285785140805654) (lf 16040943819) (lf 16040943819)) (node (lf 3342703) (lf 7748524331441874059332) (lf 3342703) (lf 3342703))) (node (node (lf 1368103) (lf 6420241642551826022428) (lf 1368103) (lf 1368103)) (node (lf 110514207752328) (lf 115458116829196) (lf 110514207752328) (lf 110514207752328)) (node (lf 16980287669) (lf 115459056353306) (lf 16980287669) (lf 16980287669)) (lf 927831143637172248))) (node (node (node (lf 24740152582155) (lf 900827139401121836) (lf 24740152582155) (lf 24740152582155)) (node (lf 7583703081) (lf 7896026217641687826484) (lf 7583703081) (lf 7583703081)) (node (lf 46734814781461) (lf 7453367389375915655182) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244303) (lf 115459861659686) (lf 3244303) (lf 3244303))) (node (node (lf 1220629) (lf 1135009371618508858) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 7305577260705321746440) (lf 12416622745) (lf 12416622745)) (node (lf 1761487) (lf 127553281785876) (lf 1761487) (lf 1761487)) (node (lf 3293509) (lf 129756465823826) (lf 3293509) (lf 3293509))) (node (node (lf 6862900449933387776138) (lf 7895963147455695224848) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564849) (lf 7748524298456525225992) (lf 1564849) (lf 1564849)) (node (lf 1135039063399416012) (lf 882787994900512790) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3375485) (lf 9224281872839343685702) (lf 3375485) (lf 3375485))) (node (node (lf 26940786663433) (lf 7896161312436369653788) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058123378647646346) (lf 909804098462236684) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712007864) (lf 7748515301152875118618) (lf 16712007864) (lf 16712007864)) (lf 819744752848519196))))) (node (node (node (node (node (lf 141837671120900) (lf 918823944650850332) (lf 141837671120900) (lf 141837671120900)) (node (lf 89464347826477860678582280) (lf 7895963155152276619294) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 42336231399437) (lf 6051198666989325418510) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523833435) (lf 891797396534116378) (lf 8523833435) (lf 8523833435))) (node (node (lf 42334217707533) (lf 963864889196724268) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686383) (lf 9371873831031705026614) (lf 16174686383) (lf 16174686383)) (node (lf 117112149942421) (lf 7748524301755060109326) (lf 117112149942421) (lf 117112149942421)) (node (lf 3490065) (lf 137450094542886) (lf 3490065) (lf 3490065))) (node (node (lf 10182836931263069331460) (lf 963880282359513160) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9150418326558640242840) (lf 666607519560531976) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 2089119) (lf 882786895388885012) (lf 2089119) (lf 2089119)) (node (lf 3260743) (lf 130857453863016) (lf 3260743) (lf 3260743))) (node (node (lf 15944730714125) (lf 9298059812248247402512) (lf 15944730714125) (lf 15944730714125)) (node (lf 1614019) (lf 9224263824355973709832) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 1062931982679687190) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 1071965570885075014) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630814725) (lf 783715955963707422) (lf 4630814725) (lf 4630814725)) (node (lf 8560081976655523119240) (lf 7896161313535881281566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535523139599) (lf 7453160223793056235534) (lf 44535523139599) (lf 44535523139599)) (node (lf 114852675792889672121417788) (lf 7748380198661611896868) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 918828892453707914) (lf 963865988708352046) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339638464533) (lf 9372081013107238862932) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211594469526) (lf 8781713106670514438158) (lf 118211594469526) (lf 118211594469526)) (node (lf 3326235) (lf 7748542329347709157414) (lf 3326235) (lf 3326235))) (node (node (lf 47832447000599) (lf 1135019269370642508) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074925) (lf 84671522357256) (lf 4094074925) (lf 4094074925)) (node (lf 16040911015) (lf 8781541973183208931348) (lf 16040911015) (lf 16040911015)) (node (lf 3391829) (lf 1126007667169984562) (lf 3391829) (lf 3391829))) (node (node (lf 10551816850933027127310) (lf 6715371531134182948888) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1630279) (lf 8707502790911056789516) (lf 1630279) (lf 1630279)) (node (lf 9372026984762365821102) (lf 9224281846451064619030) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 783715955024183312) (lf 1071984262582747240) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 79791760533807327459983364) (lf 1134996726899245086) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062952877965025444) (lf 7822347321140702724136) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13893165199) (lf 91268994875406) (lf 13893165199) (lf 13893165199)) (node (lf 1056889) (lf 891802890870865956) (lf 1056889) (lf 1056889))) (node (node (lf 113811198713999) (lf 1080962877555081268) (lf 113811198713999) (lf 113811198713999)) (node (lf 30239992635415) (lf 966689) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072629275) (lf 84672327663636) (lf 67626072629275) (lf 67626072629275)) (node (lf 3211559) (lf 15570108466) (lf 3211559) (lf 3211559))) (node (node (lf 84626873552489231146975240) (lf 981902377450422358) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564735) (lf 8781397851398063046664) (lf 1564735) (lf 1564735)) (node (lf 136905372803241) (lf 693636813906198550) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211625) (lf 115456640434226) (lf 3211625) (lf 3211625))) (node (node (lf 1351717) (lf 6641539521041959993372) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 8707601870102859120652) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506990739632) (lf 747682203894595610) (lf 132506990739632) (lf 132506990739632)) (lf 734173610880778264))) (node (node (node (lf 1812062219) (lf 981877088682983464) (lf 1812062219) (lf 1812062219)) (node (lf 1071961176731410574) (lf 8855401020266358947884) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6107619411) (lf 137448483930126) (lf 6107619411) (lf 6107619411)) (node (lf 3514795) (lf 9224317882944665042980) (lf 3514795) (lf 3514795))) (node (node (lf 97316510998665) (lf 1135007172595253302) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639543) (lf 78074452492296) (lf 8120639543) (lf 8120639543)) (node (lf 6241869853) (lf 7231871355800711905300) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 129755660517446) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 6420151563962208682000) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 1044909887320375304) (lf 12819292319) (lf 12819292319)) (node (lf 68727060930605) (lf 9224119716864478986262) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539313) (lf 909834884787814468) (lf 3539313) (lf 3539313))) (node (node (lf 1324087980348203014) (lf 6862999529118679597084) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 50033081294923) (lf 137448349712396) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147447) (lf 137449289236506) (lf 8121147447) (lf 8121147447)) (lf 1080953530968047640)))) (node (node (node (node (lf 1335443) (lf 954852741669879836) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 8043555122140730982430) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 7305577264003856629774) (lf 59928551661581) (lf 59928551661581)) (node (lf 139105067163867) (lf 945840592062660634) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 95117487743115) (lf 1135001675037114412) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879653521) (lf 9372026953419035902006) (lf 11879653521) (lf 11879653521)) (node (lf 1761367) (lf 8560199055398266290190) (lf 1761367) (lf 1761367)) (node (lf 3277077) (lf 945847186716246054) (lf 3277077) (lf 3277077))) (node (node (lf 99516339626131) (lf 1117002669690388552) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558541550665754) (lf 82472499068936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1056861) (lf 1044916484390141972) (lf 1056861) (lf 1056861)) (node (lf 3539273) (lf 15838658668) (lf 3539273) (lf 3539273))) (node (node (lf 103914386186381) (lf 5829873772398985314328) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 909801899438981128) (lf 1613893) (lf 1613893)) (node (lf 69826438094895) (lf 7305793441184017317910) (lf 69826438094895) (lf 69826438094895)) (node (lf 3408255) (lf 945866980341727306) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4764803079) (lf 878304192522305566) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416805) (lf 9371909846634584522782) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197556239) (lf 6125012664882062114830) (lf 61028197556239) (lf 61028197556239)) (node (lf 139105000063164) (lf 9224119724561060380708) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 43433863553039) (lf 1116988376039227438) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716973625493) (lf 675618011645919246) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401625) (lf 6051207677487115059220) (lf 5973401625) (lf 5973401625)) (node (lf 3490077) (lf 945847189132427302) (lf 3490077) (lf 3490077))) (node (node (lf 10256777044238889312262) (lf 963883580894396494) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8389107757) (lf 738665109035188232) (lf 8389107757) (lf 8389107757)) (node (lf 66528037642313) (lf 8781559987581718446100) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359067) (lf 1062958370958917682) (lf 3359067) (lf 3359067))) (node (node (lf 105014032031887) (lf 7600842268271616311320) (lf 105014032031887) (lf 105014032031887)) (node (lf 1468216364308684806) (lf 7231790286609372577804) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 62129856946281) (lf 1044917584841736214) (lf 62129856946281) (lf 62129856946281)) (node (lf 900809545336029200) (lf 1126030756914577518) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 110511187435657) (lf 783718705078321192) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 7896161319033439420456) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 8560036925811680657422) (lf 5436465229) (lf 5436465229)) (node (lf 3219847) (lf 1062939679261081636) (lf 3219847) (lf 3219847))) (node (node (lf 783713206245908618) (lf 900819991971561526) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424633159703) (lf 5534653800828964536328) (lf 65424633159703) (lf 65424633159703)) (node (lf 16846119123) (lf 6125057704176870785044) (lf 16846119123) (lf 16846119123)) (node (lf 3326247) (lf 16778215474) (lf 3326247) (lf 3326247))) (node (node (lf 84122774184073) (lf 1135024766928781398) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341883) (lf 108860778528776) (lf 8523341883) (lf 8523341883)) (node (lf 1080992019110232232) (lf 7453223278585886048278) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3244397) (lf 127551268519986) (lf 3244397) (lf 3244397))) (node (node (lf 1315079681179164676) (lf 9371657643955939688476) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 57729259970569) (lf 7305658327697637818380) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007699) (lf 8781397861293667696666) (lf 1007699) (lf 1007699)) (lf 810737553325326360))) (node (node (node (lf 10403029131) (lf 1135014319756378152) (lf 10403029131) (lf 10403029131)) (node (lf 3288719401) (lf 9298086850338686091310) (lf 3288719401) (lf 3288719401)) (node (lf 981902380739748034) (lf 945833992576712718) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 3260681) (lf 1062939679932645412) (lf 3260681) (lf 3260681))) (node (node (lf 10134659219) (lf 918836589504331834) (lf 10134659219) (lf 10134659219)) (node (lf 3825541145) (lf 8781289765007005958152) (lf 3825541145) (lf 3825541145)) (node (lf 8389369933) (lf 747678909923115028) (lf 8389369933) (lf 8389369933)) (node (lf 3473729) (lf 115462277578826) (lf 3473729) (lf 3473729))) (node (node (lf 10404369013426501148682) (lf 6198808649475800924176) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325151) (lf 1125974681821003784) (lf 17114325151) (lf 17114325151)) (node (lf 1639378441600868396) (lf 111060741341206) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3424633) (lf 9224317900536851087428) (lf 3424633) (lf 3424633))) (node (node (lf 1035927981128999074) (lf 7896026204447548293148) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1486230763086635018) (lf 1062926485121548300) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 8523800631) (lf 945840589646479386) (lf 8523800631) (lf 8523800631)) (lf 734173611149213724)))) (node (node (node (node (lf 1409359877) (lf 1080953531236483100) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289445) (lf 7896017198347805163550) (lf 128104984289445) (lf 128104984289445)) (node (lf 112713566560397) (lf 8781316789903305113614) (lf 112713566560397) (lf 112713566560397)) (node (lf 138004481663163) (lf 1062934182374506522) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 112711552835723) (lf 837765199141748782) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691421747) (lf 9298113888429124780108) (lf 3691421747) (lf 3691421747)) (node (lf 65426781003799) (lf 9224281842053018107918) (lf 65426781003799) (lf 65426781003799)) (node (lf 3326231) (lf 91267384360998) (lf 3326231) (lf 3326231))) (node (node (lf 117110136348821) (lf 1144024269602144328) (lf 117110136348821) (lf 117110136348821)) (node (lf 137451705696443) (lf 7453160220494521352200) (lf 137451705696443) (lf 137451705696443)) (node (lf 1892547) (lf 7305793440084505690132) (lf 1892547) (lf 1892547)) (node (lf 3260747) (lf 16778215542) (lf 3260747) (lf 3260747))) (node (node (lf 103364630364308) (lf 6420178589958019465240) (lf 103364630364308) (lf 103364630364308)) (node (lf 11953868503918762827780) (lf 8781695088973470040072) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 132507192090831) (lf 7748524306153106620438) (lf 132507192090831) (lf 132507192090831)) (node (lf 3539327) (lf 1126010965705277514) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2617434119) (lf 927831144039825438) (lf 2617434119) (lf 2617434119)) (node (lf 97318390243469) (lf 9297942731852075089960) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920481182758518798) (lf 6125057700878335901710) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 14093889002893577404478) (lf 111061680865316) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 25840603750407) (lf 819754099167117364) (lf 25840603750407) (lf 25840603750407)) (node (lf 12685058213) (lf 882787998994300950) (lf 12685058213) (lf 12685058213)) (node (lf 8120901705) (lf 7231799298206673846292) (lf 8120901705) (lf 8120901705)) (node (lf 3473695) (lf 1062940779444273190) (lf 3473695) (lf 3473695))) (node (node (lf 118209782161559) (lf 1135020368882270286) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107357) (lf 8560027915313891016712) (lf 12685107357) (lf 12685107357)) (node (lf 1621361844068098088) (lf 8781695095570539806740) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3375457) (lf 945866977925742642) (lf 3375457) (lf 3375457))) (node (node (lf 12819095695) (lf 7600878297068635340824) (lf 12819095695) (lf 12819095695)) (node (lf 127008023060679) (lf 82472767504396) (lf 127008023060679) (lf 127008023060679)) (node (lf 111225898279994892218925104) (lf 9224434968838395494422) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 963859940119330832))) (node (node (node (lf 109961364504713) (lf 837761900606865448) (lf 109961364504713) (lf 109961364504713)) (node (lf 11142328850567662002190) (lf 9371909852132142661672) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5436448841) (lf 107761669537806) (lf 5436448841) (lf 5436448841)) (node (lf 3285391) (lf 7453367401470543560740) (lf 3285391) (lf 3285391))) (node (node (lf 927837191354310794) (lf 927841589735833654) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 104465954168998) (lf 7231754255613330292744) (lf 104465954168998) (lf 104465954168998)) (node (lf 138003407855819) (lf 7453223277486374420500) (lf 138003407855819) (lf 138003407855819)) (node (lf 3457327) (lf 127556503011396) (lf 3457327) (lf 3457327))) (node (node (lf 84122707067016) (lf 1117024659922944112) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228243487) (lf 129751499767816) (lf 4228243487) (lf 4228243487)) (node (lf 16846266603) (lf 91269531746326) (lf 16846266603) (lf 16846266603)) (node (lf 3244399) (lf 130849803452466) (lf 3244399) (lf 3244399))) (node (node (lf 94569275629730) (lf 7822176177757792567324) (lf 94569275629730) (lf 94569275629730)) (node (lf 128106595147913) (lf 107761535320076) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980582613) (lf 107762474844186) (lf 16980582613) (lf 16980582613)) (lf 900809545872900120))) (node (node (node (lf 13624369291) (lf 819749701120606252) (lf 13624369291) (lf 13624369291)) (node (lf 3288702993) (lf 9298122879135705120814) (lf 3288702993) (lf 3288702993)) (node (lf 981902380672499858) (lf 78073244827662) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3244301) (lf 107763280150566) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 981886984287633466) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 6124985639985762959368) (lf 12416639129) (lf 12416639129)) (node (lf 1794255) (lf 108861583835156) (lf 1794255) (lf 1794255)) (node (lf 3178821) (lf 13556957258) (lf 3178821) (lf 3178821))) (node (node (lf 120407060603019) (lf 7822131135164449013776) (lf 120407060603019) (lf 120407060603019)) (node (lf 96718788214909369626001440) (lf 882780301674709000) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 139104396091565) (lf 130851950936086) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539321) (lf 7748542346939895201862) (lf 3539321) (lf 3539321))) (node (node (lf 31338833174565) (lf 7822338307344378200092) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058124478226456770) (lf 7453367388276404027404) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13872528070710259286072) (lf 84670314594330) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 783715955829489692)))) (node (node (node (node (lf 2483134469) (lf 756694358199435294) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289417) (lf 7822239229252087496734) (lf 128104984289417) (lf 128104984289417)) (node (lf 112713499443340) (lf 82472901722126) (lf 112713499443340) (lf 112713499443340)) (node (lf 1144052309766652090) (lf 747687701452734500) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 112711552966797) (lf 918841538044854318) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638579221) (lf 8855401042256591503444) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134471) (lf 9224317870850037137422) (lf 14430134471) (lf 14430134471)) (node (lf 3473689) (lf 7748524314949199642662) (lf 3473689) (lf 3473689))) (node (node (lf 954862087519248530) (lf 963882483530252364) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094124085) (lf 8781325793804024987656) (lf 4094124085) (lf 4094124085)) (node (lf 16040927463) (lf 882786898744475668) (lf 16040927463) (lf 16040927463)) (node (lf 3457357) (lf 1044942872669356082) (lf 3457357) (lf 3457357))) (node (node (lf 17044242358287) (lf 7600770210677578252312) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111747322053) (lf 6051171644292049518604) (lf 117111747322053) (lf 117111747322053)) (node (lf 140203773255855) (lf 891795197510860822) (lf 140203773255855) (lf 140203773255855)) (node (lf 734173610343907344) (lf 1126015363751788626) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 22541666230281) (lf 963877533244899358) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304812884133) (lf 9297978760649094119464) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040714443) (lf 7748371179367729233934) (lf 16040714443) (lf 16040714443)) (node (lf 17114816703) (lf 130852890460196) (lf 17114816703) (lf 17114816703))) (node (node (lf 81605370723245044522893318) (lf 927840490224205876) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1499191) (lf 13154394180) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 8559964871516177481748) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195173) (lf 13153894450) (lf 3195173) (lf 3195173))) (node (node (lf 963870386419859607) (lf 981901277938794580) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091061) (lf 747672308289945608) (lf 16980091061) (lf 16980091061)) (node (lf 132506789404841) (lf 1125981278891327508) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490145) (lf 1126010965704917042) (lf 3490145) (lf 3490145))) (node (node (lf 270361) (lf 7822320290746845429784) (lf 270361) (lf 270361)) (node (lf 1035945575462789314) (lf 693631311784656908) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132507124990184) (lf 7453223280784909303834) (lf 132507124990184) (lf 132507124990184)) (lf 1134996725959720976))) (node (node (node (lf 1138699) (lf 918841537642201128) (lf 1138699) (lf 1138699)) (node (lf 131404458745999) (lf 8043564137036567134252) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965201) (lf 127552879132686) (lf 7583965201) (lf 7583965201)) (node (lf 3350935) (lf 8781559996377811468324) (lf 3350935) (lf 3350935))) (node (node (lf 82209907429036952849072136) (lf 963877534855512118) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1515577) (lf 5460875831733246869512) (lf 1515577) (lf 1515577)) (node (lf 1126020317460381850) (lf 738671710668357652) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3424565) (lf 137452107808836) (lf 3424565) (lf 3424565))) (node (node (lf 1269787) (lf 1144050655733727352) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 882780298319118344) (lf 12819325103) (lf 12819325103)) (node (lf 16846250187) (lf 7748380190965030502422) (lf 16846250187) (lf 16846250187)) (node (lf 3375473) (lf 8560181070686570725444) (lf 3375473) (lf 3375473))) (node (node (lf 30239724216359) (lf 6862963500321660567580) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044945627757707400) (lf 127552744914956) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16913465556) (lf 127553684439066) (lf 16913465556) (lf 16913465556)) (lf 954852741401444376))) (node (node (node (lf 42334217674763) (lf 918828892922937388) (lf 42334217674763) (lf 42334217674763)) (node (lf 7583703057) (lf 8043618184630142189620) (lf 7583703057) (lf 7583703057)) (node (lf 12544200349672429731860) (lf 7748515294555805351950) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3293455) (lf 127554489745446) (lf 3293455) (lf 3293455))) (node (node (lf 29139004497941) (lf 1144016570873266234) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 7453151213295266594824) (lf 16711622837) (lf 16711622837)) (node (lf 2089175) (lf 129752305074196) (lf 2089175) (lf 2089175)) (node (lf 3342661) (lf 130855977467986) (lf 3342661) (lf 3342661))) (node (node (lf 8043492070650799079562) (lf 9297915697060171284496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548473) (lf 8560181037701221892104) (lf 1548473) (lf 1548473)) (node (lf 1135039063399415980) (lf 891795194289471510) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3391869) (lf 945864781318471750) (lf 3391869) (lf 3391869))) (node (node (lf 31338833174537) (lf 9298113862040845713436) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478159274122) (lf 1044912087283597324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056315) (lf 882790197279359002) (lf 2056315) (lf 2056315)) (lf 878301993364799516))))))
set_option maxRecDepth 524288 in
private def p31318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe241dd43bd87120ef223ac38d08e911de1c6847687ef0e2c1fb43ff87160ffa0f6c1c503d90fe61c583f887fb0e2c1fe41ef838a07ba0f8c1c503e1075e0e181d683ab070c0ea41db8386076a3a1c38720d51bb61a08e668da30ddc37687710da11bce1bb85130e861bca37ac3770dea1bca86cc1ab01a1435e29284490781435603680e30149434e07180d0a1a3433c8688f5b0ba63e7a868c5cf0ba23d1a867c5cb1e9317342e48f4884d3095473c426584ca0df4134467d80ce19f235fcfb90d7d426601d90989fa700d47e946558caa001a832d065075d4336013839a8cff1cd433f50cb89320eca864c20103c9431e26c83fea18b009c1ce50c38766164c3ab8704a18300ec7f98fb28eaf1dac3ab50bf80d6131c1f950bd83ce196600386590d9942be01d90ae8c6718cc3b587570b2942ee24685dea17303d40d58140a16f00e424c90b587661c0e00387030ef61932859c05101a142c631985948eab1dec3aa50af9ff6079a532c16314c93f7e15f81e68e1f0f241cc467d833e00c405f80071fbe19f2351c14d07a21c3c35150ad8c9209f429985b6a1570a2c07450a98e321d6a853c29301d516d632485b48d770a2c12546278662189a302c4e50c8a06ec192860502d20d3435d8626a14b04dc851c2f702b142862aa85aaa13f0e4422b84128d0b144c34281a8a13b05a430282951bf1426e25781250291403e1c680f3201d426636781e48d131a24387c6f50e1d420607c9080a0e7040427690728d0f1d943a08686a12f09fc22f80dca12b13cc83b908f0c51424e1c483d50741424627983310c520624847c7870d5f1d04357508d8a420f8a845c3d500b53ede1c480f71f6d1aee3c481a70cd319a435d5005a00a16da355c1bd029a1aac0c4508985da06f425d80ff0291421e0df84f301fe41da839c1bf20e5421613d878ca10703d4840c06f002541fe1bb814b0dda1a763b8869ca0fb03c4009507b8dda0dda3c6c1bf029a0384341c69d0ee21a0a370c78d0dc141e617885f7029a1dd4350c7410d4141de198818a8e6f03cc23946858d621cda332c6650d0941d63af86b18f1a1ac22d4c5a90e5141ce0a686ab031541c610681d88dbf1b7c155506f829e03bc09e506d811e004a0ecc1c303b1045e08b85dea0d70f641d0502b837a40aa82fc39920be0732355c6ab0f021a6a3b0c6650ec11b4e33486d2a0d301dc0094097812e004a833c3b120cb0e6c831c6f70e01418613f845f0b6d1dfe3c0877e83a3009c1ce86ff0d8607427fecffd03c9417e36086fd8e6a1bf236fc6df0b531dc43c145a78b5214542d3505d80d20fba82dc3170305416629283c0a0af001c025866b0c9541560248ff98d8a19ae3bc866a8d9f1b3c7fc83b09f930e347e4505389460f02828c0f900e6004a827c17703310f061c483c0948329040c5473f8a261cfc241504d8a2618e43c58736a0970cf40878175032d412619b904786ba0e123b7c3650edd3ec61c1837b1f61265e05780ad132d41161998314a0870e7c20f49af933e02ac4d746eb8dd60dda820c5af0b250e8e1c383a28dd31ba41bb503f831a340a81ec1c3038a088a287c2e10a1d40ee1638ceea07301bc05047438cd21d0a3b7c1e905a9198e331876e9483144c35587810e7128ce520835914650aa61a482a8a06b157428e4e67813e066239fc7390e4f1e0439346678cce1cfc28946e98dd21e2e3c6878a8d231dec3484e639cce130c73142a9863e0b8414a8377206a0aa236ec7810db940de1568377206b1b743c086eaa0670c3475f50318a521472817c5570b0540b6144833b03a60912287c3290a1d40ae0c582ad0d5a40a63b886de8a1f0a541a4850f0551409e19d8289070940961cf83e2a047155c28e50218a2a187a349c42d075d195e34986570e0e0ec280fc35d0629405e2ad9016a03b0e342428474a03710041f7501986c206e233dc67b0ef61c4a80bc5250a3940261989008a02b02fc809c6c920231dac33e500f891211d2327c7030c9e1c4c1f75003871a400a806c55b0a39400e0799002a017149478946538cfa194c36481e28c73190c31c50098c8a13cc1bb818b0dd6401e3c086aaa00b0ddc3b087630ddd400e2438474a0030b1c1678ecc8e5f144c397878d0e6d1cae3c6872a8e431e34390474b8ef21d2a330c2bb03b5143e36e86df0cc2198c37586ad06ee143c0c546cb8d963ffe3ac86929fe73fcc1d747098e6a1c227f0cfe107e5194632880069ffb1af4362465b800e196632d86589f9f3f3c1d7465f8cbe1b3a7fdc6cf07663fe632f870a9fef1dec33d4ff5894605027f9c7090e6a1b3238ac76b0e293fc601381d08d87197c3614fef8716105c1d24fed80c6061c00e808c9f83001c7e081d08d171de4345416d80c6061c0b64feb807607927f4c03304aa079a7f3c3c9075d3f960c3801d02151af63bc86bc8ceb1de433a46d98eb21b627f1c3f11fc3001c38a8fdf8ed619427eec0e300da034a7edcfcd07311c6639a87189fb310141f84fd780d60fca7eac42b1fa70fcc7e8c3b31f9f3ee43894fcd8e221bde3bc86f69f9700941ce4fc9890a0e927e3c037059e07927e2c1cf1f87001c7e0c6bd0ef2192a7dfc02300d608cc205818701193ef603680129f7710141ce4fb98ef61c0a7dbc4a308ed1b1e3bd86c69f6b10ac1d94fb38076079a7d8c1c504c1) (ReplayFast.packedGroup 6 0x480e1e58398a403051402551ff89ee47f627e84768da3135c23b42058da208128fdc21303d947e621783f2a3ef1bec38a905ca3eb0fcc33d80bea3e7141428385aaa3e3167414385c4a3df0f2429c83af23db1c243a451eb8a2a17142bf469782620ecc34b870aa3d3135c1fe519d858e46728f3c06d01c643540518341032d47962d080c70b45478e2ad916885db0bb42fb51e184f216ca8efc1c30025463e20a918ea3bb0d0c2bd862ea3b70c140ae4191832204628ecc5190a99475e26b83fd001211d28eac41b0741474e1b685a0a3a3147c2dc85a4a1bb16e42c0431b80623fdc34880bf21ba04c218cc31906f20c6a8e7c035075d4736200842507f5472e29c90f70ae1472621e83fea38f0d6c31b51c59ffe04aa507c037227d27261ad86f2932727340918992932327240928990941b03e426d817e938b271450781671419470e0bc8314a1331264167909892fb281c52480ad12f9436603990d8a38308b42b851bf804e0e628dec06f031a029a8ddc071082e0fea8dcc42d006a3f3c82e51b78ab643428dac20d00b546ce0fd81e2a36308340eb505f804e417a8d7c38d20e545460f99150a35b067c05f51ab83f6453a8d4c2550066078a8d3c0670cb5469643488710b16213a8d1c8b50b1222b28d0c77f0ddd467e733868720c1439603090e4a15b0184856519d8cb207928cdc20d03d946662ab9072a32f00bc8c1519587920e648c9d063075d46462aa85a0a31f15641fd518d85f217f28c5c3410495462614385c2a30f136c8c2c0f908e9460e38183aea3030d948bfc2f705ad45f606b80d1050a03b28bdc42b07dd45e63bf86eaa2ef10141ce83f122eb11e425e8474a2e7061c04686770ca145c610e914922a6075a8b7c0f71b1145b61b08314a2d711e423951698a3e14728b3c47908dd459626d80f908ed458e1678c20a1ef08b487b5161862a187a8afc031227d42061c69080a0a30e34828515d86760a041c2515b8a4a0ef28acc02b227d455e205840517d1455600386f71f75454e14685c2a2a30a740ec514d8a46453283ec03520f9453e01b81e4a23b125c88e50e9805a43a28a6c20f03d91ba63748636a203169414980d29f9700948808fca8437086c8a5c2b103b1452610e83d70a9d451e1ec83a2a28b128c8a0514388f211d28a0c4cf08ed44fe32891250e2a425289ecfc3039944ee30e84f90c3541f6216907c85bb11bc24783a30786442216dc2dd06f60b6a83ed07d075d44e625f86f2a26f028c1408341048d18c631086310c3144d624283a2a267133c24f8476a2630f4c1d0512fa2020e72896c4cf08e942561e19094a2570b245885129897a123c23b51278046339a80dd01b074144968808398a24700ac00b8654a243156c84d511f8b5e14e288ec2cf006e04c288dc31f0de544661cc808b0cf21bfa88bc3c1077e10941e18fdb07dd4456167803703cd444e1ea83a2a1bf07e486f5111805e2c321d5c42b0755443e1f7858d0ae1443635c8376a21712f41f9510980760ec2883c7250a2544160a7805aa2073f341f751018dee001a87fc2d721fb0bdc09d50fb897a0fc287cc3cd076143de0f981d6a1eb08340ea4fd1806a10b47e883eea1e741c410682b703da07bc1b28384a1e3051400b802b21df04bc7ff8654a1db00a432d50e9802e1972188c31121d118f62ad861f0c3a18f43168384a1d70ac410581d8a1d30c4c1c250e7880a006c1cc50e581b6022a871c0390761438624984971a99425684a83bc9f97101423e8fcaa1bf00640e650dd891e10941e050db84e641ea865c02b0cb5431e12e81eca15b00a406d80150ca219dc045509f870e004a84dc3870a391b5e2ad83890a4a41ca08dc14f0235192e36b864aa12f0e240e19082a12b10941f7509180e603d4009507d87de41e61e18401074141de3268fb90761409e01a9026a0e7070c28e502b88160fba813c42d076540262d98a418ec2144a4d7c48b07491a8e25c86a2932f06f45204781837a42523bdc32920551de632390788edf0bd43b7450f837a143a3b8c03921951dae25a90728ed306f48484763932e26ba3acc1bd20111d3e03b90c68e8f06fc84d474589d2427a313c6450c4d1d060de90768e6b01bc83e473385f6409a2fcc6470bf117d632385f4831306f40c4418b837a062a31ac6430c6918de32186368bef191c2fb40e18382038206ec1c101b916de32485b6829b06fc0a64149837e05220a3c1bf028d052e0df814a8c4b191431246298c8a18a2311c6450c4516ce32485b28e1b1d0439946e78e821c3235cc7410d711976373865c8d4f1b9c35346978dce1a5a33cc6e70cf119ce37386728d2b1cd434a46718e6a19c2392c7630e491c7e3b1871e8daf1d8c36b46d58ec61b52396c7710e591ca63b887288dc71dc437147318f021cc238ec7810e391b963c086e48d4b1d64352468f8eb21a3a39ec76b0e9d19de3b586768e771dec3a3466d8ef619b239cc7790e8917563b485d48a271cf428946f18e76144a377c7390a250dde37883768c971bbc1bb40078c96001a32ec65d000d19363268006a0d70e1c7de41a5837606920d3c1bb034d037e0e080de835306ec0d4445b88b642b2830c1c1212d399e32490608e6f0e3439b43a1870e0e821fdc38b07f50e961c383a488e70e342394471871a11c2237c38d08dd0efe1c483be8777)) (q (ReplayFast.packedGroup 6 0x41729a2c71b22f54d0e1e48ef0a683009c0108bc4a67f335c0798e5ca677008499d533d80ca44ba99dc3c922494ce62e98cfaa66f174c9855313833e4c4a99acd8301de34326f7cd8301ea37ba5dccbed01ee2ee2999d2ed03f64cc636286bd26114cbe1198fc0a65b34340788deea65703c46ee517380c645ca994c5cb1a254c9e6b480f51ba94c962078063225d4c8e031865c97832f040108e328ecf1d9c010801d1a411d9e5fd802517691c3638687868da70a342e34207840e1b4c3b35321881e1c3a98fce8104662f2a98ec0610cb54c6678e80f326314c6e24c82cb0d2d4c6672280231a0d4c5e218931584aa19f295ac47925694c4e24c8130a623009c0128cce99a30094668530f89ba0ffa986c5cd16b54c2e2e68f00a613008c15281cea60f173470751938796464a982c5cd1f314b4e01792d2a6074b74980cf0125ff173476252fd805e4492977d1e909ae4bba97dc2a51f814be62e68e64a5ef009466f52f59c9a173473652f39e3a17347b652f18046347a977c40107fe44bc2128479216a123c23751cd87921c2c37f83af239a4a220b3c4312169042e0b3810aa34f00d48d352ed858e46aa88ec6cb22394bae0718054a5d300d492c52e7841a431a0eac219055e0752972c06723054b8e191876aa5c307ec7f552df9b1203bc68852dd8ba64b6e2e58ecca327464c90152d987922cda96bc5cd0ba239ca96ace4d0402387a969c039162145be8b78f44a5a3174c967c5cb1e494b362e58e52a3db0ebc8f6911ea57700bc95d4c8b98d6173464552cb8ba631aa642c5cd19094b262e68ca4a58f4b0c962c5cd0ba232b2961cc790b9231da960cc6f193b173464e4c9f8ba2327a95fc5cb0ba631da95ec5cf0ba631e295dc3cb075d4a3626192a9249544de9468058a1ab038c004913721a94ae60ac8054a56f0f248c99288a56b0f2c8324631892a00e41d94591873a1be437d87550e7a1644318856ca56311f41e480250736418c95852b398fe172c64252b1892a438a957c19701414ab60358c30a53b101489f526d851a0a4c052504b87ae016a53fc3c9142929f62029124939306ec4e44a19a096029a50ac039253927a620e80a693cf0f2c93649c793ce27a44e38167143127a60b489e893cf279c53f81631429285e27e83fe83e30d7c0f84a1386d216aa4d9c6ff073526c653e8a13024a26c24ccc999142e048c4d949998252049c4cc52ab850a03aa121c24304760e12954c06b0cb94a9e27c85a0a54b135c951d1fd07fd4a861eb83bea53f130c0358fe2a53b01ac83b529b850e098283ec06920f9272632189c8a21b06fc8865279896a49e2520c649148141fe0df907ea00b070480250098382402288cc06522314a661ae82d8a46301a4918519d806e467234bc0390d2d45c629091708d4706fc351527b85c649ea91bc027246d3f460348fd08f030cc43c04779837e1de2945c51f251516ce13f85b2a4fb09cc93e522f85ea48ba8c7c415231d491e0e19246a52f03bc0094fe7806a3f9a872c01521c91da63228768a47713cc91d422989160e8a113c2290706089a914c4bb245147462aa91d0a3d3157c8f451d78abe475a94ac03b03c5452629091488e9f0e343a7462789e6189a3a0c4f30e814a4e29483c0849b148412652918a520efa947c30502b119860e18660a51b0c040ac503187120714818528b8b721532944c3c9237d4a1e2188255215d4a161be838305a916ce22f80dd0d0e16ca941c49907611d5e3ab86c8a5030a0413046eb837e0bac375527f8482075a93ec58d0b6949ee1ac84af024e17c40ef814b05a61b8434c52798202053424187270d3549de010912ea0ff12ec178907ea4eb13cc314500584fe117c802527389ca188a520c45f1482399a938c5550a3927a60b089e8a4df01c41fe526d805e0ec284dc51f213549ae2aa85b90a3e168a8b4c55522d1110e22192448b6709fc2d9500984fe117c80452698ab201c420c83fca4cf08740eb5265849e033a2fcc52d0bf1498e2af851ca4c301ec07042d18dc20b4292fc6f10e5a126a886c12305ca44340d450a3a4ae00ec38583ae8c9f03cc07b82130a4607bc851805a875710ac1d183a50786100432783aaa4bb016c075525b851603b292cc0670cb9495e01d865ca3eb10bc12a91f4a4ab0cec15e52538002067c09552518aae18ac30e524f87aa0efa901c01b24054936014842f1fc1492e38d83f2a49311e408f5247849221fa846c3c1211a0eea922c55d07fd463e8c7924389ee0ff2920c20f0a9d48fe0c481a50d621aa283dc69d20f548f61ad81a6a4770cc431252398cd6001a91bc6f70d7a0e6c08181cea46b0bec17981eea46709040ed424d87ae0ef2124c24907020932918c035085a42d288cc407223148be17981d89fcf10c47f3522d84fe117c2da468385e212ec0a5868301bd48ae0558357035148a617885f6847308fc11c8384a44f08dc11e8384a44b1564839522380ea10f41fd50c78a4e431a910c5230a9d487e07c8ec4a43b0834291914d03b246c490dc1ef06ca0bcc8ae5215a42a486690c842f08623ca290ccf3b085a3cc290bc62f0bc9485663a8c6b085631b2909c5a10b560a1c2e3521189ea0f02907c407073148360ed82fb03ad1a9e353871aa417036c024520988360f8a903c20d24093c7e79683cb1e3d48160eb833b03b1) (ReplayFast.packedGroup 6 0x35946d7802d22e22c82a01c02b006e2d248b88eb4a5eb36ec01b8ebc941f11a4507852125e9283e0128469141e501472493631c9a4f04202913f0056500c5975405941e009407b84690b9a4f14202806b227e35540158e6d1676500e1eb864e941f00949ec8e4926c6387c9e08405141d4e560159394a40300ac9005401856e076a9dfc02b277d4ffe0ec81d7240a07bc0f692350502092c1b29226a7fb17949f9c5df27a70bfc2fe43b9873a0ee48b351178bfa178a82bc02b028a0f3c82b5095a12a0e627a4c40500d6445a236c009087a488c1ff840108da0e641e183ba995b351c1638dd08adf0c347214469a7a611a4292856f1e8a17347ce456f88d214a49e98cad0b5e4c2c7258e8f266a34347a382cf057619840ec822d03e6453c36287390add11a6234800f002214742af8f4927a703cc65691c1a75a33ca656d1c1195a3b127a4cf491e014706656846900124f4c28a852527e647042b653f3804a00242d793af0b2347a42008590a7a732b4234800f002214742af93af9d9a4cae2e48ecea62b394c2e48e54995b11a498585d10b9a00243a685150a4a32b48e08fae995b03dc294851501f2009400485af195a100478b85918a2a135c1ff8425077211bc23c8590995b47a491183fb1d7a36ec70d93151959470626b93748e9b17442e68011001e14742af8f1688d31d3476284690e9a402a8cdcd150b92344a805c0f319e51d3623485cd201610148cd93af0e9a14942948eaf1a6a3e7407782bb0cc216bc6d581d9045a0b1c0f9857127a6453a3a6d3af0b9a0044007851d0e9a43442ad8f9c8e9b4ebc20285cd1a6a03c43a6806b1c1d46de9958cfa8e9b16bc15d866103b208b40f985710e9a1d4439d8719212a447a8cdc5cd1cca03cc66f500b8b9a402c7c7456f8e9614dc2b785f30c421782805c5cd01e634c2234d00b23364704234806b265911a623485290a4a00948db8f45080a03e47ab8df51d2a45bc87b8037059e193489286c70a66453a8dbc4690a5216bc76280f91baa03dc7668d69080a009473a90f7806e0b3c954864d0ea61b1c2b890f7229d11a620280250022003c28e846927fa4fcc2d791b6a7fb0f0c9e3c3bd09fa0efa8dbd1b71e8911a607c846900d63752234c0f7001e004428e8405004a44fc23493c70ab64b0c9fdcd8b0b923632961c03700624fe422492c2a7f33a642e48e96a78f45bc9e3803716d643cc74a520d9bee17246fc456d9eae17247ac4469804a101488b84690a5a16bc9f983c3077a10941f787110e9615c42b6822d0c4248349fac5fd0bbd47068058e30a3373b0c805c5cd27b24ecc8cd900b27f142f601b82c72179402e2e693f500d6101401285290b9a35e48058e850b5e00dc8ce865d03e61d4c8e081d6a33717348cd93f99e024fde2e680f91bc9466e9d985cd23364fd607b8f00a3370094202806b227e17346bc93c7006e2d6c74290f3a1d643ca161c2c30bed43ce8d8919b050243ca9f9c3990df21bec39d873d2395365e6cb80ef01ee34926cbcd9701e632e29f8c5d327df17347bf53ed8ba63dda9cbc1fb00664e5a9f5c1fb26114fa62e68d78a7cf03dc6bc53e59aee03dc77f53e3963203cc57953e18b9a36929efc03324b132762e98c9ca7bb174c9edc5cd1f1d4f662e68e40a7af03cc9e653d584aa02fa98ac42526294f4e3a586c4a7a331bc07c8c32a79f006c9e353cd99a6173466f53cb9c3e173471653c98b9a2cea9e3c3cf005644929e2c5cd1cc131162e68c44a7870da416c53c180d63b0a86ac41d21a94efe1e79200a77b173478753bb8ba217347d653b98b9a34ea9dbc5cd1d6d4ed61bf8158a767173477b5103a20646fa9d8c5cd18c94ebe07993ad8b9a340a9d5c20326114ea62e68eaa98a7173462953a7880246fa9d2c5cd19514e8e5598376a7431744743539f8ba234129cec5cd1a614e6e2e68eeaa733019c9cbc65923514e56035929c9f3717347cd53939b8e17346e853919baa4e3e2e68de49c0f17347034cc99992173469a538d86fa091a86ac00901c643547eec0cf0a0a3f729c5c4dd07f94e262e58e96a70f172c79e538580562b8a9c1c40f00c244ba9c0c037225d4de69bc8deaa6ff172c63b537d8b963cca89ec03722794dee2e58d28a6f303c4684416f8d4a05ba9bbc425017d457e034915ea6eb10e41ff537386ca09829b5c43d26d5112600490d704ba112428080d6a6e300c492c536f858e3fa29b6c30d1dd942b611990aca6d748441ff404b80720f340a2820100954da678e80f31a0d4d9e10081e2a6cb3cdc0798d0a9fb301ac2618fd8a6c7392c07b8d4aa6c335f407b8f1c9e83361407b8f40a6bf360407b8f36a49701ac21692e924954d766c080ef1a154d6e7a080f31a1d44f60fd913c9bdf37bc07c80f71a894d6607b8ec4a66b4cd407b80f319694d5e07c8dd4a65b487c6ea4fd3885a3f4a664d32d01f203cc66453558b963d9a9a4d35501ee4d229aacd7101e632ca6c8cd9101ee03bc68d4d919b2203cc65b4ceba6aa03dc0778ceaa6ab357c0798cb09a6734cc07b80f3197d4d4e6b580f71da94d3e9a78ed4a6a319243238536a69f03cc67a4da98ba63b52699cda901de34ca7e6cfcd0e1d4d360de81bf020d35469a680f301de35429a6ccaf01ee33629a5cc61218e3c329a4c0ef19f53f3e7e783eea68f00d492c842d0e36))) (q (q (ReplayFast.packedGroup 6 0x17349ca50cb85ea0b5a864c6591fd1412e31585e49d5b067c12a8a109b730b247f4431b833e0c6a603c02b028a04ba099cc0725420874099904a9b1b00b48644ccb841e075a652c48d0bc931e6035806719192eee00d90ca972b17445ca474d83e649fa33cc011001e408a2c8c069249911b62618eac8893101c5dd43b98012112401386790e9a1454290930301f216446528ccb0b92363401b82cf07723d446fc81fb03ca1b3437e865b08da019c63c43b98b22332c0048449004e19e43a69303194a3634167803701f2148428a84d707720ffc37c86ff087a1b1c32e914f03f631c40338df09b1b148429485251d2a3a449f393f899973b34652c591260603cc3a685210cf2112401380090ba217346c68ccb194a4e7c9998fa8994b00dc2908515004e135c1dc83ff0df21bfc21e86c724b24bb46524d8d8a4214a42928eb51d724f9c75e4591a60603dc230874d0a42149433c8449004e00246dc916f1e82362c2d785c90b2236326dcc5210a4a17442e68dbb1b7236bc9f3c5af0b214ea66b285cd1ab146de0339396a2bf4ffc76250d58ba63c023a6c6790022003c28e855f275e1d3433c4f498b9a3c5a709c5cd1b4a34c49998f9099d74ea474646798cf23b0c9d98679a60603e422480271e9219e467585211baa01ac5ff80370c9a1b1c76691b71d8d2ffe07b8d688cf33d24202930301e6112401385cd0cf214942908ccb00d64f9c01b919d224a194432681f303f607e41e186770d8e3e9c69c8b991f7e4dbc02c8bff01c63292665c0f701f211846a38ccb2666384a7a4cceb0a5239d42e68ceb0a523a12675d3030892009c33c9357093e3d2233cd40f22be4c0c0798449004e0e3ca08909519d619e42e681c70ac647045ad8c651f7e43545f25411a7ee4c0aa07d30301ee35a498180f727d1502e2e685d31d5d4ffe99b92daa7c71b340f243b98a2a135c8f483ff08020ee284ac6ff0e364252656c2cb19594f5e008800f20194f3616382cb1d5d46de16791aaa2bf1014224802722bd383e8db80f301f2331a665ce0f01e603e46654e0f9c1e03c469a5395a72a03cc07b8cc2a72b36ac0778d34a2b3019c018819f22b219520b7c0670062067c0b78654a64b46242a652f58ba63b328e5cd1301de362a8b8c5cb1ead45667ff8130a21f157c1ff50358b9e3cfa6c2c5d31d951e5e2d791ca8cd318e40d486690f2d35466198df7059e3fa269bc5d31ad1112696e84489a1f174c9c34ced80424c92675c01b2729301e10e83d7180e165c8254cbf898e0fc2603c21d03b204348254a0f8b9a2e4a224c44926011d4e24685e28bab4f6c79b4597a51e1542234c6f50ba9112623480f30ea611242908d390b9a4d6a224c4490ea6003c008926301e64e7c079800f0022498c8cd4449a21e1d4c07980f708d2158c2248d51197632fc202806b243633ac50793e30b2e45c2507c01b005a44fa224c75301e6158c68784490036283c60393d70b2e03cc66ecafb19af173458345978022003c2cb851c980f33748b88b04941f1d4c234935b01e6283a224cd0f0ea603cc234856319da34dc22493ff180e4e749b24c0781e60044007840500d644fc01580370a3a165c57b444999ae1014035913f006200dc6038449199d34de2b18cdd1a5e45c4202806b22b22c12676cd2d1a6e1014035913f006200dc60a844919d9343e3a980f308d2158c2c39035003636146698d0f22e22bea6c2d0350036161c3a980f30ac636149eb917115f140d62c3875301e611a42b1903519a64d946879171080a01ac8ac8afaa06b161c3a980f30ac636149d9840500d644fc0158037279a45c490d8af69b0b1d4c0798469141f173469c475388d21d4c6c28a0f206a4bd29b1c5cd1b7140d6008800f20694bd60078011141e11a43a98d8524c615b46c2800f0022498c961c5cd0ba23eba94ec5d11955283e23487531b0a283c8874d858a4a14847a685cd1f4d283e3a9802501ee11a42b18011001e4bd450793631b0236246c293ff080a01ac6ac913f005a14742cb8b10941f4bd43a9802508d200440078a0f0a3a502ca07855b27823b3496185c9253a3cfaa07c56322e22dac9ca8f3aa817003c008851d1e9a502c2ad85c91ea14bd63a980f70022003c97a85cd0ba214746dc855b1b7550362e68dae8b2f09342cb9148a12b10140359094a8173e9c7c8840500d644fc0188037194a112475a52f58ea6009407b84690022003c50785cd0ba21474a05940d0ab63e5c202806b24364bd489f540d8ac645c47ca93951735502e7d386d71f51486e8a6820f03b2486c0eb520da41a386e2e685d11c351d4e23487530a423b1c29094098b9a3c223a9c7530022003c931874d275d50162e694038ba23c5a3a9c753221d48d62e68e12a21f03e49fb8dd48ea711a43a98a0ea1ef48d48ae4753804a03dca0285290a421d4c6c28e911e9e3ce401b82cf080a01ac95490f70c9a1c6c36383ef0b1a079a3a9c58701ee158c2e694031b5e3e4475a840500d64aa4163919d0c9a1c6c3a981f30d8e075c0f3822d221d50162c3802501ee158ca028ec3080a01ac89f94091b0a45c4588802d27fe3562a04c02b006e50248b893ff167d502674890f316cd501e79f85c91e7950162c3802501ee158c2e693b3080a01ac89f9403280a00ac6d793ff841e4ffaa02d3ff041e08345cc5403a806) (ReplayFast.packedGroup 6 0x2bd466d83cf04022162297c86910d614bc42c52118a36146421c921128795426007800b036205fc06b817d09aa0d7c19c8316aa0f23fc2c788969b7f003c00581c31b7e519c0c055038016070c12483352a05423e8478188a48f158c119840b248d54160138fbaaa07028c1458246aa03070c19a82448aef0d0c0e18577051a091aa33c00f0016519aa7fc44f07ce10d2a7ec1c50502098aa7dd373115553e62e98b4aa9ef00dc09554f5a9d636f2a79c5d31e055046a088f02a9e3376c2608ddca9df1abc0c454ed901e0e4440354eb977a08cc6f054e980a640f2042c083010a21faa73c51b038609242be828d0489539677984071db1538e0e282daa9c32d145cc82c916cd537e13f80de82ab0bf40aa54dd81e6121c6fd508d89ee4232a6dc4f7252526c6004814f0232024c1a089b0a02f00340059016a02b00cc88a819f202952d609d94b502815366007851ca9af05fc19b8316a0a714844f7c9ef20a5534e01b94d2a9ab00dc16394d383ce1b2c09854d181de053c09d54cf89ee11daa66c4851bf5532e1c69022a0db0e240e19267043a04cc83694c987ae0162a63d2bf18b9236646b88d900254a567fd9294a98b0ccc1c254c3806a4652a60c0212909110e03a8442a4b7027492d54bf83ae07641d083a30af252f62ed8552a97701cc0d8917c8e0700d438154b989263f42a5bc1ab217204eca5ac2f702b952ce1b280d4a9630f5425183bb13df13dc7db4993932627baa57c55f0da2135c00483fea95b10b482e54ab8916451aa54c14522461a3c08354a788024a7aa52c401225d528e29e85fc9fc7131c7f154a1898e05baa4fc425216d527601a865aa0570194815549b80c641daa4cd239009141560fc905503c91b3e7d9803b0d9d292e2178fd6946f28dc52580b91411525e2428422a92b009432e5493804e073a329c65301792a062158fce8c2f185c28e4a2394462a040928a1a9447049c0918a22a923184c18b51cf82fe0c52381c703239d523e1d083c3214552361c49016a91715548394693806a1a4aa44c43107655086016942092d701144b55487a61e0c52a42c3c920cd520e03a80d6a903155c89d547f851e03b2625cc4d18a210ac625507b83a617920a3c1bb02460b9483d8146a8fb0dec1bc82bca7c70bf408881589efb0b8414a82aa9c130e842464e0582260562701ce051c063df47bb4e059c123e042638e049c13130c2608e08a0d30e2c834531d87ce138c377924d8e62132a1e8c3a907a147be1d48436a31701c400950478c5617824d8c9b103251f560e282d48fa71f4c3ea80128e1b0a2c12241778e1a18920bac17702ea004a412c823104a004a417c82d105e004a7fcc09921553dbe04d81989ed3026c210416b898605aa758c1c91b7d3aa601993e31d4f00cc98e4ac78512462a560cac10b962b1a3b9c52921e51b561ea82288bcf2aec2e68ac6846b01c494b407f807607ec01383c9256e47bc75383af20ca1c0438586bd0e72197c0e7853b03ca0c9c17384b3214601fc11a87730bce17da11ac2790daa08d2753d2b70ad247ba731c357034d397610083cd2131380617990469bfb12246fdc47509ea11ca6e9cd8d04023fe492649b1833204624ccc9991361373e08a81589b8337046e784c3098a3da26e7cf6f098e3d926e0ce011bfa13046fd4dbf9b9e370c6e084c11b7d373e73184c7098a39726e6cebb1b9e131c754446d88da3ac46e684c71d4d11b623684c50982372a236c46d1ba516762ce9188a8f704440cb5479852603a2a3bc36528eb0a1c1c25473828a005c0845471890a11ca8cbc3cd232d51be2ef833f0579159e49292470ace248aa36c065080e0fc2a35c36705ad51a628183fea8cf0c6418b836102fd51960e294639cea51862e68e84a8bf003c005818d02fd517627a8a16a8b713fc30f545989f211daa2bc8bb117e0ea4461545582fa13ec0c05453882e0e82a28cedb04aa39daa27c8ad10e6159c458544d838a004aa25c5cb17c9512603090c8a88f095476554458a421472a21c19d017d510615d81d8a87f1484784510d86a64432025c01700953f4e0348fd2a87b01c49ba532180424c8293cc4ed24f129060e08a40a013192480450058c92401288cc021223147d603491f4a4c70e2c93141338a4204ca900c017240115b6961856ca54b157c95247818c8a1e02a1dc1c521014ab603492aca4fb114c93e518f8ab2463a9c5c07727154c3e03b930ea5431484950503781c601620ffc15b023907f60ff81fd206d50e60c6817ca86f019c62f543587123ef2a19c557206150c61448343049550be19a8314a85b18ac30c542b840246729d3c3c3274d482e1e78203241550a60438048a0b3002c28e443b88764162a13c401084a0fdaa12c38b0a46071493154238a46084c0f754219f86437aa0fc3890025507610e81d8a6d701d49b5443d887a0f02817c62b205d28662e98a188833002420c528d80d610ac946541b80663092a0ccd7f01de34229c5c55f27154c3e2af930ea6fb174c9be541783b2076c1059226a82b06ec0df812a8e9b1d345f954138522170a991c0212645486e291921a9367495c4d9541189863be27bec4c51ef94f9e36691a8a39718ac2be4beb80d201845f54fd789863f5a50cc5cb2395106693484190482286491953bf8b72153a9cac4791fc9493601293bea29f)) (q (ReplayFast.packedGroup 6 0xa94744410580f6003c00581c3030a13b405382470c560c5c35581050652062c3b586ad0fa21f4c8148f7c8d571f3c97188b88d431a8445b889310a6077ca3246a180aa00f40e286ab10aa1f2442787f3037e12d4081835101320534426869b0d420c9c13686dd06ee0aac55982c915691aae0e281c305421f443e287cd03be02643e581c9199e11f471342a1838a070c0df84b50206053434d86a10dba1aac19386eb0ef6077c67282a1199d1aae0e282ad03921bac13786ab0ef721dc04c87fc8dd721cc04c87f68d57077c1a893a2840b01ec007811d00aa00f40e281c311b6230443187df123622940df826f03be0d44355880f013222140e4832715720812355c32901fe13c40c58ab3200e1baa287c5fb060a0c0c02d805505f20bfc47983a507b6003c08e95170bca00f428d81c30a320b7c1bf838306f603a4122819b2446111c82c83c12a12030c27a84ff094a0c5430f850f104a1aac460888510c61dec49f48258fea1fec3f988150ef707246df46ab807a13b4196877b0f9e271c25a81010d551dee196805b0786015406c803d001e002ca8589210ef6222c88c8877104a1f2c0918cba924313b43e48857103e219c25a81690d55222ea8581c3039250f2287c3a529263704470888b118a248447b893f102a09d40e480892a16143a479c00f023a016c02a9517007a070c16f837f070623cc0748245033629841c783d52926499409e8cd91276236c46088850fbe203c09380ff039232ba66cc00f027a070c66c92790ffa1fd43fd88110392542c0938cae99b3070c3e787cb0fc2542c0e48cdf21c23362530c51b0a320f6c9b5841e91e7179402d8055007a0b7c1bf837b00f6027404d80e31f6252dc90885750c560c5c47988630f92214c42687f3064e1daa479c8f30ef61fdc3fe87f50ff6205c3e2880104e60724a8594d68ef713b4196876b0ef50cb6191832d06522982479c8a511b6230444289410fbe203c479827301fe0724a6bc649037e0aa2a5bc00f023a545c02d803d038a0e3c1ea949324ca04f4a5b88a511b623043ef893b101e077c07f94d6a96f003c09e81c5296e1fdc3fe87fb10221f140ef950b29af049c65854b789da49e43bdc7cf0f96542c0e4877aa927218c3e492790fe549962808139094d41661c483c10a02416406b50cb838a432a8adc1c302220af280dc00f00160c641af94d6858b4a6c2d041ab9d9a43540d583c303863904a32800b058a340c01195151dd600ec80d848f09fa41dc032806917ca3194250850121a6546280dc00f08ee3b342679402858b3b342e88f17099e403a0d5c2c50356003c97a8f010b2f122423942c589fa0b120d5c2c5084a3b340e18e4128ca002c681901b0b2e3bac01d915b00ca01a40358be518ca3794071903703e64cc416394931af2123c0d5926525294cc699881e4a9270afc16390b91af1456ea3285971dd600ec0e18e411a06008c76682c5084a003c92b90b50e36123c1f984bd08ee43522cbc2c528ca524c2cb803322b5524e162806922b7111c63245978a320efc80d81c31c82340c0118ecd054a0b1421294650cba001c38d86bd07de10041d08edd2926174c0f981fb1e02016c78484a30b2d406e0e18e411a06008ca328b5b005a07e4a5b8c6500d2193480d86c71dd646a48ad8f12a96f2d6c68182c5088e3bac80d806b296e379280dd465005a070c7208023058a1094851865d07961c6c80d8edca96f52dca8ccb5b038639047668d03054a51940e282db1af20b1c0a288b702aa1f42a5bc00f09fa52da509c00f038a146c28c813b230205042d583eb85ee0da416b42c58a320ef4775800b0a360b14215842d1e2631941f5824f23e6035a1f5c2c50a320ef4775842b085a548463294651d9a003c1f5847714263c040ce81b51af21254a6a43eb858a14641de8eeb085610b4a9083eb09424bd478043eba8ca3bac01d8ecd0386390400781c505b635e425382c708ea23847d9951907d61962509cf131d9a51940e28a130a120b6c6bc95252a39548628c83bd1dd63b34a3281c509ea13ec50982db1af20b1c2d6c8dd0752233a162c519077a3bac0e282c51e2616b427a84fb125e20dca9191812a41548ea32800b1142035c12a8c648b5b3c4c28c83bd1dd6519400585ad1142095463280d70a02141ca9145ad9e2614641de8eeb001e071412782650b5a123c23b95231e02141c24a91811af116b6a32803b0386390428c90c3252a16b40f981fb0a9e3c22a91c00f08ee24bc2848f01036a12546bc42c58a361464a9189312a4a0b142d55525801e18ec27f8f1708ee130478042c5849e548c49885871d9a519428d85190b4224e41439525091e14048578837058a0b1c31c8d790f2a128435c8f0109860692a92c00f038a11dc49785091e020dac24a8261036a35e2a91c1c50a36146427c84f509f616ac4979181106e548616d8d790252235aa8fc28304c1456e28c83bf09fa456aa8ec2c711c1546e20d83a4aa33009c0118edd090e340a509c00f038a002c28d8519027605048c082f701ae0b5c5098ca8a303003c0e2813b23020502a8bc00f1bf554560078519093e544ea6783c0aa23152c113550f838a070c2a48226aa1b003c23b88c507ce4fb69f68f28aa17041408187c4a8df070c17e946ea4230f6c908841ca87b334c2e98cd899ab07140e18ccf19aa) (ReplayFast.packedGroup 6 0x226445583a91c05248ea3289231256077c4a9891b1969254e16382c9198524ae42a8045119d248e58085cf16111aae45b88531176224c02286aa9117041419485fb0a320dec1c1830505f203b4075876b07820f84007813d06fe0bfc181925b013614340e2800b0a36035c34c8263111613e431d946902fe209449088c528ae380a490c0ff1965222e28d85192426479420d857519491dae00781c50016146c28c850109fe04e406b84a704c60ef490492128a1b003c005851b0f9e1f243e581c9086e140427f84f507fe05fc3f283150c3e36fa21bc7dd0fa2003c0e18519078204f43f083e10fae0ea472d8d4d0596391a194c1050bf6003c28c830305fe0be418282df06fe0dec21b83a1077a38242f2850d0a0204f43b587d10f9e1f5c3ed87df0fc21f741c883a90652363c1638f188ed714641de83a1001e04f43b58919111622ea48cc1c50386234c48d804516862d8457e8b3326662dfa3b5c519077a0e84a2b888b0ed61bac0cd8099114a23cc48c891b90aa049c4324919838601140e48b3519aa2cc49588b3691e722041d48886911707144678859120e240c09382a10206222c66a450d8a320ef41d0800f0272129c286819b0132143c34c881b28ae229442c8903118f21ec08181c919a922960e188c7075221844528880918f070c4328887114b01140e48b0a9037129c34c88d3118d1a6647988dd024620f2287c00f027214641de83a10fa21f5c3ed87df0fc21f743e38391075204a46c7450d8a320ef40078139094e1a6428794910a19143e28c83bd001e04e425383a1114a231c469899911e6206c28748f3824a049c41548d39b1e36641e78b14918f129c0e281c31446216448382a11a9a07e458a48a58a320ef425383a1038a515c37586a10ed633545118859120e0a84445c1f915e51a660078139001605fc18a850d0d32515c35086eb0ed6233c4768a23052a32d23b5c81b0752218448c876b1255206e432893b123a1dae022839124f11bae40188110752202a350c10301fe203a34cc519077a146c00583fb0d321a8445f950d11791a8607f850e8d334dec692450f8742200ca76880f2a16345a286c00f00161f443e787db0fbe1f843e387d30f8a13a4a85835302520c8c0b0923e886f04142fd800f038a002c28d851905fe0be4182837f07060dec07680eb07c20f8c03d80a9074e0f041c783a509ea140427f85d70c32035c18b82630306161c90981970ac6051c27384370fca1f1c30287d289cf23144148605117110de19584e70e4610dc31487850f0e1c7c3579087100e202c2278412886f143427784371231139e195877f200e18a484384ef100d051e47388c90fd2254c42388fd1036139c1a981230646058407f923e820b17ec00781c506060bfc17c830505be0dfc1c1803d00aa016c08285d70a1e051c1ed838f073e12142459265027a1a84375876b129a1fa44368127095e0a840a581df0d3222c43588fb1018602a4423877b86a606a23b5c05506fe0e0c195877b0ed61f6c3ee84ef089e2214445862908261c7c3c2488b8386158c2b2856b0b8e091c4d64885838601ec122819b0f9602243e2477b83860dfc1c1892f123a13bc227877b0c521e1438f841300f609140cd8887011220423bdc1c306fe0e0c2b185650ad6171c1238a668ed706fc01e81c505be0dfc1c18127095e0a840a5869b0d3a1dfc3b584ef09e6217440381df033622740718fb08ed7191437886290ac6171c3b5891908a6248a3b5c44f08b224ca375c1c30fa2234c47388dd11ae06fc277844f0c8a0cac25786ef0efe18a42b185650ad6171c1238a628d43003c005851b06fe0dec27b85050a0618641fe83170306065c3b586eb0fa2225446987fd11ce2374470882b09de0cc407f8357024a1a82375c00f0016060c44286ea8ed7031c7d846eb8f9a1fdc45888a71156209c19884f301fe049c1a986a182c648fa0a3c05b00aa00f4007851906fe0e0c1bd951521161a8424680fd023206143b5884f112a1f34458864506561dec1e08505088e03a441386eb06a609d40a3477b9162002c28d851909fa13d428084ff094a16ac30c88ab01ae209c45a85c50c0203a47fc8123289e026c2c18db68ed70614a8a800f0016146c44584fd09ea140427f861907fe035c18b80e903061deca3281df0ed51dee0e1877a91170614a8a851b038614641e084f70a0a140c22380e9087218647fc809b237a0c5c442877b90aa1dec75888e0910b146c30c86ab0ed721b4433881f213a215a355c1c503be11b44aa87e524f6251a287c05b00aa00f428c82df116e1f3c42988c90a1e0f6c350889303be1aac1e088c30a0649ec46546ab912623240e2851b0a3213f427a84ff0b5622fc30c88c51196163c3008eba8d43071428d81c30a320dfc1c1837b1f62098c06380e326d6435c122904309fe160c909450f8c8a1f3c0df88b7007a003c0e2839f07aa121445e926509de04f44618127095e052c34e82a10de2077c2278459112622fc8f888c68543356c6b284931abd08161ed951509190416182830300aa00f42fd800f038a0bfc17c82df06fe0e0c1bd85e52a2e047447983a50a1e038c7d88205020a1a8415088b71126214c0ef8e9d0b9a3a22150c055007a1aac3e882a110a91aae19486ab0206347c1648d068d571f240ef87cc865307140e18e2119ce)))) (q (q (q (ReplayFast.packedGroup 6 0x8161028177028e04142fd800b03860bfc17c830505be0dfc1c1837b007e1eac3d487b3065a01ec35587b1014a113c12385630f6a175c3df8413865613bc31483e30f0a0e3c38f84128f6b1ea40df85e50f6a18ac2bb84b509d20c5c3de87ad0c9209f4378c34922351aae3d987ab001e070c28c837f07060dec1f183e1073e37ec20d83c10b8e091c3b585010f7a1e947d8879f0c9209f419387a709cf02e4886432d8f5207140e182450f4a072496a82950f5a0c5418b930f065a1ec4821904b08410cb63d281c50386100481785c70f7a15a473482011c5108160bb8147020a17ec00782ff060a081408e848b07c50ab647088c5052a23da102c1050bf60c0c17f82f905be0dfc1bd82050bae0ab442a885310c61a6c0818afa855b070c15482ad0d36139c46d8103160607ec57a42ad8552071445b87a9117e0cb4460845504f62d2457b84b5059604040a587fb0d3e066c3329260840b1794156848504090ab6156885510a6181434dc1c309ce0b2434d8b3a89cf07140e18b2b054a2bda156c3e10552003c005851b0a320f0427a850109fe129430c831703061aac58788cd024620b2154c1c3055905de0a381050bf6070c18182ff05f205dc1d1848b226a1bc4467885906520aa430e84e703f62cba378c6f1008a01043d046f18552139c302cb6d0b962d92273c1c3065a4f2434d82a510aa07ec581432d838622dc429861d059207ec59d42a9838a502c59f41778a320ef40a381050bf607140e1830305fe0be41548177065a181442a87a10082139c30e86a3054a1a6c57b46a396be0f245b0469b854a0b24583461d838a5382196c1c5038622dc4298329065a139c30e89c7168918760fd8b4107922d0a302c1c503860ca419684e7054a2c0c0fd8af689cf2ccc96c8b3082ef04142fd81c306060bfc17c88cf10b222ec194817711da0a54156c875165d05de17f88bb0606216408285fb03860dfc1c1837b062a0c5c0bb85d70c56240c12388c682ef17fc0af88bb0bca2444246832b08c2136c48584e502ee1322154c519077a06fc0a381050bf6003c0e1830305fe0be418282df06fe0e0c1bd80fd023a046424485d709ce0ca430288cf1176240448887af0c8a115413d82a911da0c540c68171048a04e425382ac85530aa414a88748c0b0ca4007811901fa14641de851b09720cb4302869b033201ec351861d0d561eb4478845521091aaea3286dd0d5607ec59446dd861a2d72351c00f0a3613d427c84fb027a1a6430d8b230b9e2c6234dc51b03860634122887709aa1872302c00f023214641de81c3062a0c5c0af818d261e05c40bc85ff048a107c09c881b117a129c34c88a489cf06fc42a885310c2216443687a109721144322832b0082053434d869d0dba1bc47be84e510ae470c4334329807e01143d742ad8a320ef419482ad1176515c27342ad8a320ef40e182ad119e21ec48387af0392049c01f8b0a855b12e4022814d0d361b7427388f303920c9c15644e7808a07140e18b33168607ec35143298a320ef43024147820a17ec007851906060bfc17c830506fe0e0c1bd8147023a046424585d707c60ef427383288c0b214c42c891b114a234a273c3e30a3603b40c68099062a44ec43b4329801e04643e887cf0f92003c0058519077a1f5c196829501da1f4c0c68314828f04142fd800f0016146c28c830305fe0be4182837f06f60ca444583bd226a051c3eb87d10f9e1f24a8b85d7065a0a543e98315062e459426888c8865b26644d68874828f17ec082832903860c0c17f82f9060a0dfc1c1837b065a091c122809900f602745118317028e175ca8b41478ac6222c89a8519077a003c28d857d214e02a40a384f509f604f434c84e7124222eca2b891889cf14641de88030dd624620a3c00f08ee14040a384e70c0a03fc3c046059002205430287ee9447146c315857d0b8a133c31d8618865b0ca42fd8105111644d428c83bd0a360c0c17f82f906fe0dec43b832d062a459426d91870bae232627f8618917b06fc45f88bb08a212e446288c90c8a4c7445e432d86f60dfc17c82ff060617ec0828329111614641de913510ee146c19684db230e175c30e4877862e21dc45b885311760114355887528ca07ec4e3c2c9173121d60e2887490ef21dc42a885910ae0a544d68b5f16c20f245b349ad9e3e0f3e1e683cf1e3126660e18b2f1c8e0f347264877838a070c43b8879119a23b40e48045165e248e59d82c9165521de0e281c310ee24ac022829510f6072496a4877838a1aac0e48877052a21d659f81fb16cd1aae0e18b2c865b17ec08283291116070c18182ff05f20dfc0cb832d10061fec3f987fd10021fd4022829503922cba196c1bf0bf60414194888b06060bfc17c830505be0cb435580ff020222dc42988bf117222ec43a88c104ea0d2425c84510bae232432284f30de5222ea8a83e08d5744d466a86ab10a622ec0228af88d57003c355850d1f62030c09c89230392215442b888b103d248e43b88791046222e14a8123104b05846a246ab838a1aac0e4887710f221ec0ef8295008a2cfa355c85510ae0a54679450d909e07244394329820a17ec007800b0a36146418182ff05f20c141bf838306f60ca492d80ed01d6026c286876b078204f41f0888b09f6141c06181b107fe0c5430f88250d5603fc49188a71142) (ReplayFast.packedGroup 6 0x514c1fe8fee978f155ca1643f980ee13343a783f90ab2108a5d4c5d116b92d1628f87c496830f248714b3780724a0a59ac07525492cce01093829653130c925447189fa0ef21d6c3cb003600bc1d683f3091e12f41cd847908e1254e4a983b082d706f40dd816a8d1b006482a4047837e070400b934d008e19b434641eb83de07640f681eb03ad2c6e1a0904e96172c24568801b29f22c2a58cc0090cc20aec2448093023d2c2e90d8b1916162d9258cc5cd17262c2e15d90eb0912445a584c01b004e2cb2581c50108ed2bf63ed836b02f92bd62e58ada95cb4c345a54ad1804a006c66e4ab985924a1a55ac38d23c52ace26284c71ddd2ab69658c8694cf01a48fc4a6380ea47221bbc4f707810b961e592fc84eb09d4193837682930b94093814888ff18942d4847e94c3013c9554a3d86663802511d2a109fa0932503c3892889280e03892a493930f3490043fd8abe0e7c26983fc938f101c88149a988361d0a4d3c3790702098211ac38b046926662079202920310bc203905c8f9f24040f141eb83d61f3a4cbc72d0f2126560a78994839f3ff40e7499587b6016a224c4050891254e247916b0735248e20291b8924310ac2029194923717442e68f74923336942518f7a921712248c34901815e0122479c5030781236e26b847491a7092c8cc824485a70b8c0ef82d2918f013c0ad48c588a247ba103c45b008614cc10346698172163c33444e7a4fa02e41ab84e68f6b10bc03480311fc11e364a987b5196112e601681f905924cc2175c3390709010622e84b900820bac07f878c8d0f48b434388149183008499e473789121cda45ec33124e9222e0de84f32342189a2a4c2910a92171239fc4b107221cfa442c5450bf921ee1a681a690ef15d42e148758bd218d2176c4b305d9214e182815a909b0e8402c945323aa3da2416c5f10c69206e40d882d135204a44d3482d8246049451e481b940e26540938a028c93192486d46e98c920d3c2c486030dd1205622f94de8ff738d4773823317b11fce24f80f71f6e13ec09d47e984aa319a3edc33306be0e123e7c36521ed1f162dc9190825f0b3c24c812e8f87006c0108ad08f3310c412a86528693147c9df432986520d243cc47b5859640ea355c6ab22562c823d4c27d04ea22323c4c8a11266162c49c476b8172312a378c00f0272140409e46ab838a0cb434dc2cf16d918a60e2800b0a3614641c1837b01a6034413185070b4118763ca86b9247917ee2cd826289cf41d40d4447b9d66080c71544378f42015443087c910aa003c0058139103e034409180ad15c1104e16482a99afe124c6c141058592358a052c00f06060be418280a50552041442a87c90a0a13f409c869910ca17c46bc43e38f4205de0208858820b029408285fb06060be4182838302ed0cb616582c7169105de007850509fa04e40bb87d10f8e1f84094814682ef13f42828699028e05dc01f892b0f560f8422380ea82ef07140e181771635051e0e281c3028e18740bbcb0b03f62c320a3c1c50386051c0bb8d49040635820bbc1f902ed0aa605281050bf60c0c17c8305065a003c0e2850309ee141427e87ed11d604e423b869912a20f8c1f082a1122a011415482c916410f8e282884b038a0e0c1bd8445088e098c07588b50f86077c055803f15c90cb6281887082ef08041648e6c828f4b540fc82031d21029608285fb001e070c18182ff05f20c141bf8383028e05dc3e887cf0f921e643ee8455014a1f6c19687cb048e091404f841b02320f8c21b834980861f5a196c30502ee051c3ee879908aa02943ed83030f920bfc3e782f90fa204142fd81c5038614640e4832d0bca40941de87d70086248c4cc432d86060c140bb87c905fe1f3c0e4822d028e1f743cc8455014a1f6c17c87d1020a17ec007800b05be0dfc1c1837b0bae04743ef832d01424abc1a48413086f1a6c15444138fbe0c9c0e4827b0fba11543e8800f038a002c0e192d5052a1f4c21b831702f218340b895170ed61f943f687c709c22724056847b187d0d260e281c315ea333c1008cda865b070c0cd87c52a16020c5d440a5860a1e6418187c905fe1f3c17c87d1020a17ec007800b03860b7c1bf838306f6100419685d7023a1f7c44283490f9602940e4819b2a162ea21a4c00f038a002c0e182470aee158c31587e7062e1f4c14a8349063e0aa4802820325a90cb63cc827b0382070c16f837f07061fa4322832b09de08143e58247048a158c03d86290f0a1e2433286f501ba0d440548fb10f990816200800b0a36070c11681c9010e15ac0528583178d05de0a381050bf607140e1830305fe0be418282df06fe0e0c0bb820510aa214c43087a108aa104c122884d064e09dc273885d010e1aac2eb886d065a15ac5e88bef05923002355c853001e0474431819b096a040c27487f3155a265a273c51907c60f841cf83c110c613d428084ff096a219c40f887109c22722209c303040a21840a387a108aa0bfc42982f910aa05dc08285fb001e070c28c830506fe0e0c1bd841310ba0f8c1f0839f1bf6106c1e085c7048e1dac2808869109a3ec440f864904f20c9c273884e882701ec18187a105fe214c17c8855037e04142fd800b03860b7c1bf838306f610040528247065a175c315857710c60c5c43484b509d2215c324827f0de10cb62b1841310d9)) (q (ReplayFast.packedGroup 6 0x191438f400d8c56155c006913a832707042558984801b05bc0e985790c560034825833b0576177c2a3927f032613a417f828d070a151400885630bfe0d8c1b08a3d06be2f1c27a84f7028221f42d4925d0422188c3be87830d621a74189883f1152237c3dc87e3024648aa189c313120a201446887d909523362189c4ab0e52307c28587a3008a0bbc0a542119226258c459886f11d2253c3f5879b24f5074e315816f070e0e2c2ab857d03a641ec93f841e83a718ac2ab857d0bbe0e1c1c5816f20960bfc3b1862b0bbe155c2be904b05fe05bc0e98211065e0034376852d00220cec2b1837d048a01ec04e805512ca18fc27b84fb0c3628f41af887d062603f43c0894512b6253c3e084a906dd0846006816f0c56155c2be86ed0bbe14b4008851720960bfc2b1854b0e660a24816807b013a0cbc02b89650c7e13dc10884fb10fa186c07e835f10a20c4c3c0894512b61f04258836f89da2902189c7f110321fe440688130ffe04a427341d38aae145c0e9854f0e660a2411181f10729074e1c3838907b90036825816f067618ac2ef82ff0aae16f42be8313001a0cec39981d31145003631585df20960bfc0b7833b0aae16f42be8313001a0e1c1c588a30ec50036008800d288208e493f819b06c60dbc0be48a3802200341be836306de091404f817c86270e1c1c585570c56186c18987638486107a103c2e303be081a2dec5570c560a341888385072b18fc30d42778a0e0e520b7c16f04ee0e5627d8bc684ef141c0b7c62b0bbe155c2bf8277065e004428b904b05fe0e540b792992786186a1cac14105fe2214108432f89ea30fa0b7d04b0c56177c17f8277072a0cbc0b743958aae18ac1ca84f90c3613dc2d4c00d01ae034414287da872b00345e392510a060ccc1b180d701a20a141c2432f871a0e24253430999aa0af20b7c5570c5615fc2ef904b05fe17f42de896509aa09dc1c683890716145c81784010aae18ac2bf85df20960bfc2b185ff0b72151c2a285bd089a075c0f78965097a13e430d830906660af407e832f114636dc2d4876302de067c418883b109220fc25583950571228e95f84f90c361f6c2e9838b0712113490a9447114525965e392510c7e5312496c1ab1ded222624b82cf11b91d8e6e58dc9297237422d4c5d318910f8e34c83e306522c442e68b208a171d8c4b489650172259a23fc993132204a4093898e857313ac24185a90c4509de96e85570c5615fc2ef904b05fe0ae42ab847f0a3a09dc247867908e618ac82584f90c360ccc26a831509ee407c1b083c10282134c441850b0b9a360a441c1ab1f1d21f694784fb028120866cf8da5085a30aa3a0c5f1132e26fa394c7290252049c4cf899d131e1abc4d1472993221ca409289a5136a26dc4dd864308a2222a394ca1d14362884357c4510a231914445450b893212d62e68f2a88ff412c31585df0aae15fc29e93d284ef155c315857f0bbe412c17f827708fe13e430d8333294612068cc82bc88ff0bfc15ccbc724a20d8c199847e84ef155c315857f0bbe412c17f82b904ee208223fc3850b7a17f213bc47f20960ae407e902f0aae18ac2bf85df05fe158c27a8277127621f213bc4d309ea13ec26a84f70a22142c17f85ff096212d444186230f061e143c387290cca1abc240838f083e01ec3a0888928f63dbc4d589a1138625b4056827701b9222644289f291070bfc4428a9288ff412c15c80fd0aae18ac2bf85df20960bfc23f8821978e18fc41085bd070911fe2ab862b0afe177c82582ff0bfe13d423f887da946147223fc93b129a380c443432f90fa2424444894f127a0cbc27584b108fd21f643e84ab11060ea47714883926e24b4701888290fb2414489887d0952380e19784eb08fd08462ab862b0422135427c861b0666407a108c2ff178e49441b48a3d231a0b5c2de82110a9d380612a90149bf7157c26b83f68637019c18d4dcf85fa373a6e9c4cf08dd106603881c30832004a6e0c02f079610ac8c14dbf8b9e359a6dbc38d1abe172c6b24d998576047a6b0d311224e38826a6c2c71ba5345e00b94a899cf14a40f64cdf843a0f64a5f4cd5831a40e265ec2c903c932e63158420952f1264167928694730f4c9e346078c0e1652519c14f00ad27fe8f4855f09ae10041ff8425232927e600494cc93ef0064876408d8cea1bdc046839d030a49224dec233081643924d2c9bd02522692278ccb909e2330a4dfc5f119a9261622e86ee912327b44fe85f1140113c62498cbc89d313a427884eb09da27e2278c4e913ee13cc54b44e989d213bc27889fe90a320143c0891283e3145c1ae81f08f37010c022879a86070c0c2fe48218c7617f41c185c48f4720843d180ab10a119a62ba841c8a1b190c38f44378a1a0724411889111020d5e1ab866887c7050c1f1843692070a4411248bb814a17f23a2c1c505b6245448188bb119e1f5c4838103024e17c4661473f8a36146490985be8a27114432185128e3f115c274873e860b0c142fe435194660d541a88a388a2713a425885130e3e1d124b5c9bf12d626124dfc043007e26fa66ec1f903f62d5266dc255183d11ee5cb847b168d2e5e0fc81fb172d3366080814899ab0d5431c4997932e126a564c64306aa17c4564904c99630d6c31a4caf89a6108261fc4ff178d2d06387906316812f462e98b5287fb) (ReplayFast.packedGroup 6 0xc4428e8541178e134c16940d584724952021c043187e13d4021409784fa16da021c62b0bbe412c17f816f0676155c2be849d001a0dd40f8820701be0c4428e85230a22150422e81010ac617fc13b832f09f2134c1ab8043228e017420f807b048608ec1a3809705c604342d440978f02191404b404382de18ac2ab857d065e0d5c006849d0bbe134c27c831104ee412c17f833b06ea07c410380df0c8a147429185110a82117408085630bfe0f44114841f00f6090c11d8781068e010c5ad80979122084427585a90f0a1dfc214876108b6064c4b9404381aa048409f80430b7a043404b40438f02224410885a90f0a10a43b0845b008625ca06ac78101aa214c23f896b183e16a4086850b008a10a21e8c16f0c56155c2be832f001a12742ef84d320960bfc188851d0a82074c169432f8c56155c2be85df093a003482582ff02de0c4428e8541178e259431f823b05a60dd4825816f0676521a103c28b24b602740748385228e107c0db948281bf412c31585df05fe05bc0f88557093a0034188851d0a4614442a0837508ba04042b180df15222a145378989040e2a7206fc49d0c56177c0068557062214742a08375209605bc22e81010a5a0cbc54a898d15522a8c53d84b108a2010c13d80af07a21a2406f432f8c56412c2ab85df05fe127400683110a3a148c8b485110a82281c2be837502de1174080852d0ac6139c1d1832e89cf261c4c5898313020ea40ef858d1d410cbe13e85430eca1b9c3af872108a60cbc5398a7714d612a402183d0865f114c2c680af086a16cc1f28626862318ac2ab857d0bbe12740068375209605bc22e81010a5a0cec17f85630a32002c0e2832f090203f489d81f123a2139c0698511062224d44ac87bf11ce22c405781df0b1a3142273c1c3013a1c32188c5ff0a1a1e143b083110f66399c49943118bfe14343c287610f061a7418884e704fa150a273c81712921ef44a081bd08aa139a188c33b0dda456c188817104d6150c3f3894910860bbc3a3454388a616da286d273042222f449f8357101d1176296862b0aae15f419d82ff0ac6150c399851d090240b407e807b013a027c31f861b03e214343c087f70f3a202c22e88168a1b24d44ac87bf11621176057919e86eb13dc1a8c503178d0406197849d0a5a003431585df0aae158c2ff81010a821474430886510da218c434845309ce08441ba87850ec216da080c45d020107060dd81c112e9040624e83490a9e09dc08086230c56155c2be904b0bbe0bfc91085110a4205bc2b185ff09f2135430d86ed03e20d44286841f00f602740e980d501fa192452485cd24291926324878113b617c44e8464994ba17c451f41018c56412c2ab85df05fe127491085110afa05bc8a3822924b60402311c49d04ee18ac2ab857d2096177c17f92210a2205bc5e3925106c62594121828b083e451c1148101a3b6206c0804511a27613c61ae82d68203117424e854f0a42488431585570afa05bc2ef904b05fe158c2ff813f09e2186c5e383570c4607c408080d5183d040605481010a2107c61af915c820325f42858a37020212bc07e822903e21e04313c07b083d188e2788517899e2f1a278d04b0c56177c17f816f067613c431f838489e318ac0b7845d0aae15f411d82d288bb412c0b7833b261e134c5e392510c7e0c52080c50b12fa12bc27881f108ba040412a8a348a233074150897c893b18ac9f9904a88bb07c422e8979148a290c279900888bb145c24e845d0a21145e4bd86af12fd07c64ea89d312de275c4ec8451038207c224eca5114b213b4804442993d617c44fa435782f21bb2169c3a3083d043625482110efa1e2c35886e10e5618d40868357037604a40d481f1093a0b4c2148a7086af19144e78a310a2e2892086c645150e27c428b8a8e812f0cec17f8385068e025c090810d04221df43c586b10c6a2a6c5178a79017206a2086ca77145a2aac1ab8a98812f0cec94782bb021a025c122420784fe081a2d4c2110f021e144fd89e512e227344f98665017209bc22e80dc85c70cec17f8385068e16f42d48a2715422a7c54489fd0376191445e827d05c60cc48bc45bd8b7a0b8c3118635140229d45538aa506620b4c37181bd0c91188e3c787910efe1b8c16989e30c4e29ca2deca8d143e29a41ab8a828b530cec17f8385068e048494780fd0576091403d809d0b5227b43c08a8a8b5304a41718977139628ac514827f0eb114362d48a4f14762814094850c8b5316a431a878f0f2a1dfc35c821114aa28fc5048a3702521dea2d4ca5714ba293452d89db0952191428bc453111514365298a05146a0d5c52344efa5ba3232273c4a903e10dbe0ce848f0d3204a43e842b9903a1fdc1ab880a842313ac31141f18c8a13ac1b7400da09618ac2ef800d27a5074e19d824105790036315904b0bbe0bfc0b7833b0ac617fc0e98579051a151c2a28385001a0914189836306c228f40f8835f178e495407e82b909ea084215cc0fd05720044247814109cd0ae641d8849106a20c425883910571139e273889b10b6245c46885f103be04a46b244e7837603f4273894512c6143449344e7895606ec07e807b0f020e5444f880910be235408880990f36077c094805d16190e56322845709de0dbe377877f0c45084641f891f129e24f448481bb04210c4e31594808423))) (q (q (ReplayFast.packedGroup 6 0x182c2f0414991ea20f400781c50016251c0c181691bee35141678dc68207070441e807d06c618544a381490c1a0714108823b11ba4a14081423ba0025192108d465001e002c05287d511ba1a6416387e11baa4a3c0bf81fda7c6072e08985e4838301f430a800f08ee34dc6b8414982be058c18a83371021040e51e85e080fb07f42e681fd00fa040c0a4800f0276050417b81bd0a36186c24981c30c5651947628e311d9200ec8b286d108e6165ca388dd51d8611e46798ebf2782008c8aa4149893235a2081c07d03fa052400781c502060b6c0e5820703a605bc0e0847706de172c6c142078bd217b447541d392be17c447241cb838a0b6c0078d7f0396125c1b788eb1e5617a44728dfd251d040e007851b03a501f60fe8149001e146c03e810303a7050409d82f7037a187c0b78ec08207254400781c50a36146416d88dd0bd6072c4a583bf078205bc05288850bfa18642eb844712924a8422285d9127609940ad88c3114e1f8408e858b0246040c66041cb838a35fc1678e8a80fb07f4007807d0da2172c762410181fa175c2ed8113129a230c40882e106561b7c91d40b780d23b0a040c1c522c6312203ec1cb00fa05244538c55016205240fe807d114e0e9c007851b016e02e449790b5089a13dc30c861f08ee074c28c851b0b4625440e282db11ba17ac4a580a50bfa22142eb926b040e0e8c20e407d810202a40a4895106b607f40e2851b0bfe4f0491e86b30d6e1ae437286650f2a18dc2c3821123020b6c46e85eb129601f4131835f020223d42ec830f063e230a03ec28505020a1c3db8887129201f48304211829225441ad85ff015248f435c87950c6e161c35987310016146c06b80cf114e162c4a484f70526170c30c89470aea247427183e909950206040800f038a002c28d81cb01ae109485a803b007213dc6ac81d30c3d072e4a881fd038a460416d85ef11b902060fe89510292003c005851b042224bc22584f70c32187c23b83390102033c45381cb0476252431585c28477162c2e58f44839707140e1838305160a4c14781bd110e252443288dd0b16072c0ef8e2a810302a40e280c706be1edc18a94fd04c6057c4438287247a02044a486b70cca4182108c1fd12a205240e2800b0a36146421280d701a214248c08285099e0b6c46e85eb129602942fe82110476231c44287e123ca252409185891b1108ee05288dd038a070c4838207083a10841d1822901c602742ed81590446230c3f08123114908460e2851b0a3218ac3e2810104c5081e48381c5074224741c98d7d1d12222478e41fd83fa3b32102c1ab1b4907f600781ab1dee1b4486a41d383a605020c5c35f134e0c520a4c84b0292062c41e81c505b620ac2f88d7903e30b1ca32418b907a071416d882b0be23b320b7c51906ed05260a48839109620f4007851b0bfe04848c081410276209c17b8359037a186c2eb88450bd212b443a87910e5a4bd424d4149909620f400781c50a3611e4239814902de187c420846303160b6c0e9d0fd0379062e41e800f038a050441585f11e8e3abc1638daa8293212c41e851b0bfe186c0c580a5037a20ac1aa882d0f1e1e443bf869d037a20ac42384a908f2070c2f2833324760af43f780fd022205243e341bd838a13c20c5c4790bbd05be007883d0952212c321800b0bfe184c417834f02de21142f488750f1e1e443ca90070e4e198c1768829031648a43e3418b88f251bc07e81110fde18ac0de832309da199c0c5848300f610341c78423106505be425800f0016184c417834f08f211cc321883d038a070c05285d910520c7c0b785f110560b6c16b813b06f20df4182862b048e208c2f381f1029e074c7628e39054a33ea0e9c49303a507c6a3280a5038a070c11191db103e03f40e481fd1659074e23c92a1228e053c768847d19ed05be2ec8829001e002c309882f08f211cc41e816f028220ac14a8d8b1e8e1a6424a87c71e66070618292a110a505be2ff884b001e002c309882f069e18d43c987610386176441480a5038a0b6c16b812123020de41be88270c5613dc1238a13106e05bc2c7881f086e38fa0c9c1f918a105be05281c503860894296854724fa210a09fc1c503865442086c5690ad62562021c043113903563c491a30b1e16344ae4043909e224c43987a7040a22c2006c62b2096177c17f816f0676010c146838506260d8c5e384f72096010c31585df05fe528c021904b02de0a3431585df05fe003419d8385062628f41b0810d01aa0e8c1b18bc70aae04042bc85630a3a120446980fd00f6026427484f5027e200c40787f7101620743fe881129da1144258858f159104fe0de87811286244449a89250a262582086c62b0bbe010c2a293fc81ab412c31585df05fe03542fe904b02de0cec31585df05fe010c1468385001a0c4c1b18bc70af2158c29e85470c2e234c0e0885d10c2218c42c887100f6144a080c36d06be186a06ac043209618ac2ef82ff01aa16e42fe40df95e2173457440d58c56177c82582ff02de0cec021857901aa1464005800f29ce0ef4051915b0272037ca8b84a681bf003c09c81f300b20f8c28740d582de010c31585df051a00342ab851d0a7a1712021c62b0aae44ec315904b0bbe0bfc0b7804301fa037c1b180d481bf412c31585df05fe05bc02180fd03a6155c2be849d001a) (ReplayFast.packedGroup 6 0x7143d384370f6509c6138845508be24ca21bc7ab03be0b8c625442989fe010220fc4fd00810d5e1e88577063e0714005851b0a320d5c20692810827169428185a2881b112c068435787a20c86315808482930f441a1857706ea01ec0e187a102920a06140827f8c56091a0a4c86908be09fc18f881f0bfe213c05580dd0d021e2c35881490c1a182c42b886702d2398a0a4d1a5238e21c206fc1c500160344132832106ae052406f43e38b9a2bc21bac1c304920dd42bd83d18082146c27a88c886eb0dd42bb828d2a02146c89d437583860dd412442d385c620dc3d980ab1141064e00781390016033c0e281c305a60f440c98c4287a30b8c28588370246235a1abc2e30647020c450419383262bba190c1c503860c8a142c1c505090c7e28080408567044c0ab4177838a0dac1314171879a216209ec8d7112a163c47540c58016146c28c82592201020e12a946480fb0a4c2e24041818a01f400781c50016146c28c850509f6141c15983c107fe11dc30c836106720c540b88385036206b413582d502ee074c2ec85d70c560fac08f928f027a0ca444282930aee0e8c3a280a1083a0cc4190831f01060102194c1c50a3614642d0826501aa34020bbc1c50a3614640bb85a104ca0354183417780160a4c2bb80a102ee020c2ba842082ef06ac5fe40c580fa071428d851906f60e0c05280c505ee0bf40bb85050a0e06c498781d304c247cc18380d5208e170a183c1ab1f2905de1bf830700f905ce19487a102ee1f22062c07d0a0e031403e862b07a10316062837f00fa0d5c0b9830686af141c03e40c586fe01f40628307a2da0ace28d84fb0a0e187a09ed50b0d421f7a062c07d018a04660e281ad05b5031606280a506fe0e0c1bd807d001e071428d81c30a3204f4183850509f6141c30f81d3062a06c4159826123e635e42e180d523b23e9c7ab8eb91ce24ccc69e40c580fa14140e1837f0706091c005807d001e0bec08c83e3018a029c17a80a506f6071428d851909f6141c1ff861f083a0c540d885e304c20e7c8f985c306ad0fae0e288c3116e03b60808276818b029417a82fb070603b4074822100a2030c06285c70a0e0d5e28c851b0b4a0efc0e980d506ad0f8e17a807d0a0a002c0e1837f0706091c050851b07c610841f4c4d307fd0f8e00581c306fe0e0c12380a1014a01f4041850703a62f921e8c37f06f6146c30d861902f60c5218fc31f0fb90e4e0e18e3e864711ec1918e2b040239aa042c1c306f24e32041c083010a21fa1bac51b23950dbe216918282e7146c0b981710c3d09be1b3826e86b31afc0e64207838a0d9c8bf41d3840e074c4a5435783863d5c7388f871a7a0a94a2b4207840e25442f588dc869f0d9c8654347868e255c299890e868f14c429a890c864707140e18b39172e2d1a18fc1c30fc21f5c18f87ca821b00fc3414085810602143fa40879922320c2038ba68107021c041810c810f1e740438806821b02143d84089821a0c8a042c08501121e92197c1c304920cbc49a404d838a070c147804d044509c6070827f04e222b2198c1c30fea1bac3fd432f83862534447831f12210c3e198830e865707141438262864722342b2888e8643070c3db87a50f661ebc18fc3a90ff50c4e0fc8686862353fc2719106861f48ec279908e85c70b8c41380af0f3d0b8e05c80ad0f4d0b4e0e281c31ac6354c0fc8b1e855302940e281c30a8e240a150c1fb18850a562e98c9a850b0a141304277854209dc75184951d5d09de24b84991d3d040616482cf055101f600782770282040403e81c50016146c28c829511e6140c27c863f0c7651a414c80d705c620ac46b88950172312c16982ed1112126464342ed83563252171c1c505c604a441b9215058e0b2c9e684951d450b8e0e282a1082635e2169c50311ae20ac005863f0c760a6444a80d70172336c6144299838a002c1318265050a034214ac00f22810a2e1b786990f8d09de00781c504ee0bdc09d82da84fb209c09287cc84ef01f41b4826f838a0b5a080c07d001e0714080814107d604ea0a4c1c5038605241008203186d05260e281c3188207e46274103a8ca511c62a4101820623d40e282db11ba0a640804147a8ca0b246bc41018bfe040c0a3894b00fa05243058d6911ea253419281c505b6237441e81230fc24a3c07e826f020224ec2f284eb27c61894408878702c253ba137c1c505b608460f888dc8293071416d88dd11ea20f4007800b128e060c0a482770421051e0e282db11ba040c47a883d00fa003c005814704de182c4a38183029209de0b48cac84df17cc2f0883d038a0b6c46e81230fc217cc11dcdcf0bbd051e2f98147020623d441e807d001e002c108860b047609bc08b817d104a2042137c5f30bc108ee0e282db11ba23d441e800f00160a54461811702fa20440b081c0822f070c19e8117057908460e282db11ba23d441e800f0016251c0c1814902d207066a082c91a8d051e41e810311ea0d340dd807d038614641bd838306fe0b7c052894b04221f840e088c305e60bec46e869910ca09bc11d832306420c944088887129a091404c857700aa15340a3426f838a09bc13e88a70bf6252211dc4bb0c8e1bd483f8777007a17e40a341c1838a0b6c14e80a5020623d403e81c111b90846052810311ea01f417b82fd11ba230c0e0c2950292)) (q (ReplayFast.packedGroup 6 0x1952058c0b10e160ecc05c80b30cb23eca058c65f24ae02c47d9454988621dc22a3c42b0ee1150e01c83c9230514d622091ba8a6314c47204533a5ba392a298c5cd1c6114be00b8b2a8a271734737450f80ce00c48d6450d8032007c56a450b806e00cc61345038a0214141e044f180564aa2275c5cd1c1513a62e68e1689cf173476e44d383f6008c7e193088997007432a44a9a152410224ec5cd1bfd126e2e68f668907174c7ae4481a59e3c72222c02d0592111206ec2c701b911fe891868f28e511eea288c5688e311e4006445d808214941c4927088b746342f0445180ce3172222c01903f2073a0f4c28303d2088a21bd24f07aa11c2214c065080e4f3a20fc37d15f90c9619286e8883b00cc329441980724c4a205c02924150ce60199448829311340a441c1867207021fec02d0d190f4603883fc879f071c23d42e980ce380213ac2e904e90e0e03289c685cb006c1724373805e464a1aac03b0f3104be01b812e86a70f3c35143478076464a19cc121195905ae035816a864301ac65f431f8a46490218ac03323e906a61ad81a886270e2c20c4311805e43e2184c0270f850a861aa882c85030044a6c427981ee4512135c52323f5089e07a813a83bf106c120923303ae0e941d085dd0b0a160c2aa85488393148451c41a7801245f2073c2a51885037e004825d01ad03761658e9c818b00b49b3409b8466437a043c36b06ca04e2042d3b118a90106042809b205e021c20f80c501520c7c020851b0a320a0405580e705a60a4c2e140ab838a02aa04dc087083e0314054809b063e01040e2800b0a36146427a8a1709fe0f441408bc70cd21cfc06e90a701560b4a06ed14707b2175c2a84087883e031405480870136021418f8041038a146c28c85ff09fe0d5c132884f104e228445680d5116a1ea422991c70f261d842da852d0a6222ec45740c5808213f418f80410016031406e84ff0502037c06b835f0531037e0e2826503bd03760628087063e0104005851b09ea13fc1e882810672285c5e391890b86209c06b88a1116a0df4135829306b60c543d3815f08aa069c35b866501ba01ec65c81c8818b0c7c02081c50016146c28c80c501be13d427f8281068e039c50b8bc706be3da4143840d04c1037e020851b0a320d5a062c0410a3614641ab800b063e037c06b825f018a161c02085ff0b3613d41408339062a0e140af80a506e5037e02081c50a361464140835701ce02ae1af929a810f010428d8519049e039c005831f049e107c06b80df0136010428d84f509fe0f441408339142e02ac04381df81aa318a043c04109fe13d45e38339010a002c2e1837d24da0c8404389af033502ae5e3800b063e093c06b8085001e070c65c841d203a02ac1cf81df01aa170c2df837d07060a4c2a283150612178a0efc295020502ae28c83a30bae154439f80ab18bd07260e18c3918b631849238ba081bf093c020851b0a32037c073c4fd09fe16aa06fc09b28ca089c041824f010a0c7c02084fd09ea13fc1408bc701be077c0fc824716b2039c41180b91101039e16982e317c6072413f80e71479026e042831f0082123c005851b0a320c4404d824f09fa13d427f80d7142e2f1ca0980d518c60b4c14780eb00a20ef477a8f0d1dd210b449988810ad23f42113c0830725021e1508227062609e443f80870816103c63e427984663182113cca71926491c5f1409b8082002c28d809b09a6285a04dc31f06a6209c0428873062201042ff84fd09ea13fc4508bc7116a0d6ca0988ad01aa09e422986370f2619943b085b50a5a026c8f085691139026e0e281c3044e00f419c83d1197201ec07087a7051e026c112837b0641104e218842d1f250d4e18881c50506098c1af82808623010427e84290b0e0c7c020800b0a3614642ff85ab0b420a0c15484f505020ce41a38bc706ea0d7c18a8385242602a4206815f04420c44a3f809b06a50dd60e2835f2a3d0d1e020851b0a3213f419c834706410dce1888353906624a430e91c686230d4c18881a70d6e1ae439287950c6e24e4a7f895486a720dc42084e329fe0f9c9268722862306ec1b9835b06a624e44af895511d6113c18882f709761fb21abc4fd09fe1682190c31f0082003c00584f506410d1e1af85aa86730f4419c8280868722fc2c788928643473c140431381062e82171c2331e190a860e18c3885130cf4a3d42818082146c27a945a84ff224c45f80b9105109c616482cb1ac5091e41588d701722252042c375010a027404c80410a3613d427f83d10c3e18aca814149a42a040c45040df90c202e440f40cf801613f406b40ab868e14ba051c5cd173102160e183d10aee0d0c04282810a3614642094085808213f4042409f80764a52042c09f0a5a0f441a18577063e071400581c301a20994169842901aa310c6288c7501460214123838305120b5c65482c90f56238c1898854814718ac1e8409f87a20d0c0e1809f051209fa04fc3d106420f441a18375063e0104007800b0a3610a4051809f09ea05fc8b040a386ae53f41e885770292107c1ba831f01be016402a842901aa002c03d80410a36028c1fd84f50c3e50bc0af818d214a02ac24f83d5094a0c1424693e30bc502ae06f803d086e09c434086b1019e228441b80ab1cc5033e00580cf038a070c1718c4b0542328a21bc00b019e) (q (ReplayFast.packedGroup 6 0x1b8c36988368107049428d800b07fe02b430180410a32133427c84fb09ea0f042e380b904c216ac45086e901061bac63341258a36002c1ff83fb015a021c02081c50a3213d41e084cd09f213ec2e380b905ee09842d586e901aa538c09281270a8a0b5c1be85c310ee463c1ee94d12175049e00583db231e16fa092c3a90b1e1aba05cc603001e050413e8211092a126478040ad80820c6447880ad0016146c1ff8125112e1464301800f099a13e427d85ab2a0e20bc05c8294824b146c00580ad07fe13e427a8041063223d4007800b0a3602b41ff84fb105e180c13088cd028204a40a340ad80820c64478800f0016049441780ad09ea05bc27c88f511fe049c13088cd028204a42f88820824f02b402084f9001e002c18c8125105e23c4301851b0a32225c2d5950701724a72056c13909fe021c020831911ee23c4007800b024a20bc0e2851b0a3223fc093835b04ca3ec413085870b4223340d287950d7202b4260900f02b10696020831911ee180c00781c50c6e18e430082c90bd623f423688fb0bae11d2056c1211f6207144d3835b00820c640d481a5015a058c3d6880114c2429c0269105032d04e6043800f024a11dc260814105ee002c0208319105e07148c082d706d2049a092c041063213ec47b86d30dc5021e0208319001e002c28d85190d62049409c82ad010e16ac14288f1105e541c27d88f71e2a3bd42638de2810f003c0e2851b0a32099404382c4850b049415686b10a36146414285ab0dd10ab6007850709fe04ea142c60300825194257830d1df2319c3f48284827304943588603001e146c28c819d027604e427a84ff04c216ac09386e9055a0c34257cddb1862020c14242ada8ca01046f387e902d222aa142c42f114109860e2851b0a3209944d38fb128ee1682093c041063223c428d8519112e16aca8380b918c5049635880410632003c005812708c21b4c13087d311e220bc14288f709ea13e447a88ff024a12bc15688970172307a156c1c504ca0ab42c3874111990c8e60f86e51ad90a16007800b00820c64369882f11e20a1444b80b918ce30c42638c5a850b003c005804106321b4c41782ad119a048c0208d6f1a86131c6bd4261824e1b4c35886030082098413e8285055a519416388d7105605a46ed8c31085a54542e342ad838a1b9a142c00f097a11dc301851b0a320a141868609186213fc2d588b50106378a142c27d0c06519416386d30082071463382db048d09f630180411a860c346bd4261824e1b4c13e8c1f064613d44988841015a1eec13080b9115509860e2851b0a32099413091d3050909867d881c5134e180c020831903860a1ca3b8261055a403ca3e4323983e049c23086b10082003c0e2851b0a3211dc1e085c709f20c8c13289a71f62161c2d094770d7e1b962168d6e8d7f003c005892f11b224e43ee84af0e810c8e28d85190b5635dc218832284fb049c36986030082071428d85190dca13e427a94650d7e4a149b985ab04fa1ba43f482550dd70c3461846e98c0601046f1830d1e2909f613e88a68dcf4a149b946e5824e1b4c0e287e51082048c16d88e08da7003c0dcc4fb1605049e35880410a32137ca3284c10a06140428381b906ce0dac37187e511c2251c09386d28983010426f8319098223dc371c0410dc253c46f346e195660104a0844c18082137c30184c1061a3be47818d7b18ce130c0cf88408983519402084df0c0607146ee8de71a86376c61884c1058e24c442088e101724a14a7d46b18d621b7e02090d08da7010418c851b0a3216ac6bb8cdb1142225c2e38431183d1afe34c82c7051626e2358c51b001613341ff45ad8b5a235a1d4c95107522452357c8a1114e0ea444c460380824eba0d5c8f11272180c49a4101838a09dc16d81ab02022382351c51b0a3216ac0a446a1801e5332062c03b079a3fcc062468d8a4e071493845b9a5ba0ee42dc468999f6008c71c468780d65252341c4fb1f6d0fde2ae843f07ed19a673e825518b909a603a826918b1194e07b8ff48c93010455a46478c9210e43234649893e145421c83c08bdb2e3c0a28d3085ff0cec2fe837f05fe485a19dc5e30676177a19fd1dd0c5e0cfc0ed45c79d824db46ec433b867e18ba125c33b0495154e242846e8527171c14985ec851b0a342a94647899a0fda1e9c3d3226919164fc945c8c4f0104a22462380821484a65461d89ea13f41fb461b890a003230bc4cf094211da232c71b0dfe0fc42328fba8ad71c6c2b54615a9b611da309c4951fa5183600c94208c1700c40158ae68bf700c401b8c2e8b733e6c7a1443b887616e4868443b893e10ea2fccedf2066375a2f9c2cf22b117b62e386d307024aba2f4c9c502c229922ecc5d9003e005459845d99786006456b45bd8ba637722dcc0410a4a15741c5851c8b6f12941e04571a5a23b52105c6870ae10826104820b282e0d5615b838485e3018406d835482970bc40a545b580be3f122d9c0310b4516a624786d08b4701a432d436f806a01a41b74597852e07922c6c07701f24a922c5d471203a161624784bd1fa5160e12a936f0af7404c28745798796460a02ec14300b915de328865d0e2a15ae37f917685d70d7c175409d813a42aa2b2c07301ad07a617a81e88aab155486e40b580de50e2059c38b231502c601880b129a604c434b8fff016a) (ReplayFast.packedGroup 6 0x30e04c808300920334212824f28ca00fc020800f01860f0c27e8141057e033e86080c7888e171a061c0830132012406384250186093ca32803f0082111c2e380cf091e027c0f981f900b204a2067c0830132012406691808093026401f8041038a146402483bd0b8e04341b281470296053409b90cb05ae016c05281290aa20f34067414d8132020c0a381b52301052e041810d028e06d415f803f0082146402483bd0b8e026412794650d9e123c8c04147813204341b2803f0082146402483bd0b8e030ca3287d50ede029417b805b0aa204a406781f902e10436a32803f0082146402483bd0b8e026412780830152180c005851b021a09f416388d70b5a123c27f84f529aa23ac1ff88e1069a18240b4887b1c1a1ae421587950c6d04360208083001e06d4028c14109424342024c0c328ca00fc04186030082002c1e1804903f607e4067812907b209342fc85c700a20afc163827d036a1bc402780d080a351940618099049e00fc3018fb30d9a1bf486684792a2e051a024c0990106002c0e1810d00921dbc0f481b52165012608680990506052c1e180c3049e519401f80830152180c378827d006e0b1c0f087d10d8a1ce40d282df014a0bec47288b709760a940248129029a0884028869f019e1eac33288150a7101260d294650c0600fc08680990506052c378827d058e093c01b81e10d9a19c41e180c3010600f400c950f0092036431441a5818600fc08680990506052c378827d28ca180c163824f006e078436287d1078601040e281c3207a089401e824d07b2152c2e385f911ca42643679237095a1de20a5c30129d10436a32803f010602a4301800f029604342c381a5103e0d340d482bf058e0b243bd827d0d7205043ca84ff0c7221c20d4c00b0106069406880d90786030c04c824f28ca00fc020800f0a3221540d4827d0b6e171c36783fd091e04a4027813a8353071409082da834b519401f80830c0606d413e94e3058e2152086c099007e1ba414c832b0a0e04320a5c09928ca00fc04180a90c060df412f8365036e0db43748855103e043416382c905821dec2e286b50a5a151433185f510d504a601f860300821b74593410d90d221c42c48860819f00fc30180411bbe0c3478540c3807e180c02081c30ade36f2056c3431195026604180410016026406b8087810e434204cc083007e180c28d851923e606d428385050dd209f4a7181f1027900fe056851b0a3200fc8f9803f015a020c30180410632003c0e2809902420b6c466850109f60b1c47a90d708ee09da04cc041063200fc04180cd11e2030c3d684550152003c0058099040e09bc1a787d3014a215c47d827b021902660208319007e020c06688cd00820c6401f850711fe02b4041800b0a0213ec0da88f5248a17c4102403f815a180c0208319001e07140058519105e00fc47f80990b3e0db427f84f911e623d4144918108ee4914466827702520b241024099801602b404c8082807f002c0568083007e026622580d6807f003c0058041063220bc04180a9038a06ac06788cd05b604840d486b50d3a1ae41ad8643037602b40e183652302096416b90cb026e0dfc05282f310ae1f4c47d88b90976052c13a9089007e21e440087ad01320912067c00f0016010418c882f06b602b42c380830152180c16585f1035223d435c8795019e103406384f5248a06920d5c00f0016010418c882f06b602b42c380830152180c0e286390f2a1ae40d4812105b62334163816e815b0a140568041063206ac47a80830c06003c0e28211119a0ab447f85f1058a13ec0da847711ee07046dd84c51b550b160208319035623d41428211119a020c15688ff0be202b4301800f02820a2a156c0410016141c320836d01ad08460418211036a538a145c5d11b750a2600781c521fe0b6a142c041063206ac00784f708ee23dc04184410dc502b602083190c0607140909465058e02b2108c00b01ae0d9414c41ab8c06010418c81ab112e13f4280829906ca23340f8946500820c6427f88ff010602a4007800b0a0220bc0d486b90f2a1adc39286b50cc61acc38e84fd0356225c14c837d11e208442c488f90b86158c2e2852d06ca2334321835b037613d447b860305920b0431a860111fa21dc47785f5089e0f9c27188fb086610443428545078e23b2108c041063206ac44b84fd0a020a641b288cd09fe23fc007800b105e0d6c27a88f70a36285c04180a90c0607140d28dcd0f2a0b1c35c81a88357093c0418501019d05be2e88ebc82c317446bd41478ba6049e30180411bba0c3478141258d320a2c3f040b980763fec7f540ad85b62332041c0830c06010470d40838c06020c0208319015a02e427b86e111ee0c340938f02817302b4301804101720c34a7940b9810602b427b946500820c640e288f7087e099444b80b9098a1fa478a40b9838a19a477f40ad8106021e00791fe8107180c02081c3010e02b40418125028e15bc18680b909be13eca8b883702c2202c1448113117e0a946824147824a020c0438041028e137c3718930828f01046f381c31b7a180c18c800f2a2e04e445f85dd1b9e06ac250945882730a942448cc6824f174c3014125815a010409285c70106180c0938c31085a376a093c041061a3be42168c66824b020c28c95150782140425284c0817324c404180ad02d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14641e083eb05c2020c1554099810e235c46788c511b9020e16582c90295010e08b80d300860aa404481c3038a045c052804301a6011411182250a96015c043824d055200fc007800b0a3614641ba85a5010613d407483ff0a0213fc0a4817f28be035419b9049057a1bc407340838086045c0e280a50386034c02282250a96020c04385190782045c02182a901a60d74082408381a601140e181c5022e0294021822300ae03a4043851907820aa428d83750b4a00fc020800f00160c5c06783370322020c0bd83ff08ee05240d68507069e03540d2827106520fac3e880ff0ff9020e04385190a36169401f800f0016089c0bf808309f2049406a8d76808b010408640438086016c28c808701a6045c05281bd0bfa1bc42a780450156429c0b9809911ae1eac44a80af15cd01160698117014a06f4378814d0086016c28c8087077a00fc02081c50362159480d84f509a204940a38205008a03b4061404381a6045c45d854500860226043803f0082002c28d8519036203442b2835f20360a6427c91e48087046408b80d3014a06f437880e507ba1a8425388bb0a8a0534028808700820714005851b0a32041418b80cf014e269c19b83350bca1694050857f2086010c0448126820b034c043851b0a320d8c1b0835f0b56035408285088233045c07288bb0a8a034c043803f0082003c0e2800b0a3614641e084a50a0213d427f835705b6406c0bf80d501ae0cdc18b837d01d60b4c0c98c29103e215409187c881cb045c052805501ca17f2053c04100160c5c0678381066e0cd42f280e9073e029a072c11701a6021c01f8041038a146c28c824d0a8a0f6408c81b10aca03941af901b254e098a08cc1170a8a053406980a5010e00fc02081c50a36070c28c8119062e0df41b1836106ba0d7c07485a101aa1bc40a4810528be0af4073c0e704e20c1a082c14d02921bc4043803f038a13d42688295024a091c082830682330144005851b07020cdc19a80e90afe27a2069c117014a0144043803f001e002c28d851902320ffc0c180d3027a06cc0d885070a021f541e085fd027e016c2a281aa827f045c08c80d3014a003c01f800b030617f40d881b30302152c10f8057070a063c074413d801e00fc00581190279034e007803f001604640c18087022e02940df813f055240f4141828f01a606b428c80870a36169400583ff077a0524007803f030601040e292850a0e0354280830708ee09c447588e1119a23742d681a90c12125c7c041bf801e00fc00581190306146c04383ff022e029402880410a3206b40d981b10a0e14043ea83c1035622148538173013223ac47088cd0b5a18245c341ab810e071428d85190b42099435180d5060e09c446b87d111ce23ac466885511c622540df82ef04e60c920d4c0870646235a0a5c041038a36fc6af4119807e010426890d0822f045c01f81ad022e13ec08b814b007e06cc28380cf0231052e02885e0822f014401f800f0016052c0bf81830092045a058c2cf0161052e27a84f90355045e08b85e0827b06b40c14119838a0b6c007803f001606a40c14081807e003c005945480a3014408c850709f2020208cc119029604f40d4c5010159046609e8119007d05be0b78e96827b0144040814b09ea0a24056c1d30349020601f8041001e002c0bf8183068a0c5a028c14b010e00fc020800f001614641bc837b06fa18bc02881a9029a040c05681ab09ea060c175835d01ae428437880e905a604f417680810596307a09ec087027a318a0d5c03f038a089c16d81aa820700fc007800b09f20d8c0c140ad86fa0dec1bc803f001e071400580ad06ba060c27a822705b502b6020862f010e00fc00781c50016070c28c86f1035613d40c1945f05d60af406b90a1034a078408180e70f1a0b241658d491ac60a9405640e7810e002c06b81c3116e04f412380e683c322d445785eb112906de1528cee83571bc40a6812503a608120d4c1b3007d014601f81b300820de4317837d06f6052c043803f001e002c28c81ab03c206dc0ac805102fa060c0cd84f509f213440a0848d06ca47544d480d72142013c2e281a880a30dec0db81590082003c1ae8050836f07840a6804106f218bc1be837b010e00fc007800b0a32044c244950902fa05fc175835d036d07860a6804106f218bc1be837b010e00fc007800b0a32178ca8b946f0222107ca84817d02fe28f40dbc36309ea074c85083c11106174c0a441ab86fa0dec01f800f0016056c0ae81ab0bc6044c0be817f09ea0d740a041ab807e003c005811102fa05fc51e84f5028106a616980d51956173c64d41a5829a24b20b8c08704fe0e4c1528d0081cf039c60b414d810e1ac20a5c5d72a2e1b7a0a3c519010e0ef404c85ad162904de043803f001604a60d880d0824f519463082551e1904361be8381062d033e0208333062d03361638d78818f17447d440878082021a022c8650fc2011448340898a3616040448566818724ac3e84099838a1aac59f81c50d560cb4586408380920d743ea404980820dec1bf8316807f01043018083007e519404c824f00921094061827d058e033424790af018d033606694650c0600fc061827d058e02640248425049e01040078519077e171c8578495299e049a066d4650c0600fc061827d058e02640418049084a093c02083c3019d) (ReplayFast.packedGroup 6 0x147c77484d7166a0994368900f02be065495282690a0230fc0b141f189ae0fda0f4c55f0c3a10fc31d84230c3e18642ba818b0b4d058e124816283c3161c29541d585920ce20e9c1f913ee4f9a0e5c027003e2f5a0b1c7fb13ba297c0b18a0a838b12d47bf41bf8b0e06fa0e1c42b216a119c7f041bf83ba14aa0dec4bd1f6d06ce244800c835f03dc07f41ad81ee185a0d5c485222506a612a90b082f751c40bd901c834b403c0bd8736833710ac0ad419380ca2ef20c8c3cb02e1063e01d802f1649062689a83c306dd060e2008fc88303122c11483a502fb0f0c2008fce82f7123c25e8fd482f300e45404177880a11920bac71b28d905ce109826b07ae09342ce854e800b4a2437d8715085645ec00292b682e341941d784790e0a11d438a910a82bb3ee495d415ba16a44a47f0415388f211fa0a7c3c9166d053603480290aed052e00c820300523f120a4c3cd085647b20a3d2572689002e005909e8283002c890413f801608d209ec00b299504de005909a826b002ca46412f801605d2093c00b20d1049600594348247002ca0f411d8016403208dc00b24c504660058fbc822f002c8b441138016478a088c00b210104360059050820b002c84841038016420a080c00b0e6903fe005906a8027002c00940ed80161472075c1fb01d3196c7e286cd0b2d039e242912c8113127c04440e5801649c206bc349274e155206ac4052959034e07b82da81a318cc36440cf878640da061c0330b4503062039276816b38642e68df48167124c4f3400f80160e1c0a7929701de122c1d2811b023a0cf400740ad87aa02b2048c091146502be10e824d20da4524a6480c128f102b65199105015a0a3c17a8224815b129483740ab804a26ca053d06f29a20d9c16b82af13620752052c3cb2199026623c9066812b0514097408986ee154a043c0332191020e22383bc810313ac6f640518792248a026c00b016501262428fc9074610041e18a80808b00942a140438016408a020c3c3226900fe89b8056801f02540cc400b807e003c0268089001606b40a0400b8086002c0208507276a0292020c04d0112010c005928f0159002e02480830086021c0e2851b0a32054c0058265134e0104283836b28ea1682020c1c50106002c4d3826500860144043851b0a3202942d080ab01320202005c14d010e146402683c1010600fc00781c50016146c053804102fe13e426885ab008a09dc49788a70ed620f2022c089009a146400580a7007e003c020817f09f2021c28d85ab09a205341e080830d46020402280fd02be02d405787690ac6170c06a8307052a0b2412340af810e1ff43f782c9058e0ae2020c0a70102053407e8089010e146402683c1010600fc0af8041001e07140bd850708ee519c351831d015e09dc06180b5019e1804272830f0c4a1ff43be878b0541033e0e280870a3201341e0800f08ee09dc0a6808911c20404066c2c9058e369205ac08900a202d447340c3811223ac05ac2c9019902be0268051007e057c4a6881112a2251c300830e814f010c0288098814b00fc020800f0016040c27c905a8113071404482da813304440e54089810e146428d8089010609842d5804305ee01240268051007e003c00581c3029e04d428484d101320de41be835d057a05f40cd80a501aa17142e189a919490296021813501320bdc024814f03860de415e8087010602241308519009a0f040a686a30a3616ac0b88083010e146402683c10a36022413085ab029a1a8c020929c813307148bf80428113010c17b803f001e0714005836905aa04d427c818302fe01148244049809a010c01f800f011201240d68141296a0bdc0de811301010126159815b00920202044c04300a2022442985de81130134007804300a200fc0d6814105ee06f404085df008601448ed81110bc901360218051007e003c005850109ea060c0bf8049066e456c2f280830a32021c04483bd0a36010c27f84f50a020104007803f0016060c80d85ab029a0134169814902fe0cdc0228049022638140cd84a1091a47542e180d525390136021808309ea1404007803f0016060c044804902fe011407580e9009a2134a2f81590942123404c4089808613d4280800f007e002c0c1804902fe0cdc8ad80510112072c0ae40898086022427a8501001e00fc0058183094201240bf833722b601440a78099091a17841ec83048133003c01f80430a02002c27a8183009205fc19b915b00a21792044c043001e00fc280800b09ea060c024817f066e456c0288e050bc9020e043803f0082003c00580830a0213d42b2901b0305020e0218087007e020c0d881370aca013ca5d9181007e003c0ad8157009202d2041c04300a2021c01f8083011202040d88565230207f49474089810e00fc0058099011206bc06b408981320d9404440998086022417b826f05110226028803f2172010c11d85e08107026404180888133021c01f800b0362035a044c045010e0d7c0bb82988107020c022804900a2021c28d8519011216ac3ed85e08113021c01f80410a0e13e480d8564810701140248087007e010404481b1055215941af901b0532166c3ed831702f20c7419a81bd0b0e00fc02184d1010e14641e080a900a2057c00790b910fa214c07e8305206e2d14197833109e6062435486ad0e4240a404c81a5010e)) (q (ReplayFast.packedGroup 6 0x89c0e88a0301fa135c07c807123d2157c1ff84250802009ca61923503a24c0c09c8a0300e247a420080f901ee157c26b80fd03ba192450b81c108de11e486286f90d8e3fa405a42d580e206fa113c1d1260604e450180fd01f2381a0e8c13900e24c0c8f48417140603e426b926901fa4b740ee8def27a237cc6f482210bf60ee46f589ff1be219246fa8a971bed04e696e813903c2137498781d12615078626e930f03a23b1209cc0fd02724b74176930709ae157c1028dd682730e3c09c938b09ba01dc0f041d181f247f209cc0fd25ba04e401d82ed03a24c1a108c5cd186907460138bbd1862018410882ae827304e401380fd03a2350c1708bbd044e30c20e8c139004e03f45df8d4505aa30cc75386cd1aa104e609c938b09ba01dc1c781e0827303f496e82ed05d6377426b80f708ea11e45de813929ea378420781d085d70bb407e92dd05d64c1a176c0fd1ba90bae26b8351094252ba170cdd90876378a16acdeb087637d2113c2c7067107f6013801f17d1058e2908042823717346aa40fd823604fc07e40b9859e126405c413f80e2157c22083e881fb03f496e811b00e2058c0fe813f01e64a9209fc16302364b7407e813f004e0f4476a413f844e114401d813f01d6326209fc1fd05c204fa113c55f044e0b5413fc0271da907f6038803b04fe0bac8f4841705da009c0fe42eda54a03dc01d82ed05de3204611933318190bbe15789ff286d0bb601d8067055e139a175c27f0076114416fccfb09a63bea147cc1309a6326213fc55f044e09fc01382c084ff157c113807105aa135c1ff864909fa11bc23c828f190a157c26b83ff084a47a420092a501ee431437c8c6504fe307a147c03b00ce0abc14742d580760e2c228865b0d9a4b0413ac11304e90b4e0898efe84ff3ee43b840fda5ba046c038816301fa0b4c16f80f304fe0f4478e42d381fa4b7408d807102c60b5416991e9082e3afa169c2d302c6046c96e80fd05aa157c175822726310bae16a855f05d6157c113936085a7046c96e8a030d124b7408d8a0302c603f416a855f05a60bae170822718fd0b8613e8f0085a7046c50192dd05a635c216ac0710076009c16a827f13fe3b1a13fc0270076157c2289257239a326413f8f4085ab01c401d855f1406114467d8efb292a473207ed2dd0236157c11382d501fa0b849b48a031e390b8616a80fd25ba058c01382df01e60b8499a42dfa5ba0b7c08d42e198de09f47a342df94063b1209fc13f1ae10b562af811b044e4b740b182d505be008c98c8a031a350b7e1c5811305aa157c11382df18d24c5c79142df85aa157c113936114063b5216ac38b02260b54013807100760b7c157806718a90b7e63793171e890b566b482d3a6b20132162cc77262e3d5a160c02319e90a868db8d7683fb315c67a8ed700ce134a0f4c0271d7d046e0f4811b03fa157c15041fda896046e0b1811b03d24b74031801f00ea495c38581fd26010af6152932e83d307a415ccbd5056717345f241e98236058c96e807505663b5426b81e88567018c00f807500764c04157c55f25dd0aa62388cfe80bb0f0c02e42858076007c326866d03f20f2c306942905c909de0898f6a83fb135c8f4829905b9046e14281fd02c60aa415782450076046c5ea8bdf17ba135c80184d31755046e00f824524ae1c2c1d381dd04ee135c08d82dd0a560a640f842af848a00ec75f81cb055b03ac76b42a982c60a14a25801f04e207ec01d82450b9603a476642a185562f72142c28501090a562e58bf2850b07f40b1829505520a842af8137050a0aae26b82048553058c0fe82950542157c12294f9026e074c6c242a18e86451c96e82a105322f72150c01f0abe04dc14c8ec51e02075477f4299882a525a14ac24507163afc0e585d302260a3e76a803b03ba11ec76d90bd08624d4c2d490b4850b2d4c0fc82848513044c76d421180120842142cbdd05e23bfa141c027007607e495d83cb0f9d087e10f8b5884ff3e6413ec4990be502360468fc084f7044c7ce41fd83fa4b740b18245004e09dc26b803b0abe084400480f713fe0ffc784949f1ae509de5ee8ec51e02317477d82c903f63aa2108c6d111b6123c23c821083fb07f40424211a16a09dc89741fda5ba058c013855f071603b4122949d0d9a0e3c28f827509ae07f401d86d111b6123c23c90b5042209de21284011bf509d67628f011b723bfa139c47919d909c62e98ec684df087c783408d853a0232134c471225d098e290811a84c33b742f98d6a82c74b740b1425f969a3b6c0e98c5684b34e9463a424783f600cc8db865b1e263b2c3668cbc848b018c0338ba08477147c7c342359f0e17347984227882e46ec27b926e844b31ac5b0806703a5088e2e68b8482c7058c9804221804e4c6210fc067010d058e08d8163037e0024103c49f0da106fe26b855f26e9058e26b855f201e08140b18a0301ee081c0df821f1e62349c6ce93331f05087e2af84d7040a058c038843f07fd081e2af84d7040a058c937840100e20ffc50180f7201e147c50b8441040e11bc6938f61191211e40118210840f109422084fd08de11e41038027191608460338033225d081e78c8d8f0b0631ea102c6450aa5058e26b816303fb00240f4d1e903c3157c1ff83510845058e26b81dd02be2cd4368816303c207a4774416383ba) (ReplayFast.packedGroup 6 0xcc033821f065e15dc6b5421f80ce00cc32686c7059e3f1c0fc821e865f2c740e98db2844b089400742a1801e414c112c649044909be5c281d31f0d089603f8137844a3cc2096c06700663ca42909053026e36940cf86551ffe544c24785ed025904de03380331b0219343638fc703f22d8a03fc00f00fe0cbc1a28137004e0a84007807f065e0d1409b826f004e06b42e694dd0066364c0cf834d0672048c80b8f7286730b1c19c8f5e84df009c13782a1885a06b42e682a1033e0b1c19a8696854353746c9426fa9ba009c2e681ad06ae048c1269017084a3dcc2c18d92826f0cbc0338033001e0c8c007807f065e04dc2e683590542048c80b826e8543019c019864d0d8e0d6a137c0670066193436382a1058e4bb413742a1854235ca1adcee525da35b21acc2791dd50d5ea6e8f62868b01fc1a285cd00ce00cc1a142f799ea33dc17b8d00869f33d4a588cf6868b0d14011832f00fe003c0d68cb3069a1924680434d885e160a1a2c32f00fe019c019800f026e0c8c2e6834500ce00cc32686c7069a0d3c97684d319850d3e7c28fa71b5e149407e848f2a250d36019864d0d8e4e5c9b78dae868b019c9ef85cd0e3600cc1a2834f09a634a41a68d3c869f3e147d3834d8a4a27ba1a2d39714ce06f47c243439e12134c68141378066019c19181ad00ce00cc32686c7071a04dc07e936f091e4a840898ee8826f4f7c1c683431aee156c08b81370a3e17346cf8d93212a36d21a1c03300ce19343638db91af10ce697686cd0d2a0cd4098433781fa0cd624787368667019c019864d0d8e0ccc13e92ed1f210cce6d18da505924b82187c64d0d8e0c3c0fd8cbd09a634c2117d3e1262e09f411742f59ef60bd47bc432f80fe09c605a93b2845f044c7ca407f845e003c05a832f00fe009ca6e8ebe80ff02d4007822f065e0cc41388ec700fe3afc24390030b0a11ca03fc1fb085a0f2403f83590d2509c60338033071a53740d68d6904e24c5c08b8eca866302d4761432f8652019c01983231d850cb624c82cf0d2d0cae21680670066056a191c42d02b508be1178027001e0c8c19483251d7d0ca60118cf2864b121c8894323845e008c013800f1e325374684422f845e003c1c68ec1064627e40094323816a003c7618067006619343638ec72366511c22e8270863b00cc7db89ef097a1494533944723663d3218bc4a329a108be007822f060f12148a3422f801e02d411742618aee3cba117c03300ce19741178ec120a6188c950848f060e15ac13043079e1e17cc6ba42fb8ad63b42138cebf0aee3b22117cf2920a64a842478d810be63cf2007c00f045e4b02128c42b193508be00792be815b10b40c0409f833e4c6a048ca2307b20bea007c251045e00645a980b5045e094405680271daa3bbc138842d003e000c0af868917ba024477f8231001e3c02048c38704aa160c6b88013013e024477d4271845e09440138ed51dc61b54344400f885a1a2477d81fb0172003c6b840ad845e09440568271016a3cdc216800300020c160c08688815b0944117801904e202b45b28f2b05d30f5429293c6815b02d4117825104e200645b2815f1dde077434482e9015a3bfc777800104aa10bc6b8850f20223fdc36487132366417420087431df502b61c3801300f202440568f7e85d3057c0078eff085e0ba46b84271804e3c72128c5d3045e09c418284c30c26172c12880190046057c6898d79001e2d6a176c2c9004634b465d82e7a5da1b2c20c42d18862160a048c74307b20242138c271045e4df4292814104a10ab61c4855b0c4d09c611783051b0a068e2e981a284a3009c96841a38986006400f80030002292c12a842f062a1c4c0cf81a31fee1b1c3aa80bd23523fa42c9845f03ee07d407085cb05a21a02123c255028e164c05e8403080a2902117c22f2601031677d8ec505ea3c0204fc1fb007646cc062809f0d9a2d4c247867f28865342118c55b026d08be95f80b502d62ca4687416b845e05ac960422f816a05ac63c822f00663b140758efa845f31e47718eef07120b4c019864d1fee095421781d3273202f45a981f3039b0364a64416ba57e091c176937d00ce00cc32e871b0caa1a9432d87490d9a1b0405a830702d6292c15683171fae109c94f84010812424c66e81cd045e08c42b48271236603ac29b853903ca094455e84b705ce1bca18bc2f71e190ab605a830700ce00cc32e871b062e3f641568ebe862f019c0198f0501d63b22183c06700663bc40758ec285db00cc9be830505da529c89842ed80ce00cc32e871b14960e2417680670066197438d8a4b060d0bb67ec82ec860f044c7864305816a343a123c0b5060a4df418380670066197438d8a4b00ce11741238f06861f17347c843079de246dc22e8ef4860b058c9be42fb8452349217bc52502810bd60fd8cbc85e34e5c79c8db91f210bbe2e68f9485db0e2414442eb8ab61494076408d811a001a0b1c38902c50b8663682998b9a3252113c1d31e75084623c81e1801a3bf20bac65d02e90746203847d118104e626b855f001247a41ff829909fa11ba07ec2c722b102d629880b501fa110498740fd81fa02d403ac0750abe135c22083fe81fb04e407e85bc82734b740f082ec816b03f409c9303140603e40e8821103a24c0c09c8a0301fa03e403891e9082e127409c930305aa))) (q (q (ReplayFast.packedGroup 6 0x8c00c80e1038a03f460441c581e634741838b0481fb0d348a740e1874e01ac98c9215181632d46888afb07b20e8412a84010a1e19ec8bd40bf817a04b400780910c9203dc05a80bf01c2096423080f701e61924070803b00d6001c345865b0db6495c385842b028e3ed48518fe108ae123c25584bd097e11bc23c80fd058e1dc460c82a502160a6a07ecab1155e173492f40e1807601ac32686910a5a17fc1b7809707864d8c163819f233a53dc0f981f90286016c5ac40bf80d60e9c32480f708c2485405f8c21216e0b1205fc52d017e45bc13e82c4817f01ac92b871b0e164c5c0e2907d26c102f6096800f0122192407980f708c202f40138023017e038407e834d04c2072460640fd9a3a072469340e1996e07246cb40bfa632072468440bd817a4ec407b8c6b184207243118521006e4aa4634909518e502f6035864901e603dc29685ff0066193434881cd012e35dc0cf80fd058e123ca7b85cd1a7a05145ac92a11dd1025e03580330ca2404432e871b0b461d6c3668255085e074c9cc8db9068a02fc05e85930b2a07d465884590f2619943b080e12056025a0e6c06b0066197432480f7039a3cc40e486230a423c8c84a8f52839b01ac01986512022095421781d32732143c05e81f303ca07346bf412d801e024432480f301ee118405a812d043e008c6088cbb1a5e0b449b2421f816a003c048812d05c2192407b8461002208bc9af93171e7504b607b850b01e6316c09680270046348c0e48d18825b192407b846100ce196c32886cd2022089c10f8ef503a64dbc6ca812d12324a82113c0671e52089c9af832f1e75024600780b50122531c0088247004609dc2168323065a453c1a6809f04f50cb6191842d00464cd40cf832d1e8d0c8e01184c30c26286213bc2470032008c0138d0f1a563d94a558b88848f04dc5949300838b0dbc91884ab085a00ec03386512022196c3ad8246826f343c2ea4091801e02440e28aad03924aca048c00f038a024409b81c90ae104de01e93f10022044c09b4091801e02d419181c500220ce4011809103920d5c2e98d91069a09da1abcf1d03460ab479140918672008c1ab84830ba602445be435796c23c64a558d08867300cc035865d0e360ce40e48da916be3c7412684251fad0ce601993f106710d16217905c86732d8478c8f2b294e1d0a0e2d2dd0022071419bc521008616e2191c323066e07249f64337a6aa3d92197c24d033e09549bb432380224b747bb83b90a42010c7c6431d8796006432e90770dfe123c8b580a482e310ac0b8429998da02d414c42fb980a302c9768c14850730446138c8f266631b2137c1f9005a03a2130cc0f29ba31ea12fc4a30e6d08ee2e68c2a801f003c042422598ee31c461081fb006e028e32c8fc680ff403c2c28736801f028c03f800f044a537400c80271699089603f80a30046006457c41e59622414c5b0412d96f6414c58b40a3825a01fc0338033001e02d432e870b03ca028c112823b066a409a11dc0330c9a1b1c11d81f9197a19b432e870b05063d9c2438473091e0c447c8423b80660c8c019864d0d8e2e2c0fd8cbd171d089603380330c9a1b1c336865d0e1602d4a6e822503f20a0c65e83231ecd08960198067016a0c8c01980670c9a1b1c1c68113171a36e45c740a383ca01fc0078225014600cc03382ee8147019c019864d0d8e08ec12f82610a4a27bc05181fb25da32f4590426183ba0f3c65e8b9a84bf019c019864d0d8e4e5c6dc8b988477019c019864d0d8e2dfc0fd8cbd170908960f28067006604b403f800f016a537411281d304c208ec311838d0226097a11dc0330c9a1b1c0fc8cbd03a608ec09e80330cba0bec773426180ce02d411281d3071a02d40898ef4844b53740198067044a098431182a084c300cc32686c7071a2dc42bb8b81022e2e0c6dc826e844b2dec8298337162d0796096807f001e02d40f2806700661934363866d0cba1c2ca6e822505060c8c78d422580ce00cc1918b6283cb019c019864d0d8e197438d800f025a01fc05a82251d86079476081f9063a0caa0f2c0b5001e01fc096822500ce00cc32686c703c9089603380330c9a1b1ca6e8225065e07e4130862320a60ce42bb8f251f8e35f219ccd871f8e3d52130c38d026e3c6408b826084bf097c2bb8f0c865f5374112806700662d845af86230aee2da2150cb4d0aee2d5a112c067006619343638b6303f23ca48298d811f8e3cf2096c12d00fe0894033803305420bbe0fc80e88543019c01985cd1732134c583422580ce00cc112800f0646003c15082ef1d8214944f780670066193436381f906573b347e38d6885df019c0e98eca8543019c019864d0d8e04b403f800f03cb0a845b58b6116ce14940fd89ef03ca1a6c58842a180ce4e5c5b34225816a04b40338033061e3b0a096c07f00ce00cc00780b5025a0a841918224854304b4007832b00fe003c1c6811300ce0a82113c22716c50a8605a8227016a2d8a096c07f001e0e3405a812d044a0a8408980e720a6188c03380330b9a0bbc2bb8d93069a3dca177c067065e0d347d542a1871a044c03385cd04dd0896033838d0226087c5c781d305dd087e019864d0d8e36e4177412d80fe003c05a812d05420894073800f00fe0e3410f811300ce097c03380330aee188c7aa421f801e01fc1c681130c46) (ReplayFast.packedGroup 6 0x44cc111822f02c64b7497992dd272214841c48b53005a010c035865d212a3bf2111c22f2722058c760806b04de088a117c00f045e020c9cd423b844e15dc5f0422f801e3b04041c52107ae020a113c65d0e36101ca369175225d058e96e80b52722003c7698eef1dc2058c13c81251de635bc5ed803704e644b2112c12517d1068e75f80ff17a905de68380ff175903be67a80ff175502460bb847d0551003e077800f2722024407c92c1257e03be07780b5001e4e4404892dd01f23bbc03481a3243d03be05a800f2722024407880f9044a008c66480190046009c07880f50ba6341c6858afb196a07243a180ef26f1089605a800f2722024496e921f01f2089403493da844b00cc07c80110cb61b3413a41a38066068a10fc06117b5079600f80231759068e07880f905bd024604880b9001e4e440d1801f004e03a65eb81111da902e605c80918122174c2e680e71e0103162429186817302e49d880908187316462e8279183d02e605c8091001e4e4406180690066197438585cd0ba603147759027091e459478040c580de048a061c0b9016a003c9c881a302223bba05cc091006602e4074806909a6030c36082a5016a003c9c881e51dae04d406241e5812202d40628091017200cc07480690cba1c2c06186c1054a17340079391026a068c0f28ed1204e123c8b28f6c83cb0a9401983890a423f0402182331db1068e2e98090826b101c7f8912f046611e423e9187042103a613880908173024405a80b9018b2f5c5ed80c517be07ec034803301d1031603480330ba62f742bb8be10c92188c5f1819b17b102e605c80b5001e4e4404881351d4e1b3401981a3018a3b5c0fd8cbd1db9031675386cd00c200cc9c88407225e11e48c385d3018907360068ee68347024427380b5001e4e44048813500c200cc32e86ff0bfe101c8df912f08f2461c0d18ac1096200cc32e871b085a48c41e283ed08c613842648ac30e5d068e0079391080e44bc23c91870122023411985d31dc6058c77e413592164f7205cc0b9012203862e68bb28173038403080331d4e001c360866b013633d4142840b19fa02e467b40e1812202d49ce8cd70122038409a416b8946459209ac061006617341a140e18122003c9c880610066038467b9231091e459499c40e18cba1c6c1268425205602e62908389008633fa048c00f2722024401180b918164dfc4858c6e817302d40079391012207a41c38019004633cc76180e1026a3b1c0fd806f0206048c6b48ec1085a02e47664135a9ba01bc1c38b4b1d8a040c09187431ad23b04077c401092a3f42070c01f17a9024662a8091016a003c9c88ec325b63b24762918700d200cc24285771d7d02fe21784bd1fc10246007939125b6024204bc557001a18ac821857c81233b1402dc4db187e459202bd3871e6d003e05a800f012202fc23080f701e6025c070805b0006009c01180ef00ae0bec60686cd1f9212143848719025b100407ed0fb05b9015e00c8023000600ec21680fd229e0b1c0cf809f25da1b34384867f0d2a1a4c05d9253078603640a18057160d03f62168d33013e34e2077c02305060bb4698405b807603f4035805b01d6317a02dc03b00d6196c36680ef06de0f0c01d806b0c9a1a44a06827d058e067c8ce94f703e607e40a1805b173103f60f2828281c30384011936518164d6c99a842d03f602e468940e19d8601ac112803b00d6196c36680fd1e8209f47a74097801e02fc0798091016a038404b80270046006405e812d15be30340d58c0e825b03cc230914f069a0bda05ecd2315fe06ac68c409781e603dc04b828300d64b240fd919d0475025e07980f70066019c05e865b0d9a025c077c4d325da32ca04bc5cd0bfe025c0e68fa681c3003c05f80f308c2024405a80e1004e008c00c931926ca302c57d8d0926b64cd421b81fb025a149468840e181e603dc070828300d60892070c0f7002200cc033865b0d9a3b0c07780e101fb07ec19540e19e5a0bac7a640bf8122003c05a80e1017e457c64e80fd0032008c8af803b00d610b42e98135229e0b1c0cf92ed013e1b34384867f0d2a1a4c05d9253078603640a18057172504d62168d33013e3e6207ed15f007601ac07e80eb0ba6326207ec06b0076196c366915f1652087a05fc0b5001e0244070806b02d600040138019017e03f46438c6f051e31fc36a8aec81fb4afc05fc16b0032008c01380b5001e0244070815f01fa174c8a78121069a03ec9f780bf17221b547b540fd82d6008c05a800f0122038407e935b266a07ec0968f45026a3caa096c42f04aa15ec8d440fd82d6008c05a800f012203840d180fd03f6089c0cf812d1e6604d47ab4227a83204d496f40fd82d602d4007809101c2068c2e580fc843f4c1426992ed269103f604880fd039b04d47c240fd81223e9a077c06b0066197438d8a4b272e10bc12a867d1e81038607e80e109de008c0e6821f1f1634ac0778da11f1e0b1c173421f8046174c0e640e181fa3b0c07081e58076019c19980ef061d03f607e802303ca009c01180190ba634ac7bb8f650daa2e220f2cc6d039b3ce49b2935d03f6067c79e812da23a3f1a07ecec3017a03862e98c8c817b00cc033865b0d9a02f477a82f5017f14949eb40bd8066019c32d86cd05e1024600780b50122118407b80f30c9204b405e80bf004e)) (q (ReplayFast.packedGroup 6 0x19442bb82a10cee315c4de80e8838b068c0e482790c4609b49c88d570c4607240358e811cee0714623426da30e11e47408e771aae311c202803100d244ba0c2c1850bd1072e0e58bc08443071c110426189ea42320c9c06b032505ce291817284b30e34346411d871a047212bc3090bb1003e0e3800e84a70bcc288422f880e2302114c01b1b810896294808883f73a442e68eb4826f07ec09b8e9883f717449fc41f78b923c920facc451875073e1dc8576838b4dc41dc856a836300c40b141a3831a3c5c2e68ece831b17242e88ecc82ff3c2c2e48f0882ef173473941638b9a2c840148c2a826f173475e413596de17245b641319e4a172479340ef81de2ba40188b1081df00a40158c2081d714942948e94819f005c59740118022003c97c40118022003c96640119c96003e00880cf026203ac007838d0046007c01380ef29ba05da067d2dd019e03ac0988023229e03cc00c8023004e4bb4366870915f24d3c0d5848519ee133c16e413181d6007c01392dd001e058c0fd80190046009c67d8b531daa4d2436a82291dc60f0c84c8f0081d703ac008c0cf00225022075c0eb035a04d2075d2dd016a03ac9ed80ce81d7033c0078131071a04dc01d813501d6071209bc131026a09e49cd80ce826b03d49f480ce81d701ac0754131a66e033a07ac1fb019e003c05a919d266603d4098813502fe4e44031813717b505fe26d900f19f104de1c68118826b04dc098c0f5019e4bb43668695006e0b1c0fd919d00be4ccc96e800f00d601949c8813522ca123c098819d141a173481f890b175504d667d8bdd031a04d207ac0cf02424b7400880b501ea4f6c0798e1281eb033c99981fb233a4b740358e0e819f4b7406780f50046402c76240f580223b1c06781b125ba02d48af80f92722402c9e081fb006e17fc32d913d1f8a1b3455e8abb064e0a9c0f191ab1f8e09b41668468819f003c0678027003e068a067c0cf01ea068c00740cf819e06c40088ec703f60f2484c8ecc82ef04645eb416397ba03fc76a40cfa2be003c0b18027003e008c06794dd02ed058e007816301eb457c0bf81b1006e003c05a8ec301ea09ec75f41c5820a4e420d8d15f035a35a20bfc0111d8d05ae79b8d8102d63ca20afc11917bd03d60fd8037024203fc5ea80650cb61b3419540cf844a3c62041c0f302fd004613a80cf00220064011802702be00ec12c808301ea09cc32481c481eb008c21580f5021703cc8e040f580060c12067c0110046009c0418275269d024628f80ec8023057c00882590106003c048827502164e4407c80f5021600ec7078d71058e4cc40f981f916a61d0c1ec8401206e2f740328147019d042e01d806b24ae1c2c38d8283019f09cc32482608123003c04182590022057c13a80cf272203e4078809101ea00ec7078d7117ba0a940d882c701c6073c0f992eb25724a3c11740cf819e192498040cf8bce00ec035865b0db6495c38580a9019e0b1c14790bd233a03cc0fb81f502162afc67a8edb054a10ac0a38fb504a60a6c7f0918308ae12441859138821701ac8ce81f503ee00ec32d86db217a0b1c2f3827f054a0a6c1a5830b02162b143258256821700ec03580070d1610ac0a38fe123060e44085427f81e600ec68081470566101467f40cf80d600ec9a9934927ca4c046e082a50856051c07b8b0f080e033c5db42758ba600420afc0110106057c13a81c9273509d69cd82710772139a138c6232779057e99b80118512020c12c92dd04fe0aa49968011022600dc090806b02be03cc7e4848508020e8c8a383c31502374c6888b6b1eae123c138415f80d6057c7a2827501f50aa6041825905124b7413f822122be03e49c8803725521c2c00882a8856703e433c862b001a088c235853d178e49442f0836320890aa60898ecb0a8e3b32147c0370c9a3ee477f85471e010a2614481c91d810a2675f92dd0106096413f822100220a249c880f9066e3caa144c03725523b147608521212a0a163118ec8850710ac8bd9079075d09fe5ff930084fb3b4c1dc8ef284ef3bdc2e6833081cf4ca4686408381ce4c0c485808284e30b3c878408381ce4c0c26d901d001e039c981838d230e046404180b5048e09dc1388065056509c6981838d001e04640e5803b033609c4144427b80ca089a13bccf31d7e008c08c847917aa04140328407270235a2041c083260609dc986913319ee0a942228eea8107003c0419303273609de8998ec084eb10ac0c0426f8ba62e220d8ca0f19f60a942228f0082ff173468f413580e613540d8817e812302447628ed50076019467d82a51f8604d2048c5d3259e0194203809082c73b040928bd4819f3f140679182826f02d409b40918076495c048912e81cf039c96e800f02c6533400780e725ba058c1c681190395058e00c8023003e09fc5a98387228e04642458bb081cf058c073826f0076058c96e80b5272209d4777806b1d8a0bbc5a942758e86002c200805f1dde051c139c38705a509be05a939125ba3bbc139806b1d8a09bc5a9427394463b8a0b1c2732606058c9c8803b016a3b4c035819b071a0a22139d30302c64e4412c803b00d6066c138c38d001e046411d838d022e3b2c130c5cd1e25096605a8246849b018c5ed4247a7663b0a117c2fd0ea5033e0f980ce8447155c006862b08f252942be41638446) (q (ReplayFast.packedGroup 6 0x3c9a0decf2500422fca0d9c13100ba06cc5b7801700363454a6e8f268367030c0d981bd026201742e48f2500362db20d9c13100ba17245b6801517e504c6061805d026217440d985cd03563dd4012939f038b03cc58c81228367174402e85cd0356300c0108f74823f03cc244900f05762c6c08f4131818601742e88131036606f60ef8086836706c400d891a826304c40d8c5cd173904c60988015002e53745da413182622de40108adc8263005400d8bfa8237046c5bb802115b5046e00a801b17f1034656980211699030e02e80c302c2352c0138019004635f458883251969030e02e80c3023604c40d88e511caa394c217825501a244520d8c131004e00640d88f2703562dba0d8c019026206c42e481ab16d906c601381f682634b5c00f85d10b9a3ebc601834d02224e4208dc11b262a017408d819d003206c42e48e9902622dba0d8ce9702622db20cec1e91c61046e96b805d023600642e885cd1d7a2e74098c529086d046e96b80271235030e0a180c30213246c09840c380ba009c71880bf804e4f6202ec05d18aa01749d84087890a0f4c17f405d8186046c30d81b100ba06f405f80871e4a07d40ce4087836201740de80c30236188c2ab806903ba021c31581b3021235e2043c2c7010e3c4a0d9c25308b506c62e681b300ba06f401985a303621d6c15f81091b1210bc12a85ef0b2906ce02e82cf037a17340d8c0330b461b340f3411b837a030c02e81b104e6071408d419d9eae06746c5411b80d200cc32e81b30e36046c1a28db5080a364a0e2c1bd017e017403480330b461b340d9936f03ea3c920d8c0c300ba09cc0e2827900d200cc0d84273890a02241d183b71ba507160de805d059e00cc2e681c4837b030c36b80be836317346be81cf1b0d06760de82550066299c18a8713033a1b1c7ef8652823700cc03486512022021c08d82bf033a194a061c1b1018601747db84bd00d200cc32e871b14ce15b20ffc0f7094652c407741b1836250149fd41efa45e51aa0d8c05d018607bc03480330cba07fc1678f571eb609540d841ff80d20174043856c83eb01a4019865d0e36168c36681f503ce0b3c7ab89010e9a46a20fac03300d2073c1c781c5059e3d520f3c033288e079a0f7c12100d207bc02e41ed83b22b1c0ed40c3818607b40a18ebe83db246c0a1c5250111030e0a1932b071e01a402e80330a4a161c061414380ba00cc2928069017e0e24a4581cf277902fe02e81a3001e02fc61d805d0346003c05f8c44823701a4019842f27a902fe02e811b0346003c0348033028607b46aa8e71017e3eda0f6c00f1c6201a416480871c7d050e02e811b0346003c034814300ba068c08d82cf00d2003c04385cd1ca1050e72981ed1ce1046e0d1805d001e07d402e82730346003c29289ef03fe046c00780330a4a09d416381430b46123c3668e3b1c6636349278b2c84eb003c29281411c89050e0348033058e46742d190ef03e61b340a18e3b1c6636348458b2c8237046c6a541ff80ba068c0078525071207fc02185131c9d09ce15681a284e339642b58e6e84db3b740e78f0e83ff01a401981ce83f70b3c04341ef82c24b0c0f6c2552179052e202814a838b01a40438f53039e3c8a0dbc4051e4906c6217871b0eba181c533417380ca01a45d040efa9ba1a0ca5a405d80ba068c0b980ef18aa4ec4077c529011206c40e2852900d227bc87980ef036d0716294838923323b220d8c529011214a44f781c521e606c403481cf09cd0716294838923324ef20b9c05d034605cc62a93b102e714a4044943313de05cc7648d6900d200c40dbc1cf1d7d030e1c480c3039e3c920b9c529011227bc0b985cd1af217340348031036e073c76e41b780d200c432e871b0b661b043268529286617347d58f711cde1ed448084bd1802403c69d930903e607bc0f6943b057e093c18d939083673dcc0e78faa82e714a408e40eb8b9a3e8a061cf5701ca3d5202ec163026e017401882792751017609b806900ba197438d817301d63a2436b8fc901863a52075c05d026e05cc034865d0e361b5c2e68e9d01d63ae20b9c13700ba39d403481cf0cba1c6c36b85cd1d723adc1a2890108022f4c120902e829747dc1cc40eb9f92030e200834480bb058c9e580c300ba07ec0a58e89011206ac0758b3f0b2212f42a983b72269052e03485cd1d3a06ac5a494dd036e052a02ec05d02c7314c62441099f6e13ec329405da79639d40b1813701860424251805d00624ea202ec069039e01740d993b68213030c39b805d00624ea407b914080bb01a42d181cf0cba195436086ff0d1e173475b8cef001a1174152930908f2088c0a581f3219a042403e805d1691058e06181fa829b17349fc40c38186486c0e241338576086c24481fe815f04cc05740e9880e0c82057c389015e004a061c1a3038a030c0e480e902c63afc1dc814d0aed058e0348c54829b188c0b9827901dd03a614280c381d2188c0b981c904f20e9c6ba80c3272235ac03582790c4605cc6ba83b902c615da061c46101f2030c6b5814d161d03a6311817303921484074826d272238f4719806b080a0ee42b5913f26e24e12136c0f91c7a182c61c8e3300d215da074c2710392188c0b980e92722139c035862302e6148420283b90ad644fc9b8802b07c503a60748069276103a630580f908c2) (ReplayFast.packedGroup 6 0x6f624785528357157c15541a98e160b720d3c4310351067620a8fc8832f018c265418788624b920bac4d901f240720b7c4171f91054623c91d6829b173c68a413b804205d2087ce3d001e3c42050c00901c6090491980a1067a043c0cb4053a5b6014a099c00f21a103862548fd68197174c02940c98042483a03cd2dd00a50176a058e8e80a7013c97f8f01009f01e407b84a328e2038402e8079094603dc02994cf077606d43f9865302a2013ca5982d680a701e407b8389002601e42519291252603dc02e80c9019604ec0298ce681c301e41308fb6817f008400e8d06815f01945f240a3830e345a044c02101c101e60448079275e07243118ec9033a3afa03cc0890b9a01e41458623039236d40ce8d9280f3173403c8089014600dca018ef700ba0e2431181c9001e3c3c76e8e41077202bc08c80bf17ca019411d40d181e604ca05fc05d0186006c06840a380ba14840a640898146022405f93ae817b008411340a3811202fca024089814609cc02e81ab011202f489a83b5076e3f242a9820709f6106c0d3411f8b9a3ae203cc07928c1028e0de8d69037a028c0ea93ae814707a40de8ecd059e375475f8ec702de3b0c9e0811f1696028c995411f9b1a2eec36640a3801e38c401b811f19e6009405181cf03e63b248a5822300fa4ae20f4c1bd00f239d20dec1bd27d1071607991de81a30714068416f83d205ba0facc3f08ed07be14891ea83a708540eb41bd837a074a0eac49f22c9074e0e981d503d3145402e84cd14c507560e9807903aa17347428de5287e3b7477b8b5b00d6006ca1541d5a76601e4a0285cd1d0a379476e8037001e01ac720811f1a060094136919d044607cc03e914b2571047e02e80f3024a047a0e9c16f276601e4a0283890086074c2e68e851bca3b74681803700d6009413641d3893e1cda0e2c0f3024906fe12d82d8837b043402e419d877244ca0b7c05d029b127c21e4079844a01e2070c4071fb651b203cc1a301c240c42ab80791dba0ee4787407980f20ee42e68ec88287139c75f405d80ba4ebc02e940481bb01845de40798b9a3afa02ec05d09ae0b542af8079037e002436888db187e23242ee81d92862076a05cc0dd1e7d021e2e88ec280bb021c02e8ef6810f01742e68ec280f301e404380b9093e191c20b81f5258d02e602e808703de06f2043c079029a02e432380b5010d02e605c805d1cc201740b780b9829a01e400780b90c8e021e20a80868173053402e80b91e7a003c02e819c817301e40a1814d00f201740ff80b9272203e405ec49f28e102e600780b900ce0e3c1d394dd03aa07140e98023017905be2e68e48829b01e40a681e9093e191c20b81fb03ea05ba0f4c14d00ba07bc755414d80f207a424f8647082e07d40fd814c840f121417f41fb88724a4a0fac1390da107be112807883d301e402e822503d107562e68f3a838b019c0fd41bd992a07142e48c9680f301e40de805d08763b0a0dec07900ba10ec9d9407980f24ebc03c9404833b17447cb416ba80e03d62e880dd8b9a3e5a066c06718b502e66d385d11b0101e603c80b9001206fa05cc20700f3017403c80dd01e901e602e80cd033a01e40e280b91cbe39247308bc503aa389205cc05d033a02e203cc05d05c20e240098615019a017423083a700f206f448c85cd02d506f68c38479019a0174a1980311da62f6c5998ef2833b4d045fb801f1cad033616a80cd033a03d602e80f701ea06f20f4c5cd1d19071614c8c4c837b353c0078d5c81eb017423080f3037a03d4311827c81eb38dc73d80f51de106f66b0800f267e009472b419d85aa033402e80dda062155c13e40cd80ba0b5406680e11d864f1405cc0b91cf5033616a805d019a128c30a82770339033602e82d501ba038416d819d001e397c7248d4f019a04440dc939104ca3ab20cece25004e3a6a070c49f0c29037663e80271879033e0de81c4814f029c57d801919a5029e01180ce80bb029c139805c817f149408e405d80ba067405f80dd004a33ca06ecebf017f067402e80bf01ba009401080e081bb01740ce80bf0b9a2fe400e8d1e817f067405f81ef00b902fe05380bf0dae029c0f480bf0222037413c81f481bb04843b982db04ca11ec12f80dd1909097e283850309f64064810425584aa009c97b4255a5e239620e2c2c11c6506760ce81c5023f047c33041c5838a067206ec49d01ba067c508419d80ba02fc0ce42539876009c63440bf817e01720fbcc85004e311205fc0bf09cd07d62e68d9283d307a475f84e703d301740f4801b169507a600d930c83cf2b445af80171a0d03be5688b13002e32da061cad1169a005c67a40a780ba030c07781ff03ce04243b9838901ee004c2518025004207a484b80a7233607be01293ac83d32eac3b984a3062e07bc83741e78212017406184a30e6e2b42077c05d01860e9c07794b104be06f41a780231c6506f60138cd081df030c07b84a301de06f402e41318262009c00d8b2e837b2c240d9cb4d003238ca098ce4500322d7a061c0c3258d047e079811f0245005600a8019003e2b3200acae3002a2e7a061c0c300ba04c40d981bd0ee64fe40f481e71e4e00940e28d1483d3000c1ea82e92226424ca238487007e127c06c809d0776075c21281f30839079e2e48ecc837b06cc098805d035606f42e48bf50042))))) (q (q (q (ReplayFast.packedGroup 6 0x2d620c4c2df1fce0d145aa8405027a2d5a0c1cb5105be0b3477a4153806a496438d815301ea0a240c48ede82a70e3401a92590e36019c16c842d02a6060c1558113169a465c76b41839db6060c1f7415388c200d492c871b00ce0694167816714ce066c5a68cf5091e12f49a982a502a611ba16cced3059e0af61558ef4842302bc14780352722496438d82d927220af401a92590dfe4f742e98b53079602948738210857b00d492c871b057a0b669ee828929e50af69ee82bd1b520aac5948efe857b00d492c871b0e164a3483e8ed482a310040a8428f857a0b64057803505c2375c14782db87160b6a147cb271bc60b7c906870109ae509435e900f051d0b86a6e816f033a331c06e94eb25f50af6057803500ce496437f82d9057a0b8405282e508f210048eb82e305cf149c2ae828106390b8e01a92590e160b7c96142e1815e469c360803524b21c2c17082e31db615741108ed727560c4419a8cf485c70b840338431232e3b5ca12891a85c3019c1c5803529ba05bc0ce82cf05b634045f182a505c63f02167c04103f5036e10180da857b0af45ac85270aba0b3a15ec2bd169a00d492c870b1fce2d54a128ba8857b019c01a94dd02de067457c8ad3057a2d5a16cc2d90b790b7e21892ba85b302bc16c8bd10ba60e2c76a83cb03f63bfc16dc5270aba03b216ccbd105b2122c7f783a5080210542e98bdd215a3bf216cc0af17a216f48d386c10ba633ec9d58efb0ba2509478142d7a84a3c22163caf5058d0ade2e982b685ab0cd40b342d38ba62bb2164c02f15c10a2621690be82db131c0b64285871a0a12045c233081e022a142c0f328990a0e79385cf1e3909c62e98c9e81b700a403080db293102be057823b9d8202bc0294227801246ec20b92428443148c16741c9806200ac57541bf880a45ea0dbc4850756123c6e9417183fe2d4207fc027003e2fea002d303009e001407f8ec08283013c76040ff800a02be9818045809e4e6a002c2c9260602bc07c939100d6068c16680f308c214c402280050002088401180491a21001698181a3015e0b3402280ff0a620b2407c939100d605c409e8141000a080438581b7007210ac2a391831e9e0f24792400581ee03e4079846122de3d046be8005080e10048f38bb882e3011407f9303034602bc16682c901f24e4403580f7037e05046b482010e161c6c0b881b79eae3c8c7a6849914fd05c62a3917b036e3d520a0d303034602bc1668045059203e49c8806b17fe00e40a040458592068c0579303059a14c40b880f92722072409e804483930b240d180af26060b3429880ff02e203e49c880f7037e01162e68f1300d603cc07b85cd1af210ac8e08edd008a3c220dfc52304d6508c14181be82e34c0c07c939100d60b340b88001004603cc2e680491a7905c698182cd01f24e4403580f70b9a35e401c81cf1e2503fe98181a3015e0b3416480f9272201ac07b80f308c203fc96980a70c9a3ee40b881c916da2dac2a38b10839307247ab916f05123c8a0e4c42b04523ed4142849926c105c607b92d3059a05060e78eca81ff4c0c0d180af059a14c416480f9272203fc03585cd02863c4c1148b5a81ff4c0c07c939100d60b3407985cd01fe008c00c8b0681ff3c4c5ad802f039d02be981804f015e3b040d19303059a02bc981838d01fe04645ea82c9299a3afc20380651c62007c0d1810d1d964e44215917b000a0e0c388871b1d8e0f0c33a8201027a084c6b48ec9220a3efc67940ff815e4c0c0d182c91c622d2c01780ff1d96149c169814127223afc035831c81ff02bc7188b4b00324c0c0d182c901fe3afc0b881ff039106b601789ad075d03fe05782c9260603fc5ea8065044d02be981804f27364c0c164838d0b9a02bc12e90c703e606b408c826b27b22f9478494cd04b23b747878407079208cc82f41ada606068c05785270b9a0b241699391047601ac0d68b5b005e0c740a08edc835b149c2e68b3b005e050412c865d04e102be2e681a305924c0c1c68531023202bc7898be50856007c0ad8039035a35e211dd303071a533411d42d3821a4c0a113c42b0032089a168c2d30b923d3c79282d117e50b4e7a88bf51e4e0b46203800482f70b442e48b6d003200bc0b8817b1e490b465b78019005e05ec5b781711e4d0b3e1c680ec859b149c08e42c983460b241668ec283ff0f2c01781fe859b068c9d982c980ea4c0a15bc027056d0b1e00f801915b10b16011801916010b0629393d6856f00645ba42b38a4e050486842ad885640aa155c52702810aa65af8131005e070a153c01f00462ed2150c5c91dd50936035824c853300ac0a291c522450a4607192b8851f377c6ea8cc727562c9a145c657180d0a261e58b36850b2db495d8f248507508c109826b05f24c9213fc2b70bc909f607c94cc84f72cd42af8535027109e6263946d0d4e05b2100c039255105261008148825b12140968fc884ef0f244a942758a5e333a139c0f904db13649514261880a0dca12fc01d19c1096e385871b0dfe0eb20d3cdb90eae069a09ec523027908ee08c825682e300bc1e58170844f00bc0ad422587961c0a10ac4d908ee13f41fc409988ee026423a4207871a04120ffd165230e0266247809883f700d40c34167806a059a0f4d30f271610940eac40106e5073e32e870b0e360a0a0e4c06b2721) (ReplayFast.packedGroup 6 0xd432e871b0ba217342e9856321a23e3c56580430c5610b4a56836f126e0f1c1ca40778a463e747f38f9880c30184293838b01ca0352030c0d5266e01842ac805f02ce09cc03b4061a66e018406a8559071602bc01a865d02021734076852325863e9c26b91cd001207d2080c0350cba1c2c7f385cd0ba20b5c78b406181aa02bc0528da900c20a1402f82d51db501860a980610201059e266926882a72f5c93484d71235040601a86550d1e3b6c67a8167054a123c48d84d70b1a11bc9ca8dd681ab054c98180af014a04040938ec9006a197438d8ebf01aa3b0a080cec905b63afc01a8101287601c40c182af275d04060808ebf08c200d432e870b275e157c0bd81910a46002476691cd031215247a0419b9d963f9c763415d82ba3f9c2b64191806a1b4446d848f08f2059c5998bf08307019c6ea412780ce049c5f5415d82ba08847a7415d8b9208847a84153a77a05742e69303015e054c09a80350cba1c6c06a8ef682a705742e89303015e054c01a805f00ce01840c1920d28762f9a0c1c58d13fe50946ef41538ba2173478b80350cba1c2c26b855f02a6149c14086d111b6123c23c83b3284e44ba0a9c4d70b9a054c80791c082f7157c01a8281009a1b4446d848f08f2059c0cd4153806a197438582a502a605ec2918f131fce3c220bdc55f050201345f24171a01e2eba0aec0a509cd04d6033806900c24e44a1d8bda826310b48154127a8764e4206ec0a50ae102ce0348eee814b02cc62a80a5016602bc06e82db04fa02dc01a82ab05be10b485a8fe108ce3b1206ec0a5016602bc1d380dd242a049c761943b17d606ca093c0dd006a049c32e806900ad049e385871b20fa3b0a06ec0db22bd029605980af014a4e4406e8ec2814b02bc05280b322bd04060308bd4816702cc08085d10556319a080c0b3266e040413e85d1015e4e440358485299a0e8c07b83c3024e30b40db8c28824f01ac01c8a15039e123c6e98caa82034cdc05985cd192a1744a66816f0272319a059c0af016610b40348035266e03740d2939081bb4d1c83c836e816702cc16d82ab01e9036e07c812681674cdc13e80af266e02949c882cf1de9029601a848502de0e8c03b83c3099a06f483b4077848a037200ac0b300ee00640528ae9002a044416940a580ee02cc0528131014e14341c38100814b01dc05980a501b6044412b40db816609f4052c0a5056e01da052c0af014a10b403b80030002174c0c082c4814b01dc00c825b0032060c137407782e2315409a80a504b2036c0578077085a01a401a81710af2181206dc0db02e21202052c0af00ee02cc10880af016605c406d813500ee02942168069044a01a479182a91e39029601a806916d6070c5b280f900b605ea03bc135032209640598191026a036c057803502e20e9c0d680770796029490c906508f2461ca0340a58ab202943a786f9084a057203bc0f900ee3c6a0d6c0b301f22d8c03bc0770ab209b20c8c17103220b6c02b4191826a036c0b880b3015e18140d683cb032243420d6cf1b05820a0a0c8c035074e003416c847920c904d606d80af006a05c405981ad00d210b40ea80f9026a080c0c88f20840702bc059817101b606b40ea813502963afa09acb5f16d21014a5687110dee541423c9187026907562168069006a18140ea85791e4107560a58480835b05c40d682db1d8506b606d8171015e02cc0d681d5169605ac07c803509b211dc247820307660ec421883cb1e45080e38086f7014a3afa0eacb4b0b1a0aca0d6d0d101b605c405980af074e0b645a581ad1e763c8c0ea938a835b02bc76183a705b250949c589ad035a3b1c20087010406530c39c911f1e410ace0ff8f1a81b702bc06d80b3058e0acc05780db02e201a401a8ec5038645c206dc0b301b612140ba918702d5036e06d90d085bf40d479b40db82e2036c05742d9884a4c3c90c40db8c0a015ca1283d11d8e036c5ea417182e202cc05782d9193a4b1c57381ff18ad0b660b882d9090a02cc8c392c685b332740b8c0b3015e4cdc1088170858f03e42c54171a66e02cc05785d1058e05c416f843105b23be216fc2c702e200d40b580f909b211d476f92b516b90b6616d8f1482e316340b88ed2858f05d4242918701e90b0626e8351261d0a3e030816684b7174c5ca4211885a01a40d9c035034b03e40ad40a589b203e48a180a483372ccc5f1415380c24cba059c153016604c4053801929ba18120a5c42d0796052a059c1531baa054c62a8153015e02cc01a80671d8610b40cd8ebf0af22d2a0cdc19b25d20b3c38d8ecb05120aac767419b96523b12059c0af02a62d2c0cd8ebf01663b141e58067006a07ec1738eca8167066c75f92e90e1602cc766419ba5b63b1416d82cf1d95062679191cd1e99036e1e680da82a7054c00c8023004e06cc57c94dd17a1060e00c801f07a20b1a0a9c153015e060c62d8ae7255a00bc00386f70ba631740cd8c5703124b120cdc2290796318c873825918c1062615581cf18c5060e0a980af03062b9c962802f0abe135ca12900f040a317c6048c57040627fc15285b4830732740a9c0af051e4e44108803524b21bfc38d806702a6060c0c4828916ba0f2c17190e704b23c420c4c067006a496407a81838dfe1c6c3858183085a06240cd825b0796029416090e708f20034786419b859a)) (q (ReplayFast.packedGroup 6 0x2fc098803b17aa019420382690345064e00e8ebe82630304098417188f20e5a098c131003a00ec0b88f2103a22fba0b8c01d00762f540328fcb1d7d04c6764801d17aa019404980bf22ae051c765801d22ae2f54032803b012602fc0988dd51fc63b1475f8ecf2676192476341318126007405f8bd500ca495c38d813100763b1407c810d0aee31a200ec01d01823b0a00ec01d0b960304766401d8182064c5ea801d00ca05c47978f2b299a3f2430d80f901ee100479a8deb02023f8a0b8cbd5003a00ec032865d033205c4762412d8e361c2c09641998e361c2c09690d0832f08648a5419381824b6c0608ec50ac610847e4416d803a45ca092c30d02d9020e041812483130e340c44191a78237520c4c0f7023102860508118805b005c01692390095060e2ab91ae83032b445b98ad1002e34620bec38b244905ee76e8ed71ad639745a64173870a08e40e9415189ae02ea048c55d012103761c2922703a502fe05f8bad004a2fa2060c0cb0b9a024c06091c1003a2f92060c5cd0346030499b813902a605c477540c18b9a2f9405585cd03464cdc775803b0126030406e858d1e1237940978edc81bb1634933941d1bca340c116829d00c6065c328868f0cee3f940a88fec818317340a981731dba00ec92b86ff018211e400680dd080e4cec78440c181824d0c1cd417382a617343248ef71e26051c2038edc82e3186c7e4848524ae32bc0d440438b9a010a0b3ccdf043a499ca0e83d9228e092c2ed828c82bb1aec95c41538176043404540ab82a602ac75f81a3026a457a0a9c153034604d499b41398272533209ac61b0269054e2e680ab1db9053621581470802523a09ad4cd1f9204e421040ff8aba147c8d740ab815608ec06585cd1dd602ae57280ab0571039e2e885cd180502ae073809315a2068c00d8135017604d41e5803b071e03fc1728cf9081e539423880aa826b0f2c01d84d7013200248f48135221d04be4ff800900ed03fe203865d20ee1c6c37f848f28da0e5c25e916681cf024c86893ff01fe2b447778bdd19f62d4c03283cb01cd03fe04990d127fe2b445ee8cfb16a607a41e58ddd00c6039e01d80ab224a11e420781e081b30f240734093812603fc057c0af01b1049e0eb92050d760152057c0af05760534919862e81b30e3480780d9025e049a0a6c4890576179209ac42508020d1a093c66101b2049c11f8198824f0aec0f680d8820300ec01b8d7e81ff024c86840e787962d52057c2b5047a076a049d3031216198406c83410332024c05740e59d7e3b6c62b8ab91db903767798ef117b64c8476940db80ca02f206cc0f30912366203bc02100ed035e769842b1db5035691381d6819b00ec7f581e3057e093c1b840c9807600dca0d40bb849a064c040408b82e6087c62d401f803e022a00dc01b03fd02ce01c81c8815f0e340e240ad80d60332041c04f0b710016002800080ef4c8c00a4061899a081202bc0352911010e0278f88802b1bfc38582768007097c5e440018a6202bc00a80010006007c011804300ae094c5d18c0b29ba302c1d38c6f01064af463681810556485202bc043002a07dc02180150046000c00080af00ae1744030807729ba306a03bc043002a008c0018001015e53741558049182d01862e9827118260aac128818080af010c00a8023193a015c0b794dd1821015e0218015003e2e940d58060808700540118027015e010c02b81fd1a0e01dc142807100fe3c6a03bc015004e15c402bc043002a008c00f80af00ae01dc0b780ad08c24d94a664077a9ba2eb202bc043002a008c0018001015e015c216818101cd015e02180150046007c03b80570107013420b82270abe26bc0a68d0c80ef0a545f64043802a02bc0218077010602cc2e6807f04a902ce013849a810701dc00a80af010602b621680a5800600042428fc902fa0e8a041c0770086005401185cd29ba34c203bc01500ee009c2b84077808600540118003000202bc2e985cd1a6a02b47c74043802a008c0139337008601dc052804d01e6020a052c5d101fd020e2e88d2080ef05bc030c5d129ba0a9a021c023004e06ac02180830099010e013802309ae007c0b84015802a31549d8801581aa018412c8077015e005405280d50086018405980db00b603e41d392150176148c109942304d60d9413382870a9e0f0c06440bba87602ea064c03520ca11e42398475091e12f47e98ec2817715b4168816a81670354030825900ee018402180d5015e00d400a80b3024e4e4432e871b0176084ca11826b027a0d94133828724420f0c0fd8f5905123cea05dc0350cba1c2c0cd40b3806a060c32e870b016615640ae40b3806a1974385813d033501de02180a51d7d01868af80438086035412c804300c203540578035014a00542e8807700d210b47f0923106de197432684bd091e0f0c38d8ff708ee52b407c80f301ee193c271939101660f2401f80d900fa02ec111819f1b6102ce22b848f08ee03dc07984ab07861734230803f01b202ec0dd819f156e497a03bc5cd015e04d47b38f9500ee04f407a4077806a19743858fe71de1010e03080d5014a005405780430ba617342b880b3006a197437f8f8f06de0f247cc8213284609ac1a4928b01ae0be41b283c3048603245ee404380c203540578035074e113406e85d30b9a02cc32e870b00ee) (ReplayFast.packedGroup 6 0x3e5a001c00b299a03e4242914729ba000c92b80d7199a370c6fc93eb1c29035e0318be681430e8c7e48401299a03dc4fc94dd1fde33ac03580d701421c6c1f783f1295a109425e816308de140486940d7809e035a050c3c30142374c24784fd0a02434c7e880848143013c6b38cf100724aa48dc802302c60284717405180a23a52025cbcf1d16012c0928ce88147018c05140dd82224c0a06bc5cd1d4500b6016810281ab0464016c38d26050076016801c803f08cc00f40d389320b2c14540cd80ca04ea065c0b305923092062c00f0a6103060568119049902fe03c8e78816f0bf418081d8816b43ac10480d48163126405840ab8072358a052c00b0169027604e92b8812b42ac95c40939e0e0f2476d4091822e005473f4083801e01c600593d8802300442e98071001614cc099807080bb03c400940118a4e01740088f470016399400785d11f3d00460058011219d01e60058e35001e3bb2038c07100f2149ca0540798a4e4e22038c52700b9014e6ad804f0ba6357a018c0350062356a028d4cd090a3f2407c80f7074610046e38d59078601ac0bc404b801a3a92024c18f1b9100fe0058530803f103c105801e80370e2c0484003854e000a005c01b009e002c01f826321a1006e024801b266d01268af801b8092002c00d803f009601c402880530346157c26b91e9221e100421284fd08de18fc30c85dd0b9a5074775837316b5014e005801b007e014407f816f08c23b4476e80e518ae3b6c54b81a7091e4d4c3688ede80a300fc00580ff00363b0462a8ecb1d9a2a5c2e48d691d9e03dc50140498036002c09f81a2807f00fc78485cd1d8d00fe02880cb00a24cdc0d1803f00a20124005801b00e2024c50180f70b9a47040648eeb004a27fa01fc05100160e2c0ee81a30abe41cc295803f266d0146029800b00360124766807918aa00cc0498cf3004a01c40288ec080f3024c005801b19e60094038831301063b0401d80518b963b144ff932a8093002c00d804909ce0f440d140498016006c75f8ecd07a205bc867403f899a110a00dc0c10036068c00580ab003a00b426b915e805b2f1c1b19250803b065c0b9401b8182006c060805322be007400580ab24ce08b40168ebf007e012401d8ec080932f5476481311ba900fe07c8214805b059c055401d8016068c2c680930156007405f8ebf1d823b1c5ea8dd5007604ba00ec1971f92121409c81988017002c04991c08037024c679400b80f2002c9d98ec30017007404981a3007e002c0ef85570c56003493f82410afe14fc0c1848c8017002c9cd801d007e0124016821b0016006c10e809500a201a499b809302524ec204ac02509cd006e0d18049005a002c04980c300a201ac99b85cd1dba2d6c00d8de480a3495c2e693bd0e363b740df8f12805b068c024803f001600b49cd8051266e121406284cf05ba1c2c92b806b271d014600b8b5929f210ac0528b528097086c91380d503b6085c1aa4049834600fc0058649266d00fe005939b00164cdc04a800b003a068c049804900da012c01f844d00a23b5c7828f0718be00940c940518076014401283c906de318c4908c6080a307741328ed908f63b6c06b85af0b7e29b2025c06d00963b5c7828b5503363c1a025c093018601b401d804b00a2062407b80d90132005426d92ad24ad012e028804b080a2d5c6a68d74809700ec38791950df210ac3368b59009635da028c03b1db22d340a48eda80930254005801d0346024c024803f016e0144a0440b7823a156c31582410afe166428b40518b9a3b74787805118c9012604981dd0186012405b81890b9a3b745ad8f0f0296319205bc17b281217345ad8d4d1af1025600e81a3001602dc99b819703ba024c0ef94cd090a27e40628293099e374c27e84ff05ba4ff4280870b01a618b432f80dd06fa02540cb80fb0b4e062c31e40b780164cdc24283e10745025629582810c2203341b881f302520992024c55b009101b62ab862b030649fc12081ef0afd0126315923324fe09042bf82b10b7608aa005cec1003a068c00580491d7e0094036926704823b24202915f043a086c049864902523b2c62a80b7028d01b600e81a30016012475f915f1696192476582292782006c6ea404983be08c4016838716963b2c00b842b029a4f040348dd518aa04146b480c51d8a18c43838fff012a3b32016d267043a50748a383d922a652f2005cec1001600ec00e8093005a3b1c75f802507920dbc62a803f01c63b1423e92b1073641946b486ff084a43640c89256805b002c04981e7005a3b1c62a835306dd00b6005801d1d8e2d2c75f915f031200b46b4400b8016315405b842d22be04b40529256801700740d1809303be00ec0d280fb00da002c7648ec71d9610ac2d780491d8a043412780e121861254993410d81c601b47ee4049821a064402440fb81c601b407d84851ba6140420641a5803a3b1c5a58ecd22be39740c48d68833710ac1304199867e4fd2050c0e300da065c1c6810d0252028410e803f1f92121419f827f20f64aba0c9c40500d2051a094c189052100fe0c480e307b600fa016c0250076012c016867327824d5c00a40fb80da038c005812901f601b40da840c825301bc071844b02510076060801c82e708e4a008172803b3b04060801c8263103c0b6401d9d8603040c98093003a))) (q (q (ReplayFast.packedGroup 6 0x68a03bc03f1c3901be0278ee71aea3c145f0803900ed00ce15080be805b003c77c80690145008e011800f009a3be2011c06d010a008c019806901b64e44037802d015602c403c9257018310b4034870b0e36409c06083f28163003c0118dad1f0202c47cf40db801e01aca4a870b01b63c0c01181dd009e02fc81380c12495036e036808481af0214051c42d014503568a9854c80270e1c0094053809e014a069cfcd07dd032e01a8069014d031618682788183123c25e805a817b00e4025400980120302048c00901210266004809880ef002403b40158012005205cc00903e902ce00481b8815b00240af40ab8012048a054c00901790236004808c814f00242bb40a38012056a026c00900990286004856a813f002446d409d8012280a04dc009289901ce004811880e30024952406d80120352033c0090da10186004847280bb002423a405b801211da009c0090025012e00480da809300e4069401183e20042023c07300b900c60198030807b002c675402b809e2652004d2dd001200ac024800f275d00ae0048071001200362e685d1001e3c5a004d301003a002404e809f0142003400bc00524365022006c005002e00341e183c90056016c1d184e6805700341e485cd005500369868005281e00e407990f30a4e1734789800321d63b74012818718ca012c00681a28057000c5bb4017a81e00e41e680d3000a026c0a2803d0ba201840f989c9005619bc338866b00ce01ac3478fff0db21d24380853b0a724d4418883af08a6005c248829f05460a5c2fb812b282a1db43bb81a10e421bd42d88434802f005ca078145008e51cc08384ed02ca12cc333829b0eea0b0a030d21b01e6013ca07812103ae07640f581550a4e3c4c5f28f1700da08dc0018f0f0b820f7c03040a1a6024fdc004404ba81e048410682910095027e0859300813b5184004409ba81e018c051915100550026980801d1cea4c04079800919e60094043c0031d7d002698080030012503c01c865d0e16001490d940f1d8e3afc0a78ecc8013001490d8ec7281e00e498080f900124ebc75f89ff032101862d789c0803b01140a0400d801a11ac00e405ba81e04848388dcf236901467e6917a8097481c8d8820d02b900a601480ca805700ac9008017247100a60548035016600a458a4049801638c2021c3dd063d01067688ee51ada10a45ec401980b64c0a001c04f090a000c2ff8fc90092006400580410745006602480431d8600140248fc90802010c00c8003090a5374027827d272213d49e0847501ee012c70f80511ab23a2c01180391fc501262e8800280873f2400185ff00c253740ba816f032a067400c848f090a013c1fa8475226a03dc1e18501008601240058136809314c412480490ba204040f28bd51d82526c6ea40498bfe0c6498f80ab272500662428553074a026c001808700061744a3880f927225374001947101ee03e424283a50802012c00c85530bfe13ec89a84f713f2013c190871b00920274020c0411ce9027604e8e1e8093071c024809d1d1608046ac409d81be0002028c00519c901260e380a703ca008c869804919c9012e027800b02024e447188cf300d6008c7f14019a8e203e489a8003090a0e942a9840109ee03dc4fc94dd009e0e1c00c85312722012c04e951b0176021c19080510ba2040204ec5ff09f610042b0842101da0cec2a083e121a6032405680510642021a028c71b0ba20ca432e404b800617fc2429135070e012c2b080ed0676150417f404b80320014a3880f9090a546c9c8804f29ba0e94200800319d60c8438b86a50ba201440254019a26a000c2ff8485074a013c005804119d6002c001804f0032174402840198ba23a2a001c0030032121402783a31f92010e0028041a43643ac1f091b123ba4fd2001c0031d0e006600194dd03560064a668fc901ee010c024804119d5012600091b1041a43ac04e4041800600640218085090a461c02780411b923a2c0508134808712146e989f9026a140427e90d2808312141d183c31f9210048dc40198082006404281ab090a461ca6e804f0092020402194cd01ee02e42188ef71ade027c76140b980ce3ca46ca8f7b16f6348c165819f053101267e4840100320214242804f0172000490d8049068a46e438987110e761d2c0e687971dc902e600c80851f92100402791b900a50126042804f055646e411a404383560af46754019890a013c1d180190086486c1f04043826a0e1c24281af04f6461ca6e804f19d6010c0898dd3091e39e41d183c3009201ac1d5811f1d2902ae0c289c513be05a44f040498092371c6a081c1198a0a2c5924043890a0e8c02783e08033121409a83a31f9210040d7827b29ba0e1c8c393910786013c0028ceb00d60064385871b07e212f4237848f07c2044c02180539d4617347454043a2f602ac1d84019800a00646748b431c463a2c029802309e1006602180b90046006457b40b980d6197410091108087352413a8e2d09322852001c00b018a013c0018f350086000e00180b901ae5374a668fc901f210049c8806b01c2008c68a85cd1a7d038601d84850c9a19747dc871b01f9000e242816f00c2000c38582dd07ea3f2206bc00b1caa002c0bb409b87ea0182001c03b0d86000c76781b1007e197c36194dd03f232f46018d3f013643a47d68065033a) (ReplayFast.packedGroup 6 0x103c00b8479073a1bec38a86f91f72004c01883e528da52b415684bd00b6123c884803d00823c1c6318b411aee081c6f1403d9b8a058c741803b840e002201ac58d02fd00c60098021071a00bc04c8035007202140238105034601d4040402f806217240178049010100c66f284d91ded005e009801700ba12f4044803c802f00ec31083c90796103c02e804b0ae608b4119801707ca00c45aa8e3b001646c473f4031806e014c30785610b0e008c0188b2c802f103c310804b0ae608cc116805d0026005c0288053844214c400592671679014630781a28097017425e80130ea21c64a36805d007b00f46f280810b92012626b8de6807b461c26c816a8077004c2ef85e527a600b40d191871ba900c6298800b243a008c741402f89b600c200bcef109b2377a00ac0370031004e009803b002a39d2009c015006e3b2400b801300ea027c0428479006a2cca009c40f0026005403180211d8e001476180d30856008c7654017a75e00560d1803b00c600840178015002e00b473f402f806e4ef401a808500ea00ec024803d00c6008420793b3006a02140179461261a486c97385cd1e12014478940498076071c00294608077063400580490076390c0528e3680770634025840f0076018c010800f046605b40468d048097002c01b810e809300ec03180a8808f001c6b44037806e068a01ec005279500de26780b880670034a30402d805a0036005800d0a6100c626c8ef8805b004ca304029813a04da009d21b0009004603a81a2800f17340088005000e004c10781d924fe332c2e88f17041e148c32480d50bb6133c02e4013871a001c03980850ba200440228005000e00b400993e90072000c014809d1e2d00a6014865d01823e4400a8f66805301a477b40138b9a004458580031db9001e0038011000a17442e680130006046a009c20d000600a4a208766800f001c00184e6800f00c40098011000a00cc01b803d243a083c9f480450072001c37b8011008e2d444cc8ef2808f194438a840722f652b4053934a807b00cc02293e9007200c400a801301523bc201bc0330062004c01b85cd002201149f48039002a194438a8f91080e45ec7d382cd018d00de0088045000a00cc9f480390062004c90e813d0b9a3c5c12c8ef70ca21c5400386f7080e03348bd80e9097a2d646f19185079605c2019c03100264fa400880450072173400a80070dee00147848523243a05f45ad89991e1d00c602f815300e25012009c03100be00cc0098bd6806700c40198bdf27d2011401c83c90ba202645f384db02a100ce0088045000a4fa490e8ad3000603445eb8bab079601245f2403181ce0044022800527d200e40018bd7002a2f7c90e8649284a2b4c5f1822917b5005632e8014805b08341c6809b243a013c8d8808f00b2015405b815929ba0f6a014c2cd041a48748d88197288202540ac92b900ea46d4093807d012d004601480110ba202947a44011805a4fa4029803900520e345e580311d0604dc0d5809f00ce004473b811708f2123ca608e7e8063000c029802d179600a473b802107ca00c409b816300ce123c14740118aba0e340768423002100b6014809d274100a6014804f015500a6a3093e9007e020c00180290ba23b7c0138039005a01b46334029801600dc014403199d601d409b40238082002ca314019a76e3a4a004c06b0006011c019806b007a01dc0188003019e00dc004804f009602ac025838d0046355c9d081130032459473f8e81091e10145a0402381064e7c23085d10045012e03c8e74806f000c023804b00de35a473a803717a9012e0278e791ada2f6401bc037009501be0378d57017a2f2a037c0830076012c07340479cee3afc041891a806300f403580330012000c80780dd097a072c06e804f071a011c0a980310ca23f8438a83f100de101c62b842d1da101be0278bd9085a2e82035c005007b002c01e8e7500830b340d1403d801600f46ab82cd02c100f603f800b007a338c166939e807b002401e82cd280900f60058003009e0e3473c8e77026e00e4012811322ca461c73f848f08f25212019c033007a0b340b540339d8600a60028ceb010603d2004c003071a028c005802900fe00cc675808125ce431c00481f3041e060467c8ed31ade2d4482b8ef08067028c03f80330052002c001838d0142010473b8d5719c600e4048404180fe000c1c6825925ce431c16680730186083c084806b00820364037803914f90286051807f006600a40058003071a37146a18dd7198e096401c80251bc201cc05d80a680ff0e3405784890576510408983030bc5010622482e516222bcc59180c5159d00ce051800b00a600cc01480a30006013c1c692e704ba01cc8a68041169d00ce0278ee08053013c03f8ee100fe028c001804f255a00cc12c8527059a43cc2e380af005202140508eed1bb2030ca5040a18006013c6c78d9b01de029a019c03300ff028c0058003009e0e3405080b1006202146e28e7700fe338c048c0250d0e0242058d2ad0006013c29382cd21e602bc01480c301ad028605980a3001633ac62d80811ade149c166819f21e60c640578ef916a2055c7618cf9061a05144cd409181220282019c04f006500c601880c902c502ae2e880be8147001405140a1809e33ac73c8d571d0201ac10080a0814701dca318079801e)) (q (ReplayFast.packedGroup 4 0x487402140018002013c76080450003000c0a1800d000239fc0058531001e05fa000c00d0026001c008838d002a02b40004015802a3bc404e817e802b0e340398c5f080a248c0658fd107860364012848f236a083404d8cfd00c2045402c808f21e90036006801380220ae2006c04d0792001c1c68073048e248c0424007806e001c0758f4a800f00340088037071a0f240098be11d923c340398007002a3184081836f03f601340404015800e00341c7803716160094106802b2771004e0058014801b00dc0028019006e003476440118022002401b8ec8802300240098021006e174400883c909d2002401b8007004201ec00b858d040e021404584130e05005e00480372775004601b80171c223e948b2848f0021005e01b802d1f4100460038037051e00b465082071c210026010840f002e11e41ce86fb0e7a1c5433b8013091200c4296801107ca0194a5682ad0036008c0049391000a081c298803d18ca302462a84b9003d006e0098c631bc6081c6bb8039045d0046009802f0062005c010840f08f20e7437c8fb9002600440168ec28023006c0088de30b1a15b2008c05b091e015c00880848063004c01883c91bbe00ec01a8ef08077004c01883c91bbe0084207801708f20e7437d8715071e0f94a5682ad18be00ec04940318042) (q (ReplayFast.packedGroup 2 0x8c000802d010e00740038531000600040168037004e002c7498009179a003467580cb00da058a006c001003a00b40058003006e3a4c00480291799002e00380790a61001e0018001005a002c73a4003800600340018001000a00dc02780b506fa170c003400d8002007401680371d923afc0048bd4800f) (ReplayFast.packedGroup 0 0x2606000c00280011ce900160008032800701e401f4001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31318 : (runProg 6 (evenMask 217) (s31318,get4 s31318 0) p31318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [63] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h57 h66 h67 h85 h89 h111 h114 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s31318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4146,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z999,Z5177,Z999,Z999⟩,⟨Z1924,(R Z7029 u123 123),Z1924,Z1924⟩,⟨Z3108,Z7452,Z3108,Z3108⟩⟩,⟨⟨Z259,Z4338,Z259,Z259⟩,⟨(R u96 Z1229 96),Z5666,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2161 u58 58),Z7131,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3392,(R (R Z7573 u21 21) u85 85),Z3392,Z3392⟩⟩,⟨⟨Z472,Z4558,Z472,Z472⟩,⟨(R u96 Z1456 96),Z6757,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R (R Z7234 u21 21) u85 85),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3642,(R (R (R Z7671 u21 21) u85 85) u123 123),Z3642,Z3642⟩⟩,⟨⟨Z669,Z4824,Z669,Z669⟩,⟨(R u96 Z1649 96),Z6851,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2783 u114 114),(R Z7345 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3875,Z7781,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4192,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1035,Z5256,Z1035,Z1035⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7057 u89 89),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3158,Z7491,Z3158,Z3158⟩⟩,⟨⟨(R Z294 u66 66),Z4390,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1312,Z5841,Z1312,Z1312⟩,⟨(R u111 Z2228 111),Z7158,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3437,Z7601,Z3437,Z3437⟩⟩,⟨⟨Z512,Z4602,Z512,Z512⟩,⟨(R u32 Z1521 32),(R Z6777 u123 123),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2604 113),Z7256,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3680,(R Z7692 u89 89),Z3680,Z3680⟩⟩,⟨⟨Z736,Z4931,Z736,Z736⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z6889 u21 21) u85 85),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2834,Z7370,Z2834,Z2834⟩,⟨Z3986,Z7833,Z3986,Z3986⟩⟩⟩,⟨⟨⟨Z159,Z4234,Z159,Z159⟩,⟨Z1140,Z5362,Z1140,Z1140⟩,⟨(R u111 Z2018 111),Z7089,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R (R Z7510 u21 21) u85 85) u123 123),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z330,Z4442,Z330,Z330⟩,⟨Z1362,(R (R Z6465 u21 21) u85 85),Z1362,Z1362⟩,⟨Z2312,Z7184,Z2312,Z2312⟩,⟨Z3495,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3495,Z3495⟩⟩,⟨⟨(R Z564 u67 67),Z4658,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1559 96),Z6808,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2662,Z7294,Z2662,Z2662⟩,⟨Z3763,(R Z7712 u89 89),Z3763,Z3763⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5017,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1817 u67 67),(R (R Z6947 u21 21) u85 85),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R Z2888 u128 128),Z7404,(R Z2888 u128 128),(R Z2888 u128 128)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4282,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u85 85),Z5432,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2083,(R (R Z7113 u21 21) u85 85),Z2083,Z2083⟩,⟨Z3331,(R Z7544 u123 123),Z3331,Z3331⟩⟩,⟨⟨Z379,Z4494,Z379,Z379⟩,⟨(R u32 Z1414 32),Z6732,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2349 48),Z7214,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3572,(R (R Z7652 u21 21) u85 85),Z3572,Z3572⟩⟩,⟨⟨Z621,Z4730,Z621,Z621⟩,⟨(R u96 Z1601 96),(R Z6830 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2731 u85 85),Z7326,(R Z2731 u85 85),(R Z2731 u85 85)⟩,⟨Z3829,Z7737,Z3829,Z3829⟩⟩,⟨⟨(R Z957 u17 17),Z5097,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6977 u21 21) u85 85),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R (R Z7429 u21 21) u85 85),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4156,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1016,Z5206,Z1016,Z1016⟩,⟨Z1932,(R (R Z7041 u21 21) u85 85),Z1932,Z1932⟩,⟨Z3121,Z7460,Z3121,Z3121⟩⟩,⟨⟨Z267,Z4348,Z267,Z267⟩,⟨(R u96 Z1238 96),Z5687,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u122 Z2172 122),Z7141,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3399,(R Z7578 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R Z483 u9 9),Z4568,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1466,Z6763,Z1466,Z1466⟩,⟨(R u111 Z2453 111),(R Z7239 u89 89),(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3649,(R (R (R Z7676 u21 21) u85 85) u123 123),Z3649,Z3649⟩⟩,⟨⟨Z694,Z4881,Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6856,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2795,(R Z7349 u89 89),Z2795,Z2795⟩,⟨Z3879,(R Z7796 u123 123),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4202,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1039,Z5294,Z1039,Z1039⟩,⟨Z1984,Z7064,Z1984,Z1984⟩,⟨(R Z3184 u58 58),Z7496,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z300,Z4400,Z300,Z300⟩,⟨Z1328,Z5858,Z1328,Z1328⟩,⟨(R u48 Z2243 48),(R Z7168 u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3451,Z7608,Z3451,Z3451⟩⟩,⟨⟨Z531,Z4618,Z531,Z531⟩,⟨(R u32 Z1531 32),Z6787,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2617 113),(R Z7263 u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3710,(R Z7697 u89 89),Z3710,Z3710⟩⟩,⟨⟨(R Z749 u47 47),Z4946,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1770,Z6903,Z1770,Z1770⟩,⟨Z2838,Z7377,Z2838,Z2838⟩,⟨Z3998,(R Z7842 u123 123),Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z164,Z4248,Z164,Z164⟩,⟨(R Z1144 u85 85),Z5391,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2022,(R Z7096 u89 89),Z2022,Z2022⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7514 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z341,Z4462,Z341,Z341⟩,⟨Z1375,(R Z6561 u123 123),Z1375,Z1375⟩,⟨(R Z2318 u47 47),(R Z7191 u89 89),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3501,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3501,Z3501⟩⟩,⟨⟨Z588,Z4678,Z588,Z588⟩,⟨(R u32 Z1573 32),(R Z6816 u123 123),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2673,Z7307,Z2673,Z2673⟩,⟨Z3799,(R Z7717 u89 89),Z3799,Z3799⟩⟩,⟨⟨Z894,Z5061,Z894,Z894⟩,⟨Z1821,Z6958,Z1821,Z1821⟩,⟨(R u57 (R u49 Z2904 49) 57),Z7414,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩,Z4058⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4298,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1200 u85 85),Z5525,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2113,(R Z7118 u89 89),Z2113,Z2113⟩,⟨Z3339,Z7552,Z3339,Z3339⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4508,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1424 32),(R Z6737 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2359 48),Z7218,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3614,(R (R Z7656 u21 21) u85 85),Z3614,Z3614⟩⟩,⟨⟨Z634,Z4743,Z634,Z634⟩,⟨(R u96 Z1605 96),(R Z6834 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2750,(R (R (R Z7332 u21 21) u85 85) u89 89),Z2750,Z2750⟩,⟨Z3841,Z7747,Z3841,Z3841⟩⟩,⟨⟨Z967,Z5122,Z967,Z967⟩,⟨Z1880,(R Z6982 u89 89),Z1880,Z1880⟩,⟨Z3005,(R Z7434 u89 89),Z3005,Z3005⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4166,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1022,Z5223,Z1022,Z1022⟩,⟨Z1945,Z7045,Z1945,Z1945⟩,⟨Z3140,Z7474,Z3140,Z3140⟩⟩,⟨⟨Z277,Z4366,Z277,Z277⟩,⟨(R u96 Z1245 96),Z5766,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2198,Z7147,Z2198,Z2198⟩,⟨Z3424,(R Z7582 u89 89),Z3424,Z3424⟩⟩,⟨⟨Z497,Z4582,Z497,Z497⟩,⟨Z1502,(R Z6768 u89 89),Z1502,Z1502⟩,⟨(R u48 Z2465 48),(R Z7244 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3661,(R (R Z7681 u21 21) u85 85),Z3661,Z3661⟩⟩,⟨⟨Z714,Z4909,Z714,Z714⟩,⟨Z1723,Z6865,Z1723,Z1723⟩,⟨(R (R Z2808 u51 51) u53 53),Z7355,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3883,(R Z7806 u123 123),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4216,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1113,Z5309,Z1113,Z1113⟩,⟨Z1996,(R (R Z7070 u21 21) u85 85),Z1996,Z1996⟩,⟨Z3211,(R (R (R Z7501 u21 21) u85 85) u89 89),Z3211,Z3211⟩⟩,⟨⟨Z314,Z4414,Z314,Z314⟩,⟨(R u122 Z1348 122),Z6107,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2253 48),Z7175,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3460,Z7617,Z3460,Z3460⟩⟩,⟨⟨(R Z538 u9 9),Z4630,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1535 32),Z6796,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2646,(R Z7270 u123 123),Z2646,Z2646⟩,⟨Z3735,(R Z7701 u89 89),Z3735,Z3735⟩⟩,⟨⟨(R u111 Z765 111),Z4979,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R (R Z1789 u33 33) u51 51),Z6910,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨Z2847,Z7387,Z2847,Z2847⟩,Z4014⟩⟩,⟨⟨⟨Z186,Z4260,Z186,Z186⟩,⟨Z1165,Z5401,Z1165,Z1165⟩,⟨(R u48 Z2035 48),Z7103,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3321,(R Z7518 u89 89),Z3321,Z3321⟩⟩,⟨⟨(R Z348 u67 67),Z4476,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1383,Z6717,Z1383,Z1383⟩,⟨(R u111 Z2334 111),(R (R Z7203 u21 21) u85 85),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3510,(R (R Z7643 u21 21) u85 85),Z3510,Z3510⟩⟩,⟨⟨Z599,Z4690,Z599,Z599⟩,⟨(R u32 Z1577 32),(R (R Z6821 u21 21) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2678 u114 114),Z7313,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3816,(R Z7722 u89 89),Z3816,Z3816⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5076,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1843,Z6966,Z1843,Z1843⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z7421 u123 123),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4310,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1209 32),Z5565,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2131,(R Z7122 u89 89),Z2131,Z2131⟩,⟨Z3357,(R Z7562 u123 123),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z437 65),Z4522,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1432 32),(R Z6746 u123 123),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2363 48),Z7226,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3618,(R (R Z7661 u21 21) u85 85),Z3618,Z3618⟩⟩,⟨⟨Z647,Z4762,Z647,Z647⟩,⟨Z1624,Z6839,Z1624,Z1624⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7336 u21 21) u85 85),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3861,(R Z7761 u123 123),Z3861,Z3861⟩⟩,⟨⟨(R Z988 u67 67),Z5137,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6988 u89 89),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z3018,(R Z7438 u89 89),Z3018,Z3018⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4176,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,Z5242,Z1029,Z1029⟩,⟨Z1960,(R Z7051 u123 123),Z1960,Z1960⟩,⟨(R Z3152 u121 121),(R Z7484 u123 123),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z287,Z4382,Z287,Z287⟩,⟨(R u57 Z1267 57),Z5826,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2209,Z7152,Z2209,Z2209⟩,⟨Z3432,(R Z7587 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R Z506 u66 66),Z4590,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R (R Z1517 u85 85) u89 89),Z6772,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u113 Z2514 113),Z7249,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3668,(R Z7688 u89 89),Z3668,Z3668⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4924,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6872 u123 123),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2818,Z7364,Z2818,Z2818⟩,⟨Z3974,(R Z7821 u123 123),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4226,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1134,Z5339,Z1134,Z1134⟩,⟨(R u111 Z2014 111),(R (R Z7083 u21 21) u85 85),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z3236 u47 47),(R (R Z7505 u21 21) u85 85),(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨Z320,Z4426,Z320,Z320⟩,⟨(R u122 Z1352 122),Z6351,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u48 Z2260 48),Z7179,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3465,(R Z7628 u123 123),Z3465,Z3465⟩⟩,⟨⟨(R Z559 u67 67),Z4646,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1549 96),Z6802,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7281 u123 123),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3759,(R Z7706 u89 89),Z3759,Z3759⟩⟩,⟨⟨(R Z771 u80 80),Z4996,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1808,(R Z6921 u89 89),Z1808,Z1808⟩,⟨Z2867,(R Z7393 u123 123),Z2867,Z2867⟩,Z4028⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4274,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1184,Z5413,Z1184,Z1184⟩,⟨(R u48 Z2044 48),(R (R Z7109 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3325,(R Z7529 u123 123),Z3325,Z3325⟩⟩,⟨⟨Z353,Z4484,Z353,Z353⟩,⟨(R (R Z1409 u89 89) u123 123),Z6724,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2339,Z7208,Z2339,Z2339⟩,⟨Z3559,(R (R Z7647 u21 21) u85 85),Z3559,Z3559⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4714,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u32 Z1581 32),(R (R Z6825 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2713 113),(R Z7321 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3823,(R Z7729 u89 89),Z3823,Z3823⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z5086,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1860,(R (R Z6973 u21 21) u85 85),Z1860,Z1860⟩,⟨(R u122 Z2985 122),(R (R Z7425 u21 21) u85 85),(R u122 Z2985 122),(R u122 Z2985 122)⟩,Z4084⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4326,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1216 32),Z5576,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2136,(R Z7127 u89 89),Z2136,Z2136⟩,⟨Z3380,(R (R Z7569 u21 21) u85 85),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z450 65),Z4538,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1446 96),(R (R Z6752 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R (R Z7230 u21 21) u85 85),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨Z3633,(R (R Z7666 u21 21) u85 85),Z3633,Z3633⟩⟩,⟨⟨Z654,Z4789,Z654,Z654⟩,⟨(R u96 Z1643 96),Z6847,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2776,(R (R (R Z7341 u21 21) u85 85) u123 123),Z2776,Z2776⟩,⟨Z3866,Z7770,Z3866,Z3866⟩⟩,⟨⟨Z992,Z5163,Z992,Z992⟩,⟨Z1919,(R Z6999 u123 123),Z1919,Z1919⟩,⟨(R Z3078 u58 58),(R Z7443 u89 89),(R Z3078 u58 58),(R Z3078 u58 58)⟩,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4150,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1005,Z5196,Z1005,Z1005⟩,⟨Z1929,(R Z7036 u123 123),Z1929,Z1929⟩,⟨Z3109,Z7453,Z3109,Z3109⟩⟩,⟨⟨Z261,Z4340,Z261,Z261⟩,⟨(R u96 Z1232 96),Z5680,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2162 u58 58),Z7132,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3394,(R (R Z7574 u21 21) u85 85),Z3394,Z3394⟩⟩,⟨⟨Z475,Z4562,Z475,Z475⟩,⟨(R u96 Z1457 96),Z6758,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R (R (R Z7236 u21 21) u85 85) u123 123),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3644,(R (R Z7672 u21 21) u85 85),Z3644,Z3644⟩⟩,⟨⟨Z670,Z4847,Z670,Z670⟩,⟨(R u96 Z1652 96),Z6852,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2785 u114 114),(R Z7346 u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3876,Z7783,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4194,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1036,Z5271,Z1036,Z1036⟩,⟨(R (R Z1976 u104 104) u110 110),Z7058,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R Z3179 u58 58),Z7492,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨(R Z295 u66 66),Z4392,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1313,Z5848,Z1313,Z1313⟩,⟨Z2230,Z7159,Z2230,Z2230⟩,⟨Z3439,(R Z7603 u123 123),Z3439,Z3439⟩⟩,⟨⟨Z518,Z4606,Z518,Z518⟩,⟨(R u32 Z1522 32),Z6778,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2605 113),Z7257,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3682,(R Z7693 u89 89),Z3682,Z3682⟩⟩,⟨⟨Z738,Z4935,Z738,Z738⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6890 u89 89),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z2835,Z7371,Z2835,Z2835⟩,⟨Z3988,(R Z7835 u123 123),Z3988,Z3988⟩⟩⟩,⟨⟨⟨Z160,Z4238,Z160,Z160⟩,⟨Z1141,Z5378,Z1141,Z1141⟩,⟨Z2019,Z7091,Z2019,Z2019⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7511 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z334,Z4446,Z334,Z334⟩,⟨Z1363,(R (R Z6467 u21 21) u85 85),Z1363,Z1363⟩,⟨Z2313,(R Z7186 u123 123),Z2313,Z2313⟩,⟨Z3496,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3496,Z3496⟩⟩,⟨⟨Z565,Z4666,Z565,Z565⟩,⟨(R u96 Z1560 96),Z6809,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2663,(R (R Z7295 u21 21) u85 85),Z2663,Z2663⟩,⟨Z3764,(R Z7713 u89 89),Z3764,Z3764⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5030,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,Z6949,Z1818,Z1818⟩,⟨(R (R Z2890 u104 104) u128 128),Z7410,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4286,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1196 u85 85),Z5450,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2084,(R (R Z7114 u21 21) u85 85),Z2084,Z2084⟩,⟨Z3333,Z7545,Z3333,Z3333⟩⟩,⟨⟨Z380,Z4498,Z380,Z380⟩,⟨(R u32 Z1418 32),Z6734,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2350 48),(R (R Z7215 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3575,(R (R Z7653 u21 21) u85 85),Z3575,Z3575⟩⟩,⟨⟨Z622,Z4732,Z622,Z622⟩,⟨(R u96 Z1602 96),(R Z6831 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2734,Z7328,Z2734,Z2734⟩,⟨Z3830,(R Z7739 u123 123),Z3830,Z3830⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5108,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6978 u21 21) u85 85),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R (R Z7430 u21 21) u85 85),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4158,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1017,Z5208,Z1017,Z1017⟩,⟨Z1934,(R Z7042 u89 89),Z1934,Z1934⟩,⟨Z3134,(R Z7466 u123 123),Z3134,Z3134⟩⟩,⟨⟨Z270,Z4350,Z270,Z270⟩,⟨(R u96 Z1241 96),Z5691,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u122 Z2182 122),(R Z7143 u123 123),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3412,(R Z7579 u89 89),Z3412,Z3412⟩⟩,⟨⟨(R Z484 u9 9),Z4570,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1472,Z6765,Z1472,Z1472⟩,⟨(R u48 Z2461 48),(R Z7240 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3651,(R (R Z7677 u21 21) u85 85),Z3651,Z3651⟩⟩,⟨⟨Z697,Z4892,Z697,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6857,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2796,(R (R Z7351 u89 89) u123 123),Z2796,Z2796⟩,⟨Z3880,Z7797,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4206,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1040,Z5296,Z1040,Z1040⟩,⟨Z1989,(R Z7066 u123 123),Z1989,Z1989⟩,⟨(R u122 Z3189 122),Z7497,(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z308,Z4402,Z308,Z308⟩,⟨(R Z1330 u58 58),Z5862,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u48 Z2247 48),Z7169,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3452,(R Z7610 u123 123),Z3452,Z3452⟩⟩,⟨⟨(R Z533 u9 9),Z4622,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1532 32),Z6793,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2626 u123 123),Z7265,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3716,(R Z7698 u89 89),Z3716,Z3716⟩⟩,⟨⟨Z761,Z4960,Z761,Z761⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6905 u21 21) u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2839,(R Z7381 u123 123),Z2839,Z2839⟩,⟨Z4002,(R Z7844 u123 123),Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z165,Z4250,Z165,Z165⟩,⟨(R Z1145 u85 85),Z5395,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u111 Z2023 111),Z7098,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z3317,(R Z7515 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z342,Z4466,Z342,Z342⟩,⟨Z1376,(R Z6645 u123 123),Z1376,Z1376⟩,⟨(R Z2319 u47 47),(R Z7200 u123 123),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3503,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3503,Z3503⟩⟩,⟨⟨Z590,Z4682,Z590,Z590⟩,⟨(R u32 Z1574 32),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2674,(R Z7309 u89 89),Z2674,Z2674⟩,⟨Z3810,(R Z7718 u89 89),Z3810,Z3810⟩⟩,⟨⟨Z895,Z5066,Z895,Z895⟩,⟨Z1822,(R (R Z6959 u21 21) u85 85),Z1822,Z1822⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7415,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4302,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1201,Z5549,Z1201,Z1201⟩,⟨Z2116,(R Z7119 u89 89),Z2116,Z2116⟩,⟨Z3351,Z7553,Z3351,Z3351⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4510,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1425 32),Z6739,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2360 48),Z7220,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3615,(R (R (R Z7658 u21 21) u85 85) u123 123),Z3615,Z3615⟩⟩,⟨⟨(R Z640 u9 9),Z4744,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1606 96),(R Z6835 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2754,(R (R Z7333 u21 21) u85 85),Z2754,Z2754⟩,⟨Z3854,Z7750,Z3854,Z3854⟩⟩,⟨⟨Z980,Z5128,Z980,Z980⟩,⟨Z1886,(R Z6984 u89 89),Z1886,Z1886⟩,⟨Z3006,(R Z7435 u89 89),Z3006,Z3006⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4168,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1025,Z5235,Z1025,Z1025⟩,⟨Z1950,Z7046,Z1950,Z1950⟩,⟨Z3141,(R Z7477 u123 123),Z3141,Z3141⟩⟩,⟨⟨Z281,Z4370,Z281,Z281⟩,⟨(R u96 Z1247 96),Z5777,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2203,Z7148,Z2203,Z2203⟩,⟨Z3427,(R Z7583 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z498,Z4584,Z498,Z498⟩,⟨Z1508,Z6769,Z1508,Z1508⟩,⟨(R u48 (R Z2471 u47 47) 48),(R (R Z7246 u89 89) u123 123),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,⟨Z3663,(R (R (R Z7683 u21 21) u85 85) u123 123),Z3663,Z3663⟩⟩,⟨⟨(R Z718 u80 80),Z4915,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1725,(R Z6867 u123 123),Z1725,Z1725⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7360 u123 123),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3884,Z7808,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4218,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,Z5328,Z1114,Z1114⟩,⟨(R Z1999 u47 47),(R Z7071 u89 89),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z3222,(R (R Z7502 u21 21) u85 85),Z3222,Z3222⟩⟩,⟨⟨Z315,Z4416,Z315,Z315⟩,⟨(R u122 Z1349 122),Z6183,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u48 Z2254 48),(R (R Z7176 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3462,Z7619,Z3462,Z3462⟩⟩,⟨⟨Z542,Z4634,Z542,Z542⟩,⟨(R u96 Z1546 96),Z6797,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2647,Z7272,Z2647,Z2647⟩,⟨Z3739,(R (R Z7703 u89 89) u123 123),Z3739,Z3739⟩⟩,⟨⟨(R u111 Z766 111),Z4985,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6915 u123 123),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨Z2864,Z7388,Z2864,Z2864⟩,Z4018⟩⟩,⟨⟨⟨Z187,Z4262,Z187,Z187⟩,⟨Z1166,Z5402,Z1166,Z1166⟩,⟨(R u48 Z2038 48),(R Z7105 u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3322,(R (R Z7520 u89 89) u123 123),Z3322,Z3322⟩⟩,⟨⟨(R Z349 u67 67),Z4478,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1385,(R (R Z6719 u21 21) u85 85),Z1385,Z1385⟩,⟨(R u111 Z2335 111),(R Z7204 u89 89),(R u111 Z2335 111),(R u111 Z2335 111)⟩,⟨Z3515,(R (R Z7644 u21 21) u85 85),Z3515,Z3515⟩⟩,⟨⟨Z605,Z4702,Z605,Z605⟩,⟨(R u32 Z1578 32),(R (R Z6822 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2680 u114 114),Z7316,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3817,(R Z7723 u89 89),Z3817,Z3817⟩⟩,⟨⟨Z920,Z5078,Z920,Z920⟩,⟨Z1847,(R Z6969 u123 123),Z1847,Z1847⟩,⟨(R u57 (R u49 Z2913 49) 57),Z7422,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩,Z4078⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4314,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1210 32),Z5570,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2133 u121 121),(R Z7123 u89 89),(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨Z3359,(R Z7566 u123 123),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z441 65),Z4526,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1440 96),Z6748,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z7227 u21 21) u85 85) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3619,(R (R Z7662 u21 21) u85 85),Z3619,Z3619⟩⟩,⟨⟨Z648,Z4764,Z648,Z648⟩,⟨(R u32 Z1631 32),Z6840,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7337 u21 21) u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3862,(R Z7764 u123 123),Z3862,Z3862⟩⟩,⟨⟨Z989,Z5151,Z989,Z989⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6990 u89 89) u123 123),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z3052,(R Z7439 u89 89),Z3052,Z3052⟩,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4182,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1030,Z5248,Z1030,Z1030⟩,⟨Z1969,Z7052,Z1969,Z1969⟩,⟨(R Z3153 u121 121),(R Z7488 u123 123),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z288,Z4384,Z288,Z288⟩,⟨(R (R Z1275 u9 9) u17 17),Z5827,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2212 u47 47),Z7154,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3433,Z7589,Z3433,Z3433⟩⟩,⟨⟨(R Z507 u66 66),Z4594,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6773,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u113 Z2517 113),Z7250,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3670,(R Z7689 u89 89),Z3670,Z3670⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4926,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6879 u123 123),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2822,Z7365,Z2822,Z2822⟩,⟨Z3976,(R Z7825 u123 123),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4228,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1137,Z5356,Z1137,Z1137⟩,⟨Z2015,(R Z7084 u89 89),Z2015,Z2015⟩,⟨(R u111 Z3251 111),(R (R Z7506 u21 21) u85 85),(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩,⟨⟨Z322,Z4430,Z322,Z322⟩,⟨(R u122 Z1353 122),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2261 48),Z7180,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3467,Z7629,Z3467,Z3467⟩⟩,⟨⟨(R Z560 u67 67),Z4650,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1556 96),(R Z6804 u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7285 u123 123),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3760,(R Z7708 u89 89),Z3760,Z3760⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5000,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1813 u67 67),Z6927,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2870,(R Z7397 u123 123),Z2870,Z2870⟩,Z4030⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4276,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1191,Z5414,Z1191,Z1191⟩,⟨(R u48 Z2047 48),(R (R Z7110 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3326,(R Z7537 u123 123),Z3326,Z3326⟩⟩,⟨⟨Z354,Z4486,Z354,Z354⟩,⟨(R (R Z1410 u89 89) u123 123),(R Z6729 u123 123),(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨Z2340,Z7209,Z2340,Z2340⟩,⟨Z3560,(R (R Z7648 u21 21) u85 85),Z3560,Z3560⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4716,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u32 Z1582 32),(R (R (R Z6827 u21 21) u85 85) u123 123),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2718 113),Z7323,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3824,(R (R Z7732 u89 89) u123 123),Z3824,Z3824⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z5087,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6974 u21 21) u85 85),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u122 Z2988 122),(R (R Z7426 u21 21) u85 85),(R u122 Z2988 122),(R u122 Z2988 122)⟩,Z4086⟩⟩,⟨⟨⟨Z247,Z4330,Z247,Z247⟩,⟨(R u32 Z1218 32),Z5582,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2140,Z7128,Z2140,Z2140⟩,⟨Z3384,(R (R Z7570 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨(R Z455 u89 89),Z4542,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u96 Z1450 96),(R Z6753 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R (R Z7231 u21 21) u85 85),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨Z3635,(R (R Z7667 u21 21) u85 85),Z3635,Z3635⟩⟩,⟨⟨Z660,Z4791,Z660,Z660⟩,⟨(R u96 Z1644 96),Z6848,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2780,(R (R Z7342 u21 21) u85 85),Z2780,Z2780⟩,⟨Z3868,(R Z7774 u123 123),Z3868,Z3868⟩⟩,⟨⟨Z993,Z5166,Z993,Z993⟩,⟨Z1920,Z7000,Z1920,Z1920⟩,⟨(R u122 Z3093 122),Z7445,(R u122 Z3093 122),(R u122 Z3093 122)⟩,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4152,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1010,Z5201,Z1010,Z1010⟩,⟨Z1930,Z7037,Z1930,Z1930⟩,⟨Z3115,Z7454,Z3115,Z3115⟩⟩,⟨⟨Z262,Z4342,Z262,Z262⟩,⟨(R u96 Z1235 96),Z5685,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u122 Z2170 122),(R Z7135 u123 123),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3395,(R (R (R Z7576 u21 21) u85 85) u123 123),Z3395,Z3395⟩⟩,⟨⟨Z478,Z4564,Z478,Z478⟩,⟨(R u96 Z1458 96),Z6760,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 (R u111 Z2436 111) 112),(R (R Z7237 u21 21) u85 85),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3645,(R (R Z7673 u21 21) u85 85),Z3645,Z3645⟩⟩,⟨⟨Z671,Z4861,Z671,Z671⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z6854 u123 123),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2786 u114 114),(R Z7347 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3877,(R Z7785 u123 123),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4196,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1037,Z5291,Z1037,Z1037⟩,⟨Z1977,Z7059,Z1977,Z1977⟩,⟨(R Z3181 u58 58),Z7493,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R Z296 u66 66),Z4394,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1315,Z5849,Z1315,Z1315⟩,⟨(R u111 Z2233 111),(R Z7161 u123 123),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3446,Z7604,Z3446,Z3446⟩⟩,⟨⟨Z519,Z4614,Z519,Z519⟩,⟨(R u32 Z1523 32),Z6780,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2613 113),Z7258,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3684,(R (R Z7695 u89 89) u123 123),Z3684,Z3684⟩⟩,⟨⟨(R Z747 u47 47),Z4936,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R (R Z1763 u66 66) u114 114),Z6893,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2836,(R Z7375 u123 123),Z2836,Z2836⟩,⟨Z3990,Z7836,Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z161,Z4242,Z161,Z161⟩,⟨(R Z1142 u85 85),Z5380,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u111 Z2020 111),(R Z7093 u123 123),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7512 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z335,Z4450,Z335,Z335⟩,⟨Z1371,(R (R Z6479 u21 21) u85 85),Z1371,Z1371⟩,⟨Z2314,Z7189,Z2314,Z2314⟩,⟨Z3498,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3498,Z3498⟩⟩,⟨⟨Z567,Z4668,Z567,Z567⟩,⟨(R u96 Z1561 96),Z6812,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2671,(R Z7296 u89 89),Z2671,Z2671⟩,⟨Z3793,(R Z7714 u89 89),Z3793,Z3793⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5058,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1819,Z6951,Z1819,Z1819⟩,⟨(R (R Z2891 u104 104) u128 128),(R (R Z7411 u21 21) u85 85),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩,Z4050⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4290,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1197 u85 85),Z5459,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u57 Z2089 57),(R (R (R Z7116 u21 21) u85 85) u123 123),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3335,(R Z7550 u123 123),Z3335,Z3335⟩⟩,⟨⟨Z385,Z4502,Z385,Z385⟩,⟨(R u32 Z1419 32),Z6735,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2351 48),(R Z7216 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3591,(R (R Z7654 u21 21) u85 85),Z3591,Z3591⟩⟩,⟨⟨Z626,Z4734,Z626,Z626⟩,⟨(R u96 Z1603 96),(R Z6832 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2748,(R Z7330 u123 123),Z2748,Z2748⟩,⟨Z3831,Z7741,Z3831,Z3831⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5109,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1871,(R (R (R Z6980 u21 21) u85 85) u123 123),Z1871,Z1871⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R (R (R Z7432 u21 21) u85 85) u123 123),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4160,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,Z5211,Z1018,Z1018⟩,⟨Z1937,Z7043,Z1937,Z1937⟩,⟨Z3135,Z7467,Z3135,Z3135⟩⟩,⟨⟨Z272,Z4354,Z272,Z272⟩,⟨(R u96 Z1242 96),Z5692,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2184 u108 108) u110 110),Z7145,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z3413,(R Z7580 u89 89),Z3413,Z3413⟩⟩,⟨⟨Z488,Z4574,Z488,Z488⟩,⟨Z1485,Z6766,Z1485,Z1485⟩,⟨(R u48 Z2462 48),(R Z7241 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3658,(R (R Z7678 u21 21) u85 85),Z3658,Z3658⟩⟩,⟨⟨Z702,Z4899,Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6859,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2797,(R Z7352 u89 89),Z2797,Z2797⟩,⟨Z3881,Z7798,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4210,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,Z5301,Z1095,Z1095⟩,⟨Z1990,Z7067,Z1990,Z1990⟩,⟨(R u122 Z3191 122),(R Z7499 u123 123),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z309,Z4406,Z309,Z309⟩,⟨(R Z1333 u58 58),Z6035,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2248 48),(R Z7172 u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3454,Z7611,Z3454,Z3454⟩⟩,⟨⟨(R Z534 u9 9),Z4624,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1533 32),(R (R Z6794 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2628,Z7266,Z2628,Z2628⟩,⟨Z3719,(R Z7699 u89 89),Z3719,Z3719⟩⟩,⟨⟨(R u111 Z763 111),Z4962,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R Z1787 u33 33),(R Z6906 u89 89),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2840,Z7382,Z2840,Z2840⟩,⟨Z4006,(R Z7848 u123 123),Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z184,Z4254,Z184,Z184⟩,⟨(R Z1146 u85 85),Z5396,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2026 u104 104),Z7099,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z3319,(R Z7516 u89 89),Z3319,Z3319⟩⟩,⟨⟨Z346,Z4470,Z346,Z346⟩,⟨Z1377,Z6713,Z1377,Z1377⟩,⟨(R u111 Z2332 111),Z7201,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3505,(R (R (R (R Z7641 u21 21) u85 85) u89 89) u123 123),Z3505,Z3505⟩⟩,⟨⟨Z591,Z4686,Z591,Z591⟩,⟨(R u32 Z1575 32),(R (R Z6819 u21 21) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2676 u114 114),Z7311,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3811,(R Z7719 u89 89),Z3811,Z3811⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5067,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1828,(R Z6960 u89 89),Z1828,Z1828⟩,⟨(R u57 (R u49 Z2908 49) 57),Z7416,(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩,Z4066⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4306,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1203 32),Z5562,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2122,(R Z7120 u89 89),Z2122,Z2122⟩,⟨Z3352,(R Z7555 u123 123),Z3352,Z3352⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4514,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1426 32),Z6741,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2361 48),Z7221,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3616,(R (R Z7659 u21 21) u85 85),Z3616,Z3616⟩⟩,⟨⟨(R Z643 u9 9),Z4745,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1607 96),(R (R Z6837 u89 89) u123 123),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7334 u21 21) u85 85),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3858,(R Z7752 u123 123),Z3858,Z3858⟩⟩,⟨⟨(R Z985 u67 67),Z5131,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R Z1893 u33 33),(R Z6985 u89 89),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z3009,(R Z7436 u89 89),Z3009,Z3009⟩,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4170,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,Z5236,Z1027,Z1027⟩,⟨Z1956,Z7047,Z1956,Z1956⟩,⟨Z3147,Z7478,Z3147,Z3147⟩⟩,⟨⟨Z282,Z4374,Z282,Z282⟩,⟨Z1255,Z5784,Z1255,Z1255⟩,⟨Z2204,(R Z7150 u123 123),Z2204,Z2204⟩,⟨Z3428,(R Z7584 u89 89),Z3428,Z3428⟩⟩,⟨⟨Z501,Z4586,Z501,Z501⟩,⟨(R (R Z1513 u85 85) u89 89),Z6770,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u113 Z2511 113),(R Z7247 u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3665,(R (R Z7684 u21 21) u85 85),Z3665,Z3665⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4921,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1727,Z6868,Z1727,Z1727⟩,⟨(R (R Z2813 u51 51) u53 53),Z7362,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3885,(R Z7813 u123 123),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4220,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1119 u21 21),Z5333,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z2001 u47 47),(R Z7080 u123 123),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z3234 u47 47),(R (R Z7503 u21 21) u85 85),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z316,Z4418,Z316,Z316⟩,⟨Z1350,(R Z6227 u123 123),Z1350,Z1350⟩,⟨(R u48 Z2255 48),(R Z7177 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3463,(R Z7621 u123 123),Z3463,Z3463⟩⟩,⟨⟨Z544,Z4642,Z544,Z544⟩,⟨(R u96 Z1547 96),Z6799,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2648,(R Z7276 u123 123),Z2648,Z2648⟩,⟨Z3756,(R Z7704 u89 89),Z3756,Z3756⟩⟩,⟨⟨(R u111 Z768 111),Z4992,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1797,Z6916,Z1797,Z1797⟩,⟨Z2865,(R Z7390 u123 123),Z2865,Z2865⟩,Z4022⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4266,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1167,Z5406,Z1167,Z1167⟩,⟨(R u48 Z2039 48),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3323,(R Z7521 u89 89),Z3323,Z3323⟩⟩,⟨⟨(R Z351 u67 67),Z4480,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1407 u89 89),(R Z6720 u89 89),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u111 Z2337 111),Z7205,(R u111 Z2337 111),(R u111 Z2337 111)⟩,⟨Z3531,(R (R Z7645 u21 21) u85 85),Z3531,Z3531⟩⟩,⟨⟨(R Z612 u80 80),Z4706,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u32 Z1579 32),(R (R Z6823 u21 21) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2708 113),(R Z7318 u123 123),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3820,(R (R Z7725 u89 89) u123 123),Z3820,Z3820⟩⟩,⟨⟨(R Z931 u114 114),Z5080,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1848,(R (R (R Z6971 u21 21) u85 85) u89 89),Z1848,Z1848⟩,⟨(R (R u57 Z2916 57) u58 58),(R (R (R Z7423 u21 21) u85 85) u89 89),(R (R u57 Z2916 57) u58 58),(R (R u57 Z2916 57) u58 58)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4318,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1212 32),Z5571,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2134 u121 121),(R Z7124 u89 89),(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨Z3372,(R (R (R Z7567 u21 21) u85 85) u89 89),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z443 65),Z4530,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1444 96),Z6750,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R Z7228 u21 21) u85 85),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3620,(R (R Z7663 u21 21) u85 85),Z3620,Z3620⟩⟩,⟨⟨Z651,Z4768,Z651,Z651⟩,⟨(R u32 Z1639 32),Z6841,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2774,(R (R Z7338 u21 21) u85 85),Z2774,Z2774⟩,⟨Z3863,(R Z7768 u123 123),Z3863,Z3863⟩⟩,⟨⟨Z990,Z5156,Z990,Z990⟩,⟨Z1905,(R Z6991 u89 89),Z1905,Z1905⟩,⟨(R Z3074 u58 58),(R Z7440 u89 89),(R Z3074 u58 58),(R Z3074 u58 58)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4186,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,Z5250,Z1031,Z1031⟩,⟨(R (R Z1971 u104 104) u110 110),Z7055,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R Z3156 u121 121),(R (R Z7489 u21 21) u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z289,Z4386,Z289,Z289⟩,⟨Z1307,Z5833,Z1307,Z1307⟩,⟨(R Z2214 u47 47),(R Z7156 u123 123),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3434,(R Z7595 u123 123),Z3434,Z3434⟩⟩,⟨⟨(R Z509 u66 66),Z4598,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1519,Z6774,Z1519,Z1519⟩,⟨(R (R (R u113 Z2521 113) u114 114) u121 121),Z7253,(R (R (R u113 Z2521 113) u114 114) u121 121),(R (R (R u113 Z2521 113) u114 114) u121 121)⟩,⟨Z3672,(R Z7690 u89 89),Z3672,Z3672⟩⟩,⟨⟨Z724,Z4927,Z724,Z724⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6883 u123 123),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2823,Z7366,Z2823,Z2823⟩,⟨Z3978,(R Z7828 u123 123),Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z141,Z4230,Z141,Z141⟩,⟨Z1138,Z5357,Z1138,Z1138⟩,⟨Z2016,Z7087,Z2016,Z2016⟩,⟨Z3252,(R (R Z7507 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨Z323,Z4434,Z323,Z323⟩,⟨(R Z1354 u89 89),(R (R (R Z6451 u21 21) u85 85) u89 89),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2295,Z7181,Z2295,Z2295⟩,⟨Z3488,(R Z7632 u123 123),Z3488,Z3488⟩⟩,⟨⟨(R Z562 u67 67),Z4652,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1557 96),(R (R Z6806 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2659,(R Z7288 u123 123),Z2659,Z2659⟩,⟨Z3761,(R (R Z7710 u89 89) u123 123),Z3761,Z3761⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5001,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1814 u67 67),(R (R Z6934 u21 21) u85 85),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2879,(R (R Z7399 u21 21) u85 85),Z2879,Z2879⟩,Z4034⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4278,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1193,Z5417,Z1193,Z1193⟩,⟨(R u48 Z2048 48),(R (R Z7111 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3327,Z7539,Z3327,Z3327⟩⟩,⟨⟨Z377,Z4490,Z377,Z377⟩,⟨(R (R Z1412 u89 89) u123 123),Z6730,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨Z2341,Z7211,Z2341,Z2341⟩,⟨Z3564,(R (R (R Z7650 u21 21) u85 85) u123 123),Z3564,Z3564⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4718,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u96 Z1599 96),(R (R Z6828 u21 21) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2719 113),Z7324,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3825,Z7734,Z3825,Z3825⟩⟩,⟨⟨Z936,Z5088,Z936,Z936⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6975 u21 21) u85 85),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u122 Z2991 122),(R (R Z7427 u21 21) u85 85),(R u122 Z2991 122),(R u122 Z2991 122)⟩,Z4090⟩⟩,⟨⟨⟨Z250,Z4332,Z250,Z250⟩,⟨(R u32 Z1219 32),Z5592,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2145,Z7129,Z2145,Z2145⟩,⟨Z3385,(R (R Z7571 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z459,Z4546,Z459,Z459⟩,⟨(R u96 Z1451 96),Z6755,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R (R Z7232 u21 21) u85 85),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3639,(R (R Z7668 u21 21) u85 85),Z3639,Z3639⟩⟩,⟨⟨Z665,Z4793,Z665,Z665⟩,⟨(R u96 Z1645 96),Z6849,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2781 u114 114),(R Z7343 u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3873,Z7775,Z3873,Z3873⟩⟩,⟨⟨Z995,Z5172,Z995,Z995⟩,⟨Z1922,(R Z7014 u123 123),Z1922,Z1922⟩,⟨(R (R (R Z3103 u108 108) u123 123) u128 128),Z7446,(R (R (R Z3103 u108 108) u123 123) u128 128),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4154,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1014,Z5202,Z1014,Z1014⟩,⟨Z1931,Z7039,Z1931,Z1931⟩,⟨(R u57 Z3117 57),(R Z7459 u123 123),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z263,Z4346,Z263,Z263⟩,⟨(R u96 Z1236 96),Z5686,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2171,Z7138,Z2171,Z2171⟩,⟨Z3397,(R (R Z7577 u21 21) u85 85),Z3397,Z3397⟩⟩,⟨⟨(R Z480 u9 9),Z4566,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1463,(R Z6762 u123 123),Z1463,Z1463⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z7238 u89 89),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3647,(R (R Z7674 u21 21) u85 85),Z3647,Z3647⟩⟩,⟨⟨Z676,Z4866,Z676,Z676⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6855,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2787,(R Z7348 u89 89),Z2787,Z2787⟩,⟨Z3878,(R Z7792 u123 123),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4198,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,Z5292,Z1038,Z1038⟩,⟨Z1981,Z7060,Z1981,Z1981⟩,⟨Z3182,Z7494,Z3182,Z3182⟩⟩,⟨⟨(R Z298 u66 66),Z4398,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1321,Z5852,Z1321,Z1321⟩,⟨(R (R Z2239 u108 108) u123 123),Z7163,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3449,Z7605,Z3449,Z3449⟩⟩,⟨⟨Z522,Z4616,Z522,Z522⟩,⟨(R u32 Z1530 32),(R (R Z6781 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u113 Z2614 113),Z7261,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3708,(R Z7696 u89 89),Z3708,Z3708⟩⟩,⟨⟨(R Z748 u47 47),Z4940,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1765,Z6896,Z1765,Z1765⟩,⟨Z2837,Z7376,Z2837,Z2837⟩,⟨Z3994,(R Z7838 u123 123),Z3994,Z3994⟩⟩⟩,⟨⟨⟨Z163,Z4246,Z163,Z163⟩,⟨(R Z1143 u85 85),Z5390,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u111 Z2021 111),(R (R Z7095 u21 21) u85 85),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7513 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z336,Z4454,Z336,Z336⟩,⟨Z1374,(R (R (R Z6485 u21 21) u85 85) u123 123),Z1374,Z1374⟩,⟨Z2315,(R (R Z7190 u21 21) u85 85),Z2315,Z2315⟩,⟨Z3500,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3500,Z3500⟩⟩,⟨⟨Z586,Z4674,Z586,Z586⟩,⟨Z1572,Z6814,Z1572,Z1572⟩,⟨Z2672,(R Z7305 u123 123),Z2672,Z2672⟩,⟨Z3794,(R (R Z7716 u89 89) u123 123),Z3794,Z3794⟩⟩,⟨⟨Z883,Z5060,Z883,Z883⟩,⟨Z1820,Z6954,Z1820,Z1820⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z7412 u89 89),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩,Z4054⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4294,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1198 u85 85),Z5495,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u57 Z2095 57),(R (R Z7117 u21 21) u85 85),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3337,Z7551,Z3337,Z3337⟩⟩,⟨⟨Z391,Z4506,Z391,Z391⟩,⟨(R u32 Z1420 32),(R (R Z6736 u21 21) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2352 48),Z7217,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3613,(R (R Z7655 u21 21) u85 85),Z3613,Z3613⟩⟩,⟨⟨Z628,Z4737,Z628,Z628⟩,⟨(R u96 Z1604 96),(R Z6833 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2749,Z7331,Z2749,Z2749⟩,⟨Z3832,(R Z7746 u123 123),Z3832,Z3832⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5116,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1873,(R (R Z6981 u21 21) u85 85),Z1873,Z1873⟩,⟨(R u57 Z3003 57),(R (R Z7433 u21 21) u85 85),(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4162,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,Z5217,Z1019,Z1019⟩,⟨Z1943,Z7044,Z1943,Z1943⟩,⟨Z3139,(R Z7472 u123 123),Z3139,Z3139⟩⟩,⟨⟨Z276,Z4362,Z276,Z276⟩,⟨(R u96 Z1244 96),Z5704,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2189,Z7146,Z2189,Z2189⟩,⟨Z3417,(R Z7581 u89 89),Z3417,Z3417⟩⟩,⟨⟨Z491,Z4578,Z491,Z491⟩,⟨Z1489,(R (R Z6767 u21 21) u85 85),Z1489,Z1489⟩,⟨(R u48 Z2463 48),(R Z7242 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3660,(R (R (R Z7680 u21 21) u85 85) u123 123),Z3660,Z3660⟩⟩,⟨⟨Z705,Z4904,Z705,Z705⟩,⟨Z1712,(R Z6861 u123 123),Z1712,Z1712⟩,⟨Z2807,Z7353,Z2807,Z2807⟩,⟨Z3882,(R Z7801 u123 123),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4212,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1108,Z5302,Z1108,Z1108⟩,⟨Z1993,Z7069,Z1993,Z1993⟩,⟨(R (R Z3208 u110 110) u128 128),Z7500,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z310,Z4410,Z310,Z310⟩,⟨Z1347,Z6105,Z1347,Z1347⟩,⟨(R u48 Z2249 48),Z7174,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3456,(R Z7616 u123 123),Z3456,Z3456⟩⟩,⟨⟨(R Z536 u9 9),Z4626,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1534 32),(R Z6795 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2645,Z7268,Z2645,Z2645⟩,⟨Z3733,(R Z7700 u89 89),Z3733,Z3733⟩⟩,⟨⟨Z764,Z4971,Z764,Z764⟩,⟨(R (R Z1788 u33 33) u51 51),Z6907,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z2841,(R Z7386 u123 123),Z2841,Z2841⟩,⟨Z4010,(R Z7851 u123 123),Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z185,Z4258,Z185,Z185⟩,⟨Z1148,Z5397,Z1148,Z1148⟩,⟨(R u48 Z2032 48),Z7101,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3320,(R Z7517 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R Z347 u67 67),Z4474,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1380,Z6715,Z1380,Z1380⟩,⟨(R u111 Z2333 111),Z7202,(R u111 Z2333 111),(R u111 Z2333 111)⟩,⟨Z3506,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3506,Z3506⟩⟩,⟨⟨Z593,Z4688,Z593,Z593⟩,⟨(R u32 Z1576 32),(R (R Z6820 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2677 u114 114),Z7312,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3813,(R (R Z7721 u89 89) u123 123),Z3813,Z3813⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5072,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1834,Z6962,Z1834,Z1834⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7419,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4308,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1206 32),Z5564,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2130 u121 121),(R Z7121 u89 89),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3355,(R Z7559 u123 123),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z434 65),Z4518,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1430 32),Z6744,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2362 48),(R Z7225 u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3617,(R (R Z7660 u21 21) u85 85),Z3617,Z3617⟩⟩,⟨⟨(R Z644 u9 9),Z4752,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1608 96),(R Z6838 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7335 u21 21) u85 85),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3860,Z7753,Z3860,Z3860⟩⟩,⟨⟨(R Z986 u67 67),Z5132,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6987 u89 89),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u57 Z3012 57),(R Z7437 u89 89),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4174,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1028,Z5241,Z1028,Z1028⟩,⟨Z1957,Z7049,Z1957,Z1957⟩,⟨Z3151,(R Z7481 u123 123),Z3151,Z3151⟩⟩,⟨⟨Z283,Z4378,Z283,Z283⟩,⟨(R u57 Z1258 57),Z5800,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2205,Z7151,Z2205,Z2205⟩,⟨Z3430,(R (R Z7586 u89 89) u123 123),Z3430,Z3430⟩⟩,⟨⟨Z504,Z4588,Z504,Z504⟩,⟨(R (R Z1514 u85 85) u89 89),Z6771,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u113 Z2513 113),Z7248,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3666,(R (R (R Z7687 u21 21) u85 85) u123 123),Z3666,Z3666⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4923,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R Z1734 u33 33),Z6870,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2816,Z7363,Z2816,Z2816⟩,⟨Z3886,(R Z7817 u123 123),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4222,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1133,Z5338,Z1133,Z1133⟩,⟨(R Z2002 u47 47),Z7082,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z3235 u47 47),(R (R Z7504 u21 21) u85 85),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨Z317,Z4422,Z317,Z317⟩,⟨(R u122 Z1351 122),Z6255,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2259 48),Z7178,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3464,(R Z7625 u123 123),Z3464,Z3464⟩⟩,⟨⟨Z548,Z4644,Z548,Z548⟩,⟨(R u96 Z1548 96),Z6800,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7279,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3758,(R Z7705 u89 89),Z3758,Z3758⟩⟩,⟨⟨(R u111 Z770 111),Z4994,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1799,(R (R Z6920 u21 21) u85 85),Z1799,Z1799⟩,⟨Z2866,Z7391,Z2866,Z2866⟩,Z4026⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4270,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1172 u21 21),Z5407,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2041 48),(R (R Z7108 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3324,Z7523,Z3324,Z3324⟩⟩,⟨⟨(R Z352 u67 67),Z4482,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R (R Z1408 u89 89) u123 123),Z6721,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨Z2338,Z7207,Z2338,Z2338⟩,⟨Z3540,(R (R Z7646 u21 21) u85 85),Z3540,Z3540⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4710,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u32 Z1580 32),(R (R Z6824 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2712 113),(R (R Z7320 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3821,(R (R Z7728 u89 89) u123 123),Z3821,Z3821⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z5081,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1854,(R (R Z6972 u21 21) u85 85),Z1854,Z1854⟩,⟨(R u122 Z2984 122),(R (R Z7424 u21 21) u85 85),(R u122 Z2984 122),(R u122 Z2984 122)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4322,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1215 32),Z5575,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2135 u121 121),(R (R Z7126 u89 89) u123 123),(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨Z3375,(R (R Z7568 u21 21) u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z447 65),Z4534,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1445 96),Z6751,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R (R Z7229 u21 21) u85 85),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3632,(R (R (R Z7665 u21 21) u85 85) u123 123),Z3632,Z3632⟩⟩,⟨⟨Z653,Z4777,Z653,Z653⟩,⟨(R u32 Z1642 32),(R Z6846 u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2775,(R (R Z7339 u21 21) u85 85),Z2775,Z2775⟩,⟨Z3864,Z7769,Z3864,Z3864⟩⟩,⟨⟨Z991,Z5158,Z991,Z991⟩,⟨Z1918,Z6993,Z1918,Z1918⟩,⟨(R Z3075 u58 58),(R (R Z7442 u89 89) u123 123),(R Z3075 u58 58),(R Z3075 u58 58)⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4190,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1034,Z5251,Z1034,Z1034⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z7056 u21 21) u85 85),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R Z3157 u121 121),(R Z7490 u89 89),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z293,Z4388,Z293,Z293⟩,⟨Z1310,Z5839,Z1310,Z1310⟩,⟨(R u111 Z2226 111),Z7157,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3436,Z7598,Z3436,Z3436⟩⟩,⟨⟨(R Z510 u66 66),Z4600,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1520 32),Z6775,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u113 Z2602 113),(R Z7255 u123 123),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3675,(R Z7691 u89 89),Z3675,Z3675⟩⟩,⟨⟨Z735,Z4929,Z735,Z735⟩,⟨Z1749,Z6887,Z1749,Z1749⟩,⟨Z2833,(R Z7368 u123 123),Z2833,Z2833⟩,⟨Z3982,(R Z7832 u123 123),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z158,Z4232,Z158,Z158⟩,⟨Z1139,Z5361,Z1139,Z1139⟩,⟨(R u111 Z2017 111),Z7088,(R u111 Z2017 111),(R u111 Z2017 111)⟩,⟨(R u111 Z3253 111),(R (R Z7508 u21 21) u85 85),(R u111 Z3253 111),(R u111 Z3253 111)⟩⟩,⟨⟨Z326,Z4438,Z326,Z326⟩,⟨Z1360,(R (R Z6455 u21 21) u85 85),Z1360,Z1360⟩,⟨Z2304,Z7182,Z2304,Z2304⟩,⟨Z3489,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3489,Z3489⟩⟩,⟨⟨(R Z563 u67 67),Z4654,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1558 96),(R Z6807 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2661,(R Z7292 u123 123),Z2661,Z2661⟩,⟨Z3762,(R Z7711 u89 89),Z3762,Z3762⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5014,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1815 u67 67),(R Z6935 u89 89),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R (R Z2887 u104 104) u128 128),Z7403,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,Z4042⟩⟩,⟨⟨⟨Z194,Z4280,Z194,Z194⟩,⟨Z1194,Z5426,Z1194,Z1194⟩,⟨(R u48 Z2050 48),(R (R Z7112 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3328,Z7542,Z3328,Z3328⟩⟩,⟨⟨Z378,Z4492,Z378,Z378⟩,⟨Z1413,Z6731,Z1413,Z1413⟩,⟨(R Z2346 u110 110),(R Z7213 u123 123),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3566,(R (R Z7651 u21 21) u85 85),Z3566,Z3566⟩⟩,⟨⟨Z618,Z4726,Z618,Z618⟩,⟨(R u96 Z1600 96),(R Z6829 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2724 113),Z7325,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3826,Z7735,Z3826,Z3826⟩⟩,⟨⟨Z941,Z5091,Z941,Z941⟩,⟨(R Z1867 u104 104),(R (R Z6976 u21 21) u85 85),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R (R Z7428 u21 21) u85 85),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩,Z4094⟩⟩,⟨⟨⟨Z257,Z4334,Z257,Z257⟩,⟨(R u32 Z1221 32),Z5603,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2159 u58 58),Z7130,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3388,(R (R Z7572 u21 21) u85 85),Z3388,Z3388⟩⟩,⟨⟨Z471,Z4550,Z471,Z471⟩,⟨(R u96 Z1452 96),Z6756,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R (R Z7233 u21 21) u85 85),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3641,(R (R Z7669 u21 21) u85 85),Z3641,Z3641⟩⟩,⟨⟨Z666,Z4797,Z666,Z666⟩,⟨(R u96 Z1648 96),Z6850,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2782 u114 114),(R Z7344 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3874,(R Z7780 u123 123),Z3874,Z3874⟩⟩,⟨⟨Z997,Z5176,Z997,Z997⟩,⟨Z1923,(R Z7025 u123 123),Z1923,Z1923⟩,⟨Z3105,(R Z7451 u123 123),Z3105,Z3105⟩,Z4144⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31318 ok31318)
