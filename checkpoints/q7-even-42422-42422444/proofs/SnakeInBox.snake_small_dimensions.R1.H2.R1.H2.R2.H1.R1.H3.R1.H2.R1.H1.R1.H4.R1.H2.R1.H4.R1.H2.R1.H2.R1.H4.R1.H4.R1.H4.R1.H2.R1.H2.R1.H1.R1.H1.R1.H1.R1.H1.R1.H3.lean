import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s16574 : Store4 := (node (node (node (node (node (node (lf 1597575) (lf 14093918290) (lf 1597575) (lf 1597575)) (lf 4094124085) (lf 6241755165) (lf 3359023)) (node (node (lf 7600770206283894702214) (lf 7748398200965493506062) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8486466154191170060422) (lf 66528037642313) (lf 3457393)) (node (node (lf 86322065875085) (lf 107756703334422) (lf 86322065875085) (lf 86322065875085)) (lf 12322848423588720623686) (lf 7718199347) (lf 6862963493724590800912)) (node (node (lf 7583703087) (lf 1098986069003108402) (lf 7583703087) (lf 7583703087)) (lf 65426915254295) (lf 9445872513900345131196) (lf 8855364989270316662824))) (node (node (node (lf 110511187370119) (lf 9127215112) (lf 110511187370119) (lf 110511187370119)) (lf 4228341807) (lf 8523604055) (lf 3342661)) (node (node (lf 7674638256168252850312) (lf 9076897040647423164430) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 128107132035269) (lf 7315742795) (lf 3391869)) (node (node (lf 270353) (lf 15570108438) (lf 270353) (lf 270353)) (lf 7583965261) (lf 113039213249465437307715638) (lf 6641602569237720039448)) (node (node (lf 11289920815357227335731) (lf 16509747250) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 1108007568553951430) (lf 1056893) (lf 9150395803058917769260))) (node (node (node (lf 11476885643) (lf 882782497342144524) (lf 11476885643) (lf 11476885643)) (lf 1056825) (lf 778329) (lf 3457357)) (node (node (lf 116558702772373) (lf 882786895388885012) (lf 116558702772373) (lf 116558702772373)) (lf 120410282221707) (lf 13429788191944845393964) (lf 927848736091652124)) (node (node (lf 57727649128485) (lf 409636) (lf 57727649128485) (lf 57727649128485)) (lf 50033618231379) (lf 136905641238745) (lf 7379454319987958022172)) (node (node (lf 3825655849) (lf 8707908153360427843666) (lf 3825655849) (lf 3825655849)) (lf 14564368585) (lf 3326221) (lf 8855337970971087274030))) (node (node (node (lf 25840603766799) (lf 1125976880844259340) (lf 25840603766799) (lf 25840603766799)) (lf 178125984563269) (lf 194621209395302) (lf 3473761)) (node (node (lf 1269787) (lf 9224434967738883866644) (lf 1269787) (lf 1269787)) (lf 121509793849541) (lf 132507057856721) (lf 1135024766928781398)) (node (node (lf 59926403964941) (lf 1107978974740758570) (lf 59926403964941) (lf 59926403964941)) (lf 134705007206611) (lf 1144052860663316666) (lf 9298239962830412316700)) (node (lf 16711622809) (lf 138003676356763) (lf 3359007) (lf 693635715132768276)))) (node (node (node (node (lf 1122439) (lf 78074452492296) (lf 1122439) (lf 1122439)) (lf 12685107381) (lf 16980353243) (lf 3359035)) (node (node (lf 9346855575561) (lf 882783596854001678) (lf 9346855575561) (lf 9346855575561)) (lf 40136939708425) (lf 13282196226605860044872) (lf 3277173)) (node (node (lf 8117414157133615939724) (lf 134148203626518) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 999913480378728646) (lf 13724918087124272185396) (lf 8043555114444149587984)) (node (node (lf 11879702701) (lf 945866977925742642) (lf 11879702701) (lf 11879702701)) (lf 103367511432038939215151174) (lf 2089087) (lf 9298122875837170237480))) (node (node (node (lf 110512261243017) (lf 8560235080896750436360) (lf 110512261243017) (lf 110512261243017)) (lf 8523341855) (lf 8523603999) (lf 3293511)) (node (node (lf 679957) (lf 882786895388655636) (lf 679957) (lf 679957)) (lf 128106595131529) (lf 7181262891) (lf 3539325)) (node (node (lf 1319057) (lf 16509747222) (lf 1319057) (lf 1319057)) (lf 7583965201) (lf 136905775308983) (lf 7896107267041817853976)) (node (node (lf 64324987412517) (lf 1126035154961088562) (lf 64324987412517) (lf 64324987412517)) (lf 8120901719) (lf 2105597) (lf 8043618180232095678508))) (node (node (node (lf 42333143965709) (lf 1098955282677153804) (lf 42333143965709) (lf 42333143965709)) (lf 1564857) (lf 1056857) (lf 3424597)) (node (node (lf 47832447000599) (lf 1062930883168059412) (lf 47832447000599) (lf 47832447000599)) (lf 8634004080183119200394) (lf 139104396091597) (lf 1135014318951071772)) (node (node (lf 15637749897) (lf 13153894436) (lf 15637749897) (lf 15637749897)) (lf 117661972979906) (lf 9445854496202495295672) (lf 9297915703657241051164)) (node (node (lf 3825541145) (lf 134154512400466) (lf 3825541145) (lf 3825541145)) (lf 14564270233) (lf 3522833) (lf 8855365006862502707272))) (node (node (node (lf 1216014783430770703) (lf 9002956940865608237068) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 954875284611965122) (lf 15705358530) (lf 3162467)) (node (node (lf 50031738740763) (lf 9076897043945958047764) (lf 50031738740763) (lf 50031738740763)) (lf 130305886871693) (lf 1153054011597390000) (lf 7379382255796850196496)) (node (node (lf 130303739125901) (lf 111062083518506) (lf 130303739125901) (lf 130303739125901)) (lf 134704470319253) (lf 114852675792889672658419804) (lf 7379481342685233922078)) (node (lf 94905178124558541550665754) (lf 138003407790235) (lf 3490079) (lf 909811795781828634)))) (node (node (node (node (lf 1630343) (lf 1062924286098063368) (lf 1630343) (lf 1630343)) (lf 12685058221) (lf 16980353229) (lf 3440961)) (node (node (lf 44531361882121) (lf 1107963581577969678) (lf 44531361882121) (lf 44531361882121)) (lf 99135754527527676485877768) (lf 136905372803241) (lf 3408249)) (node (node (lf 86441664369572614550765582) (lf 1098986069003108374) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 999913480378695822) (lf 138554908508340) (lf 7379481334988652527632)) (node (node (lf 11879686289) (lf 1126010965704917042) (lf 11879686289) (lf 11879686289)) (lf 122609976631495) (lf 14093889002893308837950) (lf 6862999537914772619308))) (node (node (node (lf 900812294652502150) (lf 8707502790911056789516) (lf 900812294652502150) (lf 900812294652502150)) (lf 17114325179) (lf 14967070879) (lf 3457353)) (node (node (lf 417819) (lf 1107966880112623636) (lf 417819) (lf 417819)) (lf 1663051) (lf 16846250187) (lf 3473791)) (node (node (lf 160532187676709) (lf 1126035154961088534) (lf 160532187676709) (lf 160532187676709)) (lf 14027448465) (lf 2039929) (lf 8855364980474223640600)) (node (node (lf 134702859460757) (lf 127556503011396) (lf 134702859460757) (lf 134702859460757)) (lf 5973385241) (lf 3350935) (lf 8855337969871575646252))) (node (node (node (lf 112710479126669) (lf 7748398199865981878284) (lf 112710479126669) (lf 112710479126669)) (lf 1515697) (lf 1827025) (lf 3359067)) (node (node (lf 48932092846101) (lf 107762072190996) (lf 48932092846101) (lf 48932092846101)) (lf 59928551710789) (lf 1135039063399415980) (lf 1135014320695902262)) (node (node (lf 1342130966965354539) (lf 14093533220) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 64327135158341) (lf 140204713140459) (lf 7600959364060951412764)) (node (node (lf 12416639145) (lf 135255500439656) (lf 12416639145) (lf 12416639145)) (lf 104576584825608357357961242) (lf 3490073) (lf 8855401035659521736776))) (node (node (node (lf 113809185431687) (lf 78068681195534) (lf 113809185431687) (lf 113809185431687)) (lf 1630279) (lf 7986798663) (lf 3342691)) (node (node (lf 981871590655615114) (lf 1107970178647539734) (lf 981871590655615114) (lf 981871590655615114)) (lf 130306960629901) (lf 8255348851) (lf 6198808649475800924176)) (node (node (lf 1062946280693907596) (lf 9224317886243199926314) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 121510330671253) (lf 139105067245805) (lf 7822320294045380313118)) (node (lf 138001528610987) (lf 9224371956933029609626) (lf 3227941) (lf 1318962)))) (node (node (node (node (lf 40134926016521) (lf 8559982879317617229832) (lf 40134926016521) (lf 40134926016521)) (lf 16980091053) (lf 6376087631) (lf 3547567)) (node (node (lf 82209907429036952849055752) (lf 115458251046926) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 110514274869385) (lf 1117024664621465768) (lf 3506553)) (node (node (lf 999903581619609742) (lf 1062964968028782614) (lf 999903581619609742) (lf 999903581619609742)) (lf 5436465225) (lf 69827109511223) (lf 8855337954478412857360)) (node (node (lf 16174686353) (lf 1126015363751493682) (lf 16174686353) (lf 16174686353)) (lf 999917878962176198) (lf 9445881521099733975230) (lf 7822230229749414133804))) (node (node (node (lf 11476770955) (lf 6272559594774731063308) (lf 11476770955) (lf 11476770955)) (lf 12819226783) (lf 17114587343) (lf 3244363)) (node (node (lf 29139004497941) (lf 765693303869227028) (lf 29139004497941) (lf 29139004497941)) (lf 1486246157188956235) (lf 1941613) (lf 878288799225069596)) (node (node (lf 126455515512966) (lf 108861986488346) (lf 126455515512966) (lf 126455515512966)) (lf 16174948553) (lf 113643749955257345633878072) (lf 8855401009271242670104)) (node (node (lf 134153036538004) (lf 127556905664586) (lf 134153036538004) (lf 134153036538004)) (lf 14564384981) (lf 3547567) (lf 8855419034664868462636))) (node (node (node (lf 918820095555379338) (lf 1044912086343630860) (lf 918820095555379338) (lf 918820095555379338)) (lf 1663171) (lf 9445732885817342951584) (lf 3318163)) (node (node (lf 828750302635262088) (lf 9002920916466635718676) (lf 828750302635262088) (lf 828750302635262088)) (lf 100344237589254090412032012) (lf 13577380161132188991568) (lf 963882483530252364)) (node (node (lf 1053944579064422538) (lf 909820588183666730) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 102762974726248130400518164) (lf 140204578660539) (lf 9298059818845317169180)) (node (lf 12416622745) (lf 138003542139035) (lf 3440925) (lf 8855401042256591503444))) (node (node (node (lf 96217938911367) (lf 1098956382188781582) (lf 96217938911367) (lf 96217938911367)) (lf 1468229559387750471) (lf 2023655) (lf 3244397)) (node (node (lf 85835946946058649289785356) (lf 882798990016725014) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 8707854107422429315212) (lf 7986896979) (lf 7600815242275805528080)) (node (node (lf 1360121175547961358) (lf 909834881834975282) (lf 1360121175547961358) (lf 1360121175547961358)) (lf 9003002018649834406036) (lf 139105067049149) (lf 7600959370658021179432)) (node (lf 1126004373065261210) (lf 6241869853) (lf 3162411) (lf 17248583748))))) (node (node (node (node (node (lf 1597579) (lf 15570575464) (lf 1597579) (lf 1597579)) (lf 4094124061) (lf 8389369885) (lf 3162419)) (node (node (lf 7600842263877932630150) (lf 93468018163726) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 8486466157489704943750) (lf 66528037642281) (lf 3482023)) (node (node (lf 121506572230805) (lf 115454224252950) (lf 121506572230805) (lf 121506572230805)) (lf 114912858300615) (lf 2007157) (lf 7379472327789397770256)) (node (node (lf 3288670225) (lf 1107993268392067122) (lf 3288670225) (lf 3288670225)) (lf 65426781003799) (lf 9445872513900345000124) (lf 9298086847040151207976))) (node (node (node (lf 92919001391241) (lf 1107960283043086344) (lf 92919001391241) (lf 92919001391241)) (lf 4228341791) (lf 6376054815) (lf 3162439)) (node (node (lf 7674638256168252833928) (lf 9224480000436622770190) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 114912455598217) (lf 7315742763) (lf 3416479)) (node (node (lf 1319071) (lf 15838576662) (lf 1319071) (lf 1319071)) (lf 5436448785) (lf 140204444672231) (lf 7822194189957278826520)) (node (node (lf 1482805) (lf 16778215474) (lf 1482805) (lf 1482805)) (lf 1777753) (lf 1056889) (lf 9297969755648862617644))) (node (node (node (lf 13624369291) (lf 945832893064855564) (lf 13624369291) (lf 13624369291)) (lf 1056817) (lf 1056863) (lf 3539277)) (node (node (lf 954862087519273109) (lf 909808493555761172) (lf 954862087519273109) (lf 954862087519273109)) (lf 129207314800843) (lf 139104396091627) (lf 954870333855924252)) (node (node (lf 57727112224777) (lf 134148203626532) (lf 57727112224777) (lf 57727112224777)) (lf 6107619411) (lf 9445854497302812360920) (lf 7600815248872875294748)) (node (node (lf 8120639543) (lf 127557442535506) (lf 8120639543) (lf 8120639543)) (lf 16711885013) (lf 3326223) (lf 9298239972726016966702))) (node (node (node (lf 43432789811215) (lf 107761535320076) (lf 43432789811215) (lf 43432789811215)) (lf 178126521434181) (lf 1925351) (lf 3490145)) (node (node (lf 32437673631771) (lf 134150351650836) (lf 32437673631771) (lf 32437673631771)) (lf 130305886871749) (lf 132507057856689) (lf 1144031966183538774)) (node (node (lf 59926403915789) (lf 1125993373518676010) (lf 59926403915789) (lf 59926403915789)) (lf 121510330785941) (lf 1135045110511911098) (lf 6641602572536254922782)) (node (lf 1531963) (lf 138003407855819) (lf 3408159) (lf 1318934)))) (node (node (node (node (lf 13355786375) (lf 666607513118081032) (lf 13355786375) (lf 13355786375)) (lf 12685107373) (lf 14832853149) (lf 3522875)) (node (node (lf 26939175854093) (lf 945833992576712718) (lf 26939175854093) (lf 26939175854093)) (lf 57729259986953) (lf 13282196222757367775272) (lf 3211639)) (node (node (lf 8117414157133615890572) (lf 135247849472022) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 8191291231262545068174) (lf 139104933028053) (lf 8855211853688846254096)) (node (node (lf 11879702673) (lf 1044946171204288562) (lf 11879702673) (lf 11879702673)) (lf 103367511432038939215052822) (lf 69827243728991) (lf 9298239969427482083368))) (node (node (node (lf 756688309946753158) (lf 115457848393736) (lf 756688309946753158) (lf 756688309946753158)) (lf 12819325111) (lf 14967070935) (lf 3342663)) (node (node (lf 221207) (lf 1062930883167830036) (lf 221207) (lf 221207)) (lf 128107132035209) (lf 16846266603) (lf 3359103)) (node (node (lf 1315079681447624741) (lf 16778215446) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 14027448525) (lf 140204310192311) (lf 8855337958876459368472)) (node (node (lf 64324987412501) (lf 108864805060676) (lf 64324987412501) (lf 64324987412501)) (lf 5973401625) (lf 2105593) (lf 8855274919476792344620))) (node (node (node (lf 1207006484530069517) (lf 945832893064970252) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 1564849) (lf 106390194915959185433296928) (lf 3539285)) (node (node (lf 3691241495) (lf 9932521492) (lf 3691241495) (lf 3691241495)) (lf 8634058123378647646346) (lf 132507057627309) (lf 963877533244899358)) (node (node (lf 1044936280432255112) (lf 13288128548) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 119860996235458) (lf 2056315) (lf 6641602571436743295004)) (node (node (lf 8120639529) (lf 9076897078030818508882) (lf 8120639529) (lf 8120639529)) (lf 16711884953) (lf 3408153) (lf 7896161336625625464904))) (node (node (node (lf 87420906365067) (lf 9076743917160580661260) (lf 87420906365067) (lf 87420906365067)) (lf 112163609419970) (lf 1892455) (lf 3195235)) (node (node (lf 120409073885339) (lf 882790193923571734) (lf 120409073885339) (lf 120409073885339)) (lf 130306155323589) (lf 1153054011328954544) (lf 7600743184681767469072)) (node (node (lf 130304007577741) (lf 8560235099588448108586) (lf 130304007577741) (lf 130304007577741)) (lf 134704738771141) (lf 114852675792889672658288700) (lf 6862999530218191224862)) (node (lf 94905178124558541550600218) (lf 9224371956933029675210) (lf 3522847) (lf 1318948)))) (node (node (node (node (lf 1122313) (lf 9126985736) (lf 1122313) (lf 1122313)) (lf 12685058205) (lf 14832738461) (lf 3473729)) (node (node (lf 82209907356971112272592904) (lf 1125977980355887118) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 114912455614661) (lf 132506789159081) (lf 3424633)) (node (node (lf 855771900802187406) (lf 1126007667169984534) (lf 855771900802187406) (lf 855771900802187406)) (lf 999912930287337614) (lf 2023543) (lf 7600959357463881646096)) (node (node (lf 16174686381) (lf 14093533234) (lf 16174686381) (lf 16174686381)) (lf 135804653068499) (lf 140204578889951) (lf 7379508371979579588652))) (node (node (node (lf 900812294652559497) (lf 78074720927756) (lf 900812294652559497) (lf 900812294652559497)) (lf 12819292335) (lf 14967038159) (lf 3539273)) (node (node (lf 679963) (lf 81367216193556) (lf 679963) (lf 679963)) (lf 50033081294923) (lf 16846250155) (lf 3506559)) (node (node (lf 12282355881) (lf 10335059994) (lf 12282355881) (lf 12282355881)) (lf 14027432137) (lf 66528440393833) (lf 7896161310237346398232)) (node (node (lf 103366442524820) (lf 135253084520516) (lf 103366442524820) (lf 103366442524820)) (lf 8120901705) (lf 3449251) (lf 9150485875051465343020))) (node (node (node (lf 112711552868493) (lf 93467883945996) (lf 112711552868493) (lf 112711552868493)) (lf 9445588753034933305504) (lf 1810649) (lf 3391835)) (node (node (lf 84628054252200188107210772) (lf 9076680871163843870740) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 42336231399437) (lf 1080994218401956012) (lf 1135014320964337722)) (node (node (lf 1342130966965370923) (lf 15570108452) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 64327135158293) (lf 140204713140443) (lf 7822320292945868685340)) (node (node (lf 12416639129) (lf 137454523727976) (lf 12416639129) (lf 12416639129)) (lf 104576584825608357357895706) (lf 3522841) (lf 9298239987019668127816))) (node (node (node (lf 96217938927759) (lf 882783596853772302) (lf 96217938927759) (lf 96217938927759)) (lf 47834058006599) (lf 16577798375) (lf 3211625)) (node (node (lf 981886983952629915) (lf 3355738134) (lf 981886983952629915) (lf 981886983952629915)) (lf 8117504253868195217548) (lf 7852679251) (lf 7379400270195359711248)) (node (node (lf 1062952877763674252) (lf 129753781469226) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 134704470204565) (lf 139105067245789) (lf 8855337962174994251806)) (node (lf 138001528610971) (lf 1810525) (lf 3260709) (lf 1056818)))) (node (node (node (node (lf 40134926082057) (lf 765686706799460360) (lf 40134926082057) (lf 40134926082057)) (lf 16980091037) (lf 8523604059) (lf 3178821)) (node (node (lf 79724190736521) (lf 127552879132686) (lf 79724190736521) (lf 79724190736521)) (lf 128107132035271) (lf 1080992019110232232) (lf 3187075)) (node (node (lf 270367) (lf 14093533206) (lf 270367) (lf 270367)) (lf 7583965263) (lf 66528440279127) (lf 8855391997673941401616)) (node (node (lf 3691421747) (lf 15570108466) (lf 3691421747) (lf 3691421747)) (lf 1108007568621101266) (lf 1153061709118423230) (lf 7896017206044386557996))) (node (node (node (lf 13624254603) (lf 8707529812508821061644) (lf 13624254603) (lf 13624254603)) (lf 17114325167) (lf 14966972575) (lf 3260747)) (node (node (lf 46731190542357) (lf 8707628896098669903892) (lf 46731190542357) (lf 46731190542357)) (lf 1486246157188972619) (lf 62129722712141) (lf 878297595318222876)) (node (node (lf 126456052383878) (lf 9224470999834437779482) (lf 126456052383878) (lf 126456052383878)) (lf 14027399313) (lf 136905775554793) (lf 9298239960631389061144)) (node (node (lf 1098981675520925844) (lf 129755928952906) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 14564384969) (lf 3326217) (lf 9150666019036560490540))) (node (node (node (lf 918828892453707914) (lf 1062926485121548300) (lf 918828892453707914) (lf 918828892453707914)) (lf 1728707) (lf 876647) (lf 3375457)) (node (node (lf 972878685320454292) (lf 127553281785876) (lf 972878685320454292) (lf 972878685320454292)) (lf 100344827939109294114897932) (lf 13577380161132188794928) (lf 963883583041880142)) (node (node (lf 1417261) (lf 1044928579018047530) (lf 1417261) (lf 1417261)) (lf 119311307530437) (lf 138004481663163) (lf 8855364982673246896156)) (node (lf 16711622837) (lf 138003676356819) (lf 3473693) (lf 9298239993616737894484))) (node (node (node (lf 113810124955783) (lf 9529753614) (lf 113810124955783) (lf 113810124955783)) (lf 1468229559387799623) (lf 1892551) (lf 3285391)) (node (node (lf 85837127663781805736280084) (lf 1062942977795899414) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8707854109071898083468) (lf 7986896947) (lf 7895963147455695224848)) (node (node (lf 11879702699) (lf 1044942872669356082) (lf 11879702699) (lf 11879702699)) (lf 9003002018649834291348) (lf 139104664527037) (lf 7896107275837910876200)) (node (lf 1126003273486385306) (lf 6241820749) (lf 3244331) (lf 13288874054))))) (node (node (node (node (node (lf 13020250246) (lf 17248878696) (lf 13020250246) (lf 13020250246)) (lf 8389107765) (lf 14832853205) (lf 3227955)) (node (node (lf 7600842271574514024582) (lf 9076563774274997141518) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1646665) (lf 62129453998121) (lf 3506545)) (node (node (lf 121506572230797) (lf 129749620244502) (lf 121506572230797) (lf 121506572230797)) (lf 114912858267791) (lf 68727329169461) (lf 7527046280379342618640)) (node (node (lf 7583703081) (lf 1126007667169984562) (lf 7583703081) (lf 7583703081)) (lf 65427317907527) (lf 9445872513899808129212) (lf 9298113868637915480104))) (node (node (node (lf 110511187435657) (lf 1125974681821003784) (lf 110511187435657) (lf 110511187435657)) (lf 8523341883) (lf 8523604047) (lf 3211591)) (node (node (lf 188437) (lf 81366276554772) (lf 188437) (lf 188437)) (lf 128107668906181) (lf 8255266891) (lf 3473789)) (node (node (lf 1319069) (lf 1099008059235991574) (lf 1319069) (lf 1319069)) (lf 7583965257) (lf 140204444672215) (lf 7600959361861928157208)) (node (node (lf 33538661834789) (lf 1108019656671526962) (lf 33538661834789) (lf 33538661834789)) (lf 5973401685) (lf 1056881) (lf 9371756731943835041836))) (node (node (node (lf 13624500363) (lf 1062926485121318924) (lf 13624500363) (lf 13624500363)) (lf 96718788214909369626001440) (lf 761945) (lf 3457359)) (node (node (lf 116560313417877) (lf 945837291111596052) (lf 116560313417877) (lf 116560313417877)) (lf 8634058124478226456770) (lf 132507057873069) (lf 963877533110681628)) (node (node (lf 15637815465) (lf 135247849472036) (lf 15637815465) (lf 15637815465)) (lf 120410953392339) (lf 9445854497302812229816) (lf 7822176177757792567324)) (node (node (lf 3825639465) (lf 9003074072938827055186) (lf 3825639465) (lf 3825639465)) (lf 14564368537) (lf 3440913) (lf 8043618184630142189620))) (node (node (node (lf 43433863553039) (lf 111060070252556) (lf 43433863553039) (lf 43433863553039)) (lf 178126521466949) (lf 1892547) (lf 3514795)) (node (node (lf 50029859676187) (lf 135249863294996) (lf 50029859676187) (lf 50029859676187)) (lf 112713566560397) (lf 1153054011597586640) (lf 1135039060579942512)) (node (node (lf 130304007577771) (lf 7453367404769078444074) (lf 130304007577771) (lf 130304007577771)) (lf 134704470319301) (lf 2072701) (lf 6862963501421172195358)) (node (lf 67623924949035) (lf 120410684874907) (lf 3440927) (lf 2105366)))) (node (node (node (node (lf 1171591) (lf 765686706262425608) (lf 1171591) (lf 1171591)) (lf 12685107357) (lf 14832804045) (lf 3350935)) (node (node (lf 44531361898509) (lf 1062927584633176078) (lf 44531361898509) (lf 44531361898509)) (lf 57729259970569) (lf 136905372803303) (lf 3252619)) (node (node (lf 86441664369572614550798358) (lf 1062957271447273494) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 936862535504150670) (lf 138555110105300) (lf 9150359758868735950864)) (node (node (lf 16174686383) (lf 1062960569982206002) (lf 16174686383) (lf 16174686383)) (lf 119311441748167) (lf 115457138711704186634616894) (lf 6641611587432091074604))) (node (node (node (lf 900803498022609030) (lf 137448081276936) (lf 900803498022609030) (lf 900803498022609030)) (lf 12819325103) (lf 14967070927) (lf 3408201)) (node (node (lf 417815) (lf 9932292116) (lf 417815) (lf 417815)) (lf 8560262142083443769540) (lf 15906726091) (lf 3383707)) (node (node (lf 160531650773029) (lf 1108019656671526934) (lf 160531650773029) (lf 160531650773029)) (lf 14027448521) (lf 1144050661371723990) (lf 9298059816646293913624)) (node (node (lf 64325524299813) (lf 111063828348996) (lf 64325524299813) (lf 64325524299813)) (lf 5973385289) (lf 2105585) (lf 7896107278036934131756))) (node (node (node (lf 1207006484530167821) (lf 9395535884) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 1548473) (lf 1827037) (lf 3359063)) (node (node (lf 47832447049751) (lf 1098959680723894292) (lf 47832447049751) (lf 47832447049751)) (lf 8634058124478159274122) (lf 139104127393965) (lf 1135014319085289502)) (node (node (lf 1400875) (lf 13556596772) (lf 1400875) (lf 1400875)) (lf 119861130453186) (lf 69827243499579) (lf 6862999529118679597084)) (node (node (lf 8120639513) (lf 9224471030620763357266) (lf 8120639513) (lf 8120639513)) (lf 1794139) (lf 3424537) (lf 8855392028460266979400))) (node (node (node (lf 96216999387275) (lf 135249326424076) (lf 96216999387275) (lf 96216999387275)) (lf 116561655931074) (lf 7986815079) (lf 3228003)) (node (node (lf 120409073901723) (lf 1062934181702746134) (lf 120409073901723) (lf 120409073901723)) (lf 130306155323533) (lf 9445818463007429755056) (lf 7895891089861657165840)) (node (node (lf 130304812884109) (lf 8707809052178392956970) (lf 130304812884109) (lf 130304812884109)) (lf 119311307415701) (lf 114852675792889672121417788) (lf 8043591150937750011934)) (node (lf 138001394393259) (lf 8191345281055680184474) (lf 3178789) (lf 2105380)))) (node (node (node (node (lf 22541666230281) (lf 1098953083653898248) (lf 22541666230281) (lf 22541666230281)) (lf 16980091061) (lf 1826911) (lf 3506497)) (node (node (lf 82209907429036952849072140) (lf 111060204470286) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 119310502125765) (lf 136904835670185) (lf 3449251)) (node (node (lf 999903581619609754) (lf 13288128534) (lf 999903581619609754) (lf 999903581619609754)) (lf 1712209) (lf 69827109511271) (lf 7822320286348798918672)) (node (node (lf 11879653521) (lf 1098993765584617522) (lf 11879653521) (lf 11879653521)) (lf 135804116164807) (lf 140204578889919) (lf 7527082324569524437036))) (node (node (node (lf 9597722763) (lf 9076437672385918910476) (lf 9597722763) (lf 9597722763)) (lf 12819292319) (lf 17114587351) (lf 3162443)) (node (node (lf 679987) (lf 1062930883167944724) (lf 679987) (lf 679987)) (lf 58829174317131) (lf 15772246187) (lf 3539327)) (node (node (lf 15503646889) (lf 10335174682) (lf 15503646889) (lf 15503646889)) (lf 16174948557) (lf 113643749955258445950943320) (lf 8855392002071987912728)) (node (node (lf 134153036562613) (lf 115462009143366) (lf 134153036562613) (lf 134153036562613)) (lf 5973286937) (lf 3482023) (lf 7600977387255553949740))) (node (node (node (lf 112711552966797) (lf 882782497342373900) (lf 112711552966797) (lf 112711552966797)) (lf 1614019) (lf 1810641) (lf 3490139)) (node (node (lf 84628054252200188107210760) (lf 108861583835156) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 59928551710733) (lf 1135037413930401964) (lf 963880284506996808)) (node (node (lf 1053937981860438154) (lf 16375513124) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 102762089264516544363790356) (lf 139105067163867) (lf 7896107269240841109532)) (node (node (lf 16711622839) (lf 137455463252086) (lf 16711622839) (lf 16711622839)) (lf 138003542139091) (lf 3375389) (lf 8855392031758801862734))) (node (node (node (lf 113810124972175) (lf 909805195020648462) (lf 113810124972175) (lf 113810124972175)) (lf 1468220762757857351) (lf 15638257863) (lf 3309929)) (node (node (lf 981886983818403978) (lf 294934) (lf 981886983818403978) (lf 981886983818403978)) (lf 8707800064226900869260) (lf 7852679219) (lf 7379409277394614468624)) (node (node (lf 1062952877965025420) (lf 134151828045866) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 9003002018649834406084) (lf 139105067245757) (lf 6641602578033813061672)) (node (lf 138001260044443) (lf 6241869909) (lf 3309861) (lf 2105394)))) (node (node (node (node (lf 1188989886728896521) (lf 1044909887320375304) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 1564735) (lf 6376087583) (lf 3227973)) (node (node (lf 6493974569610265067656) (lf 9076861011850404134926) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 128107668906183) (lf 1925227) (lf 3219847)) (node (node (lf 270365) (lf 1098993765584617494) (lf 270365) (lf 270365)) (lf 5436465169) (lf 69826975031351) (lf 9298239956233342550032)) (node (node (lf 3959857203) (lf 15838576690) (lf 3959857203) (lf 3959857203)) (lf 1108004270019068102) (lf 1153061708849987774) (lf 8043591158634331406380))) (node (node (node (lf 10403045515) (lf 9224038646573628030988) (lf 10403045515) (lf 10403045515)) (lf 17114325151) (lf 17114587295) (lf 3293515)) (node (node (lf 46732801187861) (lf 93468420816916) (lf 46732801187861) (lf 46732801187861)) (lf 120410416455883) (lf 68727060930637) (lf 878301993364799516)) (node (node (lf 126456052433030) (lf 93461844148260) (lf 126456052433030) (lf 126456052433030)) (lf 16174948497) (lf 136905775554777) (lf 6346391615862070296604)) (node (node (lf 1499191) (lf 134153975529546) (lf 1499191) (lf 1499191)) (lf 16711885015) (lf 3178765) (lf 7600959373956556062766))) (node (node (node (lf 918828892453732493) (lf 9395650572) (lf 918828892453732493) (lf 918828892453732493)) (lf 1613893) (lf 942183) (lf 3408225)) (node (node (lf 972878685320454280) (lf 9224416953340374351892) (lf 972878685320454280) (lf 972878685320454280)) (lf 114912724082885) (lf 13577380161131920359472) (lf 963886881576763476)) (node (node (lf 24741897609229) (lf 1062942977795964970) (lf 24741897609229) (lf 24741897609229)) (lf 119311307530389) (lf 1144052860663447770) (lf 8855392004271011168284)) (node (lf 12416524441) (lf 122610245066907) (lf 3490077) (lf 9298239994716249522262))) (node (node (node (lf 113811198828687) (lf 765690005334343694) (lf 113811198828687) (lf 113811198828687)) (lf 8486466157489772093634) (lf 1908841) (lf 3375473)) (node (node (lf 85837127663781805736280076) (lf 11408850966) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1695823) (lf 8255332435) (lf 9297915697060171284496)) (node (node (lf 855780697969082510) (lf 1062957271447273522) (lf 855780697969082510) (lf 855780697969082510)) (lf 1761367) (lf 139104127525053) (lf 8855337967672552390696)) (node (lf 1126004372998013082) (lf 8389369941) (lf 3309867) (lf 17248600134))))) (node (node (node (node (node (lf 9597689991) (lf 630578716099051528) (lf 9597689991) (lf 9597689991)) (lf 8389107741) (lf 14832853197) (lf 3277107)) (node (node (lf 1187857) (lf 9224137726864941989902) (lf 1187857) (lf 1187857)) (lf 57729259987013) (lf 66527500509225) (lf 3178869)) (node (node (lf 103914386137229) (lf 409622) (lf 103914386137229) (lf 103914386137229)) (lf 122609439662223) (lf 13724936103172250681428) (lf 7895981161854204739600)) (node (node (lf 7583703057) (lf 13288128562) (lf 7583703057) (lf 7583703057)) (lf 65426780905495) (lf 9445872510601273245884) (lf 8855401018067335692328))) (node (node (node (lf 110512261177481) (lf 108860778528776) (lf 110512261177481) (lf 110512261177481)) (lf 4228243487) (lf 6375989279) (lf 3227975)) (node (node (lf 417813) (lf 765693303332192276) (lf 417813) (lf 417813)) (lf 119310502109321) (lf 8255266859) (lf 3506557)) (node (node (lf 1319065) (lf 16375513110) (lf 1319065) (lf 1319065)) (lf 5436416017) (lf 140204444672183) (lf 7822320290746845429784)) (node (node (lf 29140480991253) (lf 1126034055449444402) (lf 29140480991253) (lf 29140480991253)) (lf 5973401673) (lf 2105599) (lf 7379535393577343860780))) (node (node (node (lf 1155085) (lf 9395421196) (lf 1155085) (lf 1155085)) (lf 1564861) (lf 761937) (lf 3391829)) (node (node (lf 47830836387863) (lf 1044916484390141972) (lf 47830836387863) (lf 47830836387863)) (lf 8043708269824413548682) (lf 139104127639757) (lf 1080971123422527516)) (node (node (lf 15637881001) (lf 137447141163044) (lf 15637881001) (lf 15637881001)) (lf 981902380739748034) (lf 9445854497302006923448) (lf 7895963154052764991516)) (node (node (lf 3825639449) (lf 9224435001823744327762) (lf 3825639449) (lf 3825639449)) (lf 16711885001) (lf 3457297) (lf 7822347338732888768584))) (node (node (node (lf 43433863667727) (lf 8707809035685718540300) (lf 43433863667727) (lf 43433863667727)) (lf 117111747322053) (lf 1925315) (lf 3539297)) (node (node (lf 50031738724379) (lf 137448886583316) (lf 50031738724379) (lf 50031738724379)) (lf 121509793849485) (lf 1153054011597586608) (lf 5756068777307456864272)) (node (node (lf 103915460059277) (lf 107763548586026) (lf 103915460059277) (lf 103915460059277)) (lf 117112149942421) (lf 68727732084845) (lf 8043555122140730982430)) (node (lf 67623924949019) (lf 138003407855771) (lf 3473695) (lf 891797397272313882)))) (node (node (node (node (lf 13355835527) (lf 945830694041600008) (lf 13355835527) (lf 13355835527)) (lf 16980091067) (lf 16980353237) (lf 3375425)) (node (node (lf 26939175837705) (lf 9529868302) (lf 26939175837705) (lf 26939175837705)) (lf 99135164195684672269221896) (lf 136905372803273) (lf 3375481)) (node (node (lf 86441664369572614550798350) (lf 13153894422) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 999913480378728590) (lf 136355885252788) (lf 9297933711458680799248)) (node (node (lf 11879686313) (lf 13556596786) (lf 11879686313) (lf 11879686313)) (lf 135804250415303) (lf 14093889002893577273406) (lf 6715425585324827770924))) (node (node (node (lf 900812294115631238) (lf 7453124193896525578252) (lf 900812294115631238) (lf 900812294115631238)) (lf 12819325087) (lf 17114587355) (lf 3424585)) (node (node (lf 679959) (lf 1098959680723664916) (lf 679959) (lf 679959)) (lf 7969930299079227113608) (lf 15906726059) (lf 3408255)) (node (node (lf 160532187643941) (lf 1126034055449444374) (lf 160532187643941) (lf 160532187643941)) (lf 16174948559) (lf 1144050110474928310) (lf 7822347312344609701912)) (node (node (lf 64324987297813) (lf 115461874925636) (lf 64324987297813) (lf 64324987297813)) (lf 8120901717) (lf 3318163) (lf 8043681230626878980140))) (node (node (node (lf 112709673787531) (lf 765688905822715916) (lf 112709673787531) (lf 112709673787531)) (lf 1548465) (lf 1827033) (lf 3424599)) (node (node (lf 1253401) (lf 1107966880112853012) (lf 1253401) (lf 1253401)) (lf 1679437) (lf 1135039063399416012) (lf 878300894926897196)) (node (node (lf 1342130966160048171) (lf 1062964968028782628) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 1744981) (lf 114248065300118170422165562) (lf 8043591149838238384156)) (node (node (lf 12416639157) (lf 134155988795496) (lf 12416639157) (lf 12416639157)) (lf 52232909905995) (lf 3473689) (lf 9298113886230101524552))) (node (node (node (lf 113809185431691) (lf 693632409685639182) (lf 113809185431691) (lf 113809185431691)) (lf 116561924366530) (lf 7047274567) (lf 3309923)) (node (node (lf 837756402579759242) (lf 10334978070) (lf 837756402579759242) (lf 837756402579759242)) (lf 121509793800333) (lf 7986913395) (lf 9297843639466133225488)) (node (node (lf 846773498580123788) (lf 9002956957358282653738) (lf 846773498580123788) (lf 846773498580123788)) (lf 134705007206597) (lf 114852675792886373586534460) (lf 7600959365160463040542)) (node (lf 138001394393243) (lf 9224371956933029675162) (lf 3195173) (lf 409633)))) (node (node (node (node (lf 40133852274697) (lf 1125974681820774408) (lf 40133852274697) (lf 40133852274697)) (lf 12684992669) (lf 6376087639) (lf 3522881)) (node (node (lf 82209907429036952849072136) (lf 9224281842053018107918) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 128106595147973) (lf 1117024664621465800) (lf 3473785)) (node (node (lf 8191210140627843104910) (lf 13556596758) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 5436465229) (lf 69827109511255) (lf 7896107262643771342864)) (node (node (lf 16174686377) (lf 1108000964973576242) (lf 16174686377) (lf 16174686377)) (lf 9076798002144061571270) (lf 140204578693311) (lf 7600869300864496861228))) (node (node (node (lf 10403029131) (lf 666609713080860684) (lf 10403029131) (lf 10403029131)) (lf 17114325175) (lf 14967038111) (lf 3195211)) (node (node (lf 1220629) (lf 9932406804) (lf 1220629) (lf 1220629)) (lf 1486246156383649867) (lf 1126029664986939562) (lf 1135014318145765392)) (node (node (lf 126456052433064) (lf 107762474844186) (lf 126456052433064) (lf 126456052433064)) (lf 14027432081) (lf 113643749955258445145505848) (lf 9298113859841822457880)) (node (node (lf 134152768102548) (lf 127556637229126) (lf 134152768102548) (lf 134152768102548)) (lf 8120901657) (lf 3514795) (lf 8043708252224643252268))) (node (node (node (lf 774704907479523466) (lf 909804095509250060) (lf 774704907479523466) (lf 774704907479523466)) (lf 1630403) (lf 1777873) (lf 3539291)) (node (node (lf 84628054252200188107194376) (lf 111060607123476) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 59928551661581) (lf 1974385) (lf 1135017070347386952)) (node (node (lf 1053944578930204810) (lf 882798990016790570) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 102762974726248130400632852) (lf 139105067032763) (lf 8855337961075482624028)) (node (node (lf 12416622761) (lf 9224480056511715786868) (lf 12416622761) (lf 12416622761)) (lf 121510733439131) (lf 3391773) (lf 9298239990318203011150))) (node (node (node (lf 113811198713999) (lf 9529638926) (lf 113811198713999) (lf 113811198713999)) (lf 1468229558850879559) (lf 1908967) (lf 3178861)) (node (node (lf 981886983952621706) (lf 93461844148246) (lf 981886983952621706) (lf 981886983952621706)) (lf 8707854109071898132620) (lf 8255365235) (lf 7379454313390888255504)) (node (node (lf 1433647) (lf 137450362978346) (lf 1433647) (lf 1433647)) (lf 8117540287063797563540) (lf 139105067180221) (lf 8855211866882985787432)) (node (lf 855787295844155546) (lf 6241869901) (lf 3326245) (lf 13154656324)))) (node (node (node (node (lf 110510650499207) (lf 1062924286098292744) (lf 110510650499207) (lf 110510650499207)) (lf 4228341815) (lf 6376054863) (lf 3293509)) (node (node (lf 7674638256168252850316) (lf 135249460641806) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 128106595147913) (lf 8255283307) (lf 3277179)) (node (node (lf 270361) (lf 1126015363751493654) (lf 270361) (lf 270361)) (lf 5436448841) (lf 113038991888536552793096246) (lf 7822122132363240767512)) (node (node (lf 63225878454323) (lf 16375513138) (lf 63225878454323) (lf 63225878454323)) (lf 1108007568621101254) (lf 1056895) (lf 8855247897879028072492))) (node (node (node (lf 13624270987) (lf 765688905285681164) (lf 13624270987) (lf 13624270987)) (lf 466993) (lf 778333) (lf 3342667)) (node (node (lf 98966516727957) (lf 9224137730163476873236) (lf 98966516727957) (lf 98966516727957)) (lf 129207314784459) (lf 13429734148749316948012) (lf 900827138327379996)) (node (node (lf 1384489) (lf 129749620244516) (lf 1384489) (lf 1384489)) (lf 1728595) (lf 136905775456473) (lf 6641539521041959993372)) (node (node (lf 135252682408119) (lf 137452510462026) (lf 135252682408119) (lf 135252682408119)) (lf 14564384921) (lf 3293453) (lf 7822320302841473335342))) (node (node (node (lf 1171471) (lf 1107962482066341900) (lf 1171471) (lf 1171471)) (lf 46734412161093) (lf 942187) (lf 3440993)) (node (node (lf 7969822190145161560200) (lf 129752305074196) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 130306155323595) (lf 111225898279994892218925104) (lf 1135023667417153620)) (node (node (lf 59926403964965) (lf 11408916522) (lf 59926403964965) (lf 59926403964965)) (lf 121510330785989) (lf 1144052860663447738) (lf 8855401011470265925660)) (node (lf 16711622825) (lf 138003676356811) (lf 3522845) (lf 882782501436162060))) (node (node (node (lf 6420178585566483398790) (lf 7453250295785603809294) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8486430125394151096454) (lf 62129454243913) (lf 3408241)) (node (node (lf 85837127663781805736230924) (lf 1098971775351734294) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 43435743043599) (lf 8255332403) (lf 6641602564839673528336)) (node (node (lf 3288719401) (lf 13153894450) (lf 3288719401) (lf 3288719401)) (lf 65426915254355) (lf 9445872513900345131228) (lf 9298059825442386935848)) (node (lf 1548349) (lf 6241820701) (lf 3326251) (lf 14093533217))))))
set_option maxRecDepth 524288 in
private def p16574 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3d2344c2ff04f51a1e340865e8ba70ed42e94683823a285a331c11d0cc519ee08e8a1e8b8f047c2e34679823a1a9a332c3b114a119661ff8a4e8cab010c53a46198762294a069c11f01a50b6e1fd82da8adb16842b645ab8b5628820ebc1d7141514e62d185388a6f168c29b45358b4614d207ec11d01f903ee08e80fa81f3047407c40ff823a03fa2c6c59f0b19163e2cf858e8127048404940998242026226cc5a509b1137e2d284de81af047c06b40d5823e03522b5c5a10ad515be2d0856e8ad316842b444db8b4a136a305c6190c15177e30c85de8c1b199432a45e98cca17a22e0c60d0b8116ee30685ba8b7f19642df46458d061912320c6830c81193e34a864e8c931a54324462f8d2a18ba329c6a30ca5194635686508ce719ec344466f8d1a19e2333c69d0ce5198634d868688c319bc230444b8cce112a32fc6610895197632f844a8cb7197422546158cb6112a122c6150489278612a89e0821b046c086410f8236043a04bc121012d044608d8110942710dc53145a78b4e29aa094c5ab142504960948124824f049c52c4095824202523dec3f914bd16b62d28a3885930ccc3de40a38252028a04ec1290139028609480a084d70954135409f8252027a091c259059104660918118822b048c08a44eb8b5a13aa274c5ad09d1139e2d684e689cb16b4272434984b60d221a3c25b068d276625482b88b5316944ec426984aa09a2140c257050109fe12b827e8697096c1a542c584b20b12166c2590599037e09380de81b7049c06d42c784b20b1a165c2590595161e2d485868a9316ac2a4459d8b4e16722a3c5ab0a8d15162d585448a8716ac2a141178246045a2cdc5a70b3516662d385988b0b16a42c245838b52160a2c0c5a90b0115fe2d4857e93bf00e453d46938252299a10bc2551485042610b81088c2f15942b1460f848a112c34986168c1309140f486090c1d0c4e3078244861b0c4c228830c8c031ab430045ef8c4a17ba334c66908c116be2d782bb079a277c1a6c25b069929ee257816902ad277e1be89de93cf279c15d4a79947609da1a8c35104c5170e30685c294ef0e1c13d4a7587ca0b3234fc67b0d3d29ce004800494e3057c0a84a2d826217b62308a2d0bd929be30d82648feb17fc13d47e58fca02b43fa46718ce21182335c66b08c129b6143826093bb11844ee827694a7047405d81c901ad174e06b829114a6174a535c42f0b3929a621a839694cf0cf40cc80a094cb0ccc203845889bb169426e4a63824e0462092c33b013d042e092810a8adb081c2b642f7889a114417b4a61877610cc196845885b7097c18f82da9497112c525811094bf047410180e701f5034e1d580c701a529760908049080203fa52dc25b06d20d2a2e3c1cd076e112c2e380d294b30efc06d4a57852e125a2ebc5d704c52956172803b00b1294e30c863294a302ec1ff8a46812b061c194809493ff0fdc4ff4a4d88e611a2353c403149a15bc35385dd8cca17722f5c26705f516e62dc85ea8b9704742e54a4f875e04740e680bb0b97035c2e580fa948f047c52345cd8d2a17322e2c5cd0d2a17122e8c6650ba1293610380fe9497178432d45c78b9a1a5432f45b58b6a171a524c67d0bc31ab42f0402180422802137c25504dd291e06b85cb01fd1a2e34e868a8a4306f42904a4580760012521c2a904d517262dc85c89483277423049db88c2276c15b4a3584c2175e51a812c8b97175c35185ca8d0316d4340407180e20012318c6830c6128fe0218004947b09e451dc2630c47278c3114a39830e0ca426f46a18d461a8251bc6210bee04c251ac5f50c3f196430f4a3388f611a2518c5b90ba528be22586610b6a1a0426d461b88c2186c516c69b0cd128ae0208004945300dc002470585a605740448704944f00f40024a25835e04c2511c5a708721162510c4910a91287e1fc8417142d184612285370b661842141c2570505285e50b80fe8c8f112c3238358943b112c4fe86ab0cb51dbe1e0837886170954196842d0ede0c2c22c82bd078209ba3dec267081a0bca276c5ad09d91dbe202840704dd0c2e196830b08b11da63b7806500c61da23b7c76f00c21ef2136c25504d90c2e14a830a943700dc02b4a198752285a349c5b90ccd16ce2d98692942f112c2eb86a30cb9198e50380f88213049420980550211191e32e86a30c8d16de2db86630895285612289fd0c1e1aae35686aa94270f1c2a34a1189561352507c18f042205ba506c4b308d1282e108818f04a5036609380d88227048c0894a09895611a2503c5dd048a16dc30a4a05845607da501c3c51401037609383c901b9280609380dc8c131ab430449ff85660b6213ec25704f916462cf84250b2127f62cf859093f71a8c2eb46138b4a137412286810d06184a33bc44b0ca21ab432d464d8d5a1932314c69b0ced17fe32c86288b6316c42ff49f98bfe09842d8862093ef279c13b49f585fe12844f5c9eb08c118e634686388bef16c42fb49f384b20b9413749f1826227be2fc89ed8d3617b22dec69b0b79276e4ed86388c0f19ec30349eb8cde18f415d49e593ca098231ec6590c7916be31e84610b5e19ba4f4c27b13cf189431b49e58c6a278e34d861a93c300d400249df88c209ec4eec66b0c4b1a7431245fb8d1a17ea336c66d08c1276e346866c93b30c940c2848509b9) (q (ReplayFast.packedGroup 6 0x197c32e85b50b9a025c11f80d68c2f10141f845f3831a13a22f8c0110279077601481dd01bd162621c83088ac30df41a783488a3711342ce4515815a24821a3c34f068d14261f3834c89830b44544448984b628a21cfc25b144d0d76108818904a5081619a84ec84030b54168885483c70f1406d41bb815a246a0d7c66d08c218e42ff869a833b19dc1e84179865e09fa041c199010505060b08a74825704ac0a0800d002221ec4a588f505fe11c42b04141825606744a58179028206ec4a481af08c619b423085fb0c7219bc2ff8a870fea21344f0887a83770b4433684610c72187c53189d8835f04ac0ce894b02f2050433684610c7217fc3fa887b13c221340b082d503c61a544ec419d82f204ac0a0847b035606744a441ab85a216220cec47b0fda1fac289819d12a619b433486390cc206bc1a7836706ca22dc4aa85330a1206ac4a041af8696052c1e6829314b20aea0bcc12b0282144c235847108da252c4a987ed0fd606744a482d1035e0d3c3f587ed11ea099430e8639056e029417e88b704fe0a6c0bc41af91ea0d2c1f380ab1265067654c8297071a09fc0ce835f06ca06bc197849b092e051c2a2419d82960cac134417986c60d740d7414b86960d241c683d4825705040af814b025619b423086690bf617fc4f6815102f200340088131033a223c3fa898682f3057c100812b82be144c238812b002224540bc89ab05a206ec1a5834d069e0ee4132839f0c3a10d42fd866f02a22a5c26041bb87ce02ac49c4179922a05e41b380a511a905e61a5834904da0f6c152839e825711c423b815f0a2604ac0bc89ab05a2287c4ec83cd06960d3c535826482f311c40bc836711aa029c4c341798ffa1fec50f8aa5154504ae23b815f025605e41a78a1f040a11dc0dd80a5121d08160af82d104ca27d450586208377096c3fb87f911a20d8c1ae81af053609fc17e82b7121e0b544318a29015624da0d7c3d508b20e441a641a7846605f20bcc47702be287c1a4834b071a0f3415c82bb05a20bf43fb87f904fe0a6c1ea412b88ee057c54c8297071a04aa0a5c14102960034008800902f2118433485ff13da202441389b70fea226a0a5c15f0282152c0a58179040a19b433485fb13da05440d38131033a25fa0d3c15f02f219b42fd86690cc227b433586670cde18e40d784630c2e0b3c137826b06ca0a140dd8a250262069c4cf41bb86ca0d9c24488e2835f057c533417988e211b44db414b82be11ec533847b02be0504236814b13620b440bc414b88da200c402847b0a2620041a7836706ca236c4e781af144a287c52985f10be617ec339814f0a1205dc28d851502720744550814b0496093c0c781bb0f4a1e6c4a8c4350b3920ae2b1855f046e169a400c47b06920d2c1c683cd07aa0a4c13f82fd149d1ffe0ea85448c030aec1e6834a86c30d841a54141953e25442a5815f028226bc168820508d611c44da801102f327d451c814f05fa05dc13f8139050a04fc51a414182be05044e181790cda118431c85ff0402003400888990d3626d2100c47714cd05e623b815f08e226d4008829704fe0bf450f8a9082831ffc400815f08da19b423086690bf618e42ff89ed02a2053c413822110562a844da8a2d025a07141008141062618040bc869b85fe1a6a550c00908f62a82552c34b06920eec15083d48d371a6c13b4a63879a0b445314aa3869609a41e682cf13b12a2615c83cd14c70d2c1a7826494bf0a5c13545899512118417e861f14c515ae1f3834a8a0b0d8c1a544bf850a1622102c2d10cda118433486390cde187c4f682b9098212fc1308265026204b41fa82050a0a15aa4fac5fd0bf6187c31e866d04c20adc2358a5e8feb0bfc4fa827b0d2b0df43fa462983be15121eac3d507b61162095c27f05fa1a5415b863513da18a426084bf0aca135c24d8497027e077c095854503460d942884aa1853209fc17e8a9094ef0d7c1a54489869e0d9c2444a4186ca0d223fac3cd0699122624488da8ac3290453b452188c20bfc3fa41e38cd61184336868b0c7a17ec33782b9029e054426083cd02ee078c2b2813d0a42158254fc0b5153b02bc4834a678cda299c3344a9b855209b254cc01115192a5e0f185650ac12a560e6860e952711d414b827e95231a5415b4a8f865609aa546c4751519185e0af86168c8b191432f4a8d852e0a02545ca4104f12a2616889da8cff09b413583b9081a11622d4c49b092e077c1de85448ad716a42b586a10cfd2a1e0b082d50c2f185c1e682b8950b12f42c74a83851609e230bc1510982078c30b4a81816a02a44654a7d837a04fc09d448988da12224f4c2ff13d20ada0f7c1ef14f929fe19b80a094fb07cc1294a7b85aa29d6044804a904f057c53a48099012204c41382ff14ed1a760d1850e8b131a7413f45218b12148253ac143025929ae30e86210bf6282e2fb8a0a94cf17ec4f68a0a94c709fc142826094a704f409d8177027e294a52fc28514b30bf413f4a53829e27bc09645738ae6158a528c5f50bfa282a527ca1f0575290e16889e593ca0ada51cc15f05a2287c15b4a218cde130250fc46b0c6a18fc4f68a178b62282e096814f0d5b04fc0bb81388d4f095423446a38a66141e335868b0a3d12f62db86b2891314cc28384bd09111a7617e82b68d370adc1428695859e09aa346c0370202) (ReplayFast.packedGroup 6 0x192a53fca7f02610c16183830503f92a0e2fa84bf8c3e18f425f826092e712a44b94a0787d20b2a4f3c4a312b101a60bb82fd00d119165038a5c86031914180429d853a0e3c14041d583aa1522344c2ff13ce1a224eec46f13b929fe2df85f493bb277433446a994621aa2536c2d714d92946251815093bb278c53649cd89ea13fc4e642cd87d20b324d8c15f14a122664ce84a312bd221e23789b090ef0a2413b47fb88de2a0a178c2f103f9185e21686168f8b0a1417e89dc80af015c53f805a83b307641df8a008edb221c44b84a710fd1dae237889a8e7f02b443b42138426084439f824f0426084405080568e9f02d444c474d849609440a287fa8e7f016c19b805681d308ac0fd40e581ca03a439f80e70ed903a6074874e81cb1d343e280e50ed52bae44a8ae98952220a4dbc2cd155226da09ec22d02792b9e01b80f495cb1134227837a95c7115422b837a95c3002409d44898012122256fc349069a10141bd4805871a0a744024add8c42099209bc13f037a04da437c0ad016221ba0abc03902ad2b6e204857e82db05b40b581fa95b30d342198310913f11c444f4ad78512098a56ac405081a0b2a569c4a9057524e649c82ca936b0f8c4da893992720b3243ac0ad10e9130625084c0910f1294254888695a311bc143861a90e307944384a0383ca0542438c15f13e229c20b3c0ad10f102be057887082af059c0ab40bf817e280c062451f89de147a54ac11f1529287e22d8a1e8b5b16942d64a2f824228ba308c11f0c212a2e2378a8a8ba7047c2e9487b823e21ea557c319155d04ae250812a8b8f168c2e34679840e19e2551c32b159927fe1718aa28b570c5c4ff41df83be16aa561c3b71585136e19484da957711cc55d4ab988e62ae2556c4ad15592b3e1b9826c938700ec4e141d383a6036a1cdc42b073526d625889b4956305844a9465584b619522b6c4030ad9011625a8044846b08d45584a2d88f628b22e2c4390b8905ce23a8172950f08f4543480588f620124a4c1e1129114a61de852891ab010446a494b83c2252a527c231149d07761e481dc926709644994045808a0b2a519c2571465055e2598156959b0cb41354acb8766120429b4ac98812160a2d5c3c30b552b1e0c084dc958b094412781b29587073429b46878a9a2b0a2b7c4030add16b619486870b592b0e112858c8e9f038c3a7453380760b2a28fc5330a3d2b061ca834c89b7061c26d4a2f830e0ca45174a95876e2a5255fc4ad00760ba41654abd86ca0d2a3d3c0170f4d2aee29d8496957314ec24c4611839a0edc30845878b0e158a55bc6990a712ad63408a888a4f149c2ce487b8b4607341db887b0a6d062624884ec82eb06240ba4573880e15ca559c15d02590e66215839895170a1c5454ab1886e0452557c3a7083e112a513c4b5144d0dbe0c880a286d70dac1b781fc955b0b8c1654a71894629c2141c281065a0a0a555c211036528ee51d827495530b2c19582cc954f12ac2b885628493284c1df824901b51fe614c87f8954b0f941a649c385ca0b1a49cc32b12720d344e1834a856b116c13082b504ed2a8e337842d05952a8623a829709352a5e07d810d0bc21752114c4290452043a548c2210489294e1988a5282e70a7c005827e82e305c412781729513061c19484dc8b8b095c12c832f06110e862e28096873b0e84227839c950f10f408c4a7d87820ee41404a6b889a11541874a6788ee126a532c47908d1298e4478a61931e0bfc4c34a5988121612529c18b00ee027a527c42f0ab21662413c4b5047608c44134675847619d20f6c42b03d928e60fa85628217104c0854a37851a09824eec01113b90076044801c946b0ce42754a2d80220a0a513c04502450be6195830e85eb0be422a82f48b7716ec3104675887216722f8c47b0be1122e33a848a944b0f8c1a64a0b829219da0f6c3bb08b1055e0f6815693ef08d44fac43702312786117811880ff278419784eb06120c340cc843b00fd2786197818d09d519d62ff867493bb11ec13f49cf88c61354268833509d50a9e1b3826f04da0d241a582a7085611624e1c3b9136f10cc0fe49b587c60b2a4d7c22f086203b408a49ab807e12c416545298a521ffa4aac3bd0a8d0e6e1dc839a8a5710d411b852b0b31254e251814e8cdf0b8c337494b8796036a4a4c3cb0a9124e6203840d06951f9602d8059032202821b1c363018a03040ec8a0086bb1f941ae467f8fca19fa0a5c7e502950f563f283d483df1f940f744598fca2992185c7e514c1094e3f2830a83af1f940eb41fd8fca11620fdc7e504a506e60fd824703f906de0dc824d036d139627584e5031a24de0b28154926712d4234476587ce03c239ec73d0ece039c3b248d5896607d40ab48b7814a03ea345c0fd0ccf02542da85da8a3f11b4333868b091629f428f46978d021a5a3f5c4b30fd521ee2d9865c90ab004409d484d806e040402d4673850e19ca413c04502b1202601d82e502450ade16782b6900b0044140439b868a0e6a401c10d0b72112a0a9c1e502a5200625784688ffb28dc13047fb837e04ea3fcc00b05011fde00580048feb12bc0b4803902a91fb6350865a8c37186c13147eb808207d40ac469b8d5627f201ec03d02290ade4fb82b68d2b1a043584677801204e2339c46f13b919be25681228cc307542a3423f8242))) (q (ReplayFast.packedGroup 6 0x31c37f8721013e02840118047002600943ba8793090e0c6413982910c5a18c44fd865f01f20ffc05b81e30f3110e608e86af0d6627ec2f485b701fa043c18e804700be1c8a189c219041e08543c8822304361d2c07181ff049e10ac217879b0f4a145c2c886af0d6627ec2f4810f021a017c03180cd018e1bfc3c78721013e074c02380b701f104ce20a8439085a10cc3d2879d0f36153428b858c822f142c2a240bd81c6039c3b1879d0862045a045c1ff0bc627ec07e80470b72178410c8215017a0d3c05c80b7049a093c04580da81b31044264820515360bea045c45707960f241df80a30f421e4c3cd80230b461dd455781cb0f2e0c4c529817f0f1901863c8822301c6046c12681ff049e0434087805f01b603644a5812708ae0e8c1e487a10f361e4c2d180cd0f1e018437f8023013e1dd402381cb090e03f42ec85dd0bbe16cc1228aaf0a6e05fc3cb85130a2e1e3433a87a480c3168c3c8822301c6046c0ff8061064e1e3432d89fb01fa022c30781cb02661dd23d3c31f0cb627ec07e804700921c8e04f86fe817302e439080bb0f3102e605e80b90e451dde08d831d00c6109c525476783c20f2c500451d8a3a163239ec11f076e16da211c423019a2a5a386c52512a1174619485d08e17031c06a470987260d32383c209045a07ea0ecc1d901811c0e3378aad04a61fc2380c4b507d228e233dc32d03f9174e12884ea8223292408845c7872207f21c3c8b502c220da100c20112f20b5c42b4385814e03ea0e3c419062e0fda0cac1811521033e1d1844f08ae047c1be80cf017202ec3ce87910f321e4c3cf841701ce0f0c2d2844b0cba1e842ef8a310b6618bc0e6848101fa2b2c02385c701aa0e1c14840cf8746115c1c281c70026033c3dc87ad0b4a028405180470d06108c20f876700ea1eda067c0130746115c08f8417019e19ec22580470bbe028c3de87a70e01033e0098457019e16943d587bb0f62039c1e1801b002e030c3bb870b0fc22b9c0ca41c78746047c2e98417038e112c2d282410f56039c2e541c78bbe28c43de80d7038e1e422e9c3a3089e047c3d4879d0f5e1ee40e385a50b96035c07080e30b9e28c439e85b5155e045c3db805f00ea1c242e8c187012d0e161d1811f0b46073438180d70ba2173434c865d082e1ebc3dc848115960e142e947038b4614c41be83a3089e115c00985c7008e1a0c33d8423083e1d9c3d687b700ea02822e3c11f0026028c38387030f5a0fe420b870d0b46196c4fd85c701721e4c00b86fe8b8f171c06380fb01c2045439e470d8f66005c38647ad8f5e005c38447038f5a1ec419487028f5b005c192870a8e0f1eb400b8706951f0d9c587428388f628b4141842d03f90c16216840506b60c140fe8253151d2ca62378b288cff10cc135832b0cfd185e1a4861706992cc61b28b0e9413096c5044371841207ea1b6c37106d92c961b88b2496330dc458c49b786e226da587c371161d118e1b88462962b0dc458a40e986e203a2178c37105e10c161b88304936b0dc44da416d86e205b21b5c37106d507b61b881ec854f0dc4153435d86e20d7233fc3710cfd052e1b8814a87ab0dc41ea41ef86e207ba22cc37108b10c2e1b8830a84a70dc41294a2386e2288a0ebc37103ad07f61b881fc83f70dc40fd436f80a60dba597c03f13fd29be2368a6e965b12ac5324b2b85c612b426749d985a627623f8c2e304d51f8e14b826c8ab7156c23446a388da1a8a0a7c4a9029d0dc63f180ad0fe10db61b6837103f91036206837896530a1c51e4a599652036a2c2c58114b20d842c24b29877e0f141a44b2784de0ab20cac19501452c961dc840f03f92856212859f030e2852591c26b06ed28fe12c8a3e87ef0acc1fb865b0ca60f4a34ac4dd0d2a163a233c25908ce095426884d508260cd41794b2180e6073a58fc19102dd2c761a083d095ab096c53941cf837e11e409c4199867a0662074c1cf01d126de56a89b68be70cbc2f94b1b887a04520ccc199013d2c3e5878348963308cc0c681fa962f144428683c703b6151a49cc4d3099e0864207858288c7118c49c49b7877226da58ac405077210ac0fe4b13941e126a587cb0f04d90ae616982b896230ce4267427988de09e2587c26f03da0d2a0bcc29b02f2125a586c2e504d5214e0af8852961710ec1884b038202015a3a6c4770e9916b609085ac945f16945174aed88f62c0a4b1c96315d926d625889b48cf3168433c4a0d84b628324b9c4a112e50a7623a829c939b14044e64ac786362b1a4ffc4ad13fd281e0218a06859b010c166455d889e0fb2105c20b03ed0a362b8855c803b0a340a1801c95e3096423b8af095c311dc0a48ae08fef095c3fb4b03802205cc14f8149160528462b88a10940f12c450342cd89620b32584c53b0a192c1e25684e8960b12944d14b038272294c01749cf8ae22a9c2af89cf0b4f092c2d34b01895223f257fc4a912bd2bf611e859c95ef15c457b8aa695f715c42884af988da24a2422c2d31089275649584a5122d21c60d488708d3b14c434e450f8a76143a259c1050fc90566259815892c713ec27f89d492c3258427b896295ef157457ac2310b392bce288850d12ab076c4aa4af1896211a2577c4b1119613fc4734997932e13bc4ca4aed934213dc4d142f185da0bc24d8c4a913620b4425f464b8bbe) (q (ReplayFast.packedGroup 6 0x1724048c5d10625023602381fd082a02340488763086210f421b879d0f4a1e6c112854d011e195c30580a703d102460fe84150446018c3cb830b144610b43cd87a50f3a167c2a6808f0cae194430685b90c2a1acc08683810b19023e1e883d306820ac4164879880ff1e443a581fd00de10542ea86ab0bc21944039807d0ec6088c031810d0f2e0c2c511842d0f361e943ce854d0b1a0e0c1e8407d882a10c421e879d0f4a089424340738baa19442f086ab0bbe1e443a5806f082a047406e879b00b61d8c218843d08761e743d287970b3e08942a6858d063a0f441bf844a804b085410c801f0dfe00a410d874b041e1e440ff824f048e113c1d183c707760f2422c87a10f361c840e6807300be009452380d7008e01242e787950b6a17443cf84c909da0a9417d4073806a03ec2ec85cd01a604643b1403581c202f2012c21504320f2439083c70f4207342d183bb0f36086c3a584590746113c08e820f0f2207fc127824700be00940478091006a009e01380fa806b17642ee89fb0b9a091432d80d30442107c3b1878d00fa1e5a012c3c90e4200543ba845901fe176c2da80950f3e124c51a401f8436086410a874b023a083c3c881ff049e091c0128721003e113c1d183c7077611643d0879b0b46073401a80130146028402380ff0bb217742ef85cd01a61d8c03980750f1a1e5c1108195083e09143cf844b02fe0c5c3ba8795092613241024035839a172c013c0e101c604543b1401f842a086401287210052086c3a5820f03fe093c0fe801f024a028c02f8013004e1dd40e4807f016e00d405c407f8f221d2c03785cb01f60eac2ea879b0bc20372037c0e301ce1d8c218879c806b086410a824f003e028c013877500260494003802903fa0094390820f04360934123803501360dec133821705321e542a487a10b460edc0728b2f01920c5c19087970f3e01bc03f40c98eea072402f84150e96047430a844b0bc228c406e80d50f360324063878f16421d8a072c33f082a086c10c82150e9604741078791049e15fc276854b07b61e7c3ce832101ce067204dc215039200a40fe8415043608643a5811d049e140c2bd850b06ca1e8417d85a3076e1e5404d847d0a721a642db832109d21e7a04dc2ad060e0e445164035839200a40fe84150432085412783770ede099c10b85030af6142c3ca84ed0f421e7c2d18483076e0c8439e8ab6803f00a40fe821504321b3c0128721008e00d4009801f004e026c3ba81c91452086410a81ff04361d2c3328799041e1e4412380bd01fa175435585e101ca044c3b140e5882a086410782150f22088c08680c70a6e1e6a01ac2150432093c050800d006a1b3c00240dd882a1e4421b842b0ec6039402dc223021d0096126802501b900a610d8219042a1d2c1078791049a07fc1278247089a114c2088579081e10243ca879d01ce04cc2ec85db0b9a16d4014805b004a031406f405b8e961e6439081dd0146028401a805a83bb004c01386190ee900a63a5879503ba1e443ce805d0dfe01241918029018620f42a684458b361e92014c0dd002600a404c81830ee9077605b80b901be077400980250eea1bfc024832303060262099c0fd01f6012405b80b90dfe009406f408b80e2086410a838b00461e5c10787910446086c3a580e3023a07fc2f185e913f61acc07e80fb026611143c9845903fa104420787950f32012404586fe88b30f041e480b8888b01c410c821504361d2c2dc838b0b46047412783b308960c7c19283130f2901c610c82150716008c3cb820f0f22088c10d874b01c61b3c12783f3088a0ffc20083f90f321e543ce842d162a07f43cd83c507821c843c980c7039a04342f285cd0e16004c00b86ff0146028402780708717086410782150f22088c10d874b01c6114422b838b08020fe43ca879d08b20cdc19a832b0f261bfc3cf87970902018c0878ab50bcd16462a9859a87170c5410c820f042a1e4410d874b01c6168c08e824d03fe0e2c2f185e113f6185407d83a9076e02dc21cc4390f350e2e18a84550f22088c07185a3023a043c1c589fb0cb60ecc1d487930f360c2c19d879700c61bfa1c5c7910446038c08681ff116d03e63c880e30b4604740ff8799075e196c22589fb0b7203ec05b80610171008e10c820f042a1e44111821b0e96038c2d1811d03fe093c011879b01f20e2c2ea89fb0d561784087805f00c61bfc05080130a6e1e641d786590cb61c8418c80250f2514de10c820f042a1e441118b15164a1e7421a87a5090f15342c740f9842a0864011879b04361d2c1ff80f907721e621c5c2150432008c3cd820f0f22086c3a580e3049a07fc07d80b70716049c05c438b842a0864011879b0b46093458a8b250f3a10d43d2838b076e10e609387208717086410782150f221534111821b0e96038c0ff824f0872163a189c79f01b3132427440238432083c10a87910446086c3a580e30b46047412681ff049e0ea401185e30bc216e44fd831301fa2abc30a80470f260c7418d83170dfe1e7c3ca80a301b2132420885ea8627093c0ff824d042a086410d874b041e1e4407182230046179432783a9048e0ffc1fc87990f3a03e422783c507821c843c980c704e60e2c28985170f4a154c2cc40f98432085410d874b07f21e741f9831303f9008e1d485a3023a043c086805f00c6) (ReplayFast.packedGroup 6 0xa410d874b041e1e440ff824700f61e842408075097215dc03b84210f360efc39080b9018623742c58ac30d2e136203bc4b9023a01da03dc3a3023a0ef41e5879b01721084013c44b0bbe009a039c219042a007c3c9806f0f3e0c94011802904361d2c123847d00e612e42bb857d0b3607f43d2807b08ee125a03dc3a3023a0ef43cd842100ef16dc34284d880e7086410a801f0f2601bc3cf8325004600a410d874b023a083c3c880730f4201dc3d2822500b607f41d18541077a15fc3cd854b08422a1202dc0230052086410a801f0f26086c3a5820f0f2207fc1278411081e10243ca87990f3a0eb402d4077848e166c2ce85790a7e07f2039c47d0432085400f879300de1e7c19280230052086c3a5811d041e1e440ff8247076601d43d280730b3616743ce85790aa2144c23980e703fa1a9c03e807705f6011c07e85d913f616cc32d8ac3082e1c841df879a80ef1e443ce80e7048e166c2a5859d076604740ff824f0f2a071c3cb807701f21e9c3b1807b13560a742c440778f3a105c20e879b0ec60e3c08c89ab061101d610c8215003e1e4c1d980230052086c3a5820f0f2207fc127807503fa1044204879500b61e7203ac219042a01fc3cc820f0f22089400f8793076601bc3cf8325004600a410d874b023a07fc127824708a6022c3cd83bf0e4202e4046842508521e5c3b180750f1e14643088ac3030e060434886ff0f1a27ec03b803501f502360e6811d0cba2a5434185cd030e011c06b86ff0026028a045c4210a2e16dc35986990b1a14d42a585030afd01fe10c8215003e1e4c037879f064a008c2078b2503fa1e6c1e284210a2e21ec390407d8432085400f879300de1e7c192802304361d2c10781ff049e091c592879b078a033c39040738812154c2cc8abb0afd01be0118219042a01bc3d2824f048e166c2bb84e880df086410a824f00de03643ca406f804601fc0fe806f0432085403987a1003e1e4c10d874b03fe0b3c03e8429084a10843b187970f362c941df87990e4202e4061825f00ea1e3c28c826911a501d64fb823500ea038437f80170cb101f610d8219042a1d2c08e80230052007c3c980730f420ecc18f86150d560b3c03f81fd041e1e4411289fd0a2e01f202dc31f023a039c2a681c708361e9c3cb844b00be177c2dc805b01fa1d8c02480750dfd01fe127857d09d101be030847304320854367824f00dd01f63cd8b25077e1e6413480b90186097c4684073849e13ac1278219042a1b3c246806f88d2130c27440638a8207f2014c21504321b3c12385a50b3e168c3cf87a50f4200a4030848d0a7e16642a8846880c3093c2754029848e00960fe85790b35008e10c8215003e1e4c10d874b041e1e440ff824f089a113c03780230f2a00a401285a50b3e1e7c3d2843d144610bc3cb879d01e60acc3f48b07058900a6227844d0432085412683ad07660e9c1da87990f421e6c390850b022e15241c98a01042e0dd2012c31f00de105408e87a70896017c2dc805b0ec610c421e843b0f3a1e943cb854d07ed008e10a8219041e1e4410d874b00de105400f8793023a07fc12780230dfe00943b1822300521ad4030806308960c941894063842a0864107879104361d2c037844f089a1e4c12785a50b3e168c3cf87a50f421324511842f086a13b43cb80f30f361234139827d0fcd018622784150432083c10a8791049a0eb41d983a70f321e843cd8117085610d4289879d0f4a15342c6402983fe093c2ef85b901fa016c023805f013d0096037811d086210f421d84370f3a1e943cb879b0a9a167c1128aaf0c16177c1c281e880470b3c10a8219041e1e4410d874b00de105400f8793023a09340ff83270046009407d80290e420ed405d80610ec610c421e843b086e1e743d287970f3615342cf822504e62abc32e85b70c2a182c31786b30ca207a40f58291051e16341e984fb095229ba030c44f082a1134111806100c61e5c51184330f4a1e6c2cf80c71005018608785e70bc216d430a8243012d00a60ff821b043208543a5820f0f2201bc00f8793004a03ec05b824d00460c9c20a811d049e01cc3b180610052179c04585b50f42174404b879f030613240c4877480e7113c20a8431087a10dc0e9879d0f4a1e6c3c7854d0b3e08941d384bd0a3900a6193844f082a113408e806300c21e5c2f08a2308661e943cd859f074e1852012c3270f221d2c2278415089a04742ea85df00e61aac03e876300c61e5c51184330f4a1e6c2cf83a70895008e2278013002e2804390401f8436086410a874b041e1e4412681ff0052007c37f802503fa01bc03f80fb01fa02dc02380490f2a008c00980df0172099c572857b05f5008e0ff82150432083c3c8821b0e960474014801f0dfe00940fe806f00fe03ec07e80490f2a023420a824f00461e9421e87630446043c2f385b50121008e0ff82150432083c3c8821b0e960474014801f0dfe00940fe806f00fe03ec07e80490f2a023420a859f011e10c421681ed0ec61e5c3cd822900460c742f385e10f4218542da83a5075617443cc87210f3e142c2478948811f07fc10a8219041e1e4410d874b023a00a400f86ff004a07f4037807f01f603f40248795011a011c20a879d0a9a026c1e883d3011e0ac43cd82f7059210dc2bd85770f3203cc1a9893a8137086410a824f0cae)))) (q (q (ReplayFast.packedGroup 6 0x11541078791049a07fc12380130042190c011863304ba0a3c2d582730f3a1e6c1a28b228047091c0ff82150432083c3c8821b0e96007c18a80170f3e0cf437f83350f2a0124200824d08ae0ce43c9801300420cbc3cb8455023a2b8c1bb850b0f42168c2258aaf08321e6c1a2879c8043177c2e480fd0126017c01a4017803e115c18a821b043208543a5811d041e1e4412685a500461e741fc8021066e0ccc19586ff0f261e5c20c80250f362abc1d382730bbe19743de862f016e004c147829104ba1204571850b0f41004e009801701be1c82012c219042a008c3ce801f00420cac3cb841906661e4c19b86ff04361d2c1fc85a5062a047401287a1076612042db86851511009610c820f042a1e4410d874b00461e7401287bd016e007c010832b0f2e106419b86ff07f2169422b831508aa047412681ff048e142c08b870d06f2144c3d2822514b2285450e80d10e41009610c821500461e7400f802106561e5c20c83330f26086c3a583f90b4a115c18a811d041e1e4412682470baa27ec355865b07661e8408b870d0a261a1c3d240218432083c10a879104361d2c011879d01ce0fe400f831503fe091c3ca8021082e106420e879b0f2e1d8c198832d0dfe1e4c024818701fa1a2c2ed805f0b6a284c04c80170e41008610c82150f2a083c3c8821b0e96008c3ce80e707f2169400f845708a20c5408e824d03fe091c01487a107161d8c01080250dfe012401e80fd14321e6a012c247042a0864107879104361d2c00f84510b4a008c3ce80250f4a039c08e833b06621e4c3cb83b3038e152c2cd403d8b4a047402480fd0d1627ec02f865b04920edc390402187f2047436780b70f7a27ec32d83b307520edc3c9879b0e420084509803d000900a610c82150f2a00943d2820f0f22086c3a580230f3a0fe42d2801f08ae0c5422a811d049a091c285870d0a921e6c01480b70f7a27ec32d83a70f260a841a683748053115c22a834d06f1009610c820f042a1e4410d874b00461e7407383f9003e115c22a824d044a153420d80250f42142c08b85130b1a1abc4fd86530f7a0f4405b833f06f1009620d8219041e08543c8854d044a086c3a583f90b4a007c18a811d049a07fc1238025016e163c35985b70e7a0ea421c402588361534112806f0b1a144c28c81bf0f1d008e2d2801f08ae115410d8219042a1d2c107879100461e84014854b0aea154c3d2822500b61e5420080250f360d141ba8379016e01c42128acd0f2d01c610c820f042a1e44112801f04361d2c0ff806f0b1a144c1cd406f88020c5408e86af0d6627ec2db8a5d07661bfc19d879280b70c5419b833306561bfc3c98797030e120421286948053086410a80230f42007c228831508aa091c014833706660cac37f87930f2e061c1d9848100b615fc25c82df09be0fac33e833f068a19343cd8273083e0e2428985170b321e9202dc219003e00a419b845108aa086c2bd805b07d60fc41b28a1b05e9016e10c821500461e8400f802906661e4c24083370dfe061c228831504361d2c08e820f0f221b3c0ff8247057e166c23487a5044a184c0e181cb0f1e04d43ba40298432085401187a1003e115c228845504361d2c367824d048e1e542008029068a0fac1f780430b361e9402d83b3076e1e4c39080210009016e15883450436086410a874b0f2a10042d2801f08ae114418a811d00b60e5c13883030f2e1094180405b8432083c10a8791044a086c3a587950802169400f8315023a144c02d82c30f2e109450e405b843208543678a648053086410a87a1003e1144123879b088a00961d485a5003e0c5410d8219042a1d2c08e820f0f22089428b84211439008e2d284d7003e115c228831508aa085410c821b0e96083c3c886cf049a07fc123850b022e15242898473004615fc01284d3095a166c1f583f10f4a0d1407082250f3610844fe87950802047435786b313f616dc07d83ab016e078c3904025898e11a2011c24d003e115c08b850b0a92086410a86cf0051007e10a821904361d2c10787910d9e0934127801f087e111c1ff840107f21e643ca879d00461e9411280250f420f0c28581170a92144c23e80d90f3e27f4358868109b212e456d80298aaa2932012c219041e085401187a504361d2c00f83f90f3a0ffc3cc8b1508021e5421f83f3049e01c43b1843103fa0f041e28721062607343c9879b0a2e1e441128acb0d361a3a011c219042a086c3a5801f07f21e74123842f0b21007e10c8215048e008c02d87a5004a086410a805b0f4a007c3c9806f0f3e0c94011821b0e96083c0ff824f048e00a41de83cb0f361c842c880ce8053086410a80750f320e8c02d87a500e6007c3c9806f0f3e0c94011802904361d2c08e82470f42120403e844b0c2a177c328807b0f36166c10d8219042a1d2c10787910a96154c3ce80e7163901ee10d8219042a1d2c107879103fe091c1df87210172030c3de807b0aa61e7203ec219042a016c3d280230436083c123859b0b3a154c3ce8417083210743cd87970ec60e3c1848311022a00fc07a407b8b3223742898ac30d22231c4fd81e701f501de2c8879c80eb086410a805b0f4a008c123859100f9016e10c821500de1e7c011801f0f26016c0fe807507861e84240807e80eb008c02d81fd074601cc10c8215003e1e4c037879f064a) (q (ReplayFast.packedGroup 6 0x95409480010062043a07aca11095615c4268833501e904a61e382ac806300bc018819907960bc2087c01704b609540018259142212ac2b884d1066a143457d81db0ece1a4c094840705e60fb4109810f036504a600b8003142212ac2b884d1066a143457d81db154e08240d980c108ce040409940f9802e119450884ab0ae2134419a850d15f6076c094844f01f214bc2a34129802e000423284ab0ae2134428684910275049e0738aa70b2e0dc2092cacf036503e622780f8824712ac508857109a20cd4286842f03fa150429e85a709d5018620f83190b42008200bca11095615c426883350a1a2bec0ed80170246101c03081fd085e157c10481b280c32844255857109a20cd4286854100c22bec2b8850d002e076c0d9412383b6039c553823104122b140fd401795f606c4255857109a214340ed812502462b3c5328016824b2bec0d88a11095615c426883350a1a049420381fd0a820f2c1de853d069211a4093855f02520fb4160813389d6092c27281f6825303ac06041278956293c4e74125895615c428680e7154e08c42ce852308d1048e50884ab0ae2134419a850d15f6076c227812301ce165c07c84e303f5048e2268a11095615c426883350a1a0f8421783df0abe0bcc234848d09d6092c0c687f503ed0476255857108a204741f0842f0abe033c1048a051002059400184d109c6139208ec44f01ce2a9c2c980cf0cc2138c0a2849a81cb039408cc3dd03f9045e0ec8348822b12c41f182c482270b8c3f883c104dd0446008847b0271043e0808a1a821702ac05880ad11dd02ae48380ab126903de05a888080f311d414b849707861f8a002c25b008207d43f5800501ee01e4085410d82c629ea085c23913e903fe35f86790dad03f60008465045604f207cc5930ba6151a00fc31f07f6007a07ac19709d503ce1e581e10a8d03c654e899281d30b740fe404f8962202458689f3065a013a073c4ab051903961a6834b01bf0e4406ec35f03f9036e22e8a3c81b30a2415a827505760df41e6834704c501ae1f2806a81af10dc4f040d587ba1c22069c0b5103901260a4804881a312bc49b40cf841203a2036c29708ea0e5413e87e3060a0d32027c4b106d6099c1ef82ca809311dc33b800904aa0aa410b802f066e29cc036804f00910326277812a80e313bc03840c3951a2a4c14b80998866026205ec0f701e2083408540b982ba053a051c47b10a9028627d84f51395026e16989e4813309ac136832b06d9025e27d84f51259025605688f481270b44422409181e2278407a408f815a2452046c15d1405022e17f85ae810f13fc27a89d680ff093c12881b480fb0b5c0b187fc80f702d40dd407787ae141203ac3670ad501ce1b4856a80e311c4230406f850e29b4311827880d70d344db834a80bf08f458d405d832e07440fd405b958e019c11381108093062c04f403d83f206e41168154806b117c22e89e8805308fc1208243004f0e8406b402586d20d22011c2070add008608e84030fda15b200fc3ad04be191a00bc48f0251004e10c8215043609343a5801f08ae004c0108219042a007c01286ff06761e4c0098799066e1e5412f833d0f3e1694198824703fe0934107879104361d2c00b83ff08a20c5422a811d0046112c32e85df0c9203ec3de835501c2038c01a879d067e1d8c03583ed07de155409140238432085400f80250dfe0cc43cb8451048e008a012c013003e085410c821b0e96083c3c8824d03fe091c0128027088600a43c98333065a0ce43ca87970f3e012452e8425083e10640c385db0f4a1e6c3ce85b50aa61c3404a852b0f42017c3c781c3006a087c3314029848e07fc126821b042a08641078791003e004c01280270e96005c3cc83ff062a00a401a80fb0bb2176c2d986490c821a0401e879f030e016c3cb832b0f2a012412f82db06aa0d6416c84bb09e60f3c4f5847f09b9016e00f8451042a08641238425083e106421387a50f361e743b185530e1a27dc2cc87a10f1e144c0e18aca807b07fc10d8219042a1d2c009879907fe083c00f8025048e1e44014803501f6176c32085d90c9209340138017065e0cd43cb8795084a1064024825f0f4a1e7416d83590aa612e42818ada8053091c0ff824d0436085410c820f0f22007c0098025004e11443a5805f0052008c3cb402986560cbc3ca879f0092199c52e40278e96005c3cc83ff08a20c5408e80290f3e16940134029810e1d2c3cc83ff062a0ce419a87930f2a017412f80490d0609a43ef4025849a1d2c22b8021816e036c05c40178f32115c22083ad075e0ec41d287930f421c843cd833306760ce438687950dfe1e7c3d28225002e297405b8126802f17542ed86ab0d0227f4544851308fa151a009c01f0436086410a874b023a083c3c8824d03fe005c3cf8339067a0cd43c986ff0f2a004c22483b3074e0ed43d0879b0e42142c29481df03c61e3c3ba80b7043e060c0e086448027086c10c82150e96007c00b879f066a1e54200832f0f2e0cf437f8451062a04740ff8247002602dc52e85db0bbe16d4010844b0047109420c80770f49008610d8219042a1d2c00f80170f3e0cd43ca833d0dfe012419c8793062a168c12187a10132142c0ef80190ee9004e10d8219042a1d2c00f80170f3e0cd43ca8401067a1bfc024832f0f2e0ce43c98457062a) (ReplayFast.packedGroup 6 0x255458b84570746000c07a804700a20ba451282cd0212001c00a802303ae209c5074015821204fc0198015004e047c00d802d0042014c01f841f0632007c014871c807f1d6c01f87d68053047c20f801f0ec21f0c1ff80bb00ca00a2029c75f0fba00fe30c86a90ad9008638d875d0fb61f643ea83270b420082016c01b090a034c4144027827e00cc0298327004e1c7c39a87370e661cbc2d28021883e0082013c3270242009c39d8739005a1cc2013c019090a20a40598818802b042400a80530e4e1cb4394872b0e4a048402a400783220dbc04f81fb000e00fc11e8084802b047c084805b00be00543e687150f961f1c3e787bf0ee216942018026802b0ffc05d80150e321f443e987c90f821dcc2d08027844e031c3bb40158b4a005438887130dea0c6c11380670e2e047c20f80c7149500560c281c9002a1da4194802680b71bcc3ab87510eaa1d643a98055865200b620f802c8047017401186f70efe1dec3be877908060152011c06100b60c9c2d0802300421a9434084db0f0e107c3c040618df61be403086fc80bb1d0c3a086f10e8a1d1c3a4841f0632048400f405b8f0a1e243c1878b07fe015620f8a2e80a71bb437386eb0dd2018437740478ae200ac58b8afb0a1a03cc0ed85470956133c0238563057a014657d8017042215c428681db024a016c02a80c10365011e00185710a1a2bec0ed802b0a8e113c57a400395f615c428681db002e12ac267802b0a8e157c58b805100062bec2b8850d03b6005c25584cf005625542a38453089e157c0738b1700a2011c10881fb03e205ba028c0e70ae212ac2af8afb002e084428681db07d207bc092816b00b5011e174834907d900b61d2801e80570004596401f8b420ff4023400382ca0172000cafb002e08442b8850d03b612ac23282590006095c12a825b010200ac000802d00a2007c1be805300bb092c105405b88a6115c179405383b607ec067823101ce14bc2a384530ab9014625585630abe10bc1f68455080e133c018c19309d500b609483331621007e2b88afb0a1a076c00b808104b6096410884ab003e08bc0fd8193099e2c6c018401f8ae22bec2868017003e076c555401f800215c457d850d03b6005c001802b0102096c12b84650422140c0fb8a05049608c40b780e7003e042417680c100a214bc079401f816e096c12b801f077a0e62000c57115f614340ed8017042200040c981fb01fa00b2023c65b0d4215a200fc6cb0db21b8436e86d50dc6046c214801e805b2bec00b82110002064c2b8850d03b6000c015816f008e07ec10e848f09c2132c2a08b0904b6095c25584b90a06152c2b1855f105610bc2e28a6915fa018c55583f3081602dc07f802d0d961b6437086dd0db6046c213801f8b42007a016c0ff074e00b435c811b00b900b633c86d30da21b3410180e3084500062b88afb0a1a076c00b8003000200ae10884ab02ca07ec0f8855f01ea0562000c5710956133c28685411612095412c8465002e2bec0ed8083005a126c155800102da0bcc226840715ed00062b8850d0956133c12d825715f6076c00b854101061194016849b05560144040810908fa000410884b90a06092c0b7804700a60bc40158415024e165c21684310abe033c116894b00b602dc33c86df0dca1b8435b83a5019900b604080170ae212ac26781090a1a150423e825b0002095c2328afb03b612e4281849503ae063c507804705da014c1788051005a10540938597085a0474218894b0abe02dc11680ff00b619e436f86e50d6e0eb4066c3ff0b59016e35c86c70d761b0436286bd019a016a041c4ab099e1194041849b03ae283c17880fd0b2e157a041c25504ae0ccc157408184aa096457d8017042215c428681db09560204267808301d603d43f580f901da03bc584816d0a360bca07cc21101de075a07ac23b06b903b62b8850d15f6076c00b821109560204267808301d6095c12a8129000209643f580ef02da0bcc2098b1f01d903be001824b046208f40b7805501dd03ae12a8259095615c42af80e703e6101c0b682f2810715c4255850d15f6076c00b82110102133c000833705da0ccc041855f01ce07d40758a0f01db2aac060802f0ecd020e25584cf06660bb422b846503b6020c0eb835d0002119409c408383b6165411d85470fd62c4a040c4ab0ae2064c0f781fb0ac6157c2cb859507b2018c22b84e10a8d018e03184ea80bb1b0c36486c50d7e1b042d083fd0ad2107c18c87ec806312ac2b8855f01ce101c21880ed07d9005e01884ab0ae2005c2af89af01cd005e01880170002000c255857109a2143457d81db0b8a017c543805d03de0634041405d8ae2284425585730246158a018c5710a1a12ac268801700022bec0ed803100ba158c2af842f046e149a02ec20904562c6402e81ce80a30ef402880e70a4a29a2028c407085607f2018cafb0ae214340ed8a110956134400b805101ea00c2028c25704b20cd4255857101f201442af8081085a0c22040c00100060214040818b0e0d014619a825904aa101c179825b0002000c2e2842f0ab202041f6805101dd03e6000800301ce2a9c2e2820904620214040818b03f503d612d8257073a0ef41cc852501cd00c650884ab0ae2134419a850d01f200c4584854115ee101c0fe403181ea15c42868a110956134419a801704ae))) (q (ReplayFast.packedGroup 6 0x20e008847b15f204e2034c06909e213bc4d44069934a13dc4d3400388fa002c04880690006020c47940038562000c480408380d2020c04881210216001447b40698106024406880ef01da0ac400180a5021600140518069128a22cc49e80c900e6250a051c125130623040648073130101a6002812100d222e443e881b0b82035c086884e8107024406880ef01da0044158800302762414052810b02461d344be881f1192035c04e8082812300fc1c880d101de0ac40018475015a029c506810b0122229c45288a9024222aa048c0ef01da0044402807301460244087413b81de24fa092c00512ad048e002895c8207114c081412188f6048a022c04504d503f60a680fc81ff0b8c07f40e585c6039208bc037160502460488542821f11d40bc40df946a037a083c4a702a50416280813a81db11dc092407985c6043a011c4a30045002e00580790215025647a80ad128101e603c801104b628aa03cc11712bd002e085800b012a01e400540a3820607f2048c5450ffe051c05140798a2a0344008847b056201e401f80ad12560e441be880501a2004423d84a904b613fc0538091020a07f40bc890f125222b429881211452296c0cd8847079a05642834091900a03440768091020e2bb4081410789fe11ec45781a9024103b61c8880503fa0a6c076892710e2248a081c10306c504161eb836080172504005810a8033242c05288ce801703440a680190016266c05dc74d15c2069c015407995322a4c1c88a6b05f20c3c197810700f1006605d8019104102ee23d84a904b626844d180110176055405c885c818702e43384083829a0ac417a817110b61c1444640198032241c4cd80c301030294465401992fe11ac082885d00220064040808282b3057450f89d8820b096c0aa4091806e113408283d7012105560088a2882a30014085414f8952259a036c06d1311005e05380168297232c0528906810712a40414133816a04ca0a2ca81118a029448140fb8cd627ac312834304f500b60168996809b013441940f3815a21ca026c4a90ce211842e085f70c3e18f402640d7820200dc1f385090eca035c346404d82ba0b4c4ec8131009a099413083f50352069407d83ad0c960d5a002c0050a11039e279899e815f02bc44540718bfe01c2003caa7000e039a036c0a91185000e23a806d052e03cc1b2835b00f2000c19a8a5e82870b4c42e413d85a62b7209dc4f909e6269209cc4a10355007600e85bb146d04d61528b0c826702b44074065940e1fac46a80650e0104b61a7834a81d712c455f82e913be05a42ab84d481d30f8c1a6834b077212c417180eb01d104ae1b98000823f0a2408f412988de014a061c0110185049e1b98acf04de0a1415b4125829200ac14f81730be6126a08fca79023e09da091c01113610486252801103ca04840de81a10c0618144f685fb025e1ab40a94121894a004409d85f1027e05dc09789ef02a5047e313834f0c721802029c5ed00a504460718b0f06be0d6c0fe83930e1210bc088411d82be17dc2d88131033e294203ccaa114ae01e4314411b80161fe414c867f04fd03ce079814a81bb037452040f585a612fa05bc1e514e1014605b869d00a103761ca8391071a0d9407a80f303f9034e06980dc822f02b447e41159066057444141118a5a0754297410f895a1352084c3390fe1041e1b28a41061609a2072c4ad16562ab407284d281ff12b449c40e584322b2206fc7f109cd011651382530089000e1af80df0006039430b827c81bb0ee406e40fd81fa219c0ae894e81fb0584066884a81f30c2c58640f595e6102455e40f3852609b2074c0e906be045433d826a81d30b8407440ef88ea2822076c47509c216a2075c42b08660b12071c2eb01a70a8c13540698c7e01a201fc47b069200fc1a640d188f22b041ca803f0691033e02183e508c500f6083803c80bb140402e40c185ae0302066c16302be2142065c9710ace25ba063c0c5138e129c4b640c5893e128c4b840c193f22ac205cc15d0bee285a025c0ad123d00660ae82d3017217f42fc85bf0c3e27b40258261003204b202dc26d081a09aa01fc011007d013e254804f0ce219ac0de80cb0b86147c2f8828500b502ee27b84a50ce1014602885ef0ff502de23781430516122c3fd40b3814e20ea050c0431369027e5208abd01330df41e68688810f13ec2388668810b0a241a8408385a62a0c5594081827e05dc08840698c421302033c16310a5019610c84cd02e9018e12c8a4480c3004423d827f01320a0202fc295071a0a02009c0130b01017627984fd134d016e034827e80ab045c06240538352014201fc40514fa00fa028c143025d013e27786a2800b0f9c00240478076013a01fc011050500ce27d8086805b1404050402b88ee282a014c53b0a1a0854287402782f60342011c15f0bea17f4096813102a2254c0e2817f035206b41108608804312d4404401f89f604aa00dc0b51391005e05688ac802b0e1c0ae815f1075000e1ea834c800315c42558afb002e14340ed80030326006c0008a650029006e57d8017042215c428681db0006064c0fd8001003608c4073848d0ab5006e25585710abe165400a848d08d1005627584570a8d001e21a8af4800712ac001800108ee11a2001c5710956133c57d8017042214340ed84b90a06152c015854701e6) (q (ReplayFast.packedGroup 6 0x274a000c503151e0d942b580a70002027c235847108de096c46d88bd11ca006e400801a800312942508000804f004403d810b00260f9452d8016803714ec28680290b09004639f800300720bfc085807b0022009c27a80a7015a01140ac80170352243c49588130036035c42385f7006e0404098808f02b6015a022c4a904b614241be88ad151e1484235846909560192013c0ad124d004605688fd000601ec01c8027015a029c01d82ff04b600440aa89d5008a11e440080659246204c046890e808b204c4878071125100ee0a888fc804f000c01c807b015a029c01d88af151e23fc17f8911102a24bc14484a5011a026c4928027109100ee0a8897480730044009c0ad122d00460858003002601ec008803b007202b402281a907ca2afc0508065009618842fb813102be248a032c81710e22042022c3e5157e02844898871121900e61f28abf014200e40568815009618742fd892f016e249201dc011014200ec056804503520284032804b0c4217dc098815d108d019640b801b100d01160d488410036244a01dc011014202b401c803b009618742fd892f007a212201dc0ad102900e60568910802309c40568011007623f2008c039035202b4021801111f22034144804500b712b4035404b87ca04b456b4045907e01f447d4039815a004447f401580ca03ac00a401b894e00e200aca0705ce0fa4258815703ea161a009c10b003603b454781b7000609c402180a101b2024c01081a9002600540a984a7007202ca00ac8710211004e54781470352024c0b88a8f0142029c00a88bf0026159c3d14021951e02b405388ae80371d3c010814d0006042c099804304e202d402289cd01b2031c00d81a90252012c4e389c10072016c433404b90e2012a022c04304b212c41f48a07155a0b3c17280fd008a06a409885f513da16fc5328a7510d6219c2518086808b271443484a3028229942de8087139500863a7800304e2042c0218133017e036405a80ab0006042c09980bf04e2010c06c80b5024a06a44e68021018a032c094896b00b605c442880cd0112004c38787a300fe0272010c1a904e20084056884302c604c42fa85bf14ea0b3c02240bf940e0b9403280f700860fa45568a0705ca0b3c05a896d10a225bc0668a75035229fa058c97f131e023617f8289148501c62388070807b129c0464039811a05744f84027807212bc013816913be045c01e805681270f945528a7701f2270a047c25100fe02fa02dc0cf026a016c4f982a101621dba01dc4b500760392010c4b505ca0084299842d01dd008e30f80228007000c04789868007000c0478993011e2a72003cb2d000d023e049808e817b02f45548b0a829f11dc0a7400f895211e4007416190ae12b442d400f824602e41a7863f001e0d2a09fc13f14cd056605380ad02ab2a3c4564153814e238202fc4ef054e017a0a7c25b08d1051e05388ba801b042c00681048287050c4d040db851214242b5837d069e036a0a1c471130d04f60a7896482772bfc4c7413988e226ca092c0ad1239048e05c813c824311c4436407988de26e2018c07900622caa08dc46f1335030e25380c2820b2a7c082410f8ce6266a086c033009d042605388e6820b246c0568992820711c423789d0802b005445d8163107103d64e6899909e22652031c00900c5037612a80dc81db010400180ec81df0084551831081db12d4072c3e50caa2aa456c40dd808229ca06cc66f13fe0394084831081af18ac31f862101b101c6038887681a311dc50440bd8086281c1f480bc801b00341cf40cf80860b940808a550fca0cec13540c9850e2a2c2b0861a816300dc17784b28003238c473800111bd02ae05689188127000c03d408389422672016c105005901a64b4894d137e26f443889ba80c312a44d6400f879a0ae2001c003001e0e7c08540078a120f9c0034053814e2362027c04f137d004606789328007000c0298011147e02aa029c0ad0006004451f80b111dd013e25389688007013c0018916809f000c056898e807f223427d889c806712a42528976803b13ec27f88a2801700cc03440038006002c085801d0296034400e8073007e267c27789a0807f01cc03a800508f60044068801d133600fc1be8053120222244c1898112ae11b4027405381a200744cd89a104ae0044514800508f611b409c805315fe0432029c85b095628ca00ec0d1015a02c40538a33095624844568a8f003a23c4475808311d9007623d8af9146612ac5068b010022095c5148a8f00e6025c487809301e9002e029800b003a02aa02fc909014a233200ec14b00be0344030806914b60f3400e898309ee261200ec257002228a4582847b01ae13dc4a2889110be0b4c15c801d0c7e032441140d784ae00445148b0508f6224c4a3886105a60ae400e863f104a032605c87f700822582030c97f160a03444d0801108da095c514814301e9014e05380ad01a2000c08780d701da0374085847b0236034408780ef00be22c440588af08da014c452405f802211ec02f811b00c20d9c14981030191043e27d84ff126103b6076810a821b0b4c07ac66913c6276c3e2826081db02b407780ed121d03be15889d481db095c0088a29015a034457c801108f6118407a884681af02b400189208193171c1a4408389f6020a051c4a912b9024627d84f51141) (ReplayFast.packedGroup 6 0x680950022223c009801100160004019801901e6000c08584890012220c44a800f1065000e001800b0022004c0028033003203cc3b6801d002a11ac23b8006802b000c008889f0032004c0008011000a00cc00580f302161224004801d002a029c070833f009a220a00ac89710fe030c41740078192226a002c011111e004c008800b0002042c24480a1000a15ac1a780f3000e11e4575800910ea220c0918832800f000c00580110026042c079856b069e02840028aeb002a0344003889b01222b4200ac003002200040058013021603cc2b5834f0142001457584890012005423b889b050e2b4413184fb007e188408e8884802b2bac44a8883024620c400f883480270044057874f00230094001800100160044009801b02160054011848909720024138802914c600b423b814915c200ac119801702fa063424c849b050a0aac010814f1572050c013402d8052122412d84b90012046c087896308f220042348027050e262c42c800f12b5009e13b8a790c560d3c1a4834b06fa0f34344816101722562012c013001625fa011c4ab000a034400385090ad60df41a7802304b626044bd895712f211bc254808b09de29944c140239652266a00dc0f1002701ec08580ad0022004c27f892b04b6001c59680968027000c019810b000201ec24480110016004c17f801b004611dc0a48ae1005603441198017021a05f40c6849914ce0a14155809b00422ae4090808a8047006c00180130216000403d80ad002e0bfc58086731241006e00980330006042c000807b0016002400d847702922b840158233002e05f40c6849914ce0aac0108ab90175006e08580170036221c04540138066004a010c3c70a520d3456f80770231006e030813c802300444ce81050002006c244810a8037000c008800b0032006c1388a6312be057c186817105ea08043da401b8032002c0088105000600040318271113225fc00d8021134613c40858907133e010c1f280e5014a296c577402180c621745128af106fa01bc4cd401b8012257c42e82d713ba266c0a48ae1005605dc119817d0182062c142802e8033000400c810480230414001800b000200cc00880ad1245004600c801104e20c34056810b09120bd40b8891705fe0b4403387b48023004400c8271061a042c24482f502e226b4033886305fe0b543da40198216005e0208ad4802302b4486400b8016006c447400b8036000400180210216002c0718011054e2cc4587835f06b607f41ee870900310046008801704aa008c22e845f04e2298c013401784aa008c01280168047008c596802c8017042c010801b0002000c138801514c600c44c78b3101ba095401a800b096e299201acb0f151e2cc4284837d006a0b3c06983930033017c00c4031802a117422f80311326263c0548127119500c607389928043006c08580010042004400180dd0092046c09d81af131d0086085801b00020124001803300420374018811b0116263a010c021131d00ce0008015021500c601884a1014500c64f3898c80532c144c7402185fe012408d808301f6264a00dc01b00f6008427a8b3102cd0086014800300360004024876b00f6008424480dd16622ba433489ed015a21e40d4811502610086437801b800600a403d80010042038c00d84fb09ea0a9c0858b31161e0d7c1ad80a703fa0354474401b8036012408580a7006206bc598846b0222040a018c4a9006601d445e4021800600a403d8001006213d459880208063006c4b98049015a06bc23789208053000c03d8001009209c401c80e3006200a427a82a71662014a014c00300020124138807b0072038c01880790052042c24480a7006e013c33685fb12d226fc01e8864806303a459887f102260b8c0188b27081e160c07f824f01bd00e6000807b005200240858a3f1662029c034803780ea235a014c001003703740854015801228fa008c0430e050006000888f000600a417f8011003600040858821002a096c4bf828900722c144f2809b059e047c235846f10ba266c01b890708d202944658101109a01543f2805902b613141a7833b027e175a01cc00501b6034457f810e8053042c00a80110002263c021805a8023000c000801b0022020c410899d056202c2008c01b0002000c0858011002a2084138802914c20f9452d814a802f262427e89908023006c000810b00060044078882104e2005c01482fd14c219544bf899f133a268c02183e5096a012c2b382c712be1874167815f144100a64c7897f07ca0a241a5834d069e0df451d402380ba03d200bc9a3093e2672008c0170a9603844108011132625fc4cf899d0fe61fbc4af80230109009e0938144804b09c4095806d0086011c1f482cd096202f200dc001002a241c5478080802f02844c74015800203c2008c015131d0006000873e800f096c00340018022042c001807b004e000417f80ad014e005c235845d115a01cc52d8369079a2b4c31a863b0c7e27b4303869f0b6224ac25481e5020e153c0bb85650a22068c0d08137025d005e2548017004a026452d4001815a00ec05380ad00020bfc014845b115a009452d836906fa0f3415d86370c4a09d400d82891025006e235825b110e04e400d8966805322b40128a5b06d20df41e68689093a12940a7882d00a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16574 : (runProg 6 (evenMask 217) (s16574,get4 s16574 0) p16574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h55 h66 h75 h82 h83 h89 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s16574 := ⟨⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6639 u55 55) u119 119),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1520 32),(R u48 Z2363 48),Z3536⟩,⟨⟨Z348,Z7111,Z348,Z348⟩,Z1815,Z2645,Z3829⟩,⟨⟨Z702,(R (R Z7343 u75 75) u89 89),Z702,Z702⟩,(R Z1998 u55 55),(R u49 Z2913 49),Z4802⟩,⟨⟨(R u32 Z1210 32),(R Z7694 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2199,Z3206,Z5393⟩⟩,⟨⟨⟨Z176,(R (R (R Z6835 u55 55) u89 89) u119 119),Z176,Z176⟩,(R u32 Z1574 32),(R u48 Z2407 48),Z3641⟩,⟨⟨Z404,Z7170,Z404,Z404⟩,Z1856,(R u49 Z2687 49),Z3874⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z7384 u55 55) u75 75) u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2044 48),Z3025,Z4953⟩,⟨⟨(R Z1276 u17 17),(R (R (R Z7728 u55 55) u89 89) u119 119),(R Z1276 u17 17),(R Z1276 u17 17)⟩,(R Z2241 u75 75),(R u48 (R u32 Z3280 32) 48),Z5440⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6922 u75 75),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1638 32),(R u48 Z2457 48),Z3675⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z7238 u89 89),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,Z1906,(R Z2759 u50 50),Z4160⟩,⟨⟨Z1002,(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119),Z1002,Z1002⟩,Z2084,Z3092,Z5078⟩,⟨⟨(R u32 Z1418 32),Z7818,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2279 112),Z3380,Z5547⟩⟩,⟨⟨⟨Z308,(R Z6991 u89 89),Z308,Z308⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z3761⟩,⟨⟨Z618,Z7286,Z618,Z618⟩,Z1955,Z2878,Z4688⟩,⟨⟨Z1105,(R Z7641 u89 89),Z1105,Z1105⟩,Z2168,(R Z3154 u121 121),Z5188⟩,⟨(R u96 Z1458 96),Z2337,Z3460,Z6175⟩⟩⟩,⟨⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R (R Z6744 u55 55) u119 119),(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,(R u96 Z1546 96),(R u112 Z2377 112),Z3589⟩,⟨⟨Z354,(R Z7118 u89 89),Z354,Z354⟩,Z1822,(R Z2649 u50 50),Z3847⟩,⟨⟨Z721,(R (R Z7350 u75 75) u89 89),Z721,Z721⟩,(R Z2024 u119 119),(R Z2970 u50 50),Z4808⟩,⟨⟨(R u96 Z1229 96),(R Z7705 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2210,Z3211,Z5406⟩⟩,⟨⟨⟨Z187,Z6863,Z187,Z187⟩,(R u32 Z1582 32),(R u48 Z2411 48),Z3649⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R Z7178 u75 75),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,Z1860,(R u49 Z2700 49),Z3879⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z7393 u55 55) u75 75) u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2050 48),Z3035,Z5015⟩,⟨⟨Z1316,(R Z7732 u89 89),Z1316,Z1316⟩,(R u48 Z2248 48),(R u112 (R u96 Z3306 96) 112),Z5459⟩⟩,⟨⟨⟨Z262,(R Z6929 u75 75),Z262,Z262⟩,(R u96 Z1644 96),(R u48 Z2466 48),Z3710⟩,⟨⟨Z522,(R Z7243 u89 89),Z522,Z522⟩,Z1920,Z2774,Z4184⟩,⟨⟨(R u83 Z1025 83),(R (R (R Z7527 u55 55) u82 82) u119 119),(R u83 Z1025 83),(R u83 Z1025 83)⟩,(R (R Z2133 u73 73) u121 121),Z3104,Z5086⟩,⟨⟨(R u32 Z1430 32),(R (R Z7827 u55 55) u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2286 112),Z3399,Z5764⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z7019,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R Z1759 u114 114),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z3765⟩,⟨⟨Z634,Z7290,Z634,Z634⟩,Z1960,(R Z2890 u119 119),Z4741⟩,⟨⟨Z1131,(R (R Z7663 u55 55) u119 119),Z1131,Z1131⟩,Z2172,Z3179,Z5225⟩,⟨Z1489,Z2341,Z3465,Z6319⟩⟩⟩,⟨⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R Z6774 u75 75),(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,(R u96 Z1556 96),(R u112 Z2388 112),Z3616⟩,⟨⟨Z366,(R Z7126 u89 89),Z366,Z366⟩,Z1843,Z2672,Z3859⟩,⟨⟨Z749,(R Z7359 u75 75),Z749,Z749⟩,(R Z2028 u119 119),(R (R Z2997 u114 114) u121 121),Z4816⟩,⟨⟨(R u96 Z1241 96),(R Z7711 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2226,(R Z3236 u55 55),Z5432⟩⟩,⟨⟨⟨(R Z191 u66 66),Z6896,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u96 Z1602 96),(R u112 Z2431 112),Z3656⟩,⟨⟨(R u9 (R u1 Z423 1) 9),(R Z7186 u75 75),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,Z1871,(R u113 Z2724 113),Z3884⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7397 u75 75),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u112 Z2065 112),Z3052,Z5032⟩,⟨⟨Z1352,(R (R Z7755 u55 55) u119 119),Z1352,Z1352⟩,(R u48 Z2255 48),Z3328,Z5469⟩⟩,⟨⟨⟨Z288,Z6975,Z288,Z288⟩,(R u96 Z1652 96),(R u112 Z2474 112),Z3733⟩,⟨⟨Z581,(R (R Z7253 u55 55) u119 119),Z581,Z581⟩,Z1930,(R Z2782 u114 114),Z4508⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R (R Z7548 u55 55) u82 82) u119 119),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,Z2144,Z3133,Z5149⟩,⟨⟨(R u96 Z1444 96),(R (R Z7838 u55 55) u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2318,Z3437,Z5775⟩⟩,⟨⟨⟨Z333,(R (R Z7057 u75 75) u89 89),Z333,Z333⟩,Z1765,(R u49 Z2589 49),Z3774⟩,⟨⟨(R Z666 u73 73),(R Z7305 u75 75),(R Z666 u73 73),(R Z666 u73 73)⟩,Z1970,(R u49 Z2898 49),Z4752⟩,⟨⟨(R Z1144 u82 82),Z7672,(R Z1144 u82 82),(R Z1144 u82 82)⟩,Z2180,Z3189,Z5270⟩,⟨Z1507,Z2345,Z3491,(R (R (R Z6518 u55 55) u89 89) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z160,Z6787,Z160,Z160⟩,(R u96 Z1560 96),(R u48 Z2403 48),Z3620⟩,⟨⟨Z379,(R (R Z7154 u55 55) u119 119),Z379,Z379⟩,Z1848,(R Z2676 u114 114),Z3863⟩,⟨⟨(R Z775 u75 75),(R Z7378 u75 75),(R Z775 u75 75),(R Z775 u75 75)⟩,(R u48 Z2035 48),Z3006,Z4864⟩,⟨⟨(R u96 Z1247 96),(R Z7717 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R Z2237 u75 75),Z3260,Z5436⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6905,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u96 Z1606 96),(R u112 Z2435 112),Z3665⟩,⟨⟨Z471,(R Z7227 u89 89),Z471,Z471⟩,(R (R Z1896 u5 5) u33 33),Z2734,Z4124⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R (R Z7457 u55 55) u119 119),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,(R u112 Z2073 112),Z3078,Z5043⟩,⟨⟨(R (R Z1358 u82 82) u89 89),(R (R Z7804 u55 55) u119 119),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R u112 Z2269 112),Z3339,Z5499⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z6986 u89 89),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u113 (R u65 Z1704 65) 113),(R u112 Z2487 112),Z3756⟩,⟨⟨(R Z612 u75 75),Z7269,(R Z612 u75 75),(R Z612 u75 75)⟩,Z1946,(R Z2861 u55 55),Z4600⟩,⟨⟨(R Z1094 u81 81),(R Z7635 u89 89),(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z2162,Z3147,Z5155⟩,⟨(R u96 Z1451 96),Z2331,Z3454,Z5839⟩⟩,⟨⟨⟨Z343,(R Z7065 u75 75),Z343,Z343⟩,(R (R Z1789 u3 3) u33 33),(R u113 (R u83 Z2616 83) 113),Z3813⟩,⟨⟨Z692,(R Z7333 u75 75),Z692,Z692⟩,Z1975,(R u49 Z2907 49),Z4791⟩,⟨⟨(R (R Z1173 u19 19) u55 55),(R Z7689 u89 89),(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,Z2185,Z3194,Z5374⟩,⟨(R Z1515 u89 89),(R u48 Z2352 48),Z3517,(R (R Z6556 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6658 u55 55) u119 119),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u32 Z1522 32),(R u48 Z2364 48),Z3553⟩,⟨⟨Z349,(R (R Z7114 u55 55) u119 119),Z349,Z349⟩,Z1817,Z2646,Z3830⟩,⟨⟨Z704,(R (R Z7346 u75 75) u89 89),Z704,Z704⟩,Z2004,Z2946,Z4803⟩,⟨⟨(R u32 Z1218 32),(R Z7695 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2205,Z3207,Z5395⟩⟩,⟨⟨⟨Z184,(R Z6837 u89 89),Z184,Z184⟩,(R u32 Z1575 32),(R u48 Z2408 48),Z3642⟩,⟨⟨Z405,Z7172,Z405,Z405⟩,Z1857,(R u49 Z2688 49),Z3875⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z7388 u55 55) u75 75) u119 119),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2045 48),Z3030,Z4959⟩,⟨⟨Z1307,(R (R (R Z7729 u55 55) u89 89) u119 119),Z1307,Z1307⟩,Z2242,(R u48 (R u32 Z3283 32) 48),Z5441⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6925 u75 75),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1640 32),(R u48 Z2459 48),Z3679⟩,⟨⟨(R Z508 u73 73),(R Z7240 u89 89),(R Z508 u73 73),(R Z508 u73 73)⟩,Z1911,Z2762,Z4164⟩,⟨⟨Z1005,(R (R Z7519 u82 82) u89 89),Z1005,Z1005⟩,(R u9 Z2096 9),Z3099,Z5080⟩,⟨⟨(R u32 Z1420 32),(R (R Z7819 u55 55) u119 119),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2280 112),Z3390,Z5582⟩⟩,⟨⟨⟨Z309,(R (R Z6997 u55 55) u119 119),Z309,Z309⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u113 Z2511 113),Z3762⟩,⟨⟨Z621,(R (R Z7287 u55 55) u119 119),Z621,Z621⟩,Z1956,Z2879,Z4692⟩,⟨⟨Z1114,(R Z7642 u89 89),Z1114,Z1114⟩,Z2169,(R Z3156 u121 121),Z5209⟩,⟨Z1466,Z2338,Z3462,(R (R (R Z6278 u55 55) u75 75) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z6748 u75 75),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1547 96),(R u112 Z2378 112),Z3596⟩,⟨⟨Z356,(R Z7121 u89 89),Z356,Z356⟩,Z1828,(R Z2652 u50 50),Z3852⟩,⟨⟨Z723,(R (R Z7351 u75 75) u89 89),Z723,Z723⟩,Z2025,Z2984,Z4809⟩,⟨⟨(R u96 Z1235 96),(R Z7706 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2214,Z3223,Z5413⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z6865 u55 55) u119 119),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u96 Z1599 96),(R u112 Z2428 112),Z3651⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R Z7183 u75 75),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,Z1863,(R u113 Z2712 113),Z3880⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R (R Z7394 u55 55) u75 75) u119 119),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R u112 Z2058 112),Z3044,Z5017⟩,⟨⟨Z1317,(R (R Z7737 u55 55) u119 119),Z1317,Z1317⟩,(R u48 Z2249 48),(R u112 (R u96 Z3309 96) 112),Z5460⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z6952 u82 82),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u96 Z1645 96),(R u48 Z2471 48),Z3715⟩,⟨⟨(R u9 Z524 9),(R (R (R Z7244 u55 55) u89 89) u119 119),(R u9 Z524 9),(R u9 Z524 9)⟩,Z1922,Z2776,Z4232⟩,⟨⟨(R Z1041 u82 82),(R (R (R Z7535 u55 55) u82 82) u119 119),(R Z1041 u82 82),(R Z1041 u82 82)⟩,(R (R Z2134 u73 73) u121 121),Z3105,Z5089⟩,⟨⟨(R u32 Z1431 32),Z7830,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2287 112),Z3433,Z5768⟩⟩,⟨⟨⟨Z328,Z7020,Z328,Z328⟩,(R (R Z1761 u66 66) u114 114),Z2575,Z3767⟩,⟨⟨Z654,(R Z7297 u75 75),Z654,Z654⟩,Z1962,(R Z2891 u119 119),Z4743⟩,⟨⟨Z1137,Z7667,Z1137,Z1137⟩,Z2176,Z3181,Z5236⟩,⟨Z1490,Z2342,Z3467,(R (R (R Z6386 u55 55) u82 82) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z6775 u55 55) u75 75) u119 119),Z141,Z141⟩,(R u96 Z1557 96),(R u112 Z2389 112),Z3617⟩,⟨⟨Z375,(R Z7127 u89 89),Z375,Z375⟩,Z1845,Z2673,Z3860⟩,⟨⟨(R Z771 u75 75),(R Z7361 u75 75),(R Z771 u75 75),(R Z771 u75 75)⟩,(R Z2029 u119 119),Z2999,Z4860⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z7714 u55 55) u89 89) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2227,Z3249,Z5433⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z6897 u55 55) u119 119),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u96 Z1603 96),(R u112 Z2432 112),Z3660⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R (R Z7204 u82 82) u89 89),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,Z1873,(R u113 Z2725 113),Z3885⟩,⟨⟨(R u83 Z967 83),(R (R (R Z7407 u55 55) u82 82) u119 119),(R u83 Z967 83),(R u83 Z967 83)⟩,(R u112 Z2067 112),Z3054,Z5036⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R (R Z7764 u55 55) u119 119),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R u48 Z2259 48),Z3333,Z5470⟩⟩,⟨⟨⟨Z289,(R (R Z6978 u55 55) u119 119),Z289,Z289⟩,(R u96 Z1658 96),(R u112 Z2477 112),Z3735⟩,⟨⟨Z588,Z7255,Z588,Z588⟩,Z1931,(R Z2783 u114 114),Z4548⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R (R Z7553 u55 55) u82 82) u119 119),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,Z2146,Z3134,Z5150⟩,⟨⟨(R u96 Z1445 96),(R (R Z7839 u55 55) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2319,Z3439,Z5784⟩⟩,⟨⟨⟨Z334,(R Z7058 u75 75),Z334,Z334⟩,Z1770,(R u113 Z2603 113),Z3794⟩,⟨⟨(R Z667 u73 73),(R (R (R Z7309 u75 75) u82 82) u89 89),(R Z667 u73 73),(R Z667 u73 73)⟩,Z1972,(R u49 Z2901 49),Z4758⟩,⟨⟨(R Z1146 u82 82),(R (R Z7678 u55 55) u119 119),(R Z1146 u82 82),(R Z1146 u82 82)⟩,Z2182,Z3190,Z5273⟩,⟨Z1508,Z2348,Z3493,(R (R (R Z6519 u55 55) u89 89) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6818 u89 89),Z161,Z161⟩,(R u96 Z1561 96),(R u48 Z2404 48),Z3632⟩,⟨⟨Z380,(R (R Z7159 u55 55) u119 119),Z380,Z380⟩,Z1850,(R Z2677 u114 114),Z3866⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z7379 u55 55) u75 75) u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2038 48),Z3007,Z4885⟩,⟨⟨(R u9 Z1257 9),(R (R (R Z7719 u55 55) u89 89) u119 119),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R Z2238 u75 75),(R Z3261 u119 119),Z5437⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6912,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1607 96),(R u112 Z2436 112),Z3666⟩,⟨⟨Z472,Z7233,Z472,Z472⟩,(R (R Z1897 u5 5) u33 33),Z2737,Z4136⟩,⟨⟨(R u83 (R Z986 u81 81) 83),Z7487,(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,(R u112 Z2074 112),Z3080,Z5052⟩,⟨⟨(R Z1359 u82 82),(R (R Z7808 u55 55) u119 119),(R Z1359 u82 82),(R Z1359 u82 82)⟩,(R u112 Z2273 112),Z3359,Z5503⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z6987 u89 89),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u113 (R u65 Z1705 65) 113),(R u49 Z2495 49),Z3758⟩,⟨⟨(R Z614 u75 75),(R (R Z7279 u55 55) u119 119),(R Z614 u75 75),(R Z614 u75 75)⟩,Z1950,(R Z2864 u55 55),Z4628⟩,⟨⟨Z1095,(R Z7637 u89 89),Z1095,Z1095⟩,Z2164,Z3151,Z5168⟩,⟨(R u96 Z1452 96),Z2333,Z3455,Z5848⟩⟩,⟨⟨⟨Z344,(R (R (R Z7091 u55 55) u82 82) u119 119),Z344,Z344⟩,(R (R Z1791 u3 3) u33 33),(R u113 (R u83 Z2617 83) 113),Z3823⟩,⟨⟨Z694,(R Z7338 u75 75),Z694,Z694⟩,Z1976,(R u49 Z2908 49),Z4793⟩,⟨⟨(R u83 Z1175 83),(R Z7691 u89 89),(R u83 Z1175 83),(R u83 Z1175 83)⟩,Z2188,Z3202,Z5376⟩,⟨(R Z1517 u89 89),(R u48 Z2359 48),Z3521,(R (R Z6586 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R Z6660 u55 55) u119 119),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,(R u32 Z1532 32),(R u112 Z2375 112),Z3557⟩,⟨⟨Z352,Z7116,Z352,Z352⟩,Z1818,Z2647,Z3831⟩,⟨⟨Z706,(R (R Z7348 u75 75) u89 89),Z706,Z706⟩,Z2010,Z2965,Z4804⟩,⟨⟨(R u32 Z1219 32),(R Z7696 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2206,Z3208,Z5401⟩⟩,⟨⟨⟨Z185,(R Z6838 u89 89),Z185,Z185⟩,(R u32 Z1576 32),(R u48 Z2409 48),Z3644⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R (R Z7174 u75 75) u82 82),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,Z1858,(R u49 Z2698 49),Z3877⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7389 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2047 48),Z3031,Z5013⟩,⟨⟨Z1312,(R Z7730 u89 89),Z1312,Z1312⟩,(R u48 Z2243 48),(R u48 (R u32 Z3284 32) 48),Z5442⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6927 u75 75),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1642 32),(R u48 Z2461 48),Z3684⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z7241 u89 89),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1918,Z2764,Z4168⟩,⟨⟨(R u83 Z1022 83),(R (R Z7520 u82 82) u89 89),(R u83 Z1022 83),(R u83 Z1022 83)⟩,Z2110,Z3101,Z5081⟩,⟨⟨(R u32 Z1424 32),Z7824,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2281 112),Z3394,Z5603⟩⟩,⟨⟨⟨Z310,(R (R Z7012 u55 55) u119 119),Z310,Z310⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u113 Z2513 113),Z3763⟩,⟨⟨Z622,(R (R Z7288 u55 55) u119 119),Z622,Z622⟩,Z1957,(R Z2887 u119 119),Z4716⟩,⟨⟨Z1125,Z7644,Z1125,Z1125⟩,Z2170,Z3158,Z5211⟩,⟨Z1484,Z2339,Z3463,(R (R (R Z6280 u55 55) u75 75) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R Z6767 u75 75),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,(R u96 Z1548 96),(R u112 Z2385 112),Z3613⟩,⟨⟨Z357,(R Z7123 u89 89),Z357,Z357⟩,Z1834,Z2659,Z3854⟩,⟨⟨Z747,(R Z7357 u75 75),Z747,Z747⟩,(R Z2026 u119 119),(R (R Z2993 u114 114) u121 121),Z4810⟩,⟨⟨(R u96 Z1236 96),(R Z7707 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2217,Z3234,Z5418⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z6880 u55 55) u119 119),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u96 Z1600 96),(R u112 Z2429 112),Z3653⟩,⟨⟨(R u9 (R u1 Z420 1) 9),(R (R (R Z7184 u55 55) u75 75) u119 119),(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,Z1865,(R u113 Z2713 113),Z3881⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7395 u75 75),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u112 Z2061 112),(R Z3046 u121 121),Z5019⟩,⟨⟨Z1325,(R (R Z7744 u55 55) u119 119),Z1325,Z1325⟩,(R u48 Z2253 48),(R u112 (R u96 Z3310 96) 112),Z5467⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R (R Z6955 u55 55) u82 82) u119 119),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u96 Z1648 96),(R u112 Z2472 112),Z3716⟩,⟨⟨Z531,(R Z7245 u89 89),Z531,Z531⟩,Z1923,Z2780,Z4248⟩,⟨⟨Z1042,(R (R (R Z7542 u55 55) u82 82) u119 119),Z1042,Z1042⟩,(R (R Z2135 u73 73) u121 121),Z3121,Z5116⟩,⟨⟨(R u32 Z1432 32),Z7831,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2295,Z3434,Z5770⟩⟩,⟨⟨⟨Z329,(R (R Z7032 u55 55) u119 119),Z329,Z329⟩,(R (R Z1762 u66 66) u114 114),(R u49 Z2577 49),Z3769⟩,⟨⟨Z660,(R Z7302 u75 75),Z660,Z660⟩,Z1966,Z2892,Z4745⟩,⟨⟨Z1141,Z7668,Z1141,Z1141⟩,Z2177,Z3182,Z5242⟩,⟨Z1501,Z2343,Z3488,(R (R (R Z6388 u55 55) u82 82) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6776 u75 75),Z158,Z158⟩,(R u96 Z1558 96),Z2401,Z3618⟩,⟨⟨Z377,(R (R Z7148 u55 55) u119 119),Z377,Z377⟩,Z1846,Z2674,Z3861⟩,⟨⟨(R Z773 u75 75),(R (R (R Z7366 u55 55) u75 75) u119 119),(R Z773 u75 75),(R Z773 u75 75)⟩,Z2030,Z3004,Z4861⟩,⟨⟨(R u96 Z1244 96),(R Z7715 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2229,Z3250,Z5434⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6899,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1604 96),(R u112 Z2433 112),Z3661⟩,⟨⟨(R u9 (R u1 Z426 1) 9),(R Z7210 u82 82),(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,Z1874,(R u113 Z2726 113),Z3886⟩,⟨⟨(R u83 Z971 83),(R (R (R Z7440 u55 55) u89 89) u119 119),(R u83 Z971 83),(R u83 Z971 83)⟩,(R u112 Z2070 112),Z3073,Z5038⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R Z7778 u55 55) u119 119),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u48 Z2260 48),Z3335,Z5473⟩⟩,⟨⟨⟨Z293,(R Z6982 u89 89),Z293,Z293⟩,(R u113 (R u65 Z1695 65) 113),(R u112 Z2478 112),Z3739⟩,⟨⟨Z590,(R (R Z7261 u55 55) u119 119),Z590,Z590⟩,Z1934,(R Z2785 u114 114),Z4568⟩,⟨⟨(R Z1091 u81 81),(R (R (R Z7561 u55 55) u82 82) u119 119),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2158,Z3139,Z5151⟩,⟨⟨(R u96 Z1446 96),(R (R Z7851 u55 55) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2327,Z3451,Z5819⟩⟩,⟨⟨⟨Z335,(R Z7060 u75 75),Z335,Z335⟩,(R (R Z1787 u3 3) u33 33),(R u113 Z2604 113),Z3799⟩,⟨⟨(R Z669 u73 73),(R (R (R (R Z7316 u55 55) u75 75) u82 82) u119 119),(R Z669 u73 73),(R Z669 u73 73)⟩,Z1973,(R u49 Z2902 49),Z4774⟩,⟨⟨(R Z1147 u82 82),(R (R Z7682 u55 55) u119 119),(R Z1147 u82 82),(R Z1147 u82 82)⟩,Z2183,Z3191,Z5314⟩,⟨Z1512,(R u48 Z2349 48),Z3495,(R (R (R Z6520 u55 55) u89 89) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6833 u89 89),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1572,(R u48 Z2405 48),Z3635⟩,⟨⟨Z400,Z7165,Z400,Z400⟩,Z1852,Z2681,Z3868⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7380 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2039 48),Z3018,Z4899⟩,⟨⟨(R u9 Z1260 9),(R (R (R Z7723 u55 55) u89 89) u119 119),(R u9 Z1260 9),(R u9 Z1260 9)⟩,(R Z2239 u75 75),(R Z3262 u119 119),Z5438⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6916,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1608 96),(R u112 Z2437 112),Z3668⟩,⟨⟨Z478,(R (R Z7234 u55 55) u119 119),Z478,Z478⟩,Z1899,Z2748,Z4144⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R (R Z7501 u82 82) u89 89),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,(R u112 Z2076 112),Z3081,Z5058⟩,⟨⟨Z1360,(R (R Z7812 u55 55) u119 119),Z1360,Z1360⟩,(R u112 Z2274 112),Z3372,Z5543⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R (R Z6988 u55 55) u89 89) u119 119),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1712,(R u49 Z2496 49),Z3759⟩,⟨⟨(R Z616 u75 75),Z7282,(R Z616 u75 75),(R Z616 u75 75)⟩,Z1951,(R Z2865 u55 55),Z4652⟩,⟨⟨Z1101,(R Z7638 u89 89),Z1101,Z1101⟩,Z2166,(R Z3152 u121 121),Z5174⟩,⟨(R u96 Z1456 96),Z2334,Z3456,Z5858⟩⟩,⟨⟨⟨Z346,(R Z7107 u89 89),Z346,Z346⟩,Z1812,Z2628,Z3826⟩,⟨⟨Z695,(R (R (R Z7339 u55 55) u75 75) u119 119),Z695,Z695⟩,Z1977,(R u49 Z2910 49),Z4797⟩,⟨⟨(R Z1198 u119 119),(R Z7692 u89 89),(R Z1198 u119 119),(R Z1198 u119 119)⟩,Z2189,Z3204,Z5378⟩,⟨(R Z1518 u89 89),(R u48 Z2360 48),Z3524,(R (R Z6588 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),(R Z6715 u75 75),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1535 32),(R u112 Z2376 112),Z3559⟩,⟨⟨Z353,Z7117,Z353,Z353⟩,Z1821,Z2648,Z3842⟩,⟨⟨Z714,(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119),Z714,Z714⟩,Z2021,(R Z2967 u50 50),Z4807⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7701 u55 55) u89 89) u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2209,Z3210,Z5404⟩⟩,⟨⟨⟨Z186,(R (R Z6852 u55 55) u119 119),Z186,Z186⟩,(R u32 Z1580 32),(R u48 Z2410 48),Z3645⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R Z7176 u75 75),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,Z1859,(R u49 Z2699 49),Z3878⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7392 u55 55) u75 75) u119 119),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2048 48),Z3032,Z5014⟩,⟨⟨Z1315,(R Z7731 u89 89),Z1315,Z1315⟩,(R u48 Z2247 48),(R u112 (R u96 Z3300 96) 112),Z5454⟩⟩,⟨⟨⟨Z247,(R (R (R Z6928 u55 55) u75 75) u119 119),Z247,Z247⟩,(R u96 Z1643 96),(R u48 Z2462 48),Z3708⟩,⟨⟨Z519,(R Z7242 u89 89),Z519,Z519⟩,Z1919,Z2768,Z4176⟩,⟨⟨(R u83 Z1024 83),(R (R Z7521 u82 82) u89 89),(R u83 Z1024 83),(R u83 Z1024 83)⟩,(R Z2130 u121 121),Z3103,Z5082⟩,⟨⟨(R u32 Z1425 32),Z7826,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2285 112),Z3395,Z5761⟩⟩,⟨⟨⟨Z320,Z7017,Z320,Z320⟩,Z1749,(R u113 Z2516 113),Z3764⟩,⟨⟨Z628,(R (R Z7289 u55 55) u119 119),Z628,Z628⟩,Z1959,(R Z2888 u119 119),Z4733⟩,⟨⟨Z1129,(R (R Z7648 u55 55) u119 119),Z1129,Z1129⟩,Z2171,Z3163,Z5217⟩,⟨Z1485,Z2340,Z3464,Z6315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R Z6772 u75 75),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1549 96),(R u112 Z2386 112),Z3614⟩,⟨⟨Z365,(R (R (R Z7124 u55 55) u89 89) u119 119),Z365,Z365⟩,Z1840,Z2671,Z3858⟩,⟨⟨Z748,(R (R (R Z7358 u55 55) u75 75) u119 119),Z748,Z748⟩,(R Z2027 u119 119),(R (R Z2996 u114 114) u121 121),Z4811⟩,⟨⟨(R u96 Z1238 96),(R (R (R Z7708 u55 55) u89 89) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2223,(R Z3235 u55 55),Z5431⟩⟩,⟨⟨⟨(R Z190 u66 66),Z6893,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u96 Z1601 96),(R u112 Z2430 112),Z3654⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R Z7185 u75 75),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,Z1866,(R u113 Z2714 113),Z3882⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7396 u75 75),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u112 Z2064 112),(R Z3051 u121 121),Z5029⟩,⟨⟨Z1327,(R (R Z7750 u55 55) u119 119),Z1327,Z1327⟩,(R u48 Z2254 48),Z3326,Z5468⟩⟩,⟨⟨⟨Z277,(R Z6971 u89 89),Z277,Z277⟩,(R u96 Z1649 96),(R u112 Z2473 112),Z3719⟩,⟨⟨Z565,(R Z7246 u89 89),Z565,Z565⟩,Z1924,(R Z2781 u114 114),Z4320⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z7547 u82 82),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,Z2136,Z3130,Z5122⟩,⟨⟨(R u96 Z1440 96),(R (R Z7837 u55 55) u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2306,Z3436,Z5772⟩⟩,⟨⟨⟨Z330,(R Z7053 u75 75),Z330,Z330⟩,(R (R Z1763 u66 66) u114 114),(R u49 Z2578 49),Z3773⟩,⟨⟨(R Z665 u73 73),(R (R (R Z7303 u55 55) u75 75) u119 119),(R Z665 u73 73),(R Z665 u73 73)⟩,Z1968,(R u49 Z2895 49),Z4749⟩,⟨⟨(R Z1142 u82 82),Z7670,(R Z1142 u82 82),(R Z1142 u82 82)⟩,Z2179,Z3184,Z5269⟩,⟨Z1502,Z2344,Z3489,(R (R (R Z6517 u55 55) u89 89) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6778 u75 75),Z159,Z159⟩,(R u96 Z1559 96),(R u48 Z2402 48),Z3619⟩,⟨⟨Z378,Z7151,Z378,Z378⟩,Z1847,(R Z2675 u114 114),Z3862⟩,⟨⟨Z774,(R (R (R Z7373 u55 55) u75 75) u119 119),Z774,Z774⟩,(R u48 Z2032 48),Z3005,Z4862⟩,⟨⟨(R u96 Z1245 96),(R Z7716 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2236,Z3253,Z5435⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6903 u82 82),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1605 96),(R u112 Z2434 112),Z3663⟩,⟨⟨Z459,(R (R (R Z7211 u55 55) u82 82) u119 119),Z459,Z459⟩,(R (R Z1894 u5 5) u33 33),(R Z2731 u119 119),Z4044⟩,⟨⟨(R u83 (R Z984 u81 81) 83),(R (R Z7449 u55 55) u119 119),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,(R u112 Z2071 112),Z3077,Z5040⟩,⟨⟨(R (R Z1357 u82 82) u89 89),(R (R Z7783 u55 55) u119 119),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R u48 Z2261 48),Z3337,Z5483⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z6984 u89 89),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u113 (R u65 Z1701 65) 113),(R u112 Z2481 112),Z3741⟩,⟨⟨Z591,(R (R Z7268 u55 55) u119 119),Z591,Z591⟩,Z1943,Z2840,Z4584⟩,⟨⟨(R Z1093 u81 81),(R Z7633 u89 89),(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z2159,Z3141,Z5153⟩,⟨⟨(R u96 Z1450 96),Z7852,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2328,Z3452,Z5833⟩⟩,⟨⟨⟨Z336,(R (R (R Z7064 u55 55) u75 75) u119 119),Z336,Z336⟩,(R (R Z1788 u3 3) u33 33),(R u113 (R u83 Z2605 83) 113),Z3810⟩,⟨⟨(R Z670 u73 73),(R (R Z7332 u75 75) u89 89),(R Z670 u73 73),(R Z670 u73 73)⟩,Z1974,(R u49 Z2904 49),Z4789⟩,⟨⟨Z1148,(R (R Z7684 u55 55) u119 119),Z1148,Z1148⟩,Z2184,Z3193,Z5323⟩,⟨(R Z1513 u89 89),(R u48 Z2350 48),Z3496,(R (R Z6554 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z174,(R Z6834 u89 89),Z174,Z174⟩,(R u32 Z1573 32),(R u48 Z2406 48),Z3639⟩,⟨⟨Z403,(R (R Z7168 u55 55) u119 119),Z403,Z403⟩,Z1854,(R u49 Z2686 49),Z3870⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7382 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2041 48),Z3023,Z4914⟩,⟨⟨Z1261,(R (R (R Z7727 u55 55) u89 89) u119 119),Z1261,Z1261⟩,(R Z2240 u75 75),(R u48 (R u32 Z3274 32) 48),Z5439⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6920 u75 75),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1636 32),(R u48 Z2456 48),Z3670⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z7237,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,Z1905,(R Z2757 u50 50),Z4152⟩,⟨⟨Z989,(R (R Z7517 u82 82) u89 89),Z989,Z989⟩,Z2083,Z3086,Z5060⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R (R Z7814 u55 55) u119 119),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u112 Z2275 112),Z3378,Z5544⟩⟩,⟨⟨⟨Z300,(R Z6990 u89 89),Z300,Z300⟩,Z1723,(R u49 Z2499 49),Z3760⟩,⟨⟨Z617,(R (R Z7283 u55 55) u119 119),Z617,Z617⟩,Z1953,Z2866,Z4668⟩,⟨⟨Z1102,(R (R (R Z7639 u55 55) u89 89) u119 119),Z1102,Z1102⟩,Z2167,(R Z3153 u121 121),Z5179⟩,⟨(R u96 Z1457 96),Z2335,Z3458,Z6063⟩⟩,⟨⟨⟨Z347,Z7110,Z347,Z347⟩,Z1814,Z2634,Z3827⟩,⟨⟨Z697,(R Z7340 u75 75),Z697,Z697⟩,Z1990,(R u49 Z2911 49),Z4800⟩,⟨⟨(R u32 Z1206 32),(R (R (R Z7693 u55 55) u89 89) u119 119),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2192,Z3205,Z5380⟩,⟨Z1519,(R u48 Z2361 48),Z3525,(R (R Z6637 u55 55) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16574 ok16574)
