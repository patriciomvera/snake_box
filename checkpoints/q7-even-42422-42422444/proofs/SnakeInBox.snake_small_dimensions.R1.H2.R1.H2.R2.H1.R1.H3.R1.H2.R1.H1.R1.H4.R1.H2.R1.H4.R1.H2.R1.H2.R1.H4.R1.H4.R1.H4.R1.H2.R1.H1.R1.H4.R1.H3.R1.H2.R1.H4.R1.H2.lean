import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
private def s18080 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 8043708253324154880046) (lf 1138823) (lf 1138823)) (node (lf 1080959579624636560) (lf 1044943972181000212) (lf 1080959579624636560) (lf 1080959579624636560)) (lf 1826911) (lf 3178861)) (node (node (lf 43433863553039) (lf 945830694041583624) (lf 43433863553039) (lf 43433863553039)) (node (lf 963883583378350214) (lf 8707908122574102265882) (lf 963883583378350214) (lf 963883583378350214)) (lf 15772246187) (lf 7822347307946563190800)) (node (node (lf 120409073901723) (lf 6051207673089068548108) (lf 120409073901723) (lf 120409073901723)) (node (lf 131405666967695) (lf 8781560015069509140550) (lf 131405666967695) (lf 131405666967695)) (lf 69827243499579) (lf 9372062965723380514840)) (node (node (lf 22542605918217) (lf 7453178238191565750286) (lf 22542605918217) (lf 22542605918217)) (lf 14430036119) (lf 3211559) (lf 8043708244528061857822))) (node (node (node (lf 13355835527) (lf 9371873829932193398836) (lf 13355835527) (lf 13355835527)) (node (lf 34638307581975) (lf 1071986461069115412) (lf 34638307581975) (lf 34638307581975)) (lf 17114587343) (lf 3375485)) (node (node (lf 79724190736521) (lf 6125057697579801018376) (lf 79724190736521) (lf 79724190736521)) (node (lf 15638012041) (lf 7453376408669798318116) (lf 15638012041) (lf 15638012041)) (lf 1135037413930401964) (lf 7379409281792660979736)) (node (node (lf 14765236378) (lf 8560027917512914272268) (lf 14765236378) (lf 14765236378)) (lf 5436465225) (lf 14093889002893577273406) (lf 7895981168451274506268)) (node (node (lf 163831125229611) (lf 8781397854696597929998) (lf 163831125229611) (lf 163831125229611)) (lf 16711884953) (lf 3424565) (lf 7822347321140702724136))) (node (node (node (lf 900812294652502150) (lf 9371927887421373104206) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12550758555) (lf 8560036930209727168534) (lf 12550758555) (lf 12550758555)) (lf 1925351) (lf 7895891089861657165840)) (node (node (lf 47832447049751) (lf 8560054936911655288840) (lf 47832447049751) (lf 47832447049751)) (node (lf 1679437) (lf 9224416962136467374116) (lf 1679437) (lf 1679437)) (lf 13577380161132188991568) (lf 7822176175558769311768)) (node (node (lf 270365) (lf 7453376395475658784780) (lf 270365) (lf 270365)) (lf 6107619411) (lf 3416479) (lf 7600896313666168111132)) (node (node (lf 11611234469) (lf 891797393312530452) (lf 11611234469) (lf 11611234469)) (lf 138003676356811) (lf 3260743) (lf 7600869300864496861228))) (node (node (node (lf 24740957921293) (lf 945866981079924810) (lf 24740957921293) (lf 24740957921293)) (node (lf 8523341855) (lf 8707601877799440515098) (lf 8523341855) (lf 8523341855)) (lf 1621357445551554600) (lf 6862963493724590800912)) (node (node (lf 14496768150) (lf 7305550241306580729868) (lf 14496768150) (lf 14496768150)) (node (lf 15906611405) (lf 8707809049979369701414) (lf 15906611405) (lf 15906611405)) (lf 17114652855) (lf 8043564126041450856472)) (node (node (lf 161631833489447) (lf 945833992576466958) (lf 161631833489447) (lf 161631833489447)) (lf 1810645) (lf 3326231) (lf 9372080982320913285148)) (node (node (lf 11745452199) (lf 765703198936973332) (lf 11745452199) (lf 11745452199)) (lf 6241869853) (lf 3391829) (lf 8043708252224643252268)))) (node (node (node (node (lf 106505) (lf 7527109350565335220276) (lf 106505) (lf 106505)) (node (lf 12483739828) (lf 945866977925742612) (lf 12483739828) (lf 12483739828)) (lf 6376054863) (lf 3285391)) (node (node (lf 113809185431687) (lf 1125974681820758024) (lf 113809185431687) (lf 113809185431687)) (node (lf 1646665) (lf 7453232293481722200100) (lf 1646665) (lf 1646665)) (lf 62129722466349) (lf 9371927853336512643088)) (node (node (lf 8043618172539944263826) (lf 8559964867118130970636) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 122609439694991) (lf 140204578660539) (lf 7895918118056491204636)) (node (node (lf 11342766245) (lf 7305649321597894688782) (lf 11342766245) (lf 11342766245)) (lf 5973401673) (lf 3326247) (lf 8043555127638289121320))) (node (node (node (lf 7305658333200028598407) (lf 9371909858729212428340) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1499303) (lf 7748326147769501958166) (lf 1499303) (lf 1499303)) (lf 1056863) (lf 3506557)) (node (node (lf 10403111059) (lf 7748371176069194350600) (lf 10403111059) (lf 10403111059)) (node (lf 181424653697099) (lf 8781541981979301953572) (lf 181424653697099) (lf 181424653697099)) (lf 1648386740367253550) (lf 7895918115857467949080)) (node (node (lf 17044242358287) (lf 6272640659568023879692) (lf 17044242358287) (lf 17044242358287)) (lf 7583965201) (lf 17114816735) (lf 7527055294175667142684)) (node (node (lf 129205167022219) (lf 747680004065902612) (lf 129205167022219) (lf 129205167022219)) (lf 67626072694859) (lf 3359035) (lf 7896161319033439420456))) (node (node (node (lf 11476770955) (lf 9371927890719907987540) (lf 11476770955) (lf 11476770955)) (node (lf 4094124085) (lf 7453250300183650320406) (lf 4094124085) (lf 4094124085)) (lf 15638257863) (lf 6420169578360718196752)) (node (node (lf 1252047979033116695) (lf 7748524298456525225992) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 14027432139) (lf 7305676356389798494246) (lf 14027432139) (lf 14027432139)) (lf 24831279186) (lf 9150341748868272947224)) (node (node (lf 29140078370853) (lf 8707773006888699510796) (lf 29140078370853) (lf 29140078370853)) (lf 117661972979858) (lf 3547567) (lf 7896125283639350624284)) (node (node (lf 11611185293) (lf 1062934181702746132) (lf 11611185293) (lf 11611185293)) (lf 120410684874907) (lf 3195211) (lf 9371756731943835041836))) (node (node (node (lf 112710479093899) (lf 8781280757807751200776) (lf 112710479093899) (lf 112710479093899)) (node (lf 11806492702015303909408) (lf 7453232287984164061210) (lf 11806492702015303909408) (lf 11806492702015303909408)) (lf 1117024664621465768) (lf 7822203192758487072784)) (node (node (lf 50031738724379) (lf 693631310173995020) (lf 50031738724379) (lf 50031738724379)) (node (lf 1695823) (lf 9224443984833743274022) (lf 1695823) (lf 1695823)) (lf 139654621479094) (lf 9371729699350954491928)) (node (node (lf 127005875314855) (lf 1125977980355641358) (lf 127005875314855) (lf 127005875314855)) (lf 48934106488855) (lf 3277083) (lf 7895963155152276619294)) (node (node (lf 131403384971407) (lf 1062940778772611092) (lf 131403384971407) (lf 131403384971407)) (lf 8389369933) (lf 3359067) (lf 9371900847131911159852)))) (node (node (node (node (lf 303117) (lf 7600977391653600460852) (lf 303117) (lf 303117)) (node (lf 1482805) (lf 1126010965704917012) (lf 1482805) (lf 1482805)) (lf 8523603999) (lf 3482023)) (node (node (lf 7600842263877932630150) (lf 8559964864919107715080) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 14027399367) (lf 8781397866791225835556) (lf 14027399367) (lf 14027399367)) (lf 13429788193594314162220) (lf 6715317487938654404632)) (node (node (lf 1286173) (lf 7748326142271943819276) (lf 1286173) (lf 1286173)) (lf 131405532684431) (lf 1135045110511911098) (lf 7527028272577902870556)) (node (node (lf 11342749833) (lf 8781388847497343172622) (lf 11342749833) (lf 11342749833)) (lf 14564384981) (lf 3260715) (lf 7527109343968265453608))) (node (node (node (lf 4899086345) (lf 7822347331036307374138) (lf 4899086345) (lf 4899086345)) (node (lf 8120639541) (lf 7453223278585886048278) (lf 8120639541) (lf 8120639541)) (lf 106390194915959185433296928) (lf 3441023)) (node (node (lf 14161240211) (lf 9224110701968642834440) (lf 14161240211) (lf 14161240211)) (node (lf 129207314784459) (lf 8707773020082839044132) (lf 129207314784459) (lf 129207314784459)) (lf 132507192090831) (lf 9297870665461944008728)) (node (node (lf 86441664369572614550765582) (lf 8781397853597086302220) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 14027432137) (lf 1056889) (lf 9371729701549977747484)) (node (node (lf 1053944579064422538) (lf 945838390622994452) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 104576584825608357357961290) (lf 3375425) (lf 6862972516317008347180))) (node (node (node (lf 13624270987) (lf 909804099200434188) (lf 13624270987) (lf 13624270987)) (node (lf 4094074909) (lf 8781596017478249103382) (lf 4094074909) (lf 4094074909)) (lf 16040911015) (lf 7600761199080276983824)) (node (node (lf 7896026205551489900678) (lf 8781559980984648679432) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 15906480331) (lf 7748524314949199642662) (lf 15906480331) (lf 15906480331)) (lf 16980287669) (lf 7895981166252251250712)) (node (node (lf 98967590600869) (lf 9224317869750525509644) (lf 98967590600869) (lf 98967590600869)) (lf 48933972369429) (lf 3293455) (lf 8043708243428550230044)) (node (node (lf 1062944631225090188) (lf 765702099425329172) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9224371956933029675162) (lf 3342667) (lf 7600896322462261133356))) (node (node (node (lf 774704907479523466) (lf 6272532570977943535624) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1736908) (lf 7748398207562563272730) (lf 1736908) (lf 1736908)) (lf 16846266603) (lf 9371756716550672252944)) (node (node (lf 87421711769747) (lf 891789696731086860) (lf 87421711769747) (lf 87421711769747)) (node (lf 61028197556239) (lf 8781541985277836836906) (lf 61028197556239) (lf 61028197556239)) (lf 1693423836756377656) (lf 7896026202248525037592)) (node (node (lf 127005875298439) (lf 7305586271203111387150) (lf 127005875298439) (lf 127005875298439)) (lf 14564384967) (lf 3391773) (lf 7527055295275178770462)) (node (node (lf 1433745) (lf 909820588183601172) (lf 1433745) (lf 1433745)) (lf 14832853197) (lf 3408225) (lf 9371927868729675431980)))) (node (node (node (node (lf 11208302727) (lf 9371864822732938641460) (lf 11208302727) (lf 11208302727)) (node (lf 11363464596172608667668) (lf 1126015363751493652) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14967070879) (lf 3424633)) (node (node (lf 1187857) (lf 7748326140072920563720) (lf 1187857) (lf 1187857)) (node (lf 128106595147913) (lf 7748398213060121411620) (lf 128106595147913) (lf 128106595147913)) (lf 139104396091597) (lf 6420178589958019465240)) (node (node (lf 85837127537679366701088780) (lf 6272631652368769122316) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 8781587041621250719886) (lf 114852675792889672121417788) (lf 6862963500321660567580)) (node (node (lf 32438747504683) (lf 7453232281387094294542) (lf 32438747504683) (lf 32438747504683)) (lf 14564368585) (lf 3457325) (lf 7600977385056530694184))) (node (node (node (lf 110512261177481) (lf 9371900864724097204300) (lf 110512261177481) (lf 110512261177481)) (node (lf 67623924883483) (lf 8781388851895389683734) (lf 67623924883483) (lf 67623924883483)) (lf 1810649) (lf 6420151563962208682000)) (node (node (lf 1237015) (lf 8781397851398063046664) (lf 1237015) (lf 1237015)) (node (lf 981897982156300426) (lf 8707809048879858073636) (lf 981897982156300426) (lf 981897982156300426)) (lf 9372026984762097385646) (lf 6641584554839210524696)) (node (node (lf 122056462254230) (lf 7748398199865981878284) (lf 122056462254230) (lf 122056462254230)) (lf 1728595) (lf 3252619) (lf 9371756723147742019612)) (node (node (lf 59926403964965) (lf 1125982378402168852) (lf 59926403964965) (lf 59926403964965)) (lf 138003542139091) (lf 3547567) (lf 8855220876281263800364))) (node (node (node (lf 7453250302387237781643) (lf 909817293339967524) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8389107741) (lf 7305649328194964455450) (lf 8389107741) (lf 8389107741)) (lf 1908841) (lf 9371648630159615164432)) (node (node (lf 84628054252200188107210760) (lf 639588114242846732) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 130305886871693) (lf 9224263840848648126502) (lf 130305886871693) (lf 130305886871693)) (lf 17114800311) (lf 7527055291976643887128)) (node (node (lf 1368103) (lf 747675606019375118) (lf 1368103) (lf 1368103)) (lf 14564368595) (lf 3211543) (lf 8043735265026314502172)) (node (node (lf 61026049810447) (lf 1044925280483049492) (lf 61026049810447) (lf 61026049810447)) (lf 1810525) (lf 3539279) (lf 7600977387255553949740))) (node (node (node (lf 918828892453732493) (lf 747672307484491784) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 179226167279687) (lf 8560181047596826542106) (lf 179226167279687) (lf 179226167279687)) (lf 16040943819) (lf 7600896307069098344464)) (node (node (lf 120407060603027) (lf 1062926485121302540) (lf 120407060603027) (lf 120407060603027)) (node (lf 114912858300615) (lf 8707773023381373927466) (lf 114912858300615) (lf 114912858300615)) (lf 2056315) (lf 7896134288639582126104)) (node (node (lf 1035927981128999046) (lf 6051225688587089690638) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 14430134423) (lf 3522845) (lf 7822239229252087496734)) (node (node (lf 1974445) (lf 1071950177184858132) (lf 1974445) (lf 1974445)) (lf 14832803997) (lf 3178857) (lf 7822239238048180518958))))) (node (node (node (node (node (lf 1204359) (lf 9150512897748741242926) (lf 1204359) (lf 1204359)) (node (lf 12550856885) (lf 1062958370958917652) (lf 12550856885) (lf 12550856885)) (lf 6376087639) (lf 3309933)) (node (node (lf 43433863667727) (lf 1044909887320129544) (lf 43433863667727) (lf 43433863667727)) (node (lf 1035941177416278150) (lf 8781695098869074690074) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 9224444023324234301610) (lf 8043708236831480463376)) (node (node (lf 120409073868939) (lf 6124994649384040972300) (lf 120409073868939) (lf 120409073868939)) (node (lf 122609439695047) (lf 8781695123058330501190) (lf 122609439695047) (lf 122609439695047)) (lf 8255135803) (lf 6420178592157042720796)) (node (node (lf 57727112241189) (lf 8781343811501069385742) (lf 57727112241189) (lf 57727112241189)) (lf 8191327264458147414166) (lf 3227943) (lf 6862963506918730334248))) (node (node (node (lf 11208417415) (lf 8043735278220454035508) (lf 11208417415) (lf 11208417415)) (node (lf 1396149973103861798) (lf 1126029657402867732) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14966972575) (lf 3391869)) (node (node (lf 114908697059469) (lf 6272631650169745866760) (lf 114908697059469) (lf 114908697059469)) (node (lf 8560262142083443769480) (lf 7748524313849688014884) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1957999) (lf 7526983234382605828120)) (node (node (lf 120956816408716) (lf 8707601870102859120652) (lf 120956816408716) (lf 120956816408716)) (lf 5436465169) (lf 115457138711704186097745982) (lf 8043555121041219354652)) (node (node (lf 102815948431499) (lf 9224119712466432475150) (lf 102815948431499) (lf 102815948431499)) (lf 1794139) (lf 3506485) (lf 7896134297435675148328))) (node (node (node (lf 900812294652559497) (lf 8855401042256591503444) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16845856939) (lf 8707610882799672016918) (lf 16845856939) (lf 16845856939)) (lf 1917158) (lf 5829873768000938803216)) (node (node (lf 1252030385236410391) (lf 8781415865796572561416) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 59928551710733) (lf 8781713118765142343716) (lf 59928551710733) (lf 59928551710733)) (lf 16175194349) (lf 7895963151853741735960)) (node (node (lf 270361) (lf 7748524300655548481548) (lf 270361) (lf 270361)) (lf 1522266157846528083) (lf 3449251) (lf 8043618171436002656284)) (node (node (lf 15906218155) (lf 909811792090447892) (lf 15906218155) (lf 15906218155)) (lf 122610245001371) (lf 3293511) (lf 7822230229749414133804))) (node (node (node (lf 42333143965709) (lf 630578715964833800) (lf 42333143965709) (lf 42333143965709)) (node (lf 516157) (lf 8781388854094412939290) (lf 516157) (lf 516157)) (lf 136905372803303) (lf 7600833256674315042832)) (node (node (lf 118757524684936) (lf 7453124193896525578252) (lf 118757524684936) (lf 118757524684936)) (node (lf 14832738445) (lf 8781596026274342125606) (lf 14832738445) (lf 14832738445)) (lf 17114521783) (lf 8855220865286147522584)) (node (node (lf 161631833538599) (lf 1044913185855012878) (lf 161631833538599) (lf 161631833538599)) (lf 1761367) (lf 3408153) (lf 6420223629252828135454)) (node (node (lf 11745452175) (lf 891803990382395412) (lf 11745452175) (lf 11745452175)) (lf 6241820749) (lf 3490133) (lf 9371873825534146887724)))) (node (node (node (node (lf 172041) (lf 7600896326860307644468) (lf 172041) (lf 172041)) (node (lf 12215287954) (lf 1044946171204288532) (lf 12215287954) (lf 12215287954)) (lf 8523604055) (lf 3309935)) (node (node (lf 113810124955783) (lf 6051207670890045292552) (lf 113810124955783) (lf 113810124955783)) (node (lf 57730333745223) (lf 7748380198661611896868) (lf 57730333745223) (lf 57730333745223)) (lf 68726792233005) (lf 9372080975723843518480)) (node (node (lf 8043618172539944263818) (lf 6051225687487578062860) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 131405532717199) (lf 1144052860663447770) (lf 9297870667660967264284)) (node (node (lf 11342766217) (lf 7453223274187839537166) (lf 11342766217) (lf 11342766217)) (lf 8120901719) (lf 3162411) (lf 8043564134837543878696))) (node (node (node (lf 1122313) (lf 9371927873127721943092) (lf 1122313) (lf 1122313)) (node (lf 1499287) (lf 6125057705276382412822) (lf 1499287) (lf 1499287)) (lf 1056861) (lf 3359103)) (node (node (lf 1237139) (lf 8560027915313891016712) (lf 1237139) (lf 1237139)) (node (lf 181425459003467) (lf 9224263839749136498724) (lf 181425459003467) (lf 181425459003467)) (lf 1648379043718479918) (lf 8043492068447412797464)) (node (node (lf 34636696870927) (lf 7305658327697637818380) (lf 34636696870927) (lf 34636696870927)) (lf 14027448525) (lf 140204511707358) (lf 7600842270470639566876)) (node (node (lf 837765199746654346) (lf 765694402843820052) (lf 837765199746654346) (lf 837765199746654346)) (lf 50033349713947) (lf 3391803) (lf 8043735271623384268840))) (node (node (node (lf 13624254603) (lf 8855419057754612645974) (lf 13624254603) (lf 13624254603)) (node (lf 4094124077) (lf 7748398205363540017174) (lf 4094124077) (lf 4094124077)) (lf 15638257831) (lf 6641530507245635469328)) (node (node (lf 100615985488007) (lf 8707754990291166740488) (lf 100615985488007) (lf 100615985488007)) (node (lf 130306155323595) (lf 7748398214159633039398) (lf 130306155323595) (lf 130306155323595)) (lf 16980582613) (lf 9297915701458217795608)) (node (node (lf 3020234789) (lf 8781559983183671934988) (lf 3020234789) (lf 3020234789)) (lf 119860996235410) (lf 3383707) (lf 8043699236229295472668)) (node (node (lf 15906218149) (lf 1071941381091704852) (lf 15906218149) (lf 15906218149)) (lf 138003407855771) (lf 3244363) (lf 6863008545114027376684))) (node (node (node (lf 112711552835723) (lf 639585915219591176) (lf 112711552835723) (lf 112711552835723)) (node (lf 14295867593) (lf 7748380193164053757978) (lf 14295867593) (lf 14295867593)) (lf 1080992019110232232) (lf 7527082309176361648144)) (node (node (lf 50031738740763) (lf 738667307118788620) (lf 50031738740763) (lf 50031738740763)) (node (lf 61028331806791) (lf 7453376411968333201450) (lf 61028331806791) (lf 61028331806791)) (lf 136354878636214) (lf 7379517368183718068248)) (node (node (lf 127004935774343) (lf 6051207674188580175886) (lf 127004935774343) (lf 127004935774343)) (lf 52232641470487) (lf 3293467) (lf 6420241643651337650206)) (node (node (lf 1071952929991475342) (lf 1071947978161569812) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 6241755165) (lf 3391835) (lf 8855401020266358947884)))) (node (node (node (node (lf 303125) (lf 7822338320538517733428) (lf 303125) (lf 303125)) (node (lf 11363464596172608667668) (lf 1044950569250865172) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14967070935) (lf 3359091)) (node (node (lf 7600842271574581174410) (lf 6051225685288554807304) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 14564270279) (lf 9224119724561060380708) (lf 14564270279) (lf 14564270279)) (lf 1639378441399271468) (lf 7895909108658213191704)) (node (node (lf 15944730714125) (lf 8781343810401557757964) (lf 15944730714125) (lf 15944730714125)) (lf 131406606491791) (lf 1144052309766652090) (lf 7600815248872875294748)) (node (node (lf 128104447385737) (lf 9224110705267177717774) (lf 128104447385737) (lf 128104447385737)) (lf 14564384969) (lf 3309867) (lf 7600896320263237877800))) (node (node (node (lf 2751668233) (lf 8043735281518988918842) (lf 2751668233) (lf 2751668233)) (node (lf 3825541145) (lf 7748371183765775745046) (lf 3825541145) (lf 3825541145)) (lf 1827037) (lf 3473791)) (node (node (lf 1728659) (lf 6272640657369000624136) (lf 1728659) (lf 1728659)) (node (lf 129207314800843) (lf 8781559996377811468324) (lf 129207314800843) (lf 129207314800843)) (lf 140203773485263) (lf 9371657641756916432920)) (node (node (lf 87421577519247) (lf 9224119711366920847372) (lf 87421577519247) (lf 87421577519247)) (lf 16174948557) (lf 1056881) (lf 7527082315773431414812)) (node (node (lf 1417261) (lf 1044917583901540372) (lf 1417261) (lf 1417261)) (lf 104576584825608357357961242) (lf 3408193) (lf 7527055302971760164908))) (node (node (node (lf 11476885643) (lf 1062926485121409036) (lf 11476885643) (lf 11476885643)) (node (lf 8389107765) (lf 8781695096670051434518) (lf 8389107765) (lf 8389107765)) (lf 1892551) (lf 7822122127965194256400)) (node (node (lf 7896026205551422750854) (lf 8781596009781667708936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13758980237) (lf 8560181054193896308774) (lf 13758980237) (lf 13758980237)) (lf 16913465556) (lf 6641611576436974796824)) (node (node (lf 11544101029) (lf 8781695091172493295628) (lf 11544101029) (lf 11544101029)) (lf 51132995624981) (lf 3375377) (lf 9298086840443081441308)) (node (node (lf 1433647) (lf 891802890870751252) (lf 1433647) (lf 1433647)) (lf 9224371956933029609626) (lf 3391821) (lf 7822257251347178405932))) (node (node (node (lf 918820095555379338) (lf 675614712372822024) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1630279) (lf 8560054946807259938842) (lf 1630279) (lf 1630279)) (lf 15906726091) (lf 7822239221555506102288)) (node (node (lf 87421711769739) (lf 909804095509004300) (lf 87421711769739) (lf 87421711769739)) (node (lf 61029271330887) (lf 9224263843047671382058) (lf 61029271330887) (lf 61029271330887)) (lf 13872528070709319761976) (lf 9297978751853001097240)) (node (node (lf 819750800968704134) (lf 7453160223793056235534) (lf 819750800968704134) (lf 819750800968704134)) (lf 14564384919) (lf 3440925) (lf 7822203200455068467230)) (node (node (lf 1974447) (lf 945849385739436052) (lf 1974447) (lf 1974447)) (lf 16980353243) (lf 3490145) (lf 7527082325669036064814)))) (node (node (node (node (lf 13355786375) (lf 7822347327737772490804) (lf 13355786375) (lf 13355786375)) (node (lf 1482917) (lf 1062977062656868372) (lf 1482917) (lf 1482917)) (lf 14967038159) (lf 3449251)) (node (node (lf 44531361898505) (lf 8559982879317617229832) (lf 44531361898505) (lf 44531361898505)) (node (lf 15638077641) (lf 8560054952304818077732) (lf 15638077641) (lf 15638077641)) (lf 1135039063399416012) (lf 6641539518842936737816)) (node (node (lf 85837127663781805736280084) (lf 7305649320498383061004) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8781650092566125297806) (lf 14020102025498287898684) (lf 7527046286976412385308)) (node (node (lf 1342104577880981547) (lf 7748380186566983991310) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 14564368537) (lf 3506477) (lf 7822338313941447966760))) (node (node (node (lf 756688309946753158) (lf 7896161339924160348238) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11585104751533025091626) (lf 9224110709665224228886) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 1810641) (lf 6715299469142098378768)) (node (node (lf 30238650343447) (lf 9224119709167897591816) (lf 30238650343447) (lf 30238650343447)) (node (lf 1053955576194228362) (lf 8781596025174830497828) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 9372022478413690945710) (lf 6715371531134182948888)) (node (node (lf 122056462254222) (lf 8560054939110678544396) (lf 122056462254222) (lf 122056462254222)) (lf 50033618231379) (lf 3285391) (lf 7896026204447548293148)) (node (node (lf 59926403964941) (lf 738675003700232212) (lf 59926403964941) (lf 59926403964941)) (lf 138003542139083) (lf 3162439) (lf 9371729710346070769708))) (node (node (node (lf 1155085) (lf 945846087204503585) (lf 1155085) (lf 1155085)) (node (lf 8523341883) (lf 7453223280784909303834) (lf 8523341883) (lf 8523341883)) (lf 66528037642313) (lf 7822131135164449013776)) (node (node (lf 84628054252200188107194376) (lf 6051171644292049518604) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 15906513101) (lf 7748542329347709157414) (lf 15906513101) (lf 15906513101)) (lf 16711999703) (lf 7600842268271616311320)) (node (node (lf 30239724216359) (lf 765690004797292558) (lf 30239724216359) (lf 30239724216359)) (lf 14832804051) (lf 3227927) (lf 9298122869240100470812)) (node (node (lf 34637770711055) (lf 1062939679260966932) (lf 34637770711055) (lf 34637770711055)) (lf 6241869909) (lf 3277139) (lf 9371864818334892130348))) (node (node (node (lf 1171471) (lf 765686706262409224) (lf 1171471) (lf 1171471)) (node (lf 179226167328839) (lf 8560235090792355086362) (lf 179226167328839) (lf 179226167328839)) (lf 16040943787) (lf 8043618164838932889616)) (node (node (lf 120407060603019) (lf 1071933684510261260) (lf 120407060603019) (lf 120407060603019)) (node (lf 114912858300559) (lf 8781559999676346351658) (lf 114912858300559) (lf 114912858300559)) (lf 69827377979483) (lf 7896161310237346398232)) (node (node (lf 1035927981531652230) (lf 6125012664882062114830) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14967038151) (lf 3522847) (lf 9297978755151535980574)) (node (node (lf 1384593) (lf 1125993373518610452) (lf 1384593) (lf 1384593)) (lf 16980353229) (lf 3211625) (lf 8043618181331607306286))))) (node (node (node (node (node (lf 1204363) (lf 7896161322331974303790) (lf 1204363) (lf 1204363)) (node (lf 12282405011) (lf 1071965570347876372) (lf 12282405011) (lf 12282405011)) (lf 6376087631) (lf 3211631)) (node (node (lf 1216014783430656015) (lf 1062924286098046984) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1035945575462789254) (lf 6272640672762163413028) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1941613) (lf 9371900831738748370960)) (node (node (lf 6862900449933387776138) (lf 7453160222693544607756) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 131405532717255) (lf 8781713137456840015942) (lf 131405532717255) (lf 131405532717255)) (lf 139105067163867) (lf 6715326497336932417564)) (node (node (lf 57727112241161) (lf 6125057700878335901710) (lf 57727112241161) (lf 57727112241161)) (lf 1777753) (lf 3260711) (lf 7527046293573482151976))) (node (node (node (lf 13355901063) (lf 9371900851529957670964) (lf 13355901063) (lf 13355901063)) (node (lf 1396149973103861782) (lf 1126030756914511892) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 17114587295) (lf 3416479)) (node (node (lf 9731940489) (lf 7305649318299359805448) (lf 9731940489) (lf 9731940489)) (node (lf 1663051) (lf 8560181053094384680996) (lf 1663051) (lf 1663051)) (lf 69826572574767) (lf 7600770210677578252312)) (node (node (lf 14765236364) (lf 8781388846397831544844) (lf 14765236364) (lf 14765236364)) (lf 5436448785) (lf 14093889002892771967038) (lf 9371720694350722990108)) (node (node (lf 102816082649227) (lf 693636807732150292) (lf 102816082649227) (lf 102816082649227)) (lf 51133398278171) (lf 3359031) (lf 8043708250025619996712))) (node (node (node (lf 9597722763) (lf 9298122900026426048596) (lf 9597722763) (lf 9597722763)) (node (lf 16845856923) (lf 8781397859094644441110) (lf 16845856923) (lf 16845856923)) (lf 16040927463) (lf 6198808649475800924176)) (node (node (lf 1252047977422454807) (lf 9224137723566407106568) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12249052440094493458444) (lf 9224434976534976888868) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1085498367919587536) (lf 8043537104443686584344)) (node (node (lf 270353) (lf 8781541968785162420236) (lf 270353) (lf 270353)) (lf 120410953392339) (lf 3482023) (lf 7600977378459460927516)) (node (node (lf 95119232770189) (lf 945840589646282772) (lf 95119232770189) (lf 95119232770189)) (lf 138003676356763) (lf 3342663) (lf 7896017206044386557996))) (node (node (node (lf 42334217707533) (lf 6051162634893771505672) (lf 42334217707533) (lf 42334217707533)) (node (lf 516153) (lf 9224110711864247484442) (lf 516153) (lf 516153)) (lf 136904835670185) (lf 8043555114444149587984)) (node (node (lf 14496768136) (lf 8781289767206029213708) (lf 14496768136) (lf 14496768136)) (node (lf 15906480269) (lf 9224317884044176670758) (lf 15906480269) (lf 15906480269)) (lf 139654621610198) (lf 9150368770466037219352)) (node (node (lf 100617059377319) (lf 1062927584632930318) (lf 100617059377319) (lf 100617059377319)) (lf 48934106587207) (lf 3424537) (lf 6715371534432717832222)) (node (node (lf 96218744414351) (lf 909818389160312852) (lf 96218744414351) (lf 96218744414351)) (lf 8389369941) (lf 3539285) (lf 7896161321232462676012)))) (node (node (node (node (lf 303113) (lf 8043618184630142189620) (lf 303113) (lf 303113)) (node (lf 12483723410) (lf 1062960569982205972) (lf 12483723410) (lf 12483723410)) (lf 6376054815) (lf 3342703)) (node (node (lf 6420178585566483398790) (lf 6124994647185017716744) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 57729259986953) (lf 8560036937906308562980) (lf 57729259986953) (lf 57729259986953)) (lf 1639378441600868428) (lf 5829873772398985314328)) (node (node (lf 8043618171440365453450) (lf 6125012663782550487052) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 131406606491847) (lf 1144052860663447738) (lf 6346436651858344083484)) (node (node (lf 15637749927) (lf 7748371179367729233934) (lf 15637749927) (lf 15637749927)) (lf 5973385289) (lf 3195179) (lf 9371729708147047514152))) (node (node (node (lf 1677860873) (lf 7600977394952135344186) (lf 1677860873) (lf 1677860873)) (node (lf 3825655849) (lf 6272631657866327261206) (lf 3825655849) (lf 3825655849)) (lf 729169) (lf 3383707)) (node (node (lf 14161207443) (lf 8707601867903835865096) (lf 14161207443) (lf 14161207443)) (node (lf 181425459019851) (lf 7748542328248197529636) (lf 181425459019851) (lf 181425459019851)) (lf 1648386740299874350) (lf 8855148807692109463576)) (node (node (lf 34636696838159) (lf 7453232280287582666764) (lf 34636696838159) (lf 34636696838159)) (lf 14027448521) (lf 1056895) (lf 7895990175650529263644)) (node (node (lf 1053937981860438154) (lf 891795194289242132) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 67626072694811) (lf 3473723) (lf 9371927866530652176424))) (node (node (node (lf 10403045515) (lf 76974471151628) (lf 10403045515) (lf 10403045515)) (node (lf 4094124061) (lf 8560054944608236683286) (lf 4094124061) (lf 4094124061)) (lf 1958119) (lf 6862891436130552741904)) (node (node (lf 7896026205551489900690) (lf 8781541966586139164680) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 114912724082829) (lf 8781415882289246978086) (lf 114912724082829) (lf 114912724082829)) (lf 16980582581) (lf 9371702677753190219800)) (node (node (lf 1315079681447624741) (lf 9224281840953506480140) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 119861130453138) (lf 3211535) (lf 9371864809538799108124)) (node (node (lf 15906218125) (lf 1125984577425457172) (lf 15906218125) (lf 15906218125)) (lf 138003407790235) (lf 3260747) (lf 7600878308063751618604))) (node (node (node (lf 112711552868493) (lf 6051171642093026263048) (lf 112711552868493) (lf 112711552868493)) (node (lf 1671368) (lf 9224119719063502241818) (lf 1671368) (lf 1671368)) (lf 1117020816129196200) (lf 7600869285471334072336)) (node (node (lf 1270064576834273307) (lf 747674506507747340) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 61028197556295) (lf 7748524317148222898218) (lf 61028197556295) (lf 61028197556295)) (lf 139653413519542) (lf 7600878297068635340824)) (node (node (lf 100617059360903) (lf 6124994650483552600078) (lf 100617059360903) (lf 100617059360903)) (lf 47834326425623) (lf 3326235) (lf 9297933719155262193694)) (node (node (lf 1433773) (lf 1125991174495322132) (lf 1433773) (lf 1433773)) (lf 8389369885) (lf 3318163) (lf 9298122878036193493036)))) (node (node (node (node (lf 9597689991) (lf 7896125296833490157620) (lf 9597689991) (lf 9597689991)) (node (lf 1387141674337476644) (lf 1062964968028782612) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14967070927) (lf 3252619)) (node (node (lf 7600842271574581174406) (lf 6125012661583527231496) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 15638012103) (lf 7305676355290286866468) (lf 15638012103) (lf 15638012103)) (lf 139104396091627) (lf 6198817661073102192664)) (node (node (lf 51129237069845) (lf 9224065668171392303116) (lf 51129237069845) (lf 51129237069845)) (lf 8781650092566125297862) (lf 14020102025499227553884) (lf 8043537106642709839900)) (node (node (lf 1044928033423917192) (lf 6272640660667535507470) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 16711885015) (lf 3326251) (lf 7822320299542938452008))) (node (node (node (lf 4899282953) (lf 9298122893429356281928) (lf 4899282953) (lf 4899282953)) (node (lf 1531963) (lf 8560027923010472411158) (lf 1531963) (lf 1531963)) (lf 1827033) (lf 3539327)) (node (node (lf 46731190542357) (lf 7305658325498614562824) (lf 46731190542357) (lf 46731190542357)) (node (lf 120410416439435) (lf 9224281854147646013476) (lf 120410416439435) (lf 120410416439435)) (lf 9372026984762366017742) (lf 6346436649659320827928)) (node (node (lf 87421510402190) (lf 7305676342096147333132) (lf 87421510402190) (lf 87421510402190)) (lf 16174948553) (lf 3187075) (lf 7600869292068403839004)) (node (node (lf 33538124898341) (lf 1062931982679457812) (lf 33538124898341) (lf 33538124898341)) (lf 104576584825608357357895706) (lf 3440961) (lf 7600842279266732589100))) (node (node (node (lf 13624369291) (lf 111059332055060) (lf 13624369291) (lf 13624369291)) (node (lf 4094009373) (lf 6125057707475405668378) (lf 4094009373) (lf 4094009373)) (lf 1892519) (lf 7895909104260166680592)) (node (node (lf 1253401) (lf 8781695088973470040072) (lf 1253401) (lf 1253401)) (node (lf 130306960629963) (lf 8707755006783841157158) (lf 130306960629963) (lf 130306960629963)) (lf 16913170612) (lf 6715398552731947221016)) (node (node (lf 12080971941) (lf 9224443970540092112908) (lf 12080971941) (lf 12080971941)) (lf 12544200349672429731860) (lf 3457297) (lf 9371873816738053865500)) (node (node (lf 25841409253391) (lf 909817289648668692) (lf 25841409253391) (lf 25841409253391)) (lf 9224362949183415074970) (lf 3457357) (lf 7896044227642150830124))) (node (node (node (lf 918828891648401546) (lf 693629111150739464) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1468220762757857351) (lf 8781415875692177211418) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 15906726059) (lf 9297978747454954586128)) (node (node (lf 102815008792731) (lf 945832893064839180) (lf 102815008792731) (lf 102815008792731)) (node (lf 61028197523471) (lf 7748542331546732412970) (lf 61028197523471) (lf 61028197523471)) (lf 2040041) (lf 9371765728147973521432)) (node (node (lf 1035927981531660455) (lf 7748308128972945932302) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 122609976631447) (lf 3473693) (lf 7379517371482252951582)) (node (node (lf 1417385) (lf 1044928579017981972) (lf 1417385) (lf 1417385)) (lf 14832853149) (lf 3514795) (lf 8043591159733843034158)))) (node (node (node (node (lf 10134610055) (lf 7896134304032744914996) (lf 10134610055) (lf 10134610055)) (node (lf 1499191) (lf 1071984262045827092) (lf 1499191) (lf 1499191)) (lf 17114587351) (lf 3187075)) (node (node (lf 10035389081661512728588) (lf 8781343808202534502408) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 14027399305) (lf 8781415881189735350308) (lf 14027399305) (lf 14027399305)) (lf 1135039063399415980) (lf 6715326495137909162008)) (node (node (lf 85837127663781805736280076) (lf 7453223273088327909388) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8781650092016033906830) (lf 16980599021) (lf 7600833263271384809500)) (node (node (lf 163830319906859) (lf 8560036925811680657422) (lf 163830319906859) (lf 163830319906859)) (lf 16711885001) (lf 3457327) (lf 8043699242826365239336))) (node (node (node (lf 900803498022609030) (lf 8043735292514105196622) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11585104751533025091610) (lf 6272640665065582018582) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1777873) (lf 7600743184681767469072)) (node (node (lf 47830836387863) (lf 7453250292487068925960) (lf 47830836387863) (lf 47830836387863)) (node (lf 1053962173263995018) (lf 9224317882944665042980) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 1974385) (lf 7379454317788934766616)) (node (node (lf 122056462221454) (lf 8781415867995595816972) (lf 122056462221454) (lf 122056462221454)) (lf 5839167571) (lf 3318163) (lf 9297978754052024352796)) (node (node (lf 11068316684945203691532) (lf 747682203089190932) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 122610245066955) (lf 3211591) (lf 6862999537914772619308))) (node (node (node (lf 3020038157) (lf 945846090358997028) (lf 3020038157) (lf 3020038157)) (node (lf 8523341879) (lf 7748371185964799000602) (lf 8523341879) (lf 8523341879)) (lf 62129453998121) (lf 7527028265980833103888)) (node (node (lf 10268885128) (lf 6124958620587021942796) (lf 10268885128) (lf 10268885128)) (node (lf 14027432077) (lf 9224281855247157641254) (lf 14027432077) (lf 14027432077)) (lf 16711999671) (lf 7822203197156533583896)) (node (node (lf 1324087980348211239) (lf 891790796242714638) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 1745107) (lf 3277079) (lf 9371909845535072895004)) (node (node (lf 61026049777679) (lf 1071946878649925652) (lf 61026049777679) (lf 61026049777679)) (lf 6241869901) (lf 3293523) (lf 7822347323339725979692))) (node (node (node (lf 25840603766799) (lf 891787497707831304) (lf 25840603766799) (lf 25840603766799)) (node (lf 127007486189767) (lf 8707809043382299934746) (lf 127007486189767) (lf 127007486189767)) (lf 16846250187) (lf 8043699229632225706000)) (node (node (lf 120409073885339) (lf 1125976880844013580) (lf 120409073885339) (lf 120409073885339)) (node (lf 131405666967751) (lf 8560199086184591867974) (lf 131405666967751) (lf 131405666967751)) (lf 8523833435) (lf 9298122867041077215256)) (node (node (lf 1384489) (lf 6272586617472006963214) (lf 1384489) (lf 1384489)) (lf 122609976533143) (lf 3178789) (lf 7527172388865490616350)) (node (node (lf 1974441) (lf 909835981346619412) (lf 1974441) (lf 1974441)) (lf 14832738461) (lf 3309929) (lf 7822338317239982850094))))) (node (node (node (node (node (lf 9799024774) (lf 9371900848231422787630) (lf 9799024774) (lf 9799024774)) (node (lf 12550840467) (lf 1126008766681628692) (lf 12550840467) (lf 12550840467)) (lf 8523604059) (lf 3244399)) (node (node (lf 1216014783430770703) (lf 1071931485487005704) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1035945575865442438) (lf 7305658340891777351716) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 68727060930605) (lf 9298122862643030704144)) (node (node (lf 8043492070650799079562) (lf 7748308127873434304524) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 113813078204559) (lf 140204578791611) (lf 7600770212876601507868)) (node (node (lf 57727112224777) (lf 6272631653468280750094) (lf 57727112224777) (lf 57727112224777)) (lf 5973401685) (lf 3309863) (lf 7600833269868454576168))) (node (node (node (lf 13356032135) (lf 8043744285419708792884) (lf 13356032135) (lf 13356032135)) (node (lf 12282290327) (lf 6051225692985136201750) (lf 12282290327) (lf 12282290327)) (lf 778333) (lf 3441021)) (node (node (lf 936828446616682632) (lf 7453223270889304653832) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 50033081294923) (lf 8707755005684329529380) (lf 50033081294923) (lf 50033081294923)) (lf 69826438094895) (lf 7822131139562495524888)) (node (node (lf 1302559) (lf 9224110704167666089996) (lf 1302559) (lf 1302559)) (lf 5436416017) (lf 17114816751) (lf 6715398554930970476572)) (node (node (lf 129205167055019) (lf 738672804676943892) (lf 129205167055019) (lf 129205167055019)) (lf 52232909905947) (lf 3424567) (lf 9371873823335123632168))) (node (node (node (lf 10403029131) (lf 9371909876321398472788) (lf 10403029131) (lf 10403029131)) (node (lf 137451504222362) (lf 9224119716864478986262) (lf 137451504222362) (lf 137451504222362)) (lf 1908967) (lf 6346382602065745772560)) (node (node (lf 1252047979033067543) (lf 7453376393276635529224) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12249124504285802504204) (lf 9224443983734231646244) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 1007699) (lf 8855193843688383250456)) (node (node (lf 1351717) (lf 7748542315054057996300) (lf 1351717) (lf 1351717)) (lf 119861130461395) (lf 3514795) (lf 7822338307344378200092)) (node (node (lf 130303739125901) (lf 1044919782924828692) (lf 130303739125901) (lf 130303739125901)) (lf 138003407855819) (lf 3375433) (lf 8043591158634331406380))) (node (node (node (lf 42334217805837) (lf 6124949611188743929864) (lf 42334217805837) (lf 42334217805837)) (node (lf 1056829) (lf 6272640667264605274138) (lf 1056829) (lf 1056829)) (lf 1117024664621465800) (lf 9371720687753653223440)) (node (node (lf 1269787) (lf 675616911396077580) (lf 1269787) (lf 1269787)) (node (lf 130306960629901) (lf 8781695105466144456742) (lf 130306960629901) (lf 130306960629901)) (lf 139654621610166) (lf 9297942723055982067736)) (node (node (lf 100616656707719) (lf 1071934784021889038) (lf 100616656707719) (lf 100616656707719)) (lf 48934106587159) (lf 3195163) (lf 7379454321087469649950)) (node (node (lf 131403384971431) (lf 945847186716147732) (lf 131403384971431) (lf 131403384971431)) (lf 6241820701) (lf 3359063) (lf 8043735273822407524396)))) (node (node (node (node (lf 172045) (lf 9371783757939645825076) (lf 172045) (lf 172045)) (node (lf 12483739794) (lf 1071967769371164692) (lf 12483739794) (lf 12483739794)) (lf 8523604047) (lf 3457393)) (node (node (lf 7600770206283894702214) (lf 7748308125674411048968) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12101532535098593320968) (lf 8707610890496253411364) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1639371844329504812) (lf 6198808653873847435288)) (node (node (lf 8043618172539877081226) (lf 6272586616372495335436) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 122609439662223) (lf 1144052860663316666) (lf 7379454319987958022172)) (node (node (lf 128104447402121) (lf 8707601871202370748430) (lf 128104447402121) (lf 128104447402121)) (lf 5973385241) (lf 3244331) (lf 7896026211044618059816))) (node (node (node (lf 2751602697) (lf 7822338323837052616762) (lf 2751602697) (lf 2751602697)) (node (lf 3825639465) (lf 7305649325995941199894) (lf 3825639465) (lf 3825639465)) (lf 1056857) (lf 3408255)) (node (node (lf 1269907) (lf 8781388844198808289288) (lf 1269907) (lf 1269907)) (node (lf 120410416455883) (lf 8560199067492894195748) (lf 120410416455883) (lf 120410416455883)) (lf 140203907735787) (lf 9150296712871999160344)) (node (node (lf 52228882882575) (lf 7748380185467472363532) (lf 52228882882575) (lf 52228882882575)) (lf 16174948559) (lf 1056893) (lf 9297942725255005323292)) (node (node (lf 1053944578930204810) (lf 909809593067159572) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 67626072629275) (lf 3350935) (lf 6641611587432091074604))) (node (node (node (lf 11476787339) (lf 738667307118895116) (lf 11476787339) (lf 11476787339)) (node (lf 4094074925) (lf 8560235088593331830806) (lf 4094074925) (lf 4094074925)) (lf 16040911047) (lf 7526974222785304559632)) (node (node (lf 7896026202252887867526) (lf 7748542312855034740744) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14832738507) (lf 9224137740059081523238) (lf 14832738507) (lf 14832738507)) (lf 16711852213) (lf 6420241640352802766872)) (node (node (lf 99517413531813) (lf 8781596011980690964492) (lf 99517413531813) (lf 99517413531813)) (lf 1744981) (lf 3244303) (lf 7896134290838605381660)) (node (node (lf 130303739076749) (lf 747687700647411732) (lf 130303739076749) (lf 130303739076749)) (lf 8191345281055680184474) (lf 3293515) (lf 9297978762848117375020))) (node (node (node (lf 112711552966797) (lf 6124958618387998687240) (lf 112711552966797) (lf 112711552966797)) (node (lf 1736904) (lf 7305676349792728727578) (lf 1736904) (lf 1736904)) (lf 16040960235) (lf 8043591143241168617488)) (node (node (lf 1270064576834289691) (lf 765688905285664780) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 43435743043599) (lf 8707755008982864412714) (lf 43435743043599) (lf 43435743043599)) (lf 2039929) (lf 7822239225953552613400)) (node (node (lf 127005338427527) (lf 6272568603073497448462) (lf 127005338427527) (lf 127005338427527)) (lf 12617996333166656897094) (lf 3375389) (lf 7379481342685233922078)) (node (node (lf 1433769) (lf 891806189405683732) (lf 1433769) (lf 1433769)) (lf 14832853205) (lf 3375457) (lf 9371909854331165917228)))) (node (node (node (node (lf 10134560903) (lf 8043699249423435006004) (lf 10134560903) (lf 10134560903)) (node (lf 1387141674337476628) (lf 1071972167417741332) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 17114587355) (lf 3408249)) (node (node (lf 7600842271574514024582) (lf 6272586614173472079880) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 13490512009) (lf 7453250307880231714852) (lf 13490512009) (lf 13490512009)) (lf 139104127639757) (lf 6346391613663047041048)) (node (node (lf 85835946946058649289785356) (lf 6125057699778824273932) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 8191291231262545068174) (lf 14020102025499227422780) (lf 6641602571436743295004)) (node (node (lf 1400875) (lf 7305658328797149446158) (lf 1400875) (lf 1400875)) (lf 14564384921) (lf 3391789) (lf 9150485872852442087464))) (node (node (node (lf 110511187435657) (lf 8043735291414593568844) (lf 110511187435657) (lf 110511187435657)) (node (lf 34638576050203) (lf 8707601875600417259542) (lf 34638576050203) (lf 34638576050203)) (lf 1827025) (lf 5829855753602429288464)) (node (node (lf 46732801187861) (lf 7748380183268449107976) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053962173398221003) (lf 8560235096289913225252) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 9372026984762366017710) (lf 6420223625954293252120)) (node (node (lf 999886538786652302) (lf 7453250294686092181516) (lf 999886538786652302) (lf 999886538786652302)) (lf 14027399313) (lf 3219847) (lf 8043591149838238384156)) (node (node (lf 24741897609229) (lf 1071939182068416532) (lf 24741897609229) (lf 24741897609229)) (lf 121510733439179) (lf 3522881) (lf 7822203208151649861676))) (node (node (node (lf 13624500363) (lf 765702099425329185) (lf 13624500363) (lf 13624500363)) (node (lf 8389107757) (lf 6272631660065350516762) (lf 8389107757) (lf 8389107757)) (lf 15503777959) (lf 8043483056850111528976)) (node (node (lf 13745439023113) (lf 8781713103371979554824) (lf 13745439023113) (lf 13745439023113)) (node (lf 121509793849485) (lf 8781541983078813581350) (lf 121509793849485) (lf 121509793849485)) (lf 17114800359) (lf 7379481339386699038744)) (node (node (lf 12081004709) (lf 738668406630416398) (lf 12081004709) (lf 12081004709)) (lf 1531274456747122708) (lf 3522833) (lf 7896161312436369653788)) (node (node (lf 61026049810471) (lf 945846087204503572) (lf 61026049810471) (lf 61026049810471)) (lf 9224371956382669815962) (lf 3490125) (lf 8043618180232095678508))) (node (node (node (lf 918828892453707914) (lf 738665108095533064) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 179225630408775) (lf 7748524308352129875994) (lf 179225630408775) (lf 179225630408775)) (lf 16846282987) (lf 7527109330774125920272)) (node (node (lf 120407194837147) (lf 1044912086343385100) (lf 120407194837147) (lf 120407194837147)) (node (lf 100949364644900102929465414) (lf 8560199070791429079082) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2040025) (lf 7600959361861928157208)) (node (node (lf 1035923583082487942) (lf 8781325797102559870990) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 14430134471) (lf 3490077) (lf 7600878300367170224158)) (node (node (lf 1417361) (lf 1062942977795899412) (lf 1417361) (lf 1417361)) (lf 14832804045) (lf 3539297) (lf 9371756733043346669614)))) (node (node (node (node (lf 11208351879) (lf 8043708256622689763380) (lf 11208351879) (lf 11208351879)) (node (lf 31339772698647) (lf 1126027458379579412) (lf 31339772698647) (lf 31339772698647)) (lf 14967038111) (lf 3219847)) (node (node (lf 10035389081661512712200) (lf 9224065665972369047560) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 14564270217) (lf 9224137738959569895460) (lf 14564270217) (lf 14564270217)) (lf 1080994218401956012) (lf 6862900447727854010392)) (node (node (lf 85837127663781805736230924) (lf 7748371178268217606156) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 5436465229) (lf 139105000063196) (lf 7822194192156302082076)) (node (node (lf 163831125213227) (lf 8707610878401625505806) (lf 163831125213227) (lf 163831125213227)) (lf 14564270233) (lf 3391797) (lf 9371864816135868874792))) (node (node (node (lf 900812294115631238) (lf 9371900865823608832078) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 94905178124558541550600218) (lf 7305658333195195957270) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 122060556402896) (lf 7822104113566684741648)) (node (node (lf 47832447000599) (lf 7748398197666958622728) (lf 47832447000599) (lf 47832447000599)) (node (lf 1053962173398212746) (lf 8781695104366632828964) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 62129856946281) (lf 7600815246673852039192)) (node (node (lf 270367) (lf 9224137725765430362124) (lf 270367) (lf 270367)) (lf 6107603027) (lf 3350935) (lf 7527109337371195686940)) (node (node (lf 11068532865973856010252) (lf 765696601867108372) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 138003676356819) (lf 3227975) (lf 7527082324569524437036))) (node (node (node (lf 5167521805) (lf 1062939679260966945) (lf 5167521805) (lf 5167521805)) (node (lf 8523341871) (lf 8560027925209495666714) (lf 8523341871) (lf 8523341871)) (lf 1621361844068098120) (lf 8043537100045640073232)) (node (node (lf 118757524684936) (lf 6272532573176966791180) (lf 118757524684936) (lf 118757524684936)) (node (lf 130306155323533) (lf 8560235097389424853030) (lf 130306155323533) (lf 130306155323533)) (lf 16711868599) (lf 7895990173451506008088)) (node (node (lf 161631296618535) (lf 909805195020632078) (lf 161631296618535) (lf 161631296618535)) (lf 1777877) (lf 3293463) (lf 9371927859933582409756)) (node (node (lf 11142328850567594819598) (lf 1125990074983677972) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 8389369947) (lf 3375445) (lf 7896134299634698403884))) (node (node (node (lf 43432789811215) (lf 909801896485748744) (lf 43432789811215) (lf 43432789811215)) (node (lf 113812943986823) (lf 8781596019677272358938) (lf 113812943986823) (lf 113812943986823)) (lf 16846250155) (lf 9371864802941729341456)) (node (node (lf 102815008776331) (lf 5682272791614206427148) (lf 102815008776331) (lf 102815008776331)) (node (lf 114912858267791) (lf 8707773038774536716358) (lf 114912858267791) (lf 114912858267791)) (lf 8523833403) (lf 9371909843336049639448)) (node (node (lf 31338833174565) (lf 7305604285601620901902) (lf 31338833174565) (lf 31338833174565)) (lf 14967038103) (lf 3162407) (lf 7822347315643144585246)) (node (node (lf 1974417) (lf 945864778902454292) (lf 1974417) (lf 1974417)) (lf 16980353181) (lf 3342697) (lf 7822347324439237607470))))))
set_option maxRecDepth 524288 in
private def p18080 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xec42e482350a6e083c2ac821d0185057600680090016057410e8b5b04150b164a5823b88f6110a0d1c1cf005e00b409482f701ce051403d800b001223bc11d8005034607741628955060b11ec21442c5805e00b4121820f043a2d8211dc00b001223f40edc47f04860dbc0f681ae837b073c017812905ee02e40058009074606f41d683af16ba23bc2c2815900f6002401581db0476001c1748029060a0b140ee8b728b7b021c2aec58306ef18542a742c586ee253a0edc377128d06f61d181cf005e00b409482f702b2039c05c814500f6002c004802b03b60a941d58b5d058a15740d181dd11fa2d7423f82430a26083c2718527069a253a0d1c0b900160024006815d043a06f410781a5034604d43b5455d8012002c5ae802f005a056405c802b0aba090c1b7820f03a608740ae455d86ee2542162c05906ee24e20edc12900160024162855d03b6161602b88f283b7002409482c50b0a15740ed85a983a60dba2c2c955129a159e23c84288abb24fc49e89370a6b11f4214c44d0885076e09481db005e2dca0edc00b00120ba447981db00ae23ba162c02f005a002c00481dd02be160c2c285390a76153c2ae8087018a0ba417a836311e6076c0008057058a24d20edc1db0477120415f41db927e24dc23e82be839f00b409482f70222026403d81cf03a607740ed8081085214d411d8111001600341d882ad046a172429b8559018608745b6423b805a051411d82ac86d70dac1b384308477002c00485c90b9a14dc29d85590ad208ea29ac3a307560ebc2b38005009200b4018800b13f614d413b85c10a7615740628363069a27ca2b3c159017200c404c800b001a00ac0388073058216a42b382770b7a14dc2e482a88ba7149c22684ec8b530714215836f157a0dde003837700510dbe23f836e86ef0ddc1a64567801627ec29ac49308a627ba249c44308ee27e2248c47b085f113c221423b81de030c126823b16ae18b42d444298222002c0068b6f085110ae05989d6885301c40398427038a0b4c4ea442785a627c21b7c2430361099e229822188ee110a0e7c02f02522dcc2b3802f005a04a40ae821d05ee044404c800b001a0ba41108b6705e20bbc1d7815f0b0a14ec2ae80c506c60dbc000804904ce01e416281ce86df01c40398267038a071c5538ac3158a114c21341cf952a073c577426785ca27da110c02f0856088412c82670ace0034004800b028a0bdc017802d025205740de836f054e124a213c52709d90dbe1f0800d0012002c0a2802f005a05740de811102be0ba4016809b028a026400485850a76157406283630ba62cd4000804900962bac162c453050d08862b383e1001a0024005814505ee00bc016812902ba06f4110821f02222da45ab811f0a9615c42ba85e70a8215142d985d516be00bc0948b730a6610bc214802f005a04a404d80990016002400682c5084e14d4300849116ce0dbc2ec80c486df0bbc1d5836e858b0a9c1624b73810e2dc62a785390b06057a5b3cb6f00e201cc5b381c5038e0b4c5584b6f8092012c4f84567805e04a45b7824d0acd2dbe17b802f0252159c004800b028a00bc016815d16ae152c2d48221043a044404c800d046a2db411d45258a5a103c2924b6d898e083c00280b300e227cc0e289d68acf159c0774b6b8a5a14925abc56f0b622d5a5b4c52f07da09a408f85b30b3318942b841bd84aa06f42cb85990a8215142d9857516af2d5c5af4b6796ce073c16c8a9696cf0b4c57c4b65839e055a1d8c0ef0ad214ec2e682ac86d30db41b483b1086217a431685ee966b2d9403945d388120bbc1b484310be215042e982c50925159e59a856696cb0b042494b63809207140384b618186157429d858502c12d7e10f822104d12d6e10d88ea8b17162c30e8600909b2cbc1554613846a083a17bc2f7005e13260ea8b35091b16340ce42f7805e00b409481d502ba088410f8111028a02640058009001a06cc12a82f7023e15c42ba85410a8a16cc2cc8269037e14bc299884d00f20b04246842b8c0214d4213c57f02bd0bde094802d005e07540ae821d043e08845ad80c504aa003400481450366026c04c842708560f8413485b10b66152c2a086130c56165c0df815f0b02160c29b85390ace17242a7860701de021c11a82390a420bdc1b684c896bb02cc47a42f787c20d8c088800b00120bdc25484bf16ba23c447b84f508a613aa5aec071000a083a5adc1d5005e17662ae853b0b0a057a17bc42708560fac13482ab0b6e0bdc2a485d896b3167c2d085410a8616cc2b9826916af10ac08f415d82ba030c2c28b558c1215725a9c0b3000d2d0e5a182768b8717b42e14b5183aa068229fc53f0b292d3e1568b4d965e06825a5c53f0b112d262c4827b168f14fc2e24b458c3e15325a1c5c30bda161a2e5c6150b952d061698270967f044c0764b3d802e001a2eec5ed0bb9176e30485da9677075c0ce4b3983ba058a2bec61d0af92cde0508015008a024259acb0b02bd2cce0228b2a96632cb41564b2f8b262cb62f685ce965700840034b1f963e083a594c2ed164f0ab413d8b2596261722591c35d04e12c86059820e963f08740b14b1d81562c6e00e80069633011458bc015000d2c5602280069627187c2de458f8c2a163a588cb07161f058c586c58d1617187c2c04b0985da09ea583c1d70341) (ReplayFast.packedGroup 6 0xf641fa83f90d561a9c1aac40306a9153e135807487d30fe41fe827080df0ff40378122831b06343514355870e0cec21883550be20b1e31285e082e7151c2f9843080d704a4016802b001a002404d802f01ce01ac1b481730d1a1a5409083fd07fe07d435186b10d2e095c1f4418d87c612241634069865a01a4003827f0916063415182d3086a0c5a245c27f00510fa61f4848b058f06fc163859b0bea175a2a6c26916d614f62d884f18c5a18aa246c2af079d05ce07380b902e5121e36b80810ded114655e83ab156905d6312859e82bb14c41ab85e10a82185c278406b82ba04a405c802d005e002c004800d005605d41b4869508a200ac05c812900d60da40ae802d02ea00bc34a84f902220264005800d090e1a540888b630919121e0fa81fd00f21a5c35682e305ca276c28f8486891b13e407382470d3e062411c89e080d701ac0ae80b9005a00bc0058009001a00ac0ba848c890f121c358445788ae110a29dc471094114e6238849388aa110a246c1290172037434a845191d60624476442788e2127a202c15711d50da605c80dc8433047c10c857303cf186c2d0419b88fe110a0bac0e702e701ec09a416f88e2110a0a7c76f0ed61a62035c15d022204a404c800b001a01ac024807100e6071416089df139e0dbc16981d303ce27544ee82f10c01030e1ae834a80d705740888129005a0264035814f000a01c403981b302de0b04001800b001a10ac4e889cf05a6275415585c90b9e14dc29e85590b260314061819d06da08740e989d308ae05ea0b7c2c1025200b40b782ab0b92173429b853b0ab215a406180ef043a08d40ba416f836604a40058173084e05bc11a8175043a030c2ac8537091905d610d820882df03bc0cd85690c1216420a7c06b022204a4016807b029e0da420280e7017200b4017809908a2087406185590a6e17240ba813502dd114604c820f046a03bc2b4853b0b2217340ba8235001600340d9885886d3053c035811102520da2202c0810b090e9e2e482ac86d300b404c83a7043a030c2ac85370b920da21d3c099041e08d407785690a7617341b4c1c902eb01e40b5c2c10555053e006814f02d6012c0b8c00b13a905be0f681f50ec505ae0a7806b02ba044404c807100e606cc094802d001a0b4c0038a9715122ad40b7819d02d607640b88221156505be2c685910a6e14ec2ac8569018603bc0b4c21d0c25053e0ae8111029e012c00581c902e901ae0ae81110132002c074806b010205a400280b300e201cc0d982c102e60eac0b789f282e70b4c4f28a1113e207640b28a0e82d305a4035808101d20574088812906d200040b9808103a600b404c800b001a27440ec83a7043a030c2ac85370b1a172422843a793ba0e9c4e7417382520444035808102d200b404c8173043a030c2ac85370b921012228c19f055206cc1608078880b072403c82c1055105ce094811102ba0e8c074806b010205a41d583690002074c01680990016072403c82c1080a278449e8172880b074c0ec82a90b9214dc2ac80c506c60d344f38a17074f11440bd43698132002c006807100e606cc160814f13a205be1548b2f033d05a6035815d001600340b4804b02de05d45448a97156a07640b28ab282eb054c0c489e482df002c006816e82d301ac074815d022204a40168099001a01c403981b302d205ac10e80c30ab214dc2c682d3033e2a5a0b5c1d305a62a2454b81d903ea2acc228817482d304440a7c099039201c2035c3e101d2057408881290132002c0358003000a02cc038807303660b040a783ab13ce286430082f1142e059623b84510885053e094802d0136051400582d31412279442a89f1074e066c2c685370a9a156404380c505d20d8c1b4893513f901ae202816b01d2057409480e7017200b4017807b001600343be821d018615642ad85370a7216342a78087054e0bc40d089e113a201ac0a98169092627ea035c06b02ca080c0a7879082cb055409a81650ee11df620283ab02d6000407483a302ba044409480e7017200b404c807b0016003409a877d00f20b044a689d1034218042c682e905e20bbc29b8559018a0d8c1a68a8b15762a8c2288286929b086c105493d831227823bec031005a002c006802b036601ac0e4877d054e021c2a685370b1a21660cd89d08efb1a8c3be876b873e038a202c16b009600041f080e902ba04a407380b9005a026c0a2807b00160034015816f0ed62a2454b88590342163429b854d0ab2021c06282e9080a0d8c1b48aa1126b115c143476b81ba04d40a981ef0d3105be0e489d482d70f84074815d022204a405c802d005e026c0a28099001a01c403981b302d6066c2c685370a9a156404380c506c610141d1800705a605bc1d582ef069a07245458027154505be0e48a8910b2009c1b48aa082d70b04073807b00160b4c003876b13c205bc0b581350ec51dae00589f113c2009c30082f105de124c5794601810e176615482f78a9a187c2e442c588aa114c0148006839f021c0dec3770b7d068e23b842882bb073c017802d02520bdc0058009037a068c477860102ba17640ee808100ae16144a5844d058918060058009098e2d722f3cb0b0b9117660158009001602e417b802f005a04a40e788ef037a056403d815d03ba02042c280070052002422982c50bab12042214585855a)) (q (ReplayFast.packedGroup 6 0x199a15ac06300ca1c92157c4530885094e22384428463015c00342198152081602380068357186c2b2418d8892110a0b6c55904d1059e2a385e282bb18b42d2412f8b0a0472096c259023d048e2a2855482170a8413641098a92155a07fc141043103ee2a2860e81f302ac59e40f18652130204cc6250c4501a6122806880f70134087406b8b122d1c13c402f809a001a016c585023d00a603580f1006200b4017809b028a026403d800b005600a41b486950d7a01f403f86b70d7e02e407f812d0d82042c21a843907261b0c060855b0d761b1407c81ed021203ec003816d091504260848123056a0abc03a412d87f20484092804703da153a085c6c1065a04b408586c50ab61b0a085c32d083604ba07fc53303e61b1a079c04700e900a60788031005a00ac1b48029090501a6057820e805300ac00680090016026c016803101e201ac1b480b901fe01a4079843508720e4c1ce839903de01f405c814500f6042c36f86e50dba030429882c50ab61b8407c802881e707bc03e80b9028a01ec08583e90dbe030416280f30dba0cb409686e10ab614bc29886e7099a1b92034c1ef00d1045e21881170a41053e2188b6b022f13c42f74069828a026403d810b022e10d421c8393073a0e6435486af0d4e14c42ad80690d5500a601480fb056a0422034c0f90d4e07d40fe86970d5a01a407e80fb0d3e1604125818c80d3048c084804b00d201d207cc0f90241045e19683e90d52045c0a786af0a6203cc353855b025a1aaa079c3f9024204940238205005303cc00381670051053e19684cf025a133435386ab0d6214bc2ad411787d21aa41b5832d022e133c210812f84e20ff421f40ff80560034004800b013600b401880f100d60da40a781ef01fd04b61fa81aa81ff01f405c814500f6042c369812d070a10d421c8393073a0e6436f86e50dba14c4118855b02ba1b841f186d9055e03fa096c32d00fa04bc096814504a61b9429883e90dbe0f641c5843e87b30fd41fc86e10ab61b721c5c38b046214c421086e903ea07f436786e3049e09a42d885b30b6a152c2a085430c56165c30c8b6b037e12fc279425380fa04bc096814500f60fa436f80c101ea0b1437084d90dd214b42ad86dd0996094c373414f8056002c04d802d006203c4035836903de053a13fc1190a49053e34d80b9028a01ec085814f04fe0e1421c8393073a0e6435486af0d4e14c4118855b02ba1aac09083e301f203ec2c086a284ff1a6c19683e90d5209fc1ec86af0a6212921ecc4d901ea1acc355852d080e097c2ad86a709961ac4129c25307be13ec29085170c5618b4310427f87d21aa413f836b8d5e14c41ec832d06d509fe1968465054609fc13e817b03ea055c0ca44a5894a0f6421f44a588021084359825f046214c40fa81fd0d2e1ab412784a50a990fa6196841b07d210fa1b5c43f084213a2084c349079d038e040807f0d3101ae078806b017200c4016802f013605140058009005604241b586bd0ece1c3c071812f070a0e6c1d087950f2e0f9c298859086d70424078806b017200b4017809900160024006802b0ed61a5403e86b706d6166c475436b801a002c2cf81ed06d5167e4dd859b83da054a084c0f1006200b42cd8109090506ae20a843e8213166c07880b9006200b4015810903de042e2cf8570821306ac078802f013201ec0058009001a07d41b588eb031203d44768109046a090447781d502be2c345a841098216001408440f5865a10542ca80f501fd167e040807f029d03d607a8399087d16561f783f104e1160619880f3082a0abc18b45718d4a01f436d453d8b6609a229bc4bf095512e62ca8b4704ed121e06086ec89071a8403e81ef0dad06ae2cd80f100d600c4016802f0132002c004800d005606ac17489bb11d207d45b1807100f226fc02582c113860aa42e485370b0206244de840583aa057a07fc32d01fe10fa162c69d00fa1b520d5c099017226ec4748b63137e07bc0c489bd03aa053c03f86da823314f413440ff85260c5a07ac2af04e103ce13f800681e3166c05c8031005a00bc04d8145013201ec0058009001a00ac09a813d086610d421b8419083e108c21280ff01e203cc07a820d02321af436686c50d861afc296855b01021b0435b81ed0a9e049208cc0b9013201ec0fa81fd03de121c08c82c509c904665ad846500ea0a8c26682d308a60b9428784b90356120c22140ff817201ec09e8425083e1064200859b00d600b4017809b028a002c00480ff080a1a3c36686c50d8614b41f0855b02321b042b885410be210c41c584cf0d9110160068009001602e407f809900f604d40fa8b5b06d7011c038411788ca0a8c22984ec81ff02e403d813d084a107c20c84010b3601ac016802f013605140058009001a0dac20280ff0d721a3c36486c50d86094408b40ff817201ec09a80af01fd101629685310e01045e1f0811707161612086c5490bed03fe00680090016026403d80b9026a04f407f841902190dae05c807b027a109420f84190802051420286b90d1e1b3436286c304a2045c29683e10ade15c42ad854b0a821b042f485f106d60ecc27d84cb0d95101603d813d083204d404c80ff015e0436086804703ea101207fc0ff03ea01c4202459b80560da22c8c1190b0b10c42b886250be1156e1ed83548ab316cc312859687b3) (ReplayFast.packedGroup 6 0xb5e1bd831a81fb03f409042cd859a0b5a4c0c5270a1525fe4c0898305da25fa5bcc3ab05552dde1148b75815e082a5b9c1d70d352dbe059820a96db08e45834269848609a24aac3ef07ee0af214cc01b05320a1216bc2d7087d183e27d82be827f075c30740db871e036a08bc13f022d122e025895484b3122c15d412d84b204b25b1c32b16c504ce168813288cf111c2334469888e11a20bbc01f02ed24f6239893c90b3012c42c436b80360daa260c3ed09812d9e2408b66926b013c49a484d889221325b4c0b306911ab624086ac87ff0ffc28f4b6780ae0af25b1c32d04d92d861ae826e87af0bd40ee853087ab0f5c21983d496bf077459c84ad16b715142c14b5988820b24136832d05752d5e2848563882e14aa163c45509d5036e05a80db06ae0b1c2b14b4d88e22d1e26b8442966b012c15e46658cca018c391485586162152237c46f08512cbe239804b05b20af258dc0b3069527de29389f68aeb15d404f4b118326054a233c4f508cd11a627a8468961f0bc40ec85e295df11f412949f788ee144a271c47d08850896059820f09c613620aec15d0449255616986ab057a1dc407a826c8f2f1e5c4d343f587ea0482017c015005d03961cd80e482ef07940bb495183b212aa373c4810dcd25361af8361087d24f616882bc926b11ec0f481b085ef0bc40ee82f68a2311c428e85108c5b0a5c316485985a60ae20aac15703ea055242ac479057d04ce30b84150579049610d8154820b04742ba809c812b141c29540938126000404a407b809a04cc03d80a9020a0fd4092484d8532006c141479792ae04a44dd4041808200ec1c98337087d0dd6212813c869b005c0694135816604d409d837508320d323cac2d304d905e60bd81ef02f11df61cc839105091dc6028830705751dbe23c830b05751af635e860a8ed716fc13b4767884a04ea387c3f30a3d1c16223819a896b12d40f984ba891709c415e826d073210541f7848a89f7104c27d470188f606b237bc3fd024915b62b685d08dd30fdc21f46e780ae0aea27dc39309f51b9617882ac8dc707d40d646e185e20bde15682f7010d1ade24086b68dbb170c2fe4335866a131236dc41f026d1586064827b0ac2171210cc01704311b66220801b052e0f7c137828505060b8c1958391083610fa36bc44d0a4e1392369c419020204e2367c0450142048403945fb88ee17ea056c0ad06f20d2230bc2d10c2d1b361d080e481a30e8407040cd819a000c06846cb85ca09b2364c07703ee01ca363c4c503e6070c0d645af88c216bc24746c585a6042a08bc41104c2045a349c70901761a4a348c705017a1a42291c4f10a451b06050803c8aeb048c2ba46bf875e08e45a746bd8a9a021a35cc1290bd306842f480868d6f015c0d746af8096001a356c05703611aae02582d3057509d658982748d530b041ef46a384c2148234fc25d0a4104be031812e8d3b2d34154469b8306057a2ffcb4b0bfd178e2f182a88d2f04a4043468f83ba057a316c01b050918ae057802e8c4b011c218c01b000d026604c84308c472cc42c9461f89e22daa30ec0fb0c65186e239804b05b20aea30cc01902ed185e23982ba8c2b0144003461386be1846149826e81630f2c058834a88d70a24235460f841a082c11a821d1621182617682a88c0f108418a4605921a01144bd4601813214f22fdc445088516be0d985ae8bf3113c14145f7873603822fac28d04ed046608c85228b4b0a5c2d245e38bc617422f9c53f0c1917c6150826e85fb0bf42eb459185de164413b416b874605aa2f7c29504d90efe144826c87730ee41df843e8bdb170c13d45eb897e11822f4c54d0b25178e29f819c8bc30a5c13745d785220a0a2e7c1d9033916f60ea81628b732c3c0ce45b785820d3c13845b5846a08222d9c1d5033916c614682788b5f05f40a945ab85c609c22d3c21d00d1169617482828b4302ac113820e8b3f089c034459d8366055a2cdc245015e08322cbc04d01522c6a2c8c2a90a930a242a442c385860aa22c4c2ef04f500b60a0802c825b050409640ff84a203fa2b8c14116b1038e0718570898314bc260411d8282047208dc1410235148629685208a4714b4291409f828a027a04ec1450139036e0a180da81b3050c06c45158a5e14522bcc5b90af115b62d7856c8ac316bc2b0456b8bda15aa2afc5ed0abd1616308859c8b03186c2d3457b8c4a17aa2bbc6250b5515a630485688ab7187c2fd45338c3a17e2218c5f1086104c609f813081e314cc07842698092156a086c269086204342db45658b6209a218ec045014201d203dc0a9026601ea18cc31d086e0c6221ac04f0869156e23a81c7035d156659282ac8aaf079400f817a8aab060c0a64551843a0d8c298454f8b7a058a2a6c5ed0aa1152e13d8b130b191526160826c8a8f09ec25585bf0a8b18543034543803a02a409980d28a83187c30245319692058a28dc2c303761466426819e84fb09f41364517965a182a27dc33107e210fa279c0d3019a005c07244d981660d32260c2590a3112961c9841b09170cb421f411f82820954030811e8907012c15c4465872e0382035c06b02c110d60f281b087d3012400343d985a6012c039412d87da04b41ec851a87bf0a5c13643d98c520e2e2fa857686d70a5c02043698a9215ea162c239033d0ad615a865900ce))) (q (q (ReplayFast.packedGroup 6 0x2c52163c229058d12e6023810e831f170c5968590807f063c01f44b3850e175c61443f7824e0d8c069409588a60a1c2768421096602520bbc1770ecd0be602582f8825f0c94097432b882a0cac21f439188361ba214cc2990be20f7c426839107ee106c14d843e896f111c27244b588a6138a1bec26b0d9d0a061be83030501129e23e894d04d60f0415e444b8b5610fa01fc44b0c32006415081f1007d0fb6172810a87bb11341ee43eb84860efa083c6f7020d0f8e2e782f509710b66597861b082a0b6442f8b6304e20e642ca843e877f1ab40f686b6849b149c23b84b4826b028c0394101877e09da056c0ab020204d4056405380a6076a08cc4070a5a0504126811887c3047c030857487bb149c23b84b687b711f460d41198a020462098c4110106129c098409982820fb404c84c084c7098c1ee874707b61d2a1eec3dd07c61d62131c3e707d60f8441b410584c6041234ac6950eca1b0c06086ba8ecb02ec05e878e8d2b1da434a80bf0ec92fee4cd8bfb1595089e2258023044e05e249ec617127a03d442f4c2996822ff442c4c2781ea0af212cc47905a60962573c2ed03ae2d3a1a5c35d0695214e17a81dd10a5061e5738187152130964408c23898e2222610c24d04aa09443de4c1f829203fa60ec9db037623aa60dc3bb057930662c9856b01d908fe08e823f037606dc5624101815a0de4608810109b105de0bb84250a5711fc23d852a982f0904107429b86560a6c136434986ba0d222f4c1d50bd1183e23e860e96932d240af4c1585220b26164826c98270084028828117fa0afa608c22b041d2156028885497cf15142c782f503b225440ce84bd17cd04ce0288132981f02ac115834c981b1a4c39d4c0b88fa124a604c2d108e6126a3b7c0510edd301e23f818c980b090c1074b7185e22fb242fc2d104d9214e5b880848a330b0428c46238b662c342de461588e20aba2c2c623033915c60eb82ed0bc5084e00a8614838311541148178827715c41094139933226841768996819f070409c813b003a033a0efc1df0b0a18cc5b5484f909e217c0db8852909f06e40dd884e82a706440a943ef83ae057a1e7c51d08e21444286841707de0f3a173c2e703392b7623f851295b711445328a5d0752296a228c451075e0eb45564a6994d22b9453583af15b529a656e83ad075229a256ecadd14d902b605980ad06f208ac1a680e5019916b6114845509d903ee07d85ac8acb0ba430b41c1815e02ac09c418983120702124c2490ac9300e1fc81209803015c1b74565845e15920e0c1c102a5055610d81548697000c1a4c34b06912ffe1ae8348930311dc4c04bfd87de0e4427dc413087d0d2e1a5826e859f13ec16784a5057d0d2e13884fb06951ba6137826d07221ba25fdc1d503b22b8a045c08b021d2fa60278b7e85730cb415c40db87ce036a08bc52d022d04b6297812c82ef013c0bb455788aa155a187c021061d06be23f81ae826711cc09946c1802a1b025cfc055173d0a6622482988dc7028400a803e8a17021c1d18235024e043a0f2c51d0a1505de22a817703ca1b8a307c051060e0084307446b97d211aa29dc51d0a752fe605589ac88d72c4c585827708d6057a5cfc47d173d2fde13c8b2516f12fd60eb815f08ba12aa5f9c46708db07f42364bf189ea134a2acc3ab05da15625f7c4470ba9055e10d81c902ad2fb61d582ac96cb086c5b24beb815626d2235c17d08d52fa625e84aa97cf06cc24f44d58a3a13525f2c0d7018d0c36229830c95bb0eac56e4be383ae2ef25f0c23916a12f7e20e852a97bb02bc535403b800600ea5edc0ab13552f6605789c68c1f0a0c307828697af02ac4d44bd5815626da21dc0ab14590f461fc86c8857310ec21b833107a20ae25e9c4c713d92f462638a108b5f12fc2d74369898e2992098cb6b02620da431a4771815626e2307c3070c1e1dc25e7c0ab135d07160e28156836311fc0d84bcd815628c25e5c4c7158d2f262638ab4978f0ebc15544e589ea13925e2c1290d790be623e82f88b3b086c2ce4bc388a6066a5e0c0ab015e26925dfc0ab015e289a2c5c1dd010d123e09482f117750b9e2c5848e85bf0b7c1734bbd837206721bdc1b306390c3e1bd830f050d15b6155856d01dd0c361bd830d050d2eee0ee86bc96f7028403942f996f60f041dd82f88d7b1af429b4bb9815e26ea5bdc2bf16f60af25dbc1d903410dc61b88284976b02cc50a4bb3830a057a5d8c0b314112e9e0598ba6974b02cc5d24baf866a07fc0fe803e975b0aac59282788ab315645c04b2785de2c9a5d5c4bf16b52ea605789c2863b0b0418e4ba7815628ca5d2c0ab136126ce05589b2974702bc52e41cf839e09da35cc2f503b21ae25d0c12914652e7e1e682be973b074c29b4b9b83b22e6617a8546972f06e42d9403b814200ea5cac0ab134d1b7613b86dd0bd52e4e006801311012e460098a08971f0034009887e9713000c5c441af848606ba5c6c42b1717002c4544b8981c21b025c3c01313fd037606e803a96b712ac5ad869a970b02841cf8419011d155e1148556873f000c002839e9707183429b4b8186da09ea5bfc1e306dd0e7e0508139011d09e61b6827881bb0374070839f007d2df6219843907050ff6038807507fa0482173c2e7087d0be602582cd087e0be415d4b7b86060b3218dc22b00d1) (ReplayFast.packedGroup 6 0x25d45db81d90b1a164c2ad85410ad6117c4a884a901de03b41c48321022a045a0adc3630d2a030405f86990926056a05ec363019e2da41d1851d09a611c424284f903321a4405e843f08020f042498453030e077c04e86ef0c761bb4379852d06460e1c04c41df816a01e205ec385073a02f20d6c3f1082a1232068c6cd074203441a68419087d06665b480cf012603344ba89b114a2292c0ec86d50ff202d439340bd817a030405f86a50d421a340cc86b0817b1a440d6840d017a027437586ed0de614b41908098835b1ddc3ba877b03331024190852f0131064e29d84710a3a127419984d309aa12140ba83a307e2060419583b9087e105c20c84130782143407e816f0926068c0fe845309ba07cc0ff8093046a13e4103824309e603840338187032602d43ae872d0e9e1cec384825f0d2604c20c9c6df0de21b0c0adc15b17f5061e4f389f3142e27fc5738a088303147427b84d280cf211403388470fca1ea440286fb0eae14bc12b823304be1804260417588e22d1c0f24037906a1fb437e8595024200dc015875b07c21a1a0a8c3e707ca1d6a0a7c52903c90526115837916de13645b484cf09d10256012822b1822114c04a844281630f2c058859b048a1344112850e819f1064067406d858a08e460c4043821617c41508b11032601b42fb8042828b131c523414184820efa048c1e9009e06b40fb8090827700842fc412f87862162091c3ef023b2c3459d411b85ea1a3c0ee85830a8a12aa08cc2950535041617a847310be0b441448be70ed503fe28e853b03f2126a074c58d0a8213f425640bb800a0d2205bc1d90b9e17cc29b409d8dea03043594079817a02fc3bc4067828a0504329402d805a11342628499099609c2032c6850cb618fc339825f017604c2031c063030e22e2031c18103062352016c02d0a3a068c262402d899a132c0fe844303f207cc0ff849507f6054426283ff0e1e128c25783050ace12c403c81050a5a00b403187b30f7e1c6c3c287d904be0504128822f04fd018e296826300ca101c031824701ce02bc10584df00ce1ca43a3864f0e8a1d2412f81450139019e0a08255016e019c32e879b00c2066205bc52d0fe62054409866b1022097c04ec3870646053a033c255028214b41178149042a168c0ba838b0a7a046c12f80b70ff9018e031806680cb098c3a588170f3a20dc07f867c80c7018c032406790121e44417873f01fe19da031c52d04b61404292862f09e216642bb80670e22018c39940658f321d14408882d045e096c08c402d80f2098c0a8811d005a027403282a701d219e440588310e82048c3c940e9854e101c296825b0a022dac31784f10b3215dc03381e700c61cd2033c24b01d208fa032c13b00ce0194326864b0c8a14040a48ab4813b04bc04e825b04be1fea04ec52d0a4a18bc04e85990e862034419867b016e047a097c6830ea2207c3d2883d02470194291409d8c66048c278831f025e018c38a865f013a1e2a097c31f0e6e19bc3fa809d80ce020404e4063829209244278856805b14b401687230fae1f1c3c487e10282096c207861f049100b6203802d09be077c097806283bf19843e887cb0f061ec4040825d02b6077a031c40704b614045b5862f0c6215ec2c083b5054e1f043c387b50f9a08bc0ad8222805b101c296802d04b614040978b6b0c5e15ec1da83b3054e1f7c19d87dc805b1f5433087bd0e321f4c1c383251842018c05b802c825f101c28080e90e2e1c3432381450879047603c826302a2091c07380af1636082c26f812f0412085c203811d0e3e1c8438e833b054e251a08ec52d028204743d787c10f8a1f0c12f831f070e053a08ec251023a06642b787b709e2097c5b542178e461f9c3e382510331082610b8665054e082210bc71d00c6198a104c01109fa2ad2097c12f00ce019432986550cae192c3228651067605241538aac825f14b409d8209042e093c39b8823104e19bc0a08255070e102c097424f8a5a101c1538735103a206c336814104aa0e1c0974217849e05240f381990f560a9c3d04209924e131c48f41e78e2a0a9c3894199816e04742b7857309e2079c10b8265045e2dac292840b0f45041603c82630412137c1a382b5020a066215ac79f0e9a125c40c4199856a06641aa87c88333066409d8689054e1d7c42485230f5904ee09d89368333203c41587f710420664253410584c6091c07381050f9220644158825105219c439c8821070e0cec201814504aa0a9c430812e820b01e413181050f3e1d3424bc67f0fb620e407fc22f029202dc03080fe820b0ad428f8355020a1e34117849686ab199c39287f10fde1fa43f18145064a02dc19d82a710c20d52082c10502760a9c344c755107e1e9c291c0b7045e307a09dc94903722472082c24f10821d7c42487ad0d120c7c05b822f02920204082813a8a3f24fc2638938841308245ba8246894f0a9c49b44978f761cc44038149016e03fa21ec52d04b6148c12443fb87f6125c28f4437886e10f41c144a5894a09b2196c47d0d561e545a0832d094d183e229860e89d32c8427584e9089a2d5a0f2c47103c904ce0998051129a0bec30b46ad89d62f7c27343f587ea01ca16fc2df0a75186e11480688c330a4421f459584a6110c22982a28aeb0bec15d429b850a0a0c14d839084b3012c12c44e5803a)) (q (ReplayFast.packedGroup 6 0x26a119c1e9056a08cc195c369063f131c00989cc846708cc0b781a303360a5400989c9063e272c4df858d17c50ade00989a4846705bc0d1819b14c6295c53081d7056e289c14a8a5905da0c3c1b6858d0466151c244819c856b110c19082b50647004c4e242b7817e08ac15b42b581660d740618bff08260ad214ac29501310c861658a5c863f27044e5830f137d0c4e11a8b1e862308ac356409587020252187c1d705da0c1a16aca7315060b5453c411d823a2dca183c54108d50c0e2638a6c8603004c4e441a183ae0fbc5868bbc81d3075c17680e909fe140c2568517055903a617681d715ce03a40d042fd809203e216ac1b90ae1089e14486e283d3055416a4027804e070205ac4f508aa08a411382c7016a07a45f942fb88aa1ab216ac2d514b50b862298119852e006c08c42d58026270a142c4530006046608c8284856f094c22384f5016a0ada167c2f503ba2d22165c0b306910ade27385070a56091a15acbf116360fcc28283d28567111c0b742818502224a153c3c1077609bc126c29f04990a764dd800f12150a6e1408893052700640e0428786960702140c00b137509fe027897881c30bb40eb8262807b038401e427d87360e6401e4265898e227a131c28d16862eca12fc4c713f505e64f980131531008e1148455004605e212ec4730941095e1af8b408277012c1ad825d04ae04ec1fa833704d9095e1ad825684bb0f2412bc4d9094a21620d6c2fb035909560e18b14811b0234211831484a31b9c07a8b66840f12fc103413b86b204ea127c1b90991081e5d985ff040d093614e843e836307440f681b0817702ec59182cf16c10926209841b056d09060288574847f0b6c14e826c846718245928b0881030dd4040422f86da2c9a112cb4b0a7e05a2111c00f0022002443b421788f2094a09dc3bd027508564738011134d08264e7801111d9081e0c2846082670b44099827081e70b74079414d83720532101c1290ac105a65a881690b7907f617a854b176d07de2ae869683eb0db4064407f890201fc17d81c283d30e4c1c1407380ae2154185893503d21b4c38081f7012501c60388073036614620f9c605009a011c46e41e785e207645a741e3800600141698b410f2a078c241827d0efa0a4418183d1087d078e001848b08820acc25941df888200145ac81df0f2a0b4c35581c3184d077e22381cd9242003c4ec41c3800a2d043ca86ab036f25541cc81ad861210fa0d5c4c7158106660558a38832706141f74187801622820c0c2d30edd05d61498370826f1b6c09b8423050d05ce1788b7102cf145c29b40b7837202da0adc2f1016d05465b98b0d17c504ee1db843e8263158c25b412d83da07c41fe411f808a078c0d84119822e0e44141411796c6175a08ac3cf006d024623d809081fb012c1964063828e018a071c44d0499036e1838c12812b02ac04a40d988221a8a012c025050103460578c16819f113c17e40c1862204ea05fc0ab182102f6229830e816b13ac20e84e6813b000c04dc44902310266223846709ea11b2041c43717f9020627684e716fa10dc20f8395087d01fe24086aa80fb131c4b44079898e2a4a037c4c7143d0186047831300c1019e0db812280cb30740db81b911f10186180843e806f00dc0fc851d17e21474238849b09a613dc03082cb05aa10fc1e0814e80c300dc0f683dd03ee07d40e181cb039a147426984f708e2124c24d84d505c20b6c21f85290a1a079411a83a3078a0cac033841900de024c1018207088613cc068845304de0a8c015807902621a54030806512b2255c0c1896280cb0264032823301b501e6049808300f20264032807d016a020403f40838126018404d808312fe04e408988e511c6238457388de8137026c37c84870d49026e0ef80b5107501f604c8065016a1c1c328807d0e5501fe381807f0c91020e04c80b500c9020604c80650106020405a864280cf0fc427d40378a76033c0f283f10746135428e84710a1a08d405e849d0666134c24284f902de0604195843f0926068c0fe845309ba136c20083c508320f040f981ff0126081c12180fd01a213cc01b806700f20264032814306a20d4c05a811f0a5e145431086270c5213c40d581730136190c35186588137026c19180d904661c4a032c065013a1dfc03e87fe813b01fc040877280cb1a0403286688133038c31e8637010618e203cc97312ee25b44b88ae712dd019e033835106a6018405a80990dfe1bf437c86410a5a01e204cc09d0a5a026406081170c760c8c37640998c6e1ac4352807986460262030cc0d0d22030405f868c806f0ccc21f840109f204c40338037181a0d9c08a4037866613e41f38079085a0e1c1c6838f006e1b443208061025901e621f84010229019e03380790d4e03043774131936e26ac4d489ad15ce26ba08fc7530ec21c2c397873d04ba04c208ac11502a20f9c1f2870b01821cf208ac3570bbe17940b384f10af218a428a811502b605d408f87610d3e1cf20bac68b0d3e19d20adc7cf01821db208ac7ed0d0e047c3ad40cf8a3a2d3426940bd88e2110c238851d09a602f426b850c817b135411a851d09a611c424e846303260d8c29d8333097a13bc27c817507460fc428480fd16d2080c10382450486130c0fe81f303fe034406780cd035a024c05e815b136229445278a4b1452) (ReplayFast.packedGroup 6 0xa9c06580a91215032e0548091054e003c4dd4091827a022c065407380e60074048408b815e0f345cf8051048a022c31542bf85ea17b4166413d8152032e00882a7002623a2054c055079a2e7c23e813d00aa02a4065413d815e091409e84210a2504f6122813d021d032e1e68069048a001c065810e857711240b742a786720102048c30b012107f617a81fd07ee17a213dc04b068e0be20efc1a3155106de00d8017145d01060e6847d008206dc2214041863e010448f81df001e10aa0efc31f0082073448f8213001222a2020c1cd057609ec0e68051063e11f457782d5163a0c8422181df02662d6402081a30493249400789dc8083048c25184c50081048e1118865001623aa020c1d708fa0104480892306da12fc2a382e9057e0f044a682a68083075c0cb81d1000609cc0078b9500ca276c1b68123097e05f417387eb05822df41248383072e0102190c051163a2bbc18f82130642088c1a0892486430c4c2e1822312422194480836d0b610b560e6831f06420d7213dc1cd04f60aee12b82ba84f7183c1ad41cd85aa07320e7c2f51775073618f836715de0da418f8365039a073c13d8535124909ee1b48aef06ca003c18f81cd039e11f421489dc839f075417a8263039e219413d8005015624f44808bc5124509ee17a81d504aa0c4c48085c30a9a09ec043837586c6049c60741cf85ea0754073800f06e2161c305831317ea02ac3cb81ce86e30bd40ea85c30a9a09dc042805d02462cec22e858d0a8225420e6c31f03990d961f5831f06b90c9e0c288a8851f075417a83130b86153413d8277010a021c1b28031064e0a3c2e384f101b212b4112860c83bf077c2214369896a0d6a1b3c8db001e255a1aec919001e27421adc31f06af246c00789d2859b161c1ab42bb809611f41ad82bb057e0f04166435b80960c240d682cd07b509560ea831305ea153434b408980960b4c3558b63166a095404483f4863f03f418f4359801a22421abc59302d10c7e18f835706430144099832086af004c577835300220c7c47b81330682019408e88fa8627164c2c381d706262c1a18fc3eb063e0d56008801311b10c7e577831f06a600440ea81a306aa1a6c2c180130b1e2ef447c810511f50d5600988f686a7004400988ee86a308442da819e869b08741eb434788720b4c090c1210d910b5623e82d4863f138c229831e8483003446041c385a609040e1431f863e138a1a0c30b01c50c7e18f83238022004c478424d849a09b2190c243036206ba18fc47d060306dc16ac79505a61aac07a8b34836f012c3ca8b410d562d640db40bb8176136215bc0170d5d0a061908067063e099603382cb056d08ce1918a5c80cf078403382330026099213fc2e50a75099622689ca84671134531406783c2019c140801308aa26f2033c1e903c209fc1a082cb00ce08cc1328013000a0bb45ec8bc103060db45a481d303ae0dbc4df426585aa004c13242d58882090c60280bf09c2076c289804907462ca41b6801111fd099617689c7030626fc0eb8b7316920b542c3423383d2078413f82cb0682019c176844114be08cc0028bbf1702099418085bf06de29842a28b9c846707a40f0827f05960d0403382ed046609961a0827304c9019e2208a5d00ce1154535406794f6019c53881db00220124488406783060bb40eb8151023a019c5ad8a7d0366244425e82e5093d0d060f0834108a60d1a1a0c45314b10cae02481da860303fc172829c85370b9407f42338466090c2c380bf0b862e04513426583d209fc1658a5d03c2128c52c82ed0882295c13281d7022a08d434e82c101fd0a0622a8a5484ff111c0f04233980a08740ed8b3904fd030e5ff830101850786140830504660a041a0832b05360066114834d003207840bd434d84160cc600181c0841708a410586ad099e09bc1388331073a0a8a1a0c23305360a04182833784520bea15bc34114c90a6e0cd8281856e0a6c18f82b7053608cc140832285f713d417d432b804e08ca180c36307462ca215bc1e905360cac119833706a205bc1148165004e0d1c00682b706da0d3400c817b03a60c045de858d00262c4c58489ca869b004c43a43478026270219bc1e902de0a6c1198347069a08a40b28027001a226400c817b03a60cda1a6c28704650d1e14d823303820064006889685370a6c1194341898e297219bca7714fa29fc5de800d05da163444c8541007e14dc53d432b804608ca140c229048e2c8213ac229180908ce1198a55002626f2132c33714bd08ce1408265064208cc0f4827506550cee137832d86be2e22187c2e504e109d60b7819b044209d419b833b01560c041a080030306054425f801114de046c487830f12fa0a24050832d04dd0cee0b7819b04420cec13a43418026272a19dc33706020cec1a68a748677060c1a3433794b2298452b8a63097e075c17684ab0a8e182c16ac341166109d652f8a79150229cc54182d50372075c17682c116761614136858d06820a2413a428182320996190823305020cdc0068264866f0cdc0b7819b04420c0419d815106a3004c4df4337801a226a190c33706410d1e0a884bf00220d1a1a6c183049e260c58c801112250d1e4878a6f1632046c4be433b801a227219bc2cb06450cce050826f002a0cb613e803c861f0bb436e42b585da0c3c1d3409b8042)))) (q (q (q (ReplayFast.packedGroup 6 0x10402c8349001a004404d813f0bf6042c45f88cf11a60576176812b862604ac2e1810185820402085c10b16320b044a389390256253a09fc8c91632250a095c2d50c1104260be822681f702640068013002201040338059013e026c05d82a70bf6036647d8b19110d02ee43e8b1911e1027e4798b1910fd026602c8011002600345f4807591de2c6443d40638542026202cc04100b2019c057806280cb004400988f480c7004c020805900ce166c0348245042208740318075030605842c3857f165a15f42aa81b312be01940a680fb12c901d6009806512c601a410e85fb06aa0034009896710d6075c1f685b903722592032c05312b5018e020805900ce166c034821d042202c4122800d00260044031818302c2161c2bf85c30afa15540d98075029a02ec06c8065008e28544428219086226d404f8a0281b32cb407d40bb8082283413f88f280eb02c4029800d002601d41a9804710f627cc10c8431135627bc04fc36d0b1101d602989f080c7010402c806700d20874009801100c6027c03a80130c4606e450d407580d2087431181b311ee011c172807503fe109a04fc05313e9018e020805900ce02c40318069043a0034159809f03aa17ec05d82cd165a063c10682bb0582042c2f788ca813f010402c806700d208740068013002213e404f85fb00a627e204fc2f103ba2ce45af854f0b0e0984208854d165a021415d83250a42027c084863480c701a410e824500a6003400980111416036403181d5141a02ee0dc85b880c7003427c8af50176018c2fd8afa81b3014c09581d5090a01a410e84f9039a058c2c385830a9a163c2a280d90bf623441f6894a82572bdc49b83ed117903ee288816b0a7503c6223813e81b30bd45db85cf12a20214256825b036a03c407d823c80c70bd40ee8b3907ae161c2c1836d0a9a163c2a28063172e2544042854f095a03c430e80d880c702fc524405980b202cc03140a983462872031c15d00b201041208063002604ac4b08963075602a41b68b29053102a618b800506521724585869b16e6074c1b780a88257004c0958ba51426060c0fb81a18346285a095c013075604ac117831680c7018c0068013002205744b1818312ba06841338966834325742298bc3088605bc17c81a112c90be643886d911bd018e009804100b20574120806314262e940c181f7142e099c4ff41f785e207740fb868e80c7004c0208059048204ac0318183026e068c2298bc302de0be44fc413783462812031c04100b20574120812b002626cc05c8062815302ac4b740638346057402c800301ce0564581845305c2066c09b8063032a02a2120c321002609044af43218026003417ec9fd05c221fa0aec05901660164020815d05fa0c84009896100260eac19785fb12cd0cbe223819b056a256a194c2ed17d90c8617e801312bd0c5e0d18bd48483004c0d1824085fb02ac2fd8013001a090417782fd1102285c4d8810b03ba0b042ec869685fb004c1d5812b045e26da120ca0f17622f3c17a831682bb0904009800d02ba21aa15dc2f10551090602c8041057617ec04e801313fe04ac50240078696001a054c1590482294c0f581d502521d8a02cc2cb002602a44b080a9001a004c43580a900260044020805905fa0cac46c431f85822eb217ec95f12b60a64153c2ed054e0c4a16acb2d0625016605480130022016416a801b000e012446c42d58656238202cc0a90026039c0ae804112ba256c4b1805912ca054414cc1a312cd057614c895c827f13d425b855109cd02a60088013027e0574054428f831e161a0aec32b11e902a6020813f01522e440c782cd02f102a60d18041027e003400988810026039c0bc89ff053201645098183015104fe00680130022057409f83ab02560a3c23f822f08520b54195886885ab26dc17e88fa851f057409f812b0026068c1d582ef02fe27e209fc13f0082057400881a305aa0cac147431783ba0c2e34b81bd17010a3e482836d051d0b561158c04851f252c1a68c04827f068c0ae804104e60c640ac81eb0616004c16a80130082283c27c82f503aa0b3409f828f0b862d6c13b845b067a200c26787fe8617004c4f842d5857e283a0bfcb310599016600d8297000e1b2c02c415d8346004c008804102ba05fc09582d503b6012447d42d5808205fc095801305aa27e450e818305f3093c51042d580261854502417f802600440bf81db009223ca0bfc01302fe0b5422982f90616093c0c18a0a8617004c50642f9801a2bdc57d88bd15f207745d582e78036169216acafd16022bac0a88afe82ff004c30a89fc82bb003400882d50256057410682e70e0a05fa173c00d172e164c5968b79058217bc08588cc85ab010415dc013052a27f2153cb2d17d9083646b8299160905fe57882991185057615d88cd07da2512095c3ab001a00445b881dd05e20bdc2e4812902562d145858541010a1a3c59c84ab065205fc04f815d0aa5073615d894107da231a05dcaeb053222f2016c21d02c6074c1ee84bb065e00b418b8415130102a650a81a1142d0246121820c8117068c4ee4041817602a418f80910082022c52e40a9863e02440e680a914b902ee1e3847d017504f604580a8812303f404840f581ea1e52065c54702fa12f423440918196022c15380910196242c004800f11262ee410940cb8122) (ReplayFast.packedGroup 6 0x5361d782390a35026e010809a828708e45db413f82520ebc17b413791da002443c41238246088c006801310c504ae095886d002621aa095c00d0016255a08fc5e716710476178858a822b06e40ad410d83b21b8207fc25104d903ae168825c81cf114c0ba4083868a020a026c1470099036623880fe8193087406840bb824e12e2054c04d01922aec06c898d05e20774054808b0082025405d8a3315320b342a68b2d010a1a5c15d802900ce017c06ec8a90c4a247a06cc04d0152022c59980d5923e003c4eb40cb9152002448f40c984ce02a60268aa303462aec176808b009a02ec0548a98817701340208be9180a014c4c6821d0456019c0ee8ba10a9d02a6176808b025502360c782cc81170134020808b01522a84020804d13aa002c04640a9809a022c0208005155a2f344ea800f123a068c559800b114e0db405580af08b201ec55884bf015202ec54b836f16fe074c5cc898a81772acc001800503ae2e6c2a3898b05d20cec050839f170a0cd4047841f109502a6020804d155a01ec19f80a906562a5a054cab3015602bc001800503ae2e6c2a3898b05d20cec050839f066a023c219841f0d9e09ac421409b85fe175a045c08b009a026c5ca800b05c202e204dc08b009a099c04d89dd05c2013443b8bc30c2a0a144e889db0512075c103409b8116099c02081cd00160b84026809b024601ec30988ad091e21b405e828505222534225409b85c222ba045c04d0082026c054808b177e2e54005800f0172068c0cc832905da02c42e485870c162c4c13b828917ea09bc21d80e7000a02ac121836f12020cb408a81d312d605cc51b40b98156222a045c09b015201040e6836d009a0eac594808b0176068c1b68b29049208bc4c8836d01720cec14482790b7e17042e585db055616dc1a1408b809a002c04540bb809a068c45740a98006013402089d300d60d5c00580b9015e229403381df00f62a9c247898901420cec5f48289152a027c0be80dc813f0fbc2ff85ea8137001402680410856217442d8aa3015e003c033891f03462aec17680b10b0e164c305809902f20dbc13481d30a6e2ae204cc1d716762c1c1f781630a6e092c0df8237045a05b2046c2e1114d01ae0558a2e80b3028406e404d811a000c002806b0172013404d8059008202bc0598011002600345d88a1316ba2204050809902f2090c1b78269126a074c5da8a1717560ba41cf8b85011e109456e4099816602645b982e10b0e02c44ff409981660682046c2cb00b201340088013001a23d458c888080d70134065806b00b20234009801111ce0d2c58a408d829201ae026805900d600444838045162e0034447406b809a0164008801309ca23d2026c0bb009a010403581cc80eb2d8c046406b813e026403a804d0136016400980a903060db41d58b29034627e4008800d06da02e447d8887067601ec1448a2104f201ac0dc85bb0b7e08742be858f06a20532062c27105120b045fb40a986da0eac59480130151027e026809f00ea013402080c5039a004c064813703460b8400688868193003406482e10c2a21ec0a888848193060c4f783ef023a05442c381b3165a2de4160853b1405031603a804d013601640098bd913ea28040628267143903161d580c507de161c0068b2d05560b041ef8882818b075c1d5814b033a164c59682ab058209b41388291017a253204cc0990177013404fc059000a2dfa04cc075009a026c020809f013207340098bdb03fe0c5a04fc04d013602640098bf917b60c5c30a815117d5026600989b280eb016402080750022004c121811f11e501d603a8183009a01640208011002600345c78bcf175227c417e81a306da283c0eb8b73023a2d242c38583036a0bac17985c30abe17742c78279160e0a24145823704de0d3c1a183a501d60324062821f01aa050c3608851021901ee238829a80eb026c02080131415013600680130022013402c8041013201d40c1807b06da027c09f80bb1632068c44340bb86da04fc0d188fa80f70034009805900f62c64599887c80f701640068013002201ec170886280f700340098011017501d600680130022026c02c88f71632220a026c05917d207dc106805904220044009800d00ea0364026807b162e21ca06cc04100ce07fc0068013002201640d180d88423026c02c804104220854033804d00f62c5c1ac42158022026c02c82a7042a242458c8358842b13940d1895284232934272801112750836020805900220034009809e83ff2dcc2f3832883ef07dc02c8b330026025410a41f7801a004c00880bb00b104065bc80668163170c59680fa81370164058809b019602e400180b30022004c00688f5110202842f882a104fa2e2207dc2ed02021822065c0131749026e38280fb0162026c0fb836d03fe004c00680cb0bf6018c44341ff813602c407d81f706da17ec0ff83ab1652004c4fc41ff816201040e641f783ee004c5e083170756111c15a41f780262f6a065c1d705da032c09f409b80b20034031809a839b02bc033416b80262ec207dc04100c62e3a058c0fb00a602c209fc1d705da2d22058c0fb016204fa04dc013013621f209fc05901f6013458b80410022004c006809b0b2e21fc43d8881017621cc03485fb06da087408580d880f7139403d410b85da075c298407b848a01ea07dc70501f6)) (q (ReplayFast.packedGroup 6 0x17142e58b5516960ca452b8069043a058401980c6803b00a40038a97114600ec54282ed00ae0a0419483ab0b922ca4589836304ee0074018803510a6261a02bc029000e2a5c01d8a8505da015c4c3810503ba2a6c18d8447153e0c1c1d483a680770bb40118a2d098e2e0454f85bf0b960ca430d8a5680530b2c003803b05da00a405a80af050202e442e885b085602c42c385930c16003c0698a8b0132018c55b40d385da02c43058281000600fc55b822908aa05ec0e986bf0a6e2af429c8ab881730bb419485c916262c2c2a08b81015602e4515827700c62fd451a40b9800600fc1148455146a05ec0e986bf0a6e28ec29c8a36816b02bc1408b8d01130bb419485c916262e045ca800b017100a601d800700520224149815d15150226176829301120a0419483ab0b921734589856917020a9c51580bf046a079c4c284e502ea245a044c02f011202d402380d301c2131c1b6810b057e0874034899281c302344b540d385da26145158b810b7e05242c785cb02c502d60b980b5001e269c0e78956816b24040e788da8113005c2cb822b017e0c6c11a80e115ce07f41d48992805304cc01d82ed000e00a404480b505020ca41d585c916522c4c585836d04ee222c0698a2a816b068400589a7139e131c1b6810b0b4e02d20d0c88b1142131c1b6810b0b4e22c2044c2ed01120a041d58b2906c6007405f82a7046a079c4c240d3806a0fba00ec01d045602fc0698235024e0ec2044c1ab011103864c281a11525022643b89cf01c2276418d80888357015c005812b011a228202bc4e5024500a601d80070046015c01441a18752079a014c877134e00a42ac812302560a0400f820480af015c14083ab1652002c1b6888a80af002c263861b116100ee0038273155a06840d580ab015e27545e681e9037a262c01d804b054217c41968056807702bc0f481bd1316003c01d891c837b0bd40ec830a807700fc55780ab06760a2413c85bb0a66131c55a807b156212fc2f5845f02fa13bc01d8465058d06ae55681ab14620db41498a89057e262c58c81b5923a003c4ea41ab84e6008c031804a8343001c0b8c171114d00a617a81d900522e040de80848187030c54b4175967e273a0a4c377168a16fc2e48590816b002c4ef4055963222c2003c273000e052405a80548293001c15282730096111c2718063027704ec0a0c9df001622c209dc4c702672e2c4eb412f861204ba044c44709ea0c42003c28700aa001c09d814901120922083c00f1249022622384e3016602241b38213024502b600588a2811302cc1ae829d01122a4c12a8a3a8113076417a81430472163435c83071455015613982a500aa012a040c2f512a101fe00281331279015602a833108aa138c1148247041d0156143813d015e01540118455038208a45bb801f0d5a0204267849304e22d0415881068097012c2b382cb155a131c0d18ab4809702b404f804b154201fc55981d7155e0ce42638ab501162754007800b123a229c58c807b13162ac417a8225170501fe54b84c7156a076c4ea804900af003c48e404b813e02b402081ab015a010404f8bcb015a010404f8193028202b404f805700fe010426389df0096022400781bf124d012e020804b03690226020893d01f205d203fc1a103ae01042638089116211cc14682071589015e0568141013e01040e68057042605b403f84c703bf277c0dac00f124d015e02081b500ae03e449e84c702e907360d081b50902022602084c71162002404489268343010426381a0820b261c08288a2828302b404f81410399073e1b682be839b01040d5414180822f2c02081410327131c5554141839e050405781cd03ae01541468193040e098c2c382e90b86185c2d8827906c6077c51b41cd842601040e641df8456150a0e7c0af00aa073c0a0c1410369073e02081cf167a24f40ef81f7898e264a0efc2f503ae0afc112836d0c1a14dc51b41cf83ae073c436828d040e098c2b2898e839f075c02082f504c6073626388b0836b01040b6c4c7153d027e056816d05962a8c5568ab71576027c4c682f503ba0154057893d157214dc3068141044a2a6204fcab700aa02bc10988a9013e050454c409f830a0a340eb809f04c6159455c416d82da0b2c556416d82da0b2c551413b85a604ec5a0416d815a0b2c52e8abb156e06d44c6816d000a015c0258a99123e0dc4189416d931a0bd40ee8263115224f407c8ab902da28ca0dacabb156e01440da88a901aa06fe1698b410d9e0fe45bd41b5851a0614004891f02662ae404f8a9909020c042ea41a19326041445841759326299451d8ac502db04a40e7410585ea077413140ad951202b409e8a93000e131c5454007815e015400340ad815a041400a88a106962a2c2638a93001203f448b4105815a041454589cf098e2a4c07e816c820b01445a940ad95222a345438985015a00041a58a8b127a2a3c25f81051142005c515836d1736131c54281db152502b65438a91130a0bd452a80ad15160414450817514562e042df83770d2e131c0e981d915263004542417581560adc0b9c9cf02db003c48b41058016273a056ca87130a0bd454680b3015a28ac0948231150a076435e8105151d059e2378a1682c71b9417881d90a162eda01ec29700360d7c01e81fb0bee0daa0adc0a9009a2ada0a8c16717d9) (ReplayFast.packedGroup 6 0x2a61b0837c8133000454a408b81d607e46044089800e2aea043c007158d021622a81e080bb004c5084059863a0aaa01ac011002623ea018c011002623f2003c2cb094600d4003805901622a2c0188c0700b900c602c80b11516128c01a8abd00622ab40438a5d016a263409f8084810f01644eb84a30131021604a8a3280b3128c0038059178600d202cc4a3011100c62518035000e114c2ea4007894600d405480b5000e0a5c00d84530c5a045c16b8282800f02c405484a3006200d40038a8b155a0a540ad400780b2128c01a80b1016a00c4054800701720a54091812b010e022c04288aa810f0bc40eb82cd02fe15341d183ab010e0a040938245097102e60548170816b128c01a82e1094600d401080e708a602f404d843f02460d8402f40b18946009c01a40ad82520432054c4a3006a00c4307847d182a063409e827b008202a44c28a8503d6076430a8a8d122e2a142518a8f098a074425f81bb0f7102a62518035006211f422b409f8232131c0a0403181122a6455e8035013e2974018898d03b2050c2c68b4508a60254519813305ce1a5a018c089013e297454c8abd006a009c5458b6d0b262cb40998031155a1aa45e3409f8112275c04cc035015e003c00580dc811300d4035c4c705c2050201ac01d1546022404c8aa1013e2a1c054805314b20eac5f4898905ee00d4094835700d606dc1f440a9803a027c5438099154202245518a95015229641d580ad13120bc417b817f025201aa056c01d0112027c54380ad01162a940318034815b00744e9800b114a005400e8b1506ad02a655081d7015e01a4122821d01522624178817f0a9e0d5c1d180ba815302bc0178034813f007404c8aa101122a8c4e9809f152a11fc12180530b4210d452c8a2f13120eac007812912361b8402485a8813f007404c8aa101122a8c00f898905e2076430d8a5907562dc40f385c9046a2d142d08697145d026600e808908fa274c2718301001e246a044c01d03262a8a042c00b000e022c4ec405f84de18442d580bd0c31016605689d080630a5c08c85e1182a00c201ac9d300162292018c44101b500761658000800f061c4e74001800e000455d801d015e06645318031132200d402b8ab2806b03fc16982488063007400089dd157600c4548800b00b222ba018c557000d00760008abb000e0074559803114720db401a899105de131c5638c0500a608741018a628063001c1158030806b001c5f48bca806330145e5401d80022aec00383eb179500060008005000e09cc057801d01320a0401a83190062017c556898d029204a434b811d03a62a2c1b7845107aa2c9c3c0836302ee16b202fc03106da2e0401485bf13160ddc34b84c703a60dbc55a4035815e026414080ab000e00d42158aad05da0214228847f00bd021615685c9001e002c589891f115209dc144833a806b02bc04c8281003a001c139836d0aae00a4025825308fe2f2200ec0ab000a001c5d38b95177e026451882ed01120ca42e48b1300c609dc0078a350512240413682e5146e131c0a885a914750006003800108fe00740ed83eb00922ab448f800911520a4c01a401d8002001c5f48c0500a60fac018821d050200741b680290ac204a44c5401d87d6014c1408c05043a2fa413a822b146225ac515811f065100060038001157a0214556809f146602a44c6801d151604fc14080d1043a0a3c59c40a9800e013c58b8132813f2ab4176800704e6027c18c898d00462a2c0ee822b017e034456d83d51002069c0d281ef04a62cf43d28327156d027e003804f162e139406540858002001c13982a5010a2fbc04f4001800e0264000836d003a02a40188b810b7e172c5e484c706522a4c4c9828101920f5a054c09900020db4003804f162e02a42638b09116216fc2e085cb16aa0ca414080d1043a2f944ef40a981322f2200ec27308aa0a4c11482fb0415000600e8007013202a4139822b017e034411a828115b60f540588001009e06a40188253009600a41fb83b08163001c11580d1050202fc11a8273167a2c7418c803117920ec4594812706c60334072833d107902a6003827308aa0cdc00c4099800e09cc1528481010a094c0254085800e1204249405f892600d6129803480bb01040ad8aac806b2adc0548a8a80630bb417a898a80530eac594401f803e070200ec4c71475001e165801d000e2acc55d8029006222bc01a8a9100b3131c56380630077022c55f4035957606640578a6300ae26440558031115e000c124818b00b100a600e8abb153a001c55980350052298c01d8a3900ae01744c8403b957600a453183ab00462a4401d805d96320922014c02f13220bbc0148a3906da131c5638069043a0a4c54881d50a6100a64c882ef043224940148a9103aa0524042805d00be178a02bc3ab045d00ee4c882ef02fd00d600e8033915e00c600589dc8053167c5e5401d800e00a454b801d016610ec0578a990ab20a0200ec029003a0b2c54c401d803a001c0148a9705da00c41408329075617245898b81145a02fc11a83b106ea2ca2018c01d000e00a454b82ed04e600bc18c898700762a140f581dd006228b4263836d153e169c1eb403181f20c6c05f8103153e0ea4400401d8052001c00e80c31531007601488a3000e2a5c176803b150a007451684c706da2e0454f85bf0b82))) (q (q (ReplayFast.packedGroup 6 0x90c4bd80bf0ab225b2060c95901fa0302065c063019621ba068c0d102aa0062068c00d05c221ba065c00b12b1030600788dc817b055402680188137026c564402b8056002c09b40bb82aa0102054c0071521028600f8a8480c302a445d405580de018402a80bb00de017403782950596004c0508a1f144a0a5c0ee82f10d962eac03e40bb80de004c01280a100dd02a601088c48147004c050c04d001a222204ec4c7159d026e0aa8a95009a2bca04ac0fd120605540088a2a8127074c00a408d91ba0b0c4cf4037806e2b62041c147008b004c1044027860a009c010804500e30134035c01304bd01160108155059605e2013c305004e00840aa803b889a08840b6403582aa01aa013c02102aa1134165823b1531008e0508045075e08e401d40218042009c17082cb01d1008601380350046055400c8453017a008404d80dc8043114c263806f02de0082037c155010d00860aa819703a200640108159000e030c4928ac3052a039c08c809503762afc0ca88af01be28e40c280d70d69008e013803502aa008a02ac155015100d60aa82cb0112009c0aa801901820b2c14b8132805f006402a8926804f00bc01380710596055400c806f01060b6401a84c700c901be0aa8019001a01340378013011a00d43628888811b131c0318b9281070134009807d9446131c50a406f809a093c0c1801300de284a038c083069201f2017c155004e006401780b300e2055400c804d011a004c5e88bb0811b055400c8083031e161c2c98405029616ca041c0b300fb055400c804d002601d603e8960805f009c017834902aa0064038c04d00e2032c4ff407182aa004c00c402f804e0d240aa8019009a00bc0308013011a2842030c01312d100d60aa8019009a02a2017c1550032131c0178013011a2822017c4c702aa00640098960804f00bc165802700c200d4026800d0022004c05580af098e23f444480b51681018601a8b93007a019201ac035170e0166026804b8026032a01ac04d006a01440aa80af00960a02028c01317a1012e1d5804d02aa004c07280e1015602bc26380510ee100d6025816b006a2e4c0098075142d00d60268034809705ac25180af009a05545c980650142012c009800514320ebc11c816700e22ed408881b900d9012e22681e0804f00bc165804b004d00ee038811101da01b42b481b30b9a0162013c1550076009c55181a30325009e0aa803b004e068c26380ab015e2b6c55a8a3b028202a4028c0b5066609c4144831e804f055401d8aad00a205540134051815e05541328051155a00ec0558003000a2b6c55e823901a202d419980a10b5609c414f80610582049c2b6405182aa0352017c2cb02aa00bc020805101c613940c0825716821e541b081ad10b2020c098809d01760ae405180f301ee07b404940e3842601e2017c2cb005e038c58c80e997260134072c00d0026308a071c04d02aa0384032402f805e2c64068c1550076068c09d402f82aa00ec0d1846f00f200bc13280d101c3131c05440d1957a2ab4068891e80f30554091404b854a05540ac804b042e00ea01fc195040100d60aa803f00f202a40748034815300c40ef403d85a62d043ca8361049a04bc0544025982a178414b8025007903764a6805e80eb0bb40eb80dd0b1a17240ce837b0551005600a80a1008a01d459b40dd96162c4c13b810902bd036e1d580ee81a72d8c18a403996821e54601803907b103460a6800f1429033e0e58152819b07240a94025804a2532064c2890b5d031e1b682ce8177011416e81348173013c595409f81ce0c34067843e813b2ccc58c82a2810b0fb40644079817206d201ac035049101ae1a9835c807f0c8c1ab403b803a02ea019c1c3018d00b6545801f803e000200cc019005a0b2c4c6402d803200cc4c4801d034600b2019c02d0032001c1338990805b07dc00cc2cb005a00640448aa3089e275c08c8b8a805b0064000802d0066001c5488477085e2a1a019c00100f200b600c802d0326068c05d402d8596008c035800713ba00b454e81db0092041a016c041000e2acc01682cd165a00cc124801b07be08141608100805b027401d4023889e0884227809e80330b2c00080191516008c00e8041155a009e2fd815a80472a2c00e827300462af400e818f004e0c1454c40278b262f845d182cc80472ab410b804a803300640d1801c80330064000807880330064011801d004e0a941d183ab13ee091403340278a4e113423b82ef054a09cc1568b270b920d8c58586d70ba612dc016402380460a9400e844d05de063c2c38593098e2a7c0ea8169015602bc0a48a3b0d2e0782011c3050039006600e8273000200640208023152e0754025852701e20ba40714023803a09cc02584450335006600e85671791000600c8287004e008c00080ba80470a1c00c829302ca04ea00cc2cb00320a4c5c9812b001a004c01f8c2300460034009861b010a2e3c02b8872807f00340098c0b18450066013800d0026006401f887c8033004c00c89ff019a059406540cd80260334065845502de25745028a0113de27f408a8a02819b115400984e30197131c503401988aa0c140cd8018819308fc1728049038e11d4363849e8067001c01940c7800a1aac16980f50579030e00389dc8177001c55440b98022004c47940b581520cb2058c00d1101) (ReplayFast.packedGroup 6 0x14035801317ad000e0aa8005000602ac00383051471001600180b3001e00140aa8023011201cc00c402380060014240800f016600cc032400582aa01ac002800f01660056016800b8026279a002c00f0166002c044802b001e02cc5c98063009a008c0078003015e02cc00280651726004c00a8a1917622ed450b89ff142604fc176896101262eaa015c0b3001e002c04482e11725008e00780b3015e0554119400f815e008c015800f006e0a02007c02b0046003c01bc003048600140d7807f01fa06c2007c023001e01ac046803700761564060403b801e01ac0058023015200e600989ea806f00ac5e180028057131c007800b00d6008c0548029802627b2011c4c7000601ac011821b038a003c01b89ec80470494001800503de0dba007c00b00060014263800f03b601ba007c04d0046131c02e80290882131c007800b009a004c0518a25023200aa014c029001e0134263800b00262894157802b8ab20162014c04d00a2008e26381550016000c2408041006600c40434015861e0b940e38c0300ed003e0aa80af050202bc0058155001e000c24080410066131c0088914801f001c531400b860a000e0358023007602ac057802b000628f45338ac906da002c0468029159a068c04e400b800600ec05789e10026003c0058a85125222cc01c8124800700ec0578003137a0054007890c802b00ec0578003004600f400a808c807b00cc23e8302802b02bc01d800300460c0c15280af0076000c4de80670016033444a40038056008c01d80ab000600540d1803d011a010c0238057148a0ca42e8853f00f6017a023c003007600f404680430156011c0078902808f003c040403d807a00540d1803b0066020c0aa80a8802b00f4011803b015e02cc00a83ad14d227b40198037801e24ca00ac03d0076005401b803300d227b40898932806f005401180370226131c001803b0156291c02b8932802b000c011803b0156005403f808d098e291c1b6802908de2ba200ac003004600ec0558015006e131c5238057001e02fa01bc03b011a010c0014015807a008c01d8033017e003c4f6806113d1000e01580230076011c01d802b015628fc01184f903462b5c00a807f019e02341d58099012a000c4a680368007000c002814f0832025c0f8808e812b033c30380d3082a079200ac03b0056278c01e8023002a0eac046803300d9005601d802b15aa278c00a806d801e24aa00ac02b0076068c56b89e3015628fc01e80230066023404c800b116a094c00a403d8056008c01d80ab007a28fc4f1806d011a0eac2638ad9034611c456b8ad50132003c495800b116a018c00ac0cb002a2b4c17481d302a101b601d802b007a008c23e804680c306ec036403d804600ec01e8043011a11f45e9404380762f5c011836d005227ac0d18bd2807b00ac011803b015600f40078903008602342638a47034611c452283290ba214fc02fc05f011a29141768a4302aa018c00e8a41016e2ef40498008808702ac01d803d0086008a01ec03d001e025201ec02b004600ec02b847908fa131c574803d0149015e011803b011a015c005800900460db401d808d005202ac05784c700c20ccc05a80c480c300ec03088b8812b008c01d8081011a11f405f408180460db401d84c7005224cc0d1893080d3131c0114043812a0512015c2e1008600ec0154043807602ac0218bd705c2017e005888c80870b8401d804313c2002c45940438076078c046802300860eac040800b050a017c03440618346018202fc1e3011a000c13582e300be027c04c88b8810300ec0f1808d0046010c1d58003050a01a413582e300be027c04c89ea80d309c4057800506c20482021c03b015e26f40058894804700ec03580b313ce008c06a80b313ce2d94007892e804700ec068806b01ae02cc4f380af0086170c596800b001e22dc49782e115a2008c57180fb00720232011c0b313ce2f7400588b704b2068c0468ae5031e008c0044043807602cc068806b13ce2f7406b817d15c2004c01680ab0b26003c005892f116e0b840218ad115be01a457181a315ca167416240698c1617f405584bf0bd601a40408289065a002206bc0b313ce049406ac0130059034601d80b3159601ae0aa801e807702cc0aa8021007605e201ec0af016600143ca8b4104ae00f415c8361054606b442c8c29026100ee01d804d004201aa01dc02102aa02cc0038a9900762a72065c0af000a04b459b402b826e00ac06540cf85b60362065c00f10cd0326009800d10f103064f18013150d02fe2638932815b004c4f440a5837a002204cc0ad0011023604c808d1511026600989e4811b27940ab800f125901a630185fd04e209bc16080c880a700745434027804e0262023c4c715b1002606889970596266c26389a3001203044cc4009808e0024065899c808f0b2c4cd84c70346268a004c9a10596266c26389a304e6014c4d08997054a04e40f589950596266c22c8009046a09144bd83ab065217242e685d1162615a429f8b8101da036c0cf896d024e06cc02388dd0bea21bc00b8069133e2ebc05281b90402064400c4069981e0dcc1bf82de808f044c4ac4009932e0b2c4cd80bf12da0db45c08b29005216fc2e083a312f6172c5aa80af00d208740fa8127021e07cc02380090022023443780cf0031014e165899b00a6)) (q (ReplayFast.packedGroup 4 0x183c0128c1503d6029c01f402b866a0b24262401b8a3a022a00bc0fd0105005606480310105001e0038155003e0302003c021059605640038aed098e026a003c00700020554008819300020044025800785962e1c003401197d202f2002c0130022131c1658155018600145098063016100460008155018601340028a1f00c6028a002c2cb00020554061800d009a0044002804900663092008c00102aa030c006804d184a00040aa80c3009a000c03a800102aa030c00a8017030601340088a251432281c06389b8802300040aa80c30306001402684c7142e27fc08d8085097e01f2002c155018600440268004802b0044000804d007a001600288f48007013c01d40018002062400140018006155c0004003802a00ac00d82730346000c195821b008a014a00ac2cb02aa0052021c1a30055006e00d8047098e2f0c007401b82aa011c165802d00a2006c021405182aa0b2c016803d002224ba023c2cb15a200ac4f1832b00d9010e00688b68007000c048402f800600ba020c003017100f600183e88077000c58b403780062cca019c003086100c60018b188057131c0074029817a0152011cb930265003e0aa80291525001e0aa8aa2800b131c0184003801e000c003804d000a131c0098770801f000c05580b3000a004c4d840078006) (q (ReplayFast.packedGroup 3 0x1c00080030082002a000c001098e00a2003c00b0922000a002c00b000612441658155000a0222001c00b02aa000c00c83050009000e0058003000e0554182800d0039000e165800b0002000c03c805b0022055401180e5098e00ba005c2cb001e002c0aa80270141003e0aa800b003200dc01a400b8596051c0bc8147003e01c4004c00b0012131c007807b010500260568009000e0b8406440098012002e165800a8013051c263800f0346005c009808d037200540048039161e15241f140138002004c4f040178346006c577802b0346007c05d802500a6007c05d8016804b2bbc07e80bb0002006c0e881a3003e) (ReplayFast.packedGroup 1 0x300d600240aa800100420b2c016806b015201ac021400380420006001800b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18080 : (runProg 6 (evenMask 217) (s18080,get4 s18080 0) p18080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h74 h88 h89 h98 h122 h123
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u24 := (R u88 Z1201 88)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u95 := (R u96 (R u88 Z1645 88) 96)
  have u94 := (R u96 (R u88 Z1649 88) 96)
  have u92 := (R u96 (R u88 Z1652 88) 96)
  have u80 := (R u96 (R u88 Z1655 88) 96)
  have u128 := (R u96 (R u88 Z1656 88) 96)
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u114 := (R u122 (R u113 (R u98 Z2556 98) 113) 122)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s18080 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5561,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1250 88),(R Z7259 u74 74),(R u88 Z1250 88),(R u88 Z1250 88)⟩,Z2401,Z3810⟩,⟨⟨Z310,(R Z6757 u74 74),Z310,Z310⟩,⟨(R Z1813 u97 97),Z7474,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u113 Z2726 113),Z4876⟩,⟨⟨Z660,Z6918,Z660,Z660⟩,⟨Z2013,Z7772,Z2013,Z2013⟩,Z3121,Z5055⟩,⟨⟨Z992,Z7074,Z992,Z992⟩,(R u123 Z2235 123),Z3500,Z5287⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5631,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1377,(R Z7283 u74 74),Z1377,Z1377⟩,(R u112 Z2435 112),Z3873⟩,⟨⟨Z380,Z6793,Z380,Z380⟩,⟨(R u98 Z1860 98),Z7531,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R Z2785 u114 114),Z4927⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u94 94),Z6953,(R (R (R Z720 u74 74) u80 80) u94 94),(R (R (R Z720 u74 74) u80 80) u94 94)⟩,(R u48 Z2035 48),(R Z3234 u59 59),Z5096⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z7103,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,(R u112 Z2287 112),Z3566,Z5390⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5831,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u89 Z1509 89),Z7326,(R u89 Z1509 89),(R u89 Z1509 89)⟩,(R u113 Z2511 113),Z4745⟩,⟨⟨Z531,Z6823,Z531,Z531⟩,⟨Z1924,Z7556,Z1924,Z1924⟩,(R Z2866 u24 24),Z4945⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7001,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u57 Z2095 57),Z3331,Z5140⟩,⟨⟨(R u88 Z1122 88),(R Z7193 u74 74),(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z2335,Z3647,Z5435⟩⟩,⟨⟨⟨Z261,Z6603,Z261,Z261⟩,⟨(R u32 Z1582 32),Z7406,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2651 u50 50) u51 51),Z4802⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u92 92),Z6892,(R (R (R Z614 u74 74) u80 80) u92 92),(R (R (R Z614 u74 74) u80 80) u92 92)⟩,⟨(R u98 Z1967 98),Z7613,(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R u123 Z3043 123),Z4974⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7046 u74 74),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u122 (R u98 Z2179 98) 122),Z3430,Z5192⟩,⟨⟨(R u88 Z1175 88),(R Z7215 u74 74),(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u48 Z2352 48),Z3708,Z5483⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5599,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z7265 u74 74),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,(R u48 Z2406 48),Z3823⟩,⟨⟨Z333,(R Z6763 u74 74),Z333,Z333⟩,⟨Z1818,Z7493,Z1818,Z1818⟩,Z2750,Z4897⟩,⟨⟨Z667,Z6926,Z667,Z667⟩,Z2018,Z3147,Z5067⟩,⟨⟨(R u88 Z1016 88),Z7086,(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u48 Z2247 48),Z3506,Z5322⟩⟩,⟨⟨⟨Z139,Z5642,Z139,Z139⟩,⟨(R u123 (R u89 Z1401 89) 123),Z7300,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,(R u48 Z2459 48),Z3878⟩,⟨⟨(R u65 Z443 65),Z6799,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7535,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R (R Z2809 u51 51) u53 53),Z4931⟩,⟨⟨Z735,Z6959,Z735,Z735⟩,(R u48 Z2050 48),(R u123 Z3249 123),Z5106⟩,⟨⟨Z1088,(R Z7175 u74 74),Z1088,Z1088⟩,Z2312,Z3589,Z5397⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5846,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1520 32),Z7335,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2604 113),Z4754⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6849,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u98 Z1951 98),Z7569,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59),Z4949⟩,⟨⟨Z894,Z7011,Z894,Z894⟩,(R (R Z2133 u97 97) u121 121),Z3339,Z5159⟩,⟨⟨(R u88 Z1133 88),(R Z7197 u74 74),(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2339,Z3663,Z5442⟩⟩,⟨⟨⟨Z282,Z6727,Z282,Z282⟩,⟨(R u32 (R Z1642 u24 24) 32),Z7415,(R u32 (R Z1642 u24 24) 32),(R u32 (R Z1642 u24 24) 32)⟩,(R Z2676 u114 114),Z4819⟩,⟨⟨Z628,(R Z6902 u74 74),Z628,Z628⟩,⟨Z1977,Z7629,Z1977,Z1977⟩,(R u123 (R Z3048 u121 121) 123),Z4978⟩,⟨⟨Z971,(R Z7052 u74 74),Z971,Z971⟩,Z2198,Z3446,Z5202⟩,⟨⟨Z1190,(R Z7222 u74 74),Z1190,Z1190⟩,(R u48 Z2362 48),Z3733,Z5493⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5617,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1307,(R Z7271 u74 74),Z1307,Z1307⟩,(R u48 Z2411 48),Z3830⟩,⟨⟨Z349,Z6773,Z349,Z349⟩,⟨(R u98 Z1845 98),Z7497,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R Z2758 u53 53),Z4909⟩,⟨⟨Z671,Z6939,Z671,Z671⟩,Z2022,(R Z3156 u121 121),Z5079⟩,⟨⟨(R u88 Z1027 88),Z7091,(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u112 Z2269 112),Z3522,Z5364⟩⟩,⟨⟨⟨(R u2 Z154 2),Z5725,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u32 Z1426 32),Z7312,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2471 48),Z3883⟩,⟨⟨(R u65 Z450 65),Z6805,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1905,Z7541,Z1905,Z1905⟩,Z2816,Z4935⟩,⟨⟨Z749,Z6967,Z749,Z749⟩,(R u112 Z2067 112),(R u48 (R u32 Z3283 32) 48),Z5114⟩,⟨⟨(R Z1094 u81 81),(R Z7181 u74 74),(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z2316,Z3614,Z5420⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6071,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1531 32),Z7379,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2614 113),Z4760⟩,⟨⟨Z563,Z6859,Z563,Z563⟩,⟨(R u98 Z1956 98),Z7598,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u122 Z2991 122),Z4960⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z7021,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z2140,Z3388,Z5167⟩,⟨⟨(R Z1146 u94 94),(R Z7203 u74 74),(R Z1146 u94 94),(R Z1146 u94 94)⟩,Z2344,Z3670,Z5456⟩⟩,⟨⟨⟨(R Z294 u66 66),Z6736,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z7427,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R u113 Z2712 113),Z4837⟩,⟨⟨Z645,(R Z6908 u74 74),Z645,Z645⟩,⟨Z1993,Z7656,Z1993,Z1993⟩,(R (R Z3075 u58 58) u59 59),Z4996⟩,⟨⟨Z982,Z7059,Z982,Z982⟩,(R u123 Z2223 123),Z3452,Z5226⟩,⟨⟨(R u96 (R u88 Z1235 88) 96),(R Z7230 u74 74),(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,(R u112 Z2376 112),Z3759,Z5502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5624,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1333 u58 58),(R Z7277 u74 74),(R Z1333 u58 58),(R Z1333 u58 58)⟩,(R u112 Z2431 112),Z3860⟩,⟨⟨Z353,Z6786,Z353,Z353⟩,⟨Z1854,Z7505,Z1854,Z1854⟩,Z2774,Z4923⟩,⟨⟨Z693,Z6947,Z693,Z693⟩,Z2026,Z3182,Z5091⟩,⟨⟨Z1044,Z7099,Z1044,Z1044⟩,(R u112 Z2279 112),Z3531,Z5382⟩⟩,⟨⟨⟨Z186,Z5801,Z186,Z186⟩,⟨Z1486,Z7316,Z1486,Z1486⟩,(R u112 Z2477 112),Z4737⟩,⟨⟨Z512,Z6814,Z512,Z512⟩,⟨(R Z1919 u97 97),Z7547,(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z2838,Z4939⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z6975,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,Z2083,Z3322,Z5126⟩,⟨⟨Z1102,(R Z7187 u74 74),Z1102,Z1102⟩,Z2327,Z3620,Z5427⟩⟩,⟨⟨⟨Z244,Z6371,Z244,Z244⟩,⟨(R u32 Z1535 32),Z7402,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2628,Z4767⟩,⟨⟨Z590,(R Z6884 u74 74),Z590,Z590⟩,⟨Z1960,Z7604,Z1960,Z1960⟩,(R u123 Z3032 123),Z4970⟩,⟨⟨Z936,(R Z7040 u74 74),Z936,Z936⟩,(R u98 Z2164 98),Z3424,Z5173⟩,⟨⟨Z1164,(R Z7209 u74 74),Z1164,Z1164⟩,Z2348,Z3688,Z5473⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6751 u74 74),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7455,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u113 Z2719 113),Z4851⟩,⟨⟨Z651,(R Z6912 u74 74),Z651,Z651⟩,⟨Z2004,Z7662,Z2004,Z2004⟩,Z3105,Z5030⟩,⟨⟨(R Z986 u81 81),Z7068,(R Z986 u81 81),(R Z986 u81 81)⟩,(R u123 Z2231 123),Z3458,Z5251⟩,⟨⟨(R u96 (R u88 Z1242 88) 96),(R Z7234 u74 74),(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,(R u112 Z2387 112),Z3793,Z5525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5563,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u89 Z1281 89),(R Z7260 u74 74),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u48 Z2402 48),Z3816⟩,⟨⟨Z320,(R Z6758 u74 74),Z320,Z320⟩,⟨(R Z1814 u97 97),Z7475,(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2731,Z4878⟩,⟨⟨Z664,Z6919,Z664,Z664⟩,⟨Z2014,Z7783,Z2014,Z2014⟩,(R u57 Z3124 57),Z5059⟩,⟨⟨Z993,Z7078,Z993,Z993⟩,Z2237,Z3501,Z5316⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5633,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1382 u25 25) u59 59),(R Z7286 u74 74),(R (R Z1382 u25 25) u59 59),(R (R Z1382 u25 25) u59 59)⟩,(R u112 Z2436 112),Z3874⟩,⟨⟨Z383,Z6794,Z383,Z383⟩,⟨Z1869,Z7532,Z1869,Z1869⟩,Z2787,Z4928⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z6954,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R u48 Z2039 48),Z3235,Z5097⟩,⟨⟨Z1076,Z7106,Z1076,Z1076⟩,Z2295,Z3569,Z5391⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5839,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u89 Z1510 89),Z7327,(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z4751⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z6825,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1934,Z7557,Z1934,Z1934⟩,(R u88 Z2870 88),Z4946⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7002,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z2105 u9 9) u33 33),Z3333,Z5143⟩,⟨⟨(R u88 Z1125 88),(R Z7194 u74 74),(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z2336,Z3649,Z5436⟩⟩,⟨⟨⟨Z262,(R Z6714 u74 74),Z262,Z262⟩,⟨(R u32 Z1627 32),Z7407,(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2659,Z4805⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z6893,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u98 Z1968 98),Z7614,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u123 Z3044 123),Z4975⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7047 u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z2189,Z3433,Z5194⟩,⟨⟨(R u88 Z1177 88),(R Z7218 u74 74),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u48 Z2359 48),Z3713,Z5487⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z5600,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),(R Z7266 u74 74),(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,(R u48 Z2407 48),Z3824⟩,⟨⟨Z344,Z6765,Z344,Z344⟩,⟨Z1826,Z7494,Z1826,Z1826⟩,Z2754,Z4903⟩,⟨⟨Z668,Z6932,Z668,Z668⟩,Z2019,(R Z3152 u121 121),Z5071⟩,⟨⟨(R u88 Z1021 88),Z7087,(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u48 Z2248 48),Z3517,Z5335⟩⟩,⟨⟨⟨Z141,Z5646,Z141,Z141⟩,⟨(R u123 (R u89 Z1402 89) 123),Z7307,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,(R u48 Z2463 48),Z3880⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z6800,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7538,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R (R Z2810 u51 51) u53 53),Z4932⟩,⟨⟨Z738,Z6962,Z738,Z738⟩,(R u112 Z2058 112),(R (R Z3261 u95 95) u128 128),Z5107⟩,⟨⟨(R Z1089 u81 81),(R Z7176 u74 74),(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z2313,Z3591,Z5398⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5853,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1521 32),Z7336,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2605 113),Z4755⟩,⟨⟨Z555,Z6851,Z555,Z555⟩,⟨Z1953,Z7571,Z1953,Z1953⟩,(R u122 Z2984 122),Z4950⟩,⟨⟨(R u2 Z895 2),Z7012,(R u2 Z895 2),(R u2 Z895 2)⟩,(R (R Z2134 u97 97) u121 121),Z3341,Z5160⟩,⟨⟨(R u88 Z1134 88),(R Z7198 u74 74),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2340,Z3665,Z5443⟩⟩,⟨⟨⟨Z283,(R Z6731 u74 74),Z283,Z283⟩,⟨(R u98 Z1749 98),Z7416,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R Z2677 u114 114),Z4829⟩,⟨⟨Z634,(R Z6903 u74 74),Z634,Z634⟩,⟨Z1983,Z7652,Z1983,Z1983⟩,(R u123 (R Z3049 u121 121) 123),Z4992⟩,⟨⟨Z972,Z7054,Z972,Z972⟩,Z2202,Z3447,Z5208⟩,⟨⟨(R Z1200 u95 95),(R Z7223 u74 74),(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R u48 Z2363 48),Z3735,Z5495⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5618,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R Z1328 u25 25),(R Z7272 u74 74),(R Z1328 u25 25),(R Z1328 u25 25)⟩,(R u112 Z2428 112),Z3833⟩,⟨⟨Z350,Z6779,Z350,Z350⟩,⟨(R u98 Z1846 98),Z7500,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R (R Z2759 u50 50) u53 53),Z4915⟩,⟨⟨Z676,Z6942,Z676,Z676⟩,Z2023,(R Z3157 u121 121),Z5080⟩,⟨⟨Z1031,Z7094,Z1031,Z1031⟩,(R u112 Z2273 112),Z3524,Z5365⟩⟩,⟨⟨⟨(R u2 Z155 2),Z5733,(R u2 Z155 2),(R u2 Z155 2)⟩,⟨(R u32 Z1430 32),Z7313,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2472 112),Z3884⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z6806,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨Z1911,Z7542,Z1911,Z1911⟩,Z2827,Z4936⟩,⟨⟨Z761,Z6970,Z761,Z761⟩,(R u112 Z2070 112),(R u48 (R u32 Z3284 32) 48),Z5118⟩,⟨⟨Z1095,(R Z7182 u74 74),Z1095,Z1095⟩,Z2318,Z3615,Z5422⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6081,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1532 32),Z7384,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u123 (R u113 Z2615 113) 123),Z4761⟩,⟨⟨Z564,Z6865,Z564,Z564⟩,⟨(R u98 Z1957 98),Z7599,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z4966⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z7023,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z2143,Z3392,Z5170⟩,⟨⟨Z1148,(R Z7206 u74 74),Z1148,Z1148⟩,Z2345,Z3672,Z5457⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z6748 u74 74),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1765,Z7428,Z1765,Z1765⟩,(R u113 Z2713 113),Z4842⟩,⟨⟨Z646,(R Z6909 u74 74),Z646,Z646⟩,⟨Z1994,Z7659,Z1994,Z1994⟩,(R Z3077 u59 59),Z5000⟩,⟨⟨(R Z983 u81 81),Z7060,(R Z983 u81 81),(R Z983 u81 81)⟩,(R u123 Z2225 123),Z3454,Z5228⟩,⟨⟨(R u96 (R u88 Z1236 88) 96),(R Z7231 u74 74),(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,(R u112 Z2377 112),Z3762,Z5512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5625,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u122 (R u89 Z1342 89) 122),(R Z7278 u74 74),(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,(R u112 Z2432 112),Z3861⟩,⟨⟨Z360,Z6787,Z360,Z360⟩,⟨(R u98 Z1856 98),Z7506,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R Z2781 u114 114),Z4924⟩,⟨⟨Z694,Z6950,Z694,Z694⟩,Z2027,(R Z3184 u58 58),Z5093⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z7100,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,(R u112 Z2281 112),Z3533,Z5383⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5817,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1488 u25 25),Z7319,(R Z1488 u25 25),(R Z1488 u25 25)⟩,(R u112 Z2478 112),Z4739⟩,⟨⟨Z518,Z6817,Z518,Z518⟩,⟨(R Z1920 u97 97),Z7548,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2839,Z4940⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z6976,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,Z2084,Z3324,Z5132⟩,⟨⟨Z1105,(R Z7188 u74 74),Z1105,Z1105⟩,Z2329,Z3642,Z5430⟩⟩,⟨⟨⟨Z247,Z6373,Z247,Z247⟩,⟨(R u32 Z1576 32),Z7403,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2645,Z4777⟩,⟨⟨Z591,Z6887,Z591,Z591⟩,⟨(R u98 Z1962 98),Z7605,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u123 Z3033 123),Z4971⟩,⟨⟨Z941,(R Z7041 u74 74),Z941,Z941⟩,(R u98 Z2167 98),Z3425,Z5181⟩,⟨⟨Z1165,(R Z7210 u74 74),Z1165,Z1165⟩,(R u48 Z2349 48),Z3703,Z5480⟩⟩,⟨⟨⟨Z300,(R Z6752 u74 74),Z300,Z300⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7468,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u113 Z2720 113),Z4854⟩,⟨⟨Z653,(R Z6913 u74 74),Z653,Z653⟩,⟨Z2007,Z7663,Z2007,Z2007⟩,Z3108,Z5036⟩,⟨⟨(R Z988 u81 81),Z7069,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u123 Z2232 123),Z3467,Z5256⟩,⟨⟨(R u96 (R u88 Z1244 88) 96),(R Z7237 u74 74),(R u96 (R u88 Z1244 88) 96),(R u96 (R u88 Z1244 88) 96)⟩,(R u112 Z2388 112),Z3794,Z5537⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5566,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u89 Z1283 89),(R Z7261 u74 74),(R u89 Z1283 89),(R u89 Z1283 89)⟩,(R u48 Z2403 48),Z3820⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R Z6759 u74 74),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1815 u97 97),Z7489,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2734,Z4888⟩,⟨⟨Z665,Z6924,Z665,Z665⟩,⟨Z2015,Z7787,Z2015,Z2015⟩,Z3139,Z5061⟩,⟨⟨Z999,Z7082,Z999,Z999⟩,Z2242,Z3503,Z5318⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5637,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1383 u25 25) u59 59),(R Z7289 u74 74),(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,(R u112 Z2437 112),Z3875⟩,⟨⟨(R u88 Z391 88),Z6797,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1871,Z7533,Z1871,Z1871⟩,Z2796,Z4929⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u94 94),Z6955,(R (R (R Z723 u74 74) u80 80) u94 94),(R (R (R Z723 u74 74) u80 80) u94 94)⟩,(R u48 Z2045 48),(R Z3236 u59 59),Z5101⟩,⟨⟨Z1082,(R Z7173 u74 74),Z1082,Z1082⟩,Z2302,Z3572,Z5392⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5841,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 Z1511 89),Z7328,(R u89 Z1511 89),(R u89 Z1511 89)⟩,(R u113 Z2602 113),Z4752⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z6828,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1946 u34 34),Z7560,(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R Z2887 u128 128),Z4947⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7005,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2110,Z3335,Z5157⟩,⟨⟨Z1127,(R Z7195 u74 74),Z1127,Z1127⟩,Z2337,Z3651,Z5437⟩⟩,⟨⟨⟨Z263,Z6717,Z263,Z263⟩,⟨(R u32 Z1628 32),Z7410,(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2674,Z4808⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u92 92),Z6897,(R (R (R Z617 u74 74) u80 80) u92 92),(R (R (R Z617 u74 74) u80 80) u92 92)⟩,⟨(R u98 Z1969 98),Z7617,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u123 (R Z3046 u121 121) 123),Z4976⟩,⟨⟨Z967,(R Z7048 u74 74),Z967,Z967⟩,Z2191,Z3434,Z5196⟩,⟨⟨Z1186,(R Z7219 u74 74),Z1186,Z1186⟩,(R u48 Z2360 48),Z3715,Z5488⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5603,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),(R Z7267 u74 74),(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,(R u48 Z2408 48),Z3825⟩,⟨⟨Z347,Z6766,Z347,Z347⟩,⟨Z1828,Z7495,Z1828,Z1828⟩,(R (R Z2755 u50 50) u53 53),Z4904⟩,⟨⟨Z669,Z6933,Z669,Z669⟩,Z2020,(R Z3153 u121 121),Z5073⟩,⟨⟨(R u88 Z1022 88),Z7088,(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u48 Z2253 48),Z3519,Z5339⟩⟩,⟨⟨⟨(R u2 Z152 2),Z5717,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u32 Z1418 32),Z7308,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2465 48),Z3881⟩,⟨⟨(R u65 Z447 65),Z6801,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7539,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R (R Z2813 u51 51) u53 53),Z4933⟩,⟨⟨Z741,Z6963,Z741,Z741⟩,(R u112 Z2061 112),(R u48 (R u32 Z3274 32) 48),Z5109⟩,⟨⟨(R Z1091 u81 81),(R Z7179 u74 74),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2314,Z3594,Z5411⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6035 u74 74),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1522 32),Z7337,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u123 (R u113 Z2612 113) 123),Z4757⟩,⟨⟨Z561,Z6852,Z561,Z561⟩,⟨Z1954,Z7574,Z1954,Z1954⟩,(R u122 Z2985 122),Z4951⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z7015,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R (R Z2135 u97 97) u121 121),Z3384,Z5164⟩,⟨⟨(R u88 Z1137 88),(R Z7201 u74 74),(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2341,Z3666,Z5446⟩⟩,⟨⟨⟨Z289,Z6734,Z289,Z289⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z7422,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R Z2678 u114 114),Z4830⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6904 u74 74),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1989,Z7653,Z1989,Z1989⟩,(R u123 (R Z3051 u121 121) 123),Z4994⟩,⟨⟨Z979,Z7055,Z979,Z979⟩,Z2204,Z3449,Z5220⟩,⟨⟨(R u96 (R u88 Z1229 88) 96),(R Z7226 u74 74),(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,(R u48 Z2364 48),Z3756,Z5497⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1329 u25 25) u58 58),(R Z7273 u74 74),(R (R Z1329 u25 25) u58 58),(R (R Z1329 u25 25) u58 58)⟩,(R u112 Z2429 112),Z3854⟩,⟨⟨Z351,Z6780,Z351,Z351⟩,⟨(R u98 Z1847 98),Z7503,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2762,Z4921⟩,⟨⟨Z678,Z6945,Z678,Z678⟩,Z2024,(R Z3179 u58 58),Z5083⟩,⟨⟨(R Z1039 u92 92),Z7095,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u112 Z2274 112),Z3525,Z5375⟩⟩,⟨⟨⟨(R u2 Z157 2),Z5777,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨Z1466,Z7314,Z1466,Z1466⟩,(R u112 Z2473 112),Z3886⟩,⟨⟨Z472,Z6809,Z472,Z472⟩,⟨Z1912,Z7545,Z1912,Z1912⟩,Z2834,Z4937⟩,⟨⟨(R (R Z771 u80 80) u95 95),Z6973,(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,(R u112 Z2073 112),Z3318,Z5119⟩,⟨⟨Z1100,(R Z7183 u74 74),Z1100,Z1100⟩,Z2319,Z3616,Z5423⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6203 u74 74),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1533 32),Z7398,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u123 (R u113 Z2616 113) 123),Z4762⟩,⟨⟨Z565,Z6870,Z565,Z565⟩,⟨Z1958,Z7600,Z1958,Z1958⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z4967⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z7033,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R Z2158 u34 34),Z3395,Z5171⟩,⟨⟨Z1160,(R Z7207 u74 74),Z1160,Z1160⟩,Z2346,Z3675,Z5458⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z6749 u74 74),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1786 u33 33) u51 51),Z7430,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u113 Z2714 113),Z4847⟩,⟨⟨Z647,(R Z6910 u74 74),Z647,Z647⟩,⟨Z1996,Z7660,Z1996,Z1996⟩,(R u123 (R u122 Z3080 122) 123),Z5001⟩,⟨⟨(R Z984 u81 81),Z7061,(R Z984 u81 81),(R Z984 u81 81)⟩,Z2228,Z3455,Z5248⟩,⟨⟨(R u96 (R u88 Z1238 88) 96),(R Z7232 u74 74),(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,(R u112 Z2378 112),Z3763,Z5516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z5626,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1360,(R Z7279 u74 74),Z1360,Z1360⟩,(R u112 Z2433 112),Z3866⟩,⟨⟨(R Z377 u24 24),Z6789,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u98 Z1857 98),Z7508,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R Z2782 u114 114),Z4925⟩,⟨⟨Z695,Z6951,Z695,Z695⟩,Z2029,(R u122 Z3189 122),Z5094⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z7101,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,(R u112 Z2285 112),Z3540,Z5385⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5818,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1489 u25 25),Z7320,(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u112 Z2481 112),Z4743⟩,⟨⟨Z519,Z6821,Z519,Z519⟩,⟨(R Z1922 u97 97),Z7551,(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z2840,Z4942⟩,⟨⟨(R (R Z775 u80 80) u95 95),Z6978,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,(R u57 Z2086 57),Z3326,Z5136⟩,⟨⟨(R Z1116 u24 24),(R Z7189 u74 74),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2332,Z3644,Z5432⟩⟩,⟨⟨⟨(R u2 Z259 2),Z6375,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R u32 Z1579 32),Z7404,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2647,Z4790⟩,⟨⟨(R (R (R Z612 u74 74) u80 80) u92 92),Z6888,(R (R (R Z612 u74 74) u80 80) u92 92),(R (R (R Z612 u74 74) u80 80) u92 92)⟩,⟨(R u98 Z1963 98),Z7611,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u123 Z3034 123),Z4972⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z7044 u74 74),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,(R u122 (R u98 Z2170 98) 122),Z3427,Z5182⟩,⟨⟨Z1167,(R Z7211 u74 74),Z1167,Z1167⟩,(R u48 Z2350 48),Z3704,Z5481⟩⟩,⟨⟨⟨Z308,(R Z6755 u74 74),Z308,Z308⟩,⟨Z1797,Z7469,Z1797,Z1797⟩,(R u113 Z2724 113),Z4871⟩,⟨⟨Z654,(R Z6916 u74 74),Z654,Z654⟩,⟨Z2009,Z7770,Z2009,Z2009⟩,(R u57 Z3117 57),Z5045⟩,⟨⟨Z989,Z7070,Z989,Z989⟩,Z2233,Z3488,Z5268⟩,⟨⟨(R u96 (R u88 Z1245 88) 96),(R Z7257 u74 74),(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,(R u112 Z2389 112),Z3799,Z5552⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5571,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u89 Z1286 89),(R Z7264 u74 74),(R u89 Z1286 89),(R u89 Z1286 89)⟩,(R u48 Z2404 48),Z3821⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z6760 u74 74),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1817 u97 97),Z7492,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2749,Z4892⟩,⟨⟨Z666,Z6925,Z666,Z666⟩,Z2016,Z3146,Z5065⟩,⟨⟨Z1005,Z7083,Z1005,Z1005⟩,(R u48 Z2243 48),Z3505,Z5319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5638,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u89 Z1400 89),Z7293,(R u89 Z1400 89),(R u89 Z1400 89)⟩,(R u48 Z2456 48),Z3876⟩,⟨⟨(R Z401 u80 80),Z6798,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1873,Z7534,Z1873,Z1873⟩,Z2807,Z4930⟩,⟨⟨Z724,Z6958,Z724,Z724⟩,(R u48 Z2048 48),(R u123 Z3248 123),Z5103⟩,⟨⟨Z1083,(R Z7174 u74 74),Z1083,Z1083⟩,Z2308,Z3575,Z5396⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5842,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1516 u94 94) u95 95),Z7331,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,(R u123 (R u113 Z2603 113) 123),Z4753⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6848,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1950 u34 34),Z7563,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u57 (R u49 Z2910 49) 57),Z4948⟩,⟨⟨Z883,Z7009,Z883,Z883⟩,(R (R Z2130 u97 97) u121 121),Z3337,Z5158⟩,⟨⟨Z1131,(R Z7196 u74 74),Z1131,Z1131⟩,Z2338,Z3652,Z5438⟩⟩,⟨⟨⟨Z267,Z6718,Z267,Z267⟩,⟨(R u32 Z1635 32),Z7411,(R u32 Z1635 32),(R u32 Z1635 32)⟩,(R Z2675 u114 114),Z4812⟩,⟨⟨Z618,(R Z6901 u74 74),Z618,Z618⟩,⟨Z1970,Z7619,Z1970,Z1970⟩,(R u123 (R Z3047 u121 121) 123),Z4977⟩,⟨⟨Z970,(R Z7049 u74 74),Z970,Z970⟩,Z2193,Z3443,Z5198⟩,⟨⟨Z1187,(R Z7220 u74 74),Z1187,Z1187⟩,(R u48 Z2361 48),Z3716,Z5489⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5607,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),(R Z7268 u74 74),(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,(R u48 Z2409 48),Z3829⟩,⟨⟨Z348,Z6772,Z348,Z348⟩,⟨(R Z1844 u34 34),Z7496,(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R (R Z2757 u50 50) u53 53),Z4905⟩,⟨⟨Z670,Z6934,Z670,Z670⟩,Z2021,(R Z3154 u121 121),Z5078⟩,⟨⟨Z1025,Z7090,Z1025,Z1025⟩,(R u48 Z2255 48),Z3521,Z5357⟩⟩,⟨⟨⟨(R u2 Z153 2),Z5718,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u32 Z1424 32),Z7311,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2466 48),Z3882⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z6802,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1899,Z7540,Z1899,Z1899⟩,Z2815,Z4934⟩,⟨⟨Z742,Z6964,Z742,Z742⟩,(R u112 Z2064 112),(R u48 (R u32 Z3280 32) 48),Z5113⟩,⟨⟨(R Z1093 u81 81),(R Z7180 u74 74),(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z2315,Z3613,Z5418⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6045,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1530 32),Z7377,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u113 Z2613 113),Z4759⟩,⟨⟨Z562,Z6856,Z562,Z562⟩,⟨(R u98 Z1955 98),Z7577,(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u122 Z2988 122),Z4952⟩,⟨⟨Z920,Z7018,Z920,Z920⟩,Z2136,Z3385,Z5166⟩,⟨⟨Z1140,(R Z7202 u74 74),Z1140,Z1140⟩,Z2343,Z3668,Z5452⟩⟩,⟨⟨⟨Z293,Z6735,Z293,Z293⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z7425,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R u113 Z2708 113),Z4833⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6905 u74 74),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1990,Z7655,Z1990,Z1990⟩,Z3052,Z4995⟩,⟨⟨Z981,Z7056,Z981,Z981⟩,(R Z2210 u59 59),Z3451,Z5225⟩,⟨⟨(R u96 (R u88 Z1232 88) 96),(R Z7229 u74 74),(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,(R u112 Z2375 112),Z3758,Z5498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1330 u25 25) u58 58),(R Z7274 u74 74),(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,(R u112 Z2430 112),Z3859⟩,⟨⟨Z352,Z6781,Z352,Z352⟩,⟨(R u98 Z1848 98),Z7504,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2768,Z4922⟩,⟨⟨Z692,Z6946,Z692,Z692⟩,Z2025,(R Z3181 u58 58),Z5089⟩,⟨⟨Z1042,Z7098,Z1042,Z1042⟩,(R u112 Z2275 112),Z3528,Z5379⟩⟩,⟨⟨⟨Z185,Z5797,Z185,Z185⟩,⟨Z1480,Z7315,Z1480,Z1480⟩,(R u112 Z2474 112),Z4734⟩,⟨⟨Z478,Z6811,Z478,Z478⟩,⟨(R Z1918 u97 97),Z7546,(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2835,Z4938⟩,⟨⟨(R Z772 u80 80),Z6974,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u112 Z2074 112),Z3320,Z5122⟩,⟨⟨Z1101,(R Z7184 u74 74),Z1101,Z1101⟩,Z2326,Z3619,Z5424⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6353,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1534 32),Z7399,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2617 113),Z4763⟩,⟨⟨Z567,Z6874,Z567,Z567⟩,⟨Z1959,Z7601,Z1959,Z1959⟩,(R u123 Z3030 123),Z4969⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z7039 u74 74),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R (R Z2162 u34 34) u58 58),Z3399,Z5172⟩,⟨⟨Z1161,(R Z7208 u74 74),Z1161,Z1161⟩,Z2347,Z3677,Z5459⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z6750 u74 74),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7454,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u113 Z2718 113),Z4850⟩,⟨⟨Z648,(R Z6911 u74 74),Z648,Z648⟩,⟨Z1998,Z7661,Z1998,Z1998⟩,(R u123 (R u122 Z3081 122) 123),Z5013⟩,⟨⟨(R Z985 u81 81),Z7064,(R Z985 u81 81),(R Z985 u81 81)⟩,(R u123 Z2229 123),Z3456,Z5250⟩,⟨⟨(R u96 (R u88 Z1241 88) 96),(R Z7233 u74 74),(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,(R u112 Z2385 112),Z3764,Z5520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5627,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1368,(R Z7282 u74 74),Z1368,Z1368⟩,(R u112 Z2434 112),Z3868⟩,⟨⟨(R Z379 u24 24),Z6792,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u98 Z1859 98),Z7511,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R Z2783 u114 114),Z4926⟩,⟨⟨Z697,Z6952,Z697,Z697⟩,(R u48 Z2032 48),(R (R Z3208 u94 94) u128 128),Z5095⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z7102,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,(R u112 Z2286 112),Z3564,Z5389⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5822,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1490,Z7323,Z1490,Z1490⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4744⟩,⟨⟨Z522,Z6822,Z522,Z522⟩,⟨(R Z1923 u97 97),Z7553,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2841,Z4944⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6981,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u57 Z2089 57),Z3328,Z5139⟩,⟨⟨(R Z1121 u24 24),(R Z7190 u74 74),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2333,Z3645,Z5434⟩⟩,⟨⟨⟨(R u2 Z260 2),Z6381,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨(R u32 Z1581 32),Z7405,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z2649 u50 50) u51 51),Z4794⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z6889,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨Z1966,Z7612,Z1966,Z1966⟩,(R u123 Z3035 123),Z4973⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7045 u74 74),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u122 (R u98 Z2176 98) 122),Z3428,Z5186⟩,⟨⟨(R Z1173 u24 24),(R Z7214 u74 74),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u48 Z2351 48),Z3707,Z5482⟩⟩,⟨⟨⟨Z309,(R Z6756 u74 74),Z309,Z309⟩,⟨Z1798,Z7470,Z1798,Z1798⟩,(R u113 Z2725 113),Z4875⟩,⟨⟨Z658,Z6917,Z658,Z658⟩,⟨Z2010,Z7771,Z2010,Z2010⟩,(R u57 Z3118 57),Z5046⟩,⟨⟨Z991,Z7073,Z991,Z991⟩,(R u123 Z2234 123),Z3498,Z5285⟩,⟨⟨(R u96 (R u88 Z1247 88) 96),(R Z7258 u74 74),(R u96 (R u88 Z1247 88) 96),(R u96 (R u88 Z1247 88) 96)⟩,(R u112 Z2390 112),Z3800,Z5559⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18080 ok18080)
