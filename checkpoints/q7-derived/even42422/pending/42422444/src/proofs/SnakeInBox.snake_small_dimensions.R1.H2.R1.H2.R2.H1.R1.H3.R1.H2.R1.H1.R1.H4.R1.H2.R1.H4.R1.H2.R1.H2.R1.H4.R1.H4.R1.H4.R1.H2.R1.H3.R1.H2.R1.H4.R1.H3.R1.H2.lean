import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s13825 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1126015363751673938) (lf 90117) (lf 90117)) (lf 2105535) (lf 140204578660539) (lf 1157562556744679498)) (node (lf 14698143901) (lf 1522266157712302098) (lf 3326251) (lf 9395552268)) (node (lf 11611234469) (lf 17114587355) (lf 7379454317788934766616) (lf 16509747238)) (node (lf 9002857885867424645268) (lf 140203773452463) (lf 9371927887421373104206) (lf 1098959680724336660))) (node (node (lf 1155085) (lf 179226167279687) (lf 140204578889919) (lf 738667307118723080)) (node (lf 270365) (lf 14564368533) (lf 3293511) (lf 8781316788803793485836)) (node (lf 104465417232554) (lf 1777873) (lf 9150485872852442087464) (lf 135251876560946)) (node (lf 12416622745) (lf 16846348531) (lf 765700456734605324) (lf 1107983372787269670))) (node (node (lf 5570453523) (lf 1679437) (lf 3227907) (lf 573448)) (node (lf 12080971941) (lf 14564384981) (lf 3424599) (lf 9076707888363561631756)) (node (lf 16174686381) (lf 7584161865) (lf 9150512897748741242926) (lf 16778215528)) (node (lf 16845889723) (lf 1135043461982863540) (lf 13557309514) (lf 93465468256298))) (node (node (lf 14429708441) (lf 1071978771065200842) (lf 3490073) (lf 801730896981164040)) (node (lf 32438613270539) (lf 9224371956933029675210) (lf 3506553) (lf 11006427172)) (node (lf 29140480991253) (lf 15772262573) (lf 9372062982216054931510) (lf 9002776801278559600660)) (node (lf 12819325111) (lf 2039929) (lf 1157559255659610148) (lf 1071954575231598642)))) (node (node (node (lf 872488965) (lf 1515697) (lf 9372081034554964132026) (lf 141301337882706)) (node (lf 119859250970780) (lf 119861130461395) (lf 3162419) (lf 115458116829196)) (node (lf 11879686309) (lf 17114587343) (lf 9372026936926361485336) (lf 111062083518506)) (node (lf 16577405111) (lf 9372026984762365821102) (lf 9372063014101892137072) (lf 9224480003735157653524))) (node (node (lf 95118293082253) (lf 14497218761) (lf 9445881521099197104318) (lf 909804095508938760)) (node (lf 1319065) (lf 9003002018649834406036) (lf 3260747) (lf 76972793577484)) (node (lf 130854635831471) (lf 1712289) (lf 9150512894450206359592) (lf 16375513158)) (node (lf 16711622809) (lf 16846315699) (lf 1157559254048997388) (lf 134148204068902))) (node (node (lf 46731190542357) (lf 14027432139) (lf 3318163) (lf 16509747208)) (node (lf 161631833538599) (lf 16711885001) (lf 3514795) (lf 9932423188)) (node (lf 32439284441139) (lf 62129453998121) (lf 9371765743541136310324) (lf 137455329034356)) (node (lf 16845856939) (lf 2023543) (lf 1319016) (lf 9002920928561263624234))) (node (node (lf 1761439) (lf 7583965261) (lf 3408159) (lf 111057654333448)) (node (lf 1342104577746755594) (lf 14832853197) (lf 3244411) (lf 130852890460196)) (node (lf 93091568025198314593222676) (lf 138554573144236) (lf 9298086856935755857978) (lf 7453286327881157722132)) (node (lf 12819292335) (lf 136905775554777) (lf 909820594022334506) (lf 1098976173398753330)))) (node (node (node (lf 2483134469) (lf 2105521) (lf 14020102025498824769596) (lf 141303619682408)) (node (lf 10478164998020239958036) (lf 1744981) (lf 3309875) (lf 6051198665889813790732)) (node (lf 11611185293) (lf 106390194915959185433296928) (lf 7896044218846057807900) (lf 134151828045866)) (node (lf 1107989974287311026) (lf 13577380161131920359472) (lf 1318920) (lf 7748434241857140441124))) (node (node (lf 112161729937549) (lf 1486230763086635018) (lf 1056889) (lf 1098955282677071880)) (node (lf 2751766533) (lf 14967038163) (lf 3490125) (lf 7453250294686092181516)) (node (lf 3288670225) (lf 1990891) (lf 9371765739143089799212) (lf 134153975529546)) (node (lf 103916399648939) (lf 68727597867093) (lf 1318950) (lf 1126034055449444390))) (node (node (lf 117108525703317) (lf 13758980237) (lf 3449251) (lf 801722100888010760)) (node (lf 57727112241161) (lf 67626206978123) (lf 3441009) (lf 115458653700116)) (node (lf 102816619602099) (lf 1925323) (lf 9371846809433940754486) (lf 8781388850795878055956)) (node (lf 8389107741) (lf 1684415537855774774) (lf 17248977012) (lf 9076743933653255077930))) (node (node (lf 1253401) (lf 14027448521) (lf 3211559) (lf 1071972167417741320)) (node (lf 128654538801323) (lf 16980353237) (lf 3473789) (lf 11408850982)) (node (lf 99517816152213) (lf 1957999) (lf 9371873840927309676616) (lf 1098959680724058132)) (node (lf 17114325167) (lf 2056315) (lf 1157559256599134258) (lf 1098993765584617542)))) (node (node (node (lf 40134926082057) (lf 1671368) (lf 9445872513900345000124) (lf 1157560360539963508)) (node (lf 157234323783711) (lf 14832804051) (lf 3408193) (lf 666609715362562060)) (node (lf 34637770743847) (lf 1826977) (lf 7379508369780556333096) (lf 115460666966066)) (node (lf 8120639513) (lf 16577896691) (lf 17247830024) (lf 93465468026918))) (node (node (lf 114361021759633) (lf 129207314784459) (lf 2105585) (lf 11006148616)) (node (lf 10773132750418941878276) (lf 8120901719) (lf 3277139) (lf 9002776796880513089548)) (node (lf 11879702697) (lf 958501) (lf 8855337970971087274030) (lf 134154512400466)) (node (lf 16845873339) (lf 7852433461) (lf 11946696754) (lf 801734199140040746))) (node (node (lf 116558702772373) (lf 14832738445) (lf 3178773) (lf 81370839941128)) (node (lf 12349472937) (lf 138003407855819) (lf 3277175) (lf 137448886583316)) (node (lf 133053390700723) (lf 16040943787) (lf 9371900852629469298742) (lf 1098959680723795988)) (node (lf 12685058221) (lf 9372063017957968363734) (lf 17249026170) (lf 1125993373519118378))) (node (node (lf 12416393365) (lf 16174948553) (lf 3195179) (lf 1126034055449444360)) (node (lf 24741897609229) (lf 6376087639) (lf 9371765723749927010320) (lf 14093533222)) (node (lf 134702591025301) (lf 69826438094895) (lf 9372062994310682837068) (lf 8781596016378737475604)) (node (lf 1564861) (lf 69827243499579) (lf 134151224066118) (lf 9003083075740035301450))))) (node (node (node (node (node (lf 155653) (lf 1126035154961088616) (lf 155653) (lf 155653)) (lf 1548465) (lf 138004481663163) (lf 115455700910113)) (node (lf 14698373277) (lf 1522266157846519826) (lf 3391789) (lf 93467883945996)) (node (lf 12684992683) (lf 14967038159) (lf 7895981166252251250712) (lf 16778215462)) (node (lf 1499191) (lf 140203773255855) (lf 9150666037728258162766) (lf 1107966880113295380))) (node (node (lf 24740957921293) (lf 179226167328839) (lf 140204578824415) (lf 765688905285599240)) (node (lf 270361) (lf 16443482325) (lf 3342663) (lf 9076464693983683182604)) (node (lf 1071961176731410602) (lf 2105561) (lf 9371846801737359360040) (lf 137450899849266)) (node (lf 16711622837) (lf 16577880275) (lf 909815644810723340) (lf 1125997771565187110))) (node (node (lf 1220629) (lf 44535388921869) (lf 3252619) (lf 14093533192)) (node (lf 12081004709) (lf 14564384969) (lf 3318163) (lf 945832894541742092)) (node (lf 11879653521) (lf 8121032777) (lf 9298086850338686091310) (lf 134156391448686)) (node (lf 12550824107) (lf 1117027414004367540) (lf 17248632906) (lf 1098971775351963690))) (node (node (lf 1499289) (lf 122059751022794) (lf 3391773) (lf 97859890626568)) (node (lf 32438747488267) (lf 8389369933) (lf 3187075) (lf 111061680865316)) (node (lf 64324987412517) (lf 16980517069) (lf 9372080996614564446262) (lf 9076563777573532024852)) (node (lf 12819325103) (lf 66528440393833) (lf 17247830054) (lf 909824988243640370)))) (node (node (node (lf 1409359877) (lf 1515681) (lf 9298289549712696230074) (lf 1098993768604794962)) (node (lf 14631256220) (lf 133055269994707) (lf 3195187) (lf 9396092940)) (node (lf 11879686285) (lf 14966972575) (lf 7379454319987958022172) (lf 115460130095146)) (node (lf 12819292339) (lf 9372026984762097385646) (lf 9372081028500401651824) (lf 945846087204519972))) (node (node (lf 112711552868493) (lf 1663051) (lf 9445881518900173848766) (lf 945832893064773640)) (node (lf 1319057) (lf 1761367) (lf 3293515) (lf 1098955282677284876)) (node (lf 130854635823274) (lf 9445732885817342951584) (lf 9372026945722454507560) (lf 16778215494)) (node (lf 9150418326558640242840) (lf 16309182643) (lf 10805739540) (lf 135247849914406))) (node (node (lf 83418980840614172431630340) (lf 14832738507) (lf 3326211) (lf 16778215432)) (node (lf 1384489) (lf 14564270233) (lf 3285391) (lf 97866467393556)) (node (lf 1378131176279400466) (lf 66527500509225) (lf 9371864822732938641460) (lf 137455463252086)) (node (lf 9224227824150620029098) (lf 69827109511255) (lf 2105448) (lf 945849387216158762))) (node (node (lf 14429905055) (lf 5436448785) (lf 3178789) (lf 1071967769371164680)) (node (lf 1342104577880973322) (lf 16980353243) (lf 3391869) (lf 134151425392676)) (node (lf 101716973740197) (lf 131957100478636) (lf 9371873833230728282170) (lf 801722104512135188)) (node (lf 12819292319) (lf 136905775554745) (lf 141298653528106) (lf 1125997771565629490)))) (node (node (node (lf 2483200005) (lf 2105505) (lf 16980599029) (lf 141304022384744)) (node (lf 85837127663781805736230924) (lf 64327135158293) (lf 3326259) (lf 666609713215078412)) (node (lf 6936768500368374268044) (lf 1827033) (lf 9371864809538799108124) (lf 135251339690026)) (node (lf 8120639543) (lf 16175194321) (lf 88520618311688) (lf 801730900605157412))) (node (node (lf 112161730035853) (lf 1486237360156401674) (lf 2105599) (lf 1107962482066030600)) (node (lf 3557138469) (lf 16577650899) (lf 3162451) (lf 7748398199865981878284)) (node (lf 7583703081) (lf 16242262246) (lf 9372026947921477763116) (lf 135253487173706)) (node (lf 12685107379) (lf 68727597867061) (lf 2105382) (lf 801734196858339370))) (node (node (lf 117110136316053) (lf 1712333) (lf 3482023) (lf 81368558239752)) (node (lf 101166882300068) (lf 67626072694859) (lf 3457393) (lf 9932963860)) (node (lf 102266796671155) (lf 1925291) (lf 9371864823832450269238) (lf 9076536755975767752724)) (node (lf 12685107381) (lf 140204444672231) (lf 16510099574) (lf 1071950177185366058))) (node (node (lf 10330573028833030774804) (lf 16174948559) (lf 3260711) (lf 1108000964973576200)) (node (lf 128655344107691) (lf 14832803997) (lf 3506557) (lf 11945787430)) (node (lf 134702322573477) (lf 69826572574799) (lf 9372026963314640552008) (lf 909808495569223700)) (node (lf 516153) (lf 69827377979483) (lf 141300800766022) (lf 945866979402203210)))) (node (node (node (lf 2885787659) (lf 1736904) (lf 2089087) (lf 1157562559563251828)) (node (lf 157236471267359) (lf 16443416787) (lf 3162439) (lf 7453151215494289850380)) (node (lf 61026049810471) (lf 1810641) (lf 9371765736944066543656) (lf 11946229810)) (node (lf 12416639157) (lf 16846332147) (lf 134151224066056) (lf 97861232902182))) (node (node (lf 936845490254913676) (lf 128656686547147) (lf 3162371) (lf 311304)) (node (lf 99517413531813) (lf 8120901717) (lf 3293523) (lf 801717704183922700)) (node (lf 11879702673) (lf 16577847527) (lf 9371846805035894243374) (lf 15972810856)) (node (lf 12819325107) (lf 139104664576213) (lf 17248436274) (lf 8781451913285289263146))) (node (node (lf 116560313385109) (lf 1679501) (lf 3195157) (lf 1098959680723648520)) (node (lf 101166882300068) (lf 14698569931) (lf 3408249) (lf 11006165028)) (node (lf 1482805) (lf 16846250187) (lf 9371927874227233570870) (lf 7453250299084138692628)) (node (lf 16980091061) (lf 9372063017957968363702) (lf 738678859507204116) (lf 9224443987032766529578))) (node (node (lf 119309428007061) (lf 14027399313) (lf 3244331) (lf 1126035154961088520)) (node (lf 11068316686594672459788) (lf 6376054815) (lf 7896044212248988041232) (lf 852006)) (node (lf 134702322458773) (lf 1648379043718479918) (lf 9372081008709192351820) (lf 9002956945263654748180)) (node (lf 1564857) (lf 1702428837122097210) (lf 141304022384710) (lf 9076897073632771997770))))) (node (node (node (node (lf 155659) (lf 1548449) (lf 9372081034555501134042) (lf 115459526295634)) (node (lf 12483543196) (lf 120410953392339) (lf 3457325) (lf 97865930522636)) (node (lf 11611234445) (lf 17114587351) (lf 9371765728147973521432) (lf 97867943788586)) (node (lf 65424633258023) (lf 9372026984762366017742) (lf 9372026969911710318676) (lf 1125981278891212820))) (node (node (lf 42333143965709) (lf 1646665) (lf 140204578824383) (lf 801717702841434120)) (node (lf 1319071) (lf 14832803989) (lf 3195211) (lf 765688905285812236)) (node (lf 130853696299178) (lf 1777825) (lf 9371864816135868874792) (lf 13556596806)) (node (lf 12416524441) (lf 16577880243) (lf 1071933684510367756) (lf 6979895334))) (node (node (lf 15944596496403) (lf 1495245659191222284) (lf 3260675) (lf 851976)) (node (lf 161631296618535) (lf 14564368585) (lf 3408225) (lf 9076743917160580661260)) (node (lf 16174686377) (lf 66528037642313) (lf 9371873826633658515502) (lf 137454926381166)) (node (lf 138001260109995) (lf 1135041812513849524) (lf 14094180434) (lf 7748542331546732412970))) (node (node (lf 1761433) (lf 1071978771065200842) (lf 3473693) (lf 6979633160)) (node (lf 1342104577880981547) (lf 8389369885) (lf 3195259) (lf 115459727441956)) (node (lf 64324987412501) (lf 16980222125) (lf 9371864826031473524794) (lf 9224137730163476873236)) (node (lf 12819325087) (lf 113643749955258445950812216) (lf 134151224066086) (lf 945853785262669874)))) (node (node (node (lf 2483101701) (lf 2105529) (lf 9372076526007534436538) (lf 141303216980072)) (node (lf 14631256222) (lf 133055538430163) (lf 3227955) (lf 134149814779916)) (node (lf 103915460010125) (lf 778329) (lf 7895990175650529263644) (lf 11409358890)) (node (lf 16577388723) (lf 9372022478413690945710) (lf 9372081032898448162936) (lf 765702103586127908))) (node (node (lf 112711552966797) (lf 50033081278475) (lf 2105473) (lf 76972793364488)) (node (lf 1351717) (lf 65426781003847) (lf 3342667) (lf 6567806579146423091212)) (node (lf 3288702993) (lf 1925351) (lf 9372080988917983051816) (lf 13556842570)) (node (lf 1531963) (lf 2007157) (lf 11007172644) (lf 137447141605414))) (node (node (lf 83418980840616371454885892) (lf 1679563) (lf 3350935) (lf 738671705165299720)) (node (lf 22542605918217) (lf 16711884953) (lf 3309935) (lf 9932685332)) (node (lf 1378133375302656018) (lf 1958123) (lf 9372026952319524274228) (lf 6272631656766815633428)) (node (lf 8389107765) (lf 66528440148023) (lf 15973228654) (lf 8781596028473365381162))) (node (node (lf 1761463) (lf 7583965201) (lf 3309861) (lf 1098989367538040840)) (node (lf 102266259734699) (lf 14832853149) (lf 3416479) (lf 135250937036836)) (node (lf 101716973740181) (lf 138554170245292) (lf 8855365006862502707272) (lf 9224173758960495902740)) (node (lf 17114325175) (lf 1153058410315055288) (lf 1157559256062263338) (lf 9076870038840868192306)))) (node (node (node (lf 22541666230281) (lf 9445588753034933305504) (lf 16980599005) (lf 1157559260625666158)) (node (lf 10537312397) (lf 12544308438262711230484) (lf 3424565) (lf 6272559594774731063308)) (node (lf 1433647) (lf 1827025) (lf 9372026939125384740892) (lf 137450362978346)) (node (lf 8120639541) (lf 16175194289) (lf 141297176444936) (lf 9002812838871671652388))) (node (node (lf 44533509398537) (lf 1486237360290619402) (lf 2105597) (lf 1125976880843948040)) (node (lf 3020201989) (lf 1108007568621101266) (lf 3195219) (lf 765688909446594572)) (node (lf 7583703057) (lf 958569) (lf 9371765740242601426990) (lf 14093713490)) (node (lf 138001394393267) (lf 66528305913909) (lf 11409825834) (lf 7453286339975785627690))) (node (node (lf 117110136348821) (lf 14027432077) (lf 3514795) (lf 909808493555515400)) (node (lf 11812544676) (lf 14967070931) (lf 3211639) (lf 134150351650836)) (node (lf 133053122248883) (lf 16846282987) (lf 9150512902146787754038) (lf 801722100888158228)) (node (lf 12685107373) (lf 140204310421687) (lf 17248993398) (lf 1098971775352242218))) (node (node (lf 10330573028833030774792) (lf 14027432137) (lf 3309863) (lf 1126015363751493640)) (node (lf 128655344124075) (lf 16980353229) (lf 7895981161854204739600) (lf 573478)) (node (lf 134702322573461) (lf 69826572574767) (lf 9371900864724097204300) (lf 9002920916466635718676)) (node (lf 466993) (lf 69827377979451) (lf 10805379142) (lf 9002956974950468698186)))) (node (node (node (lf 5033271307) (lf 1736908) (lf 69827243729007) (lf 9395339272)) (node (lf 1288081174635479071) (lf 14295916693) (lf 3211591) (lf 7748299120674179547148)) (node (lf 131403519221931) (lf 2105565) (lf 7600959370658021179432) (lf 130853829984306)) (node (lf 12416639145) (lf 16443662547) (lf 141303753916424) (lf 97863514603558))) (node (node (lf 3422724115) (lf 128657491853515) (lf 3195139) (lf 11408850952)) (node (lf 98967590600869) (lf 8120901705) (lf 3342675) (lf 801717706465624076)) (node (lf 16174686383) (lf 16510730471) (lf 9371864819434403758126) (lf 16375513192)) (node (lf 138001528610995) (lf 139104664330421) (lf 1318982) (lf 9076599818465178959914))) (node (node (lf 1302681) (lf 1695823) (lf 3408153) (lf 1107966880112607240)) (node (lf 32438747504683) (lf 16846119123) (lf 3424633) (lf 93469494558756)) (node (lf 31339638579221) (lf 16846250155) (lf 9150666024534118629430) (lf 7748398204264028389396)) (node (lf 16980091053) (lf 9372063017957968232630) (lf 1157559254585868308) (lf 9224480015829785559082))) (node (node (lf 972878685320454292) (lf 1728595) (lf 3260715) (lf 81373255860236)) (node (lf 11879686315) (lf 14967070935) (lf 9371864802941729341456) (lf 15972810790)) (node (lf 6936804533563976614036) (lf 140203907735783) (lf 9150566958536455831630) (lf 9076743921558627172372)) (node (lf 1564849) (lf 139105067229371) (lf 141300801011786) (lf 1071972167417921618))))) (node (node (node (node (lf 141838208024580) (lf 2105533) (lf 9372081034555501134010) (lf 115457378811986)) (node (lf 14631026844) (lf 133605361361107) (lf 3506477) (lf 111060070252556)) (node (lf 97318390243469) (lf 14967038111) (lf 9371864807339775852568) (lf 11409080362)) (node (lf 12416639155) (lf 9372026984762366017710) (lf 9372026971011221946454) (lf 9224470996535902896148))) (node (node (lf 42334217674757) (lf 57729259986953) (lf 9445881521099733975230) (lf 76970511663112)) (node (lf 1319069) (lf 16443416725) (lf 3244363) (lf 801717702841647116)) (node (lf 1071961176731410602) (lf 2105553) (lf 8855364989270316662824) (lf 852038)) (node (lf 16711622825) (lf 16846315731) (lf 1071933685786066956) (lf 134148203790374))) (node (node (lf 29139004497941) (lf 14027432139) (lf 3293443) (lf 15972810760)) (node (lf 161631833489447) (lf 14564368537) (lf 3440993) (lf 90169885884436)) (node (lf 1466419) (lf 66528037642281) (lf 9150666020136072118318) (lf 135256305746036)) (node (lf 16845856947) (lf 1135043461982617780) (lf 17248698450) (lf 909820590197129258))) (node (node (lf 14429905049) (lf 130856783577295) (lf 3490077) (lf 134148203528200)) (node (lf 1342097980676988938) (lf 14832853205) (lf 3219847) (lf 11006705700)) (node (lf 93091568025198314593337364) (lf 138554573144268) (lf 8043708259921224646714) (lf 801722102230433812)) (node (lf 17114325179) (lf 113643749955257345633878072) (lf 141303619682342) (lf 1071954575231877170)))) (node (node (node (lf 1409392645) (lf 1450145) (lf 2072701) (lf 134151224066152)) (node (lf 1286173) (lf 133055538446547) (lf 3277107) (lf 137448349712396)) (node (lf 12684992677) (lf 729169) (lf 9371765730346996776988) (lf 130853293113386)) (node (lf 16577454263) (lf 1974385) (lf 141296639508488) (lf 9002776810074652622884))) (node (node (lf 112160656195725) (lf 1486237360290627659) (lf 1056893) (lf 1071933684510195720)) (node (lf 3557105701) (lf 12618104422856315822162) (lf 3391821) (lf 765688907164893196)) (node (lf 7583703085) (lf 1990887) (lf 7895990184446622285868) (lf 130855440597066)) (node (lf 67623924949035) (lf 8389599349) (lf 17248321572) (lf 1108019656671526950))) (node (node (lf 99516339658901) (lf 13758980237) (lf 3416479) (lf 81366410756104)) (node (lf 57727112241189) (lf 1794139) (lf 3408241) (lf 111060607123476)) (node (lf 1378133375436873746) (lf 2056427) (lf 9371783759039157452854) (lf 6567779561946705330196)) (node (lf 8389107757) (lf 1684412239320891446) (lf 17248927854) (lf 9002956957358282653738))) (node (node (lf 117659959279768) (lf 14027448525) (lf 3162407) (lf 1107996566926999560)) (node (lf 1053944579064430763) (lf 14832804045) (lf 3441021) (lf 137449960325156)) (node (lf 103915996995749) (lf 138554572898476) (lf 9150512912042392404040) (lf 81370840350740)) (node (lf 12819226783) (lf 1153058410180837560) (lf 141299190399026) (lf 115455700910150)))) (node (node (node (lf 40133852274697) (lf 14295867593) (lf 16980598973) (lf 1157562559160598638)) (node (lf 8117414157133615890572) (lf 14564368595) (lf 3350935) (lf 6567707499954620760076)) (node (lf 26941189349415) (lf 2105567) (lf 9372026940224896368670) (lf 11945951282)) (node (lf 8120639529) (lf 1153054011731607728) (lf 141300800765960) (lf 801734195516096550))) (node (node (lf 10035244966473436856328) (lf 120410416455883) (lf 2105593) (lf 9932275720)) (node (lf 3557072901) (lf 5973401673) (lf 3227987) (lf 8781415867995595816972)) (node (lf 11879702701) (lf 860197) (lf 7600959373956556062766) (lf 130855977467986)) (node (lf 12685107371) (lf 8389566517) (lf 17248370730) (lf 7748434245155675324458))) (node (node (lf 98966516727957) (lf 1810637) (lf 3440913) (lf 945837291111350280)) (node (lf 12349415588) (lf 16846151899) (lf 3252619) (lf 135249863294996)) (node (lf 133053390684339) (lf 16040943819) (lf 9371873831031705026614) (lf 81370840088596)) (node (lf 12685107357) (lf 140204310192311) (lf 16778535034) (lf 1107978974741200938))) (node (node (lf 84628054252200188107194376) (lf 16174948557) (lf 3326247) (lf 1126030756914511880)) (node (lf 1417261) (lf 14832738461) (lf 7895990169053459496976) (lf 13556596774)) (node (lf 101716973625493) (lf 62129856700463) (lf 9372026965513663807564) (lf 945837292588253204)) (node (lf 96718788214909369626001440) (lf 68727731871803) (lf 17247830086) (lf 9076743951245441122378)))) (node (node (node (lf 5033517067) (lf 179225630408775) (lf 140204578889951) (lf 666609712007053320)) (node (lf 270367) (lf 16443449557) (lf 3260743) (lf 666609717644263436)) (node (lf 131404458746027) (lf 1810593) (lf 8855337967672552390696) (lf 134152364916786)) (node (lf 12416622761) (lf 16443662515) (lf 10805673996) (lf 1098976173398310950))) (node (node (lf 5570207763) (lf 128657491869899) (lf 3219847) (lf 11945787400)) (node (lf 11544101029) (lf 8120901657) (lf 3391829) (lf 9002920912068589207564)) (node (lf 11879686313) (lf 8121098345) (lf 8855364992568851546158) (lf 16509747304)) (node (lf 12819325099) (lf 1135043461982863572) (lf 2105414) (lf 9224173771055123808298))) (node (node (lf 12282224793) (lf 61028197556295) (lf 3424537) (lf 1125981278890524680)) (node (lf 25841543503883) (lf 16846119115) (lf 3449251) (lf 97867541135396)) (node (lf 33538661834773) (lf 15772246187) (lf 9372026953419035902006) (lf 765693307493105684)) (node (lf 4228309023) (lf 9372063017957162926262) (lf 141298250874916) (lf 945853783786176562))) (node (node (lf 12550660253) (lf 1522263958689046546) (lf 3309867) (lf 90169349013516)) (node (lf 95119232770189) (lf 14967070927) (lf 9372026932528314974224) (lf 16375513126)) (node (lf 9002857885867424759956) (lf 132507192058031) (lf 9298140911126400680014) (lf 1071938082557460500)) (node (lf 1564833) (lf 139105067032763) (lf 1157555959674814538) (lf 1098993765584797778))))))
set_option maxRecDepth 524288 in
private def p13825 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11621a820d087221741b7402d8422081c43781128057011421984370ac210e421a836702d210d421984370ac2158c016804300560ec41d985590a92014c02a85050a1e028c17281d1024e113c2318090824f10cc21b85610332028c22e8072805700b40218127086610dc2b084390abe10d42b1842d064e084c108802b0a1e028417281d104d210440fa84eb09e6113c22a84cf08ce0e44049826d00422212015c02d087210d4022836706d2049c21984370ac2157c216816707ce137422884d1005613e409a826d072107360e6841082cf06640ca8505009e1522016c167087210d4022836706d210cc18e8213040e0af4171850f005a025a171c127086610dc2b084350ac610b41918213041a09a40cc807d0a090af621984370ac210d42b18323063a0eb41d882a90ab109a60e882e507ce104426d84ed09d505a615d82bd0ab2085c2a8402b864e084c108802b0075059e21a843702ce0e7414d83be82cf10cc21b8561086a049c2b1812f875e1842093c433086e158421c833e808b10cc21b85610872157c108820d008a049c1a3887a824f0114093834f06a210dc198843507160efc14d85fd0c2610cc18e831705c21824169855a808b10cc21b8561086a158c1d78045087210d42214045825e049c1a78353066210cc21b85610872157c21a8563085a0c741098207012e143c17281d1082213ac22784cf008a20741df8441042e0dbc2a980bb04d2146c0998347072104be0938331086610dc2b084350ac615241e083b3025e0112093c433086e158421a8563085a010c09380ad02ce152406183b3039a06541b081690aa61254171845109de10420b3c12702ce0d3c1a98433086e158421c855f086a158c103820102e2072c2a7853507621564220821706de02ec28d8347039d11062198201040e072c2a784370ac210e42af8551068a073e2f785eb035e184a0b3c331086e10d40bd83c0824f010c1a78353066210cc21b8561086a158c21682070402073c093854907820ecc0e681950c3617b422083610aa60b8c20884ef08a212540b38147035e072c2a74441886a073c21c8440839f0cc421b8435039e0a9c1df41cf86a6119443c412786a20d341a98331086e10d40e783bf08ca049c30a41cf80aa073a232c043086610dc2b084350ac60c9c1098211041a0ec41d985590a92014c02a85050a1e028c0cc82bf05ca07440488463089e117403b887d039f0c9c1098211039e0d8401c802e839f10e421a8440825f11ec021834f06a6008421984370ac210e42af84350ac6081c10080ad022214c4061812f039e03ec0b884850396114c2a784650a6a0ec42ac805300aa141428780a305ca024a29ac61b0bda06bc2f8447b866210e421a838b08870444220c25b06dd0e2e21984370ac210d42b1820d040e06042a483b30bc217740b081550be10e261c5832d0711049e21984390abe0c9c18b821104020dc409382650a6a0ddc2ab40458bba10cc103831d0426025c28788830b5217b400d800f064e0c8c108820d10fe14140238049008a15242ac800702fe0aa422083ab0886056423d81ad01d2008c442c03b09f1220e2198207063a084c04b850f0bba0c8c106887f0a0a011c02485490ab205fc15481c311030eac0ac487f8646084c106807c90f317b42d484330422081c43c85e090fb00ec27c801510f7036c28d4879822603e4298483f874e20fa30bc3a9038e05622fdc5fb04be185a40ec39f1039209e020882690ef10e421a834d06cd21d614184b9800e12e4265844490e7071c042483f886a10cc16e840488ef11dc41f822090e30b4c140486f887210d41a9836690bb04fc42e44c5898a024a436c2a700b521ae1cd833290d312741104867858a0aa224cc27109312196162821c89330bfc173886507be0b1419542e785ce0ba410e41f7893207da432c27104c50f7e11b821c87bb0f7419783de898b0c4423184ed0989120e276848289630c4c131448785c603ec1228487099212c2431c34f06d921861a7836a90bf04fc0ec80bb0225217605d80da90b70d3c199447d899611f242cc2410465206e0b88056896f08c440d80e8894f129c25b442f83a210ba42bc35910ab0cec199443f893a10fc252823090a70d740e280f4885f10bc17281f701261264276846289d30a7414644d7896e135c2744851874a0cca427c81b103d21360bd80c29097046c2db42b387460aca41ec83d043d128626184a0909308d440d80ea88df11ac23744818452086a226c44d0901211e23f8449800e111e2248446908b205c10f4843889a11da420c477044620fe22684a2907b128426184749077089410c48398506088c41bc49d09ce12d2253c4d7094d20a60c2814e8abb10e421a882889c710e421a855c88b3138c22c433f867e157a41ac185055a209a419c3b3076220c60a68825050120be26184ba905b132c25c455d82020da22aac439086e10cc2b0855d06e61552415c11b01cd20a61268366904f0a0c0a788258976130c24842b3886e10cc15983d888d7138c235416382c60532411c4cb091d208600384a709ae110240fc01f0465207621b843502e60f0240dc47f0957130c2554819846a088c40bc80f094920560648813901203aa408c47f01d5203e273849c901b135c23d480b8192202623c847189ce11c2403c25f04452016108820d01a5) (ReplayFast.packedGroup 6 0x111c23a409381260cb42e5833709c616ba049c0930b6d026e07c80e88127024c19d8433065e0cb421a8123080e06b420282df0b9e16fc2e1825f0139024e219832f065a10d40918405059e101c0d68211041a080409085b30baa20fc16f81c70b8e170c04d8093032216ec2e78185104e046c05d83cb0aa9072e26184bb050500b6100820d0322173c2d985d50b761074016412382460cb42ae419784460656003849d09ce10f20c9c4e710d1048e2db85c301260c9c18b8261024504c600f8435086615142a183f507e62122096c5270a520d1428e4123842208040918435086617642e785b30b7e212c12f85450a860fd404e4127887210dc2a0853f068a14da05dc4330a8a097c2df409d865a10e421a836706d2090407b809c80570fe41fb802a8143027c2c083f50afd027e21a84330ace15ac1f98568813b007c25b409b864e0c5c04982648133213c074401986f20ddc00c4093864e0c5c1318092812f14dc2b883750ad9024e21c843304220804090838881230eec199407586f608c425584cc80cf0c04215406590120392030c27505d20caa02fc3bd05e2106202ec0a7012d01261d2828e808f0b0c1818271065501161a6838c8077183408d85e2806f11dc063402b886a10cc10884370b1a006410680d90a5a0d1c2e54029849e00ba012c399066500861a784088033009401084330872006428a8207063a084c04b8435086e00dc21c8433040e008418e82130032145404b8055064e0c8c24040258ba2081c010831d042610cc21c80190a2a025c21a858b086e16241d883b300b9006621a84330872162c0e882e5014210dc2c4842d041a081c015844f08c613ac00c8197082215341d681810086024200cc02b089e118c21a84330872162c17280a1004210dc2c483270426084401d84ff008a161402f83b30a9a011c0e580230a6602ec01285730032014c0244025804210cc21c83270422084c01d84ff086a162c17280a10056113c2318047039600940148045042e1612023c439086601142c283270422084c010803b09fe12bc23184350b160b94023821700520094135824480bf10e4219802b089e13ac21a858b03a20b942168410808f10cc21c8213041a0c8c021807d0a12011c2a683270422008401d84ff0ae6006402f80bb004614ca024c43308720c9c1088213004200ec27f8323041a01f42ca80170a1101162198439097e10d42c582e5086e16241d882bb052a10e421983230426083402180490089017e2198439064e08441098021007613fc21a858b03a20b940508323041a024c2c78043002e011603e8508805710d421984390b1607440508021086e1624193821304221174032854d0056142415f819900ea01cc024803b0b0a13fc00a80170a5615cc40280ad017614cc011812d042e00a41358486805710cc21b84390b1201842c38469014201140f981930056017c28b82fb0139011626d8433087210dc2c480610b0e0ae423480a1085a21fc093804507c90186219843900c2019c28b802b03be11a4050809880cb11a422e84330872028421b8589006a1424032830d0572161c03080670a2e00ac0ef809c80cb10cc21c84370b12117401a8509032a10d42c583b3085a136c1f28469014201942c3806100ce145c01581df0131019623484330872028421b8589008b0f34015805f0a2e0bec04d4037854e0f1a01ac19501420afc0238072804300841938213042200e2010c045086610e427f80350a12028c010852b002a04c4032845108ae00da032c015086610dc21c858903320afc051845f00e901762c280550a99014604a8058806b008421a84330872162c21b8589085a0c9c109821110fe0174031806500a2010c28b802b07ba161c01c8515013e064c0ef82b905f60f3427f82e503a210bc26280350b39049e21a84330872162c21b858907620ecc2c280530a99014621a84330872162c21b858910fe01440938585076210cc21b84390b12018c032802b07ba161c1e68618839f132423041cd8bee17f412f860c839707440494197876607320b4c2910439059e27384d4826b031c020813388e6208c0a54127886e10d4028804f078d006621c843708661624284852b0ae60d2c00c859881b7072c0424077854e0872022c211041a0362016c185005500a621b84330af210e42bb84350422081c100836f00520114016836710de0d3c089885f103a14940e58347039e1592016c435086610dc2bc857b075e0114014843508720dbc21984370af215dc01680bb0a4a0d1c3084045805210d421c836f086610dc2bc857b0a9601141d9802d020221dc30a85ed0866084410081230bce046c29e402d886a10e4016836e808b10e421b843507820cc41b34029886e10cc2bc84350af600a41d980450a9500a621a843906de044421b84330af215dc108820d01b614941a3861106ce0cc41e0843508720dbc21b84330af215ec2bb842d032e04cc1a380770052144c17281d104d2104418784f10722114c2694077886e10cc2bc84390aee0d1c0998197085a0c8c109820d09fa00bc136839109a2114426e83e705760afc2ba850700aa01f2022c43508720dbc0888021086610dc2bc857b064e084c108820d040e0eb41d881810aea010c02a80530a26141c05082e503a2024c15f819908c6113c22e8077008a149400a803909f9)) (q (ReplayFast.packedGroup 6 0xa7c151832a889f093411e444b847a09bc11f4443869e0e6c209840a86c70444222825b06d60d8c1b64437838610d217ec2e9043609d417e43a783ea0b6c198828e8713055c0cd815885df0d4c22141e183c2030c21b80c0858309bc1d382ef074e0e24160828c87bf0a0426b83fa84fb0fc417f823c84730c7c05380a50632113c13e823905c20f7c22581c901090f7e05380ab04b600ba191c83b043d08e62de844f059e08e412e83df052208dc0028219044a087c191849e87bf0f7c11cc23908a7093411d42398156029c1af8239005e114c2cf42b5856a01ba229c01b0b69113e22782db0b89113e22785c1003e16d2227c5c1003a167c055825b0871112e227844a88a305840a6444f803e006c2d1444b8b4200742f444478156029c01444458222030a176c08505da0172220c19b018110061278218821b043c0848214820f041c0868214860307b418283d704d9017e0ed805e81ff0a4402c403984f600e2078c2ff04cd00ae07f80f101e60f8c015426586021004132443d86be07c40f380f4868b07b413242fd85fa0cac161834480c30bf4030402b81fe00ac21e84410185110e07980f1017e030c0cf81d3088511060e984408887078c220c13904290bde17b805c887f0bcc02e419f8186067c05f443d81fe00ac0cf80c2887709e415c438385a60a0a184c3090705075607a81d501e101861618060887304140184437833a10ca21ac35f01e510ce09f81d5042910c613c8228885f029405381c3010910b605380a9103510ae05280a7010910a61d5828a86c7076c1b1805f04390bd61b4836b03b60bd41224427865a0db41b4827705710b0616083030655107616c823c8837027406343f1849a0fc220cc2cd052910461d088548813096c10c43e381e2078c07942ef85d20bbc146401980320f8a0dcc0190371018600c8060808f006402343f780321262195c0190655085600c8214827b0ae409e83cb81fa03c21c3c2cf04ba08fa072c36101c90d0e16e8086868305a414041d186ba0724079412f843e07440974327853a0872093c35d024d00ce04a8032864720b4140431785b608f2015c0ff017d006601580188567010441842618392027a108c0cb079508061a68332803300641088201024104c61a9810501e104be00f8230824f072407a4123838603d200cc2b3064e0e1c18b8261003217fc2f985fd064e0c8c2cb8229044e048a049c151018500ee114821880330e1c2e782b3064e0e1c18b826106460064114812280330acc1938387062e09840158093086e10d4112834104be006409385430a8217ac0988613069e21ac0974019870e00ac00c803b0bd50d062fb8019864e0e1c18b82b304c210e421b83410686151c00c858287eb0d4411a4123887210cc09180190a720dcc29d43f38036039a106c01b035e08321c3c093087210cc1a6838687e30d4411d4383870609b21f7c3a705ba0a320cac195043d0fb612f823087b301041ec43e7908e03a21f2c2dd07110d8607b836087c7076409b821487b70e6c1de840a87b306140a541b5875205bc0da43cd807a1a721e5c15b01810f1e1568220878300fc1a343bb833e03621d9c17302a90ec6020803f0ea90ebe411802c839b03a40e6814c875b090410e4397843608941104391859e0aac1c4438b853608721c4c3a7051d0e1612f843f100d0dee25c827e861b07cc1864379844a0dde148821a86970f3c1a580c686eb089c1104361819602fa1a4c4490922052a1a3c00b057906d60da8156837306e40e0821484b3096410e43458582086a19fc173063b0ea40e38156862303a40a680f702b6030a0e8c22503a1064e0c982ba861f0ea40ac430d87a20a0c20d82cf0819028e21883e480e7028c03942bd892e0af217dc49709250b9626f84c085c7131c18840078876001a15ec44b000d0aee21e800680cf10cc033405f886a017a01cc0ab00710ae621c839680fb02a403e42b386a2157214ac43707dd09b6219842a84d710dc1f64269886610a2132c433084d091621a8418841b053c07481cd88fa123a096c24102d104ae2538282824b0ab41698125000a20e2092c2ad05a62062069c0411069028609281fd0255027e1a9810501e500b62228006805700b4015835f012609ac199402b805a024c21b843300560cc41ed806d07b100ae132826d005609940e486010c2617ec069402b8b7e00b40498245056610dc2198295005606b404f833107b60f640c182ab0b86171c2dd82d3104d027e122802d01260acc14a802b035a0c7418b83f105c20c9c1328261086e10d413485ef0bfa18240e6804105a615fc2be833310660e64308402b863a0c5c1f882e1064e0994130802b04be170a015c09f00560282069c32704ca0c5c13083230422083427180d3045204b214ac2650b9d0916049802d074a10dc2198244814310d421980a0805b0d4c016826504db0844100812901e900b60e18265039200b2134c09306660e64134426b873209a4308833909c6177a134c335066e138c2f0426581260d642198439070a0c9c18b855d04c509160c683da846b093c11d421387c60f3a096c439025a084c1a583470ad9084e21c84370b060d242b7420781a2031a0fac2db047d07ce26584d8825b10e421b812c805b00b42ec41df845e07461208218824710e421980968177208411a409d800e) (q (ReplayFast.packedGroup 6 0x62068c015037102f600a83f68157005419540a9802a0852053c14108750296169812a814706341e2409d8212133a04cc7b1066a1eb2049c24d06a20d9a036c3a5058d00ee2248810806f004c43a403586a20db2014c82d0681005601a842f0029008e04e80c4802b136c01d82db0152029401a8015055601bc0c685c50ba60ab42de4015806a00ec05483250632029400a8183056a11440ad8447047217142d885b50b3e16442de800905c608840c9849b007e11ac2d5842d0b5a03e406680b8802b00d401d8239002a06341d28159035a16c42da80170b9a046c40a401786ae0cec4284015807602ac0538029041e00d411c82cf040a0054089842d0b8a167c03985aa802b16c405483250632029415a820f03fe00d4090806d0b6a02ac2de859f0b22026400a84f501ba03e427d80930b59005605480230a06005c00a80368047029c06e80f9004616b40498510813302ac053850d09ee008c297403b806a0c6405280a7063e00ec43982e080e700fc0078874807717042da80a5014e00ec0d68084807700d404c803b0bae16c4051880f017a060c01a803b014a203c05e80a7010a054403940bd8b7a0294054806f05560a141cb40a384720b3c23c84a509ca03ac40f83fb0236090420781b70b9901ce2d88471018e032c2d880bd0b5a03342c840358b7201cc215803480e7134c0394097849a0862039c147006a135405280a7010e0b6c10583190652098c1a181ff0152086c143828500de064442b826905c6025a01ac0db09b200d402080db04160294053820f010a021c0d682cf047201cc1c380a30b26034426b85da81a3058c00683ae8147059423d4073828e082c05382050152056c0bf80ff056500d61928329045216f406d83730792051c2f283250416029c102820f01520a54307859b01b2089c068850b0a02148415f8199014613840e7803500e61464021817e8463097c1184373828e0c9418c80a50152138a06dc147064a0c6405280a909c60294053820f0732021404380db0392100c1ff82df0076104421340db814a029c043814706320c7c06d837305c1114e06680c486e70d7c1cc833309a2114a04bc329041e0ae410580d903fe04a42d885cd0b22172404b80d10a3e0dcc29142e385c61642271c2b5041607fc0c8447b814a029c1498085010e06b423d44df875e053206dc0a5014e08140ff80da89bb003c15e442b864a0ca411485f504360a6c19a85f885c7089c2e44099838e0b74171403b8b820ca4192803b0b6a03dc26d82cf013206b4215403b848200ea26dc0a5014e021a26cc60b066a181226bc0d90181135605280a7040a07fc1a180da89a70c94194822889a30c64194833b04cd0ece15082a5065501ee03d805a834f069c18dc13f01b109b61cf83b283d70c6c11441e5875607940f5406784da019c18280d6899b1bdc37e825f0de90bce196836680bb017417b82f3043903d60df80f485e30e7c0b982f08113054406b84cd00aa01ae03580888993006c00782ba88ef046c062441d833611dc20e8852869702cc0a6416782ce11c440782ad030a0d2c1e34461873e055a219c4c908c203040618187031610ca08fc35d0819047608f811c899f051405f44cd87560a32213c4270665132e04281eb83d60562264c3ab02a90f161d2815885e307840ab42c987360f141df82c9034609aa125c36b06ce07741788244847f089c0ca41a98992086a030c2cd035209aa023c0610496011c11f44c9843a0184146435b826e13220a7c17b0181032623a8491029e0322160c35b05810bf617e821c88ef0d7423b427d86a209f2264c08d098f07bc094411d823a0852202c4130809131620988628987104c1b4448d893e128c411884307b2123441444c184fe20dc11044a78736129a24ac35b092911f61ad847c88cf0ab4233827f096a12f423882fb091a0f62072c11b01c912360ad81490182032c0634467855a119c41440e580ca056c0a6848b091a11c440680e50189019606080c3019603dc03280c4897f0d5c01244bb8732215a0dbc34d06d9040e1a98103036e03ca25bc32f0826110c203842703fa019a257c34f10d5079e20981e70885129e20983c487fb0ff41b6449d820202fa24cc01b0d0d125e00e868081cf046c224847508fe039a0a7c14f022a06b423143618236039e07383610189079e20281e704d903b607b80ec892b0b7c11e444f889e0322249c0d10189123e1498280890f08b41414231908a08c2242c4ad07d9120609980c688fb0b7c11f447b859e0aca23bc1c501e511a60c6861688cf209413f441d83d200621c3c0a9014e015a16cc223070e0a0a160c2d9083a0b0411f445d8386055a227c1ad022a03d2137c26f08b911060ce844084fb093413e4099803e0262208c355082103be1a980ee851f0d442274209854e086a06bc3ab051d035606b820901a90bbe08082ee883b0d6c20e446586be08f220cc1a9083109960f3826488c70d7c07a44618756055a22fc10101851176138821888a30e940c6815485d70bac12243d7822202fa184c399058d03be08080ee85cb102c01083a106110b8e05280a70111009619d8024858f0cec10042af86a2094411e41b3807a1142095c12b046501261d2815907ae01220d8c2e305ca0aba0d0c1b302ad01f60d8815680a7068402982c700f9115e1af823a88ab) (ReplayFast.packedGroup 6 0xe1c044803d066e066e39a826d0da502260cd81e7003e02bc19b83b906461cd203ac04101120e1c00f8449015e11fc19c833707721cf408d825f105603dc03a4089870e08b41a4812703a20cdc09b873f06721044044873c845b01040c282ad015e00740e580cf0e1a098434541e786721c2c13587108397031c1718475045a072a0cdc33300d3072416e806907c9047e1c0811e81130224094417585da0232051c03f0ed5012602482de80eb0d3c26284c304820e3c03a404980920ccc0e380a303360cdc0e381470e1a1cfc00f8727055a0ce439e817508861b4c16780368337083c1c341818392049c1ad81d081130d3c1cd841302f901261f282dd00920c7430b81c70112079c0cd84170301080633884110ce5027e12d8131020a027c100837f10c10ee639d84110e7d0e4638d83350e3d0c8e12f832285f70cd439442bb90860bec1c840af857611c40c280af05810ede19a87f487671fbc19a87f0875f104433743a7866e1dca1d1c3390fd10e5e19b8668872b0cdc3f14391830a113c414437d86720df21c6c3370da508d619c823487130ce439e4387866e1cb21bec3370ffd0de619b87f286e7002411f436f855a130216fc3370e35083e126849480430b7c24a81c9024e07441b2820f03e2008216cc6eb066a1b9a064c2d901910db6132862100161a4216cc82f09420ab416c436984ba0b3c1594363866e1dda1abc3370ebd0d46250882f060d0d2619b870c868b0ce43ea4307860e09fa127c3370f9508d619b873c817b10041278235017a08f21a1c3370fc90d0619b872686670cdc39a4011803a004418f432b854e0182194c25b014d0c36197832d105a0c3201bc03f006d0c9616980ba8647065c1c880ba8643007c25c8870863f0af4242416780820ab40b384b50705049612f8124815f02bc1a44319890e088a04fc34f020a0ff404f413b82760d341b1430b80120af20e0c48d03820c1e1bc83c6860b0dec1bc8192860706141a4844902b611d406080cb05810c060b8801485ff00fc24742fd843609041128230859b097c08d82cc85ef070c051427784ee1aa2178c041007a1dea177c03d05d3058426f42e5866e1912171c841018d0b5e19b87b885ab0cdc3f542cd844e20f424942c980820edc1dc83de84f309e404b41dd86a2024c14781dd06d5092e1a8824a83bb0774175421588ae02f4232420d830a083206bc0d708520b5410a4289853a0a22043c24f008e021a14dc0ab04b30a6412c4287844a102213bc3350d5509ae14d806084d30e8c0d44265801e0044004864c84ab0f541a242178236202c143417582ea1182064c185019107de10b80a883cf0ea40ac840b00420d54180406382ea018a0f1c00b03b700fc156829306f5055e1d481590816055c0ed819b0151076621e8268839f0d34055825307260d9a0dec01b039d017e02f80c282ef0ea40de4063854e018a03dc17700f5074e0dd84ca829701040a5404785b6011a0e0c04108cd04ee204825b02220f5c22281f710c2017e05f821d0432017c1b7836d069a07da050c0a102760f8c09441a386060c141c640f3866a1eba033c25500610186253806101e60e6c20983bf03460764033417d83e2078c20340f3882603cc164821a81e70e6c20983bf07d20d3c1b3825704a607b405540d182820ae2033c34f08260e6c0a080d10152101c212842105720c841354061869e0e6c199834f08260e6c1df80610816101c1e9806680c30e6c20983bf069e0da4262827701e60b3403083d304ca0a32079c17d0382129c0e9839b08260efc1a78369034602a41ca80f303ce0a320bec1c7098a129c1cd8413077e0d3c1b481d3034605f416b839501a10b5e13b84cf0571079e1e9826b0626079a132c2e905ae02aa0f6c41f05ae0a32079c08300b1019e1a7841306d209941be84b68033070c091801901e5012616e83ef063a071c30b83bd07b600840f683550092019a138c24d10ca025a0a8c24d07e209f410e821904e20542170c0050236204c23b42c580121122160c185018d029e2098219098a029c1b342bf87460b1a159c2ad10710abe1208322852b003c311428d87360d3c20241a782f621340a781a707850a2e14e821a84ff0ab413f426f82e2114206dc17102ae036c0aa416d864212c20a9c18702da054a10bc3530795011e14e84e9066208f4023821a83af0c1c18583a6810f023404381d705ed011e10b828d05120cc40234063873e016c031815483f70abc1fa82ff04a2025c137821d058a0b9c0554121827204840fd80d8850f046c1f941a5834a0362034c069011909b614e83ee8033055c1c48018828f0ea430b814708b9098e09d8038837b06f420681ed02b108160668185040908e60c2834882ff05fc13641f7828a10ea07dc1f7090603ea110c3f1051e02f404b4215852e02aa107c35f08fa049c16f81c905c9082e16b840a840b00f40b0848083ff096c10e41e1866e1cfa011c0cd001a008a0e7c0f90022211c1f941b9819e1d7a0dbc041029906a614e816281130b7430b8089063906660e18158831b0e7414d816382c60a2a00ac015086505fe00a82f082c700540d4411d802a04720a8c0150765051e00a841c808f0054023402b802a00aa095c0150581044e00a8454820f0054083410d802a043207fc01505dd03ae00a82fc81b700540f04019802a)))) (q (q (ReplayFast.packedGroup 6 0x97c25084ab025d009e02b8027007201ca02bc03901a1009e02b802700c901fe1db87f280cb00e404f402780720fb409d8203007201940208027066a1d2403cc2d3062212ac4178214804f010439e868b0e820b4c0d78311059207342558449004e08ca032c0390721015e01c813b024e09bc0b880db0186030419783310212043c122831b024208840c3807902a6016c02b807f054201bc15a82ab03460c5415c83670482019408f818107e60e143874065840602140b880c301ee036c198832f018209bc18d8121030e01e40a9805b00ae06b403f82a100ca03a403782b5023611e415581a30e76203c1ba8646810b0bec39340558e2a1c14384804105a61a0c387808f0c79013e042808d00aa013c075806e823f0f14384410b85a6207a04fc735012b0cd439c407386fe1c3201cc84d029e00e409f81a4807305ec4364005800a072a000c2d900020634372400185b21b8400080950736083c0ac803906ba21ac012832b013e047c37686c70cfe042c1568072812b102c37082d9007202540a386e906b21b1c01f86ef004a1bb41568383096a12f440783c7044a102433f810b09b9025637082d9007200041ac86db0412009411286ed078e128c09b86df00820aea01cc6e100021b7401c820f02b20d5400f82d9004a1bb4156832b00c21b1c148803f06de0dec112800f081219fa01cc40b00721b1c01f82d90dba1bbc3708001003e0b4c18486ed055a21d400782e30cfd00e616c807700720b64104822500ee090437786e100021b74169881f094a203c1e383090dd900e612686e2806704b4438402f8812096c04a802f007200ca0e4c3c1097a0bfa093c257054a087208fc2cf0392047c093424b857607e2068c24d043a086413884310495024e049827901a104f60828353027a0daa0fcc4a3097a0c1a047c25f03f1022e047808a817b0cb405e414d860a1fea059c47f0922053405980e884a311241f38491069508561ff887084170b2c1144203803e12620fac3370e8107c619a876e83df051c3a841d78f960cd43e741d18026003432b418f869e0e6c03084130416044a068c03501a2024a0c0c7c3066a1f020bec3370f09026e00d809a829705840a5414786e20082098c39f070101a6433821c80431b84000c02100020eac1c082cc80031ba401082cd00d2051c01082cd0262000417e823704c9051e166802100d204c401082cd028e001417e840c828f0e7411b810a82631b8c166802106a60e2a043c35f05b607d418b844b04ce075c04340a186be04141288131014210e2010c6e9004205f4166814700421b7a0bec6e502fa0b3417b86de82fb088418e4137873e0062010c2150042080c09b82ed0f1504de020841d059a0e841ae81d1024e060409b82cf025220e40f881ef031e05f415583dd00de104c20c42038dca01041668203046f096c20481050262098c01842038dde19fc31c841d0dc60b4c0fcc01d001202ea0eac35f03f2080c09481d4842b0b3414783f1046e0852010c417059a008437286ed00820b340c082cf0566097c0ac441d84be1b8a20bc4170dca0c76376831d0dc50c9612f8324882f1b9416686db0dda0326020835f0191103636f803d0d8d0b3616686e8873b0af425184ad02910bf614e82fd04390b3636e840b0db618e416686e6863b04943774305855a0c12175c20f028108ae1ce81a883bb08ac2054141851e077418e814104060bac01a41db801e076a0fbc11d03ed0e2e126838b03ba09e409e4369807e0a3c1b483f0881708843714405849a0e2a0c9c2270325100e438840185a60ffe148885904390ff615381fe815f02c405743fb8ef20c243be43f7803a1a121fac01d0d110d163f283370f21045600f801d0d4903b608a80ec85e70d1417943f38f920cd43e343ed8e5a0cd439841598dee0124371406b80d605621f4c3e90016003c31243e98ca2002434b42af855e1944006874e855f004c157436d8d260024327426586da099400680130c3d0f8e1f18639002618da1f1c00d00161b1a1edc75f066a1d821eac3d50c66003c32e43d58012002c35143d38c5a0cd431841338cb20cd432d40b18006061405880b702660b021e5c3350da50d8623a847f06c10e3e1c787408637030418d80c2842308e410882c087130e8c1c486e687470cdc19c818d0e790e061a9801885bf0b7c36f410b803a19fa01cc10b00710d6e1e5835b074506661c0819887970d6c3c943c5803a007c34143bf86b200621ddc3350f3d0e4e19a8746871f0cd43a44389831a0e0619a83370dd50dfe19a871086b70cd419b8794868b0cd419b878e85eb1bec19a818d0dfd0516080845f093a0eec1a9814505e90c46248847f06210ca636d83370df50c460d78310838301040e04215842a0862125c24d0495077612681dc82af05dc0ab4247848e087218ec43b012d021e16d8086806b093401a4049815a0122053c34f014d06661c486e68033066400c81e902450bce1a2878c85db012437242e384b6102410e822505220dba157c00b0cc1098619c8780845b12bc209839305e503761a78328818b037406241e7803e007435a414984be0abc1f640dd88de02e2063c00d019a0104011844908da11d423f8491018e0374059814901d1037605c80dd036d0226167828c8093012400682e480eb1924208864680930124107834100ea) (q (ReplayFast.packedGroup 6 0xac406b40558376062c440404f864212b414883ad0215013605187e4804b0f2c0394007804a18fc012863d000e0094026818d00aa013c1e9405580220162027c18d0022013c0078132809f006c0c6812b0022013c32a866d02ca112411c836100f5013e00d86410646112423a821100e9013600380250022013c30e8055001e013202ac01b00aa015c32081c108920d84107807b875e19aa02bc6410382015c03a40558036004432b84c9089211c41b082110401001e012863d004a0044003805500b300f431b40558c3a004402a800f0c6d015600d801100aa197c264844908e2084433d82bf06c219da02ac01b08920c42003c0250022001c027c04f007a195a003c007009a003c30e404d802218da003c0070c4e18d431581af038201540728633008a18bc25f80d0800f004400d82bd089212f423a82110622197c33a867b000e0d8433c83090ced001e003845902ca0a4c17f84df009a0b3c0d6808a804f00741ce4025804e00941c8402780b200940088027025609341388097043a07ac1544027804a01640138041007a01cc19a819a80b700440f84027808a009402c801100b6009c224847504220114384871308221c3c1ce818080b7009402c801100f6016c0398045089211d4108808080f7011401280590016112423a8361042201ec040c44906c20cd41dc407b8e8610443a34059804a0e4402c8025007a01cc03bc011079501ce00886d480b300941c8822100e6016408f40738442004402c8027004a01cc1f982bd095a128c38381490e1d01ce01280d100b2009400880270e2a112423a8211057a1c4419a87c7095a12f42018713057e1c2a030c2d305fd0166012805901a2011202cc02500220164005805b801219f202cc44906220e3a023c041007a1b42013c00b00121a52012c011004e0fa402c8025082609ac02d86ad0f661edc02383050f7a104405380930f76090418f87b480b7018414f82a304d6016c3428061053e0a8c148826b0826006c16282bd06c212f438c830505020b3c14680730fda107c0538253022501ce21181ce80b70184148841300221aec3ef876700360f0422484bd06c20a043f082cf039e108c146405980220634028c719007700fc3654025804e1a140c68011004e0fa401287bf0f661edc02383050f7a0c243dd83250075011e00e803b84421ed2012c011004e0fa400d844906c21c7400883e900360af425e84a3069a009438b8721060e1c62013c011008e009c020803d04d61b42013c03b00b209ac2098011004e1abc34a86b300160d1c0e084bd0d6a01cc11f86b70126097c3584027869e21ac030800906160c0c25e8027014e014419e402780c20a7c151826b0522104c1a78025039e009c3e8403b8076007c00d82210d0d00ee1358413069e004402d803b00161a6434e81c107aa009404986a100ca1a6a01dc011015a0af42248303097a0d8403980a70d4216942d38253031e06b401d407380c20a7c151826b0522104c1a78025039e1b14013c4230112009a02dc061053e104c004830b060612f4256805b049a025c049822d0451016e030829f054609ac1a7886b0522104c02d833d039e0c542118229051a08641678241004e207c3fb405b80c20d3c01280a700a3094c0f68112808f0044023805b031a014202dc68300b60884022405b80220154005867c80ab1124188868e807700ec26f83e7022e04640ae815f01f5011e02d8059031a0024008805b008e0c0c386870706e609741f880730e260c2402a40738fa21f141cc82c704be1f3202dc01100b6010401e818d0da1016e004801b089211d418882110e960e64163844906220d843a24047831a011a02cc221023d014602083cc809f010401f8650808f010401e875c805f007c01740458406047a013c04105010046008826d002201240008011008a009c042404384b604441eb819f10c2027406c402f80361afa013c02f002201240008045008600440248001004e0e44022c39b008d010e0088049000203fc00880490002010c0278045012a07041c9404f8022012400084110442013c1f680650119013e11080110822047c38686830e121c3c385825f00820dcc31e4047854e069a022c0490002066c0e0873e804f0ea406d401180220c9c022829d043609d414e802700a10116008822b010a01cc008829d04360c9c13a822900f60c04134802700b60b0c144805901060204027819103fa036405f80f7008e03fc18981a904aa05b419781e9008a060c1158077078a0bf4046c743066a1cea03bc3f30d0e085c3974073802200041158234804f082c1454011804e03fc008402782a2009c1c38000804f009c000819900e601dc1208209044a1cdc19b87ef04620ff41fa407380ee0904104822500e6023416983370e4e023e12f821f102e08ba046c07300ee09041048225054e1cac118801d03fe1a3a039c3370e75009e0088199041201dc13a82a704520b2c1ac810300b605e40fb811d01e900460138221011a01cc000808f00ee0ff4120824f01360b5c02083370f8e1f0435a80110fa5026e1fe807704820d3401282d700820cdc3ec87c70f821f5c35a801d055a0292047c2f300e708840008333011a00040cc807704820ff41c381f5021612b4226833700e502360008063046901ce039809b0d1501ce3a081af0e35019600f805786c2) (ReplayFast.packedGroup 6 0x11c02840098df6006c01b800900861bca004c2f50df2002438182210dee002c07f86f080131bd437d80370072088437b82f5095e002426680dd0d02125c1b9863a80730bd437c8041007e00e4379404382fe0ca201cc0630d9100de37f83350df500d60018049000100ae00982ee802b004c00a401980221b6200ac049001a004432f40098676014c0048039002a006401581e102c200fc1ec835109210066004804f00a6005401f800900720cec0248019066e00d401287c70fae1f6415682d3006e0b8c0f34035866e0cbc1df871a80330cdc19d873f00a600e41b48015801200d4012800900320cbc01a801500220cdc3af83bf0ed500d600c80bd0012083c01c801100a60cec015803500ae03240dc8042806b00d419b8782806b010402180cf0f0a00d434f401980720024008800300a60cec00c80550002012402c83a70092010400f805b015e1e2202dc33705a606bc069878280b31d943b1875f02ce1d6a02ac01100aa00941ab4055800600943a64019801200e4008805306760cbc02a801900b2016c19b804c80b70cbc1df40598006016200cc0530072015c19d800900aa0044001832f003201661df874e80330cec02a8011065e0cb400c8059074e0ab40088383003a12d44078337078e0a1c34f4059809205f200cc049002200641df876c8033004402c82d300321da202cc2ad00220a0c43a84b5001a203c1e3822504320904052865480af0cec00480110006015a02ac0110006015402bc783066e1d4a02ac041065a092a021c185055a010419782c1026a11d4239815b105e208c0f9827f050620a41e783d1052206b41f083b507f20c341e1878680730d04015403581f20834012402b809e002637d801b0012088437b400b803e010403c40098086002407f811480131bd4029802b067618ec0218035001600241b6803904ed00d602083050e0100ae19d805300aa00ac3d2879b067e015a015c33b00a60cbc02c80350056036c1dd402b865e0cec01a8055065a00ac02d83350ccd016e19d81c70c2e060c0798227055a0f1c24f81f3061a084c01f8758806b1eac332879d0f52036c3ab81e3003e00d202cc32d00b205fc3ce4059807205fc015c7a10cc61d541d882ad0016064c00f801d0f2e00ac353405580aa1e6c3ce87a10f46198c156833506ea1e7c24f8039105a0ec41c14055865e036c0bf805900aa1ec43d487590f5e199c01f82ad070620dc1ba4055865e036c02a83350ead01560bf803f0132010c0a2811500a901663d28057866a1e9a02ac6fb066a01540bf87ae80ab0ab41c180a5096a09044078219044a0f1a029c6f90666013e0018000808b000c1a24035877e1e62003c4ab105e001a019c23d01e208ea018c10504b6102409e827b006100be1b3833d0121009e00881d0804b005c00182de80370cdc0004017804a000c0008341004e005c008800300020cdc39a86d30e7607ec01f811b037a1a2a00bc011000600041f18337002e1cd436981fb0e7e00fc345801b0609009e0018001080a08d2012c025004e000c0008337003e1cb2013c0270022000c000838d0006000400983370e6a00fc15e84ad0e5a1004190402d80060662013c003000201240fa402580060e2200ac00303b9003e020877c800f00cc085400381fe010c003802707520cfc00181c5008a0404077830f017e07a40ce8139023a04a2001c027069e0ea400a801100060934016805705ce10540bb810d0069000e00780430006005400881d707b600fc027802707520d3c30b81c700ae060c08f82bd083612f406580bf021204340ab8425059e101c140836502d1003e029802707520cf442d40038022009c0298043036a017410183a900aa185c0c1800300ae003c01f8024801f009c30b81830752106c06580bf03a60432001c3d5001e00bc00181f9108604cc10380090d3d015e0b5844102a9014e2348026809f002c14a404582de01f2013c04502e6117c0134045828a009a017c65300121a62016c0690431003e007800b07a5009e110817f005a009c0c0402d82fe00b40138724805b00bc0138011005a016c3b8402d8e5600b4320402f82fe009c00a83b2804f04ec013402d807e007c00583c1009d009e0bf802f07e600bc00883db008a00bc008803f005a1ae403a801d004e017a016c02f008a00fc02c801d001e076c1ce802d105a01843ee806d0fb50116017801503ad00be0298011005e015c3ba402f80ca014c01f802f00ce01140734067801e019a017c065007e014c035802f0d7e1fe4007806d029901ae022806b074a0b1c397406b80d6076c399406b8c52078c360406580a6005403f405380a6019400f801100aa017c36a801f00ca014c02a807700bf003c01f8305005a20b402f874300da1d1a02fc0610e960e94163874480ab005439c8015066a1cd2029c01500221a24346867d0d1e007c16981c90c39005600883ab00aa01cc00a83ab038e0fbc16e83e5087e01aa00ac015075601cc02a801102c610fc029801502d60eac0b1829900f6035c129805f00de043203dc01502d60eac0b1829705320a14158806b015606ec129810d00bd01be0f2818b00dd01d600780090cb501ce0b781a080cf002c3144059866a1ad202bc3350ee5015600a816b02de0eac0b1829704b2015402b4043808604ea02bc0a9020e02fc0a180670536))) (q (ReplayFast.packedGroup 5 0x94400e81b30012006c017401d801200040178007002e0334245848908e211ac22980df01720014004802f02c2006e19b801104421dca00bc2e5005d004e06f80b8800f00bc00280010082007c0038001005e002401b80430c95001600480250001000e000801700110006004804f000600141ad802f00360cdc000800900220e640198013000a007401f84bb0042011c024804f0fd61f8c3f38031009a1af200ec035009e1f92002c01b005a0004011802f000a0cdc11b868a800b0cdc25d8009002200a40b0801300420104322872d003a0012011c035005e0df4011802f003600240088001097600a4009803d008e0f2401880350012012419b87fd0c0e180c361880104be007405d8195032e0c7c17c82d1056e090c0d8402380360024008800109760084028802e80030024008802f00020782002c039035a0024224846d019a008c07680b8800300040028035009e01140044005800200bc002803506c50016004802f0002081401a8642800300240018005007602c4000403b809e002400182ae800b0014017803b008e013c19b83690ed500ee002802f009e011c029803b055a0024024804f0e460b4c43a82e307ed014e0278394800b002400180010036002402080af00aa061402980cd040a1b3c02382ad0009014e00d805500a60e5a02ac0090192011a029c009008202bc0c28047055a014c0a5863680a7122c248880f105e0c62028c03506f1013e00d8131005b00b4004401b80360d24000404d803a0c92025c0b5016e0732003c1af003e001c0594047868200ba007c035007a003a01ac3a3005d00ce42b8028805f013c00440218012000c01082eb00660d7c1f8827d049a099c13c802f048d00ce107814103aa02840198435006a118a019c047001207541af820f005206b40198315089609240ec82cf08ae0974139836706d6103c07e8087037e02a41f5824705220ef40258161068600fc1ef82d48097000c06a8013066e06241ee81ab055601c4026804b08b6116440784b304460a0c3f7404d807a0132019c35f049a00ca023c1d501420d7c21b81c3024600d607e84c702e900a61108029006a1dca014c047006a1ddc01486d70012000c0f7803500a2014c09286cc80a700240248784805300a4028c0350efd00a601a805100aa014c023802900820bdc026402985a6097c02b8225043e023c24f82410051015e1698057095220b41bb828080af097c0ef4055806a1dba029c047006a1dda028c009000607bc02480350f09011e0c68009006a000c13081ee806b0024001833703dd006601a80188087031c012403980260ba201bc0350011006e00180088017) (q (ReplayFast.packedGroup 3 0x44014003866e00ba000c003000206bc00240038006002a004c003001a001401780af0011000e0038009000a0044001800e801700140068001005e012c1284003805e00340028003006a002400580ae800f00bc0028009000200d40088017019a001c01383c90672003400981af04a200ac17882e107f5004e017803703e900360178035006e001c19b8801001200d400880070da200d40028009005e00040d78017019a001c01381610366122c244847108d6004c2294007800a0004004802f000e005400b8043019a00340b0801d036e038c07080c4801b00640044007805e005c0068001000a00bc0208007035e) (ReplayFast.packedGroup 0 0xc0048037000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13825 : (runProg 6 (evenMask 217) (s13825,get4 s13825 0) p13825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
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
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h7 h50 h66 h67 h75 h77 h98 h116 h118
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s13825 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7822 u116 116),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u96 Z1647 96),Z3147,Z6628⟩,⟨(R u77 Z648 77),(R (R Z2108 u33 33) u57 57),Z3525,(R (R (R Z6888 u7 7) u71 71) u83 83)⟩,⟨(R u118 Z1128 118),(R u112 Z2430 112),Z4942,(R (R (R Z7105 u7 7) u71 71) u83 83)⟩,⟨Z1359,Z2831,Z5831,(R Z7280 u116 116)⟩⟩,⟨⟨Z247,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3250,(R Z6717 u68 68)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z2177 98),Z3649,Z6913⟩,⟨(R (R Z1195 u71 71) u83 83),(R u112 Z2481 112),Z5379,(R (R Z7126 u7 7) u71 71)⟩,⟨(R u96 Z1451 96),(R u113 Z2930 113),Z6054,(R Z7586 u83 83)⟩⟩,⟨⟨(R u1 Z426 1),Z1924,Z3321,(R (R (R (R Z6739 u7 7) u68 68) u71 71) u99 99)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u112 Z2269 112),Z3719,Z7014⟩,⟨(R u96 Z1242 96),(R u50 Z2640 50),Z5563,(R (R (R Z7162 u7 7) u71 71) u116 116)⟩,⟨(R u77 Z1508 77),(R Z2994 u114 114),(R (R Z6138 u7 7) u71 71),(R (R Z7654 u99 99) u116 116)⟩⟩,⟨⟨(R u75 Z545 75),(R Z2024 u99 99),Z3437,(R Z6795 u68 68)⟩,⟨Z1050,Z2342,Z3863,(R (R (R Z7086 u7 7) u71 71) u99 99)⟩,⟨Z1315,(R u118 Z2770 118),Z5706,Z7235⟩,⟨(R u96 Z1599 96),Z3052,Z6392,(R Z7701 u99 99)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u96 Z1652 96),Z3155,(R Z6632 u116 116)⟩,⟨(R u77 (R Z667 u73 73) 77),(R (R Z2131 u73 73) u97 97),Z3553,(R (R Z6894 u7 7) u71 71)⟩,⟨(R u118 Z1134 118),(R u112 Z2435 112),Z5053,(R (R Z7110 u7 7) u71 71)⟩,⟨(R u75 Z1396 75),Z2837,Z5870,Z7292⟩⟩,⟨⟨Z287,(R (R (R Z1869 u68 68) u99 99) u116 116),Z3261,(R Z6723 u68 68)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2185,Z3666,(R (R Z6965 u83 83) u116 116)⟩,⟨(R (R Z1199 u71 71) u83 83),(R u112 Z2485 112),Z5394,(R (R (R Z7142 u7 7) u71 71) u99 99)⟩,⟨(R u96 Z1458 96),(R u113 Z2937 113),Z6092,(R (R Z7620 u83 83) u116 116)⟩⟩,⟨⟨Z472,(R u118 Z1953 118),Z3326,(R (R (R Z6746 u7 7) u68 68) u71 71)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2285 112),Z3763,(R (R (R Z7040 u7 7) u71 71) u83 83)⟩,⟨Z1255,Z2647,Z5597,(R (R Z7171 u7 7) u71 71)⟩,⟨(R u77 Z1512 77),Z2999,(R (R (R Z6146 u7 7) u71 71) u116 116),Z7664⟩⟩,⟨⟨(R u75 (R u67 Z556 67) 75),(R u48 Z2044 48),Z3462,(R (R Z6857 u68 68) u116 116)⟩,⟨(R (R Z1067 u17 17) u53 53),(R u112 Z2376 112),Z3869,(R (R Z7091 u7 7) u71 71)⟩,⟨Z1333,(R u118 (R Z2782 u114 114) 118),Z5730,Z7240⟩,⟨(R u96 Z1603 96),Z3081,Z6462,(R Z7720 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u96 Z1656 96),(R Z3184 u54 54),(R Z6664 u116 116)⟩,⟨(R Z694 u13 13),Z2136,Z3560,Z6903⟩,⟨(R u118 Z1140 118),(R u48 Z2471 48),Z5142,(R (R Z7115 u7 7) u71 71)⟩,⟨(R Z1408 u83 83),(R Z2866 u54 54),(R (R (R Z5958 u7 7) u68 68) u71 71),Z7515⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1894 u33 33) u53 53),(R u48 (R u32 Z3283 32) 48),(R Z6728 u68 68)⟩,⟨(R u50 Z899 50),(R u75 Z2228 75),Z3677,Z6974⟩,⟨(R u32 Z1218 32),(R u113 Z2515 113),Z5453,(R (R Z7149 u7 7) u71 71)⟩,⟨Z1497,Z2958,(R (R (R Z6118 u7 7) u71 71) u83 83),(R Z7631 u83 83)⟩⟩,⟨⟨Z498,(R u118 Z1960 118),Z3333,(R Z6753 u68 68)⟩,⟨Z999,Z2303,Z3828,(R (R Z7046 u7 7) u71 71)⟩,⟨Z1281,(R u118 (R u113 Z2713 113) 118),Z5671,Z7211⟩,⟨(R u32 Z1535 32),(R (R Z3025 u51 51) u57 57),(R (R Z6160 u7 7) u71 71),Z7671⟩⟩,⟨⟨Z565,(R u112 Z2061 112),Z3500,(R Z6865 u68 68)⟩,⟨(R (R Z1091 u69 69) u81 81),(R u112 Z2386 112),Z3877,(R (R (R Z7095 u7 7) u71 71) u83 83)⟩,⟨Z1341,Z2787,Z5767,(R Z7262 u99 99)⟩,⟨(R u96 Z1607 96),Z3105,Z6524,(R Z7779 u99 99)⟩⟩⟩,⟨⟨⟨Z161,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z3207,Z6704⟩,⟨(R (R (R Z745 u7 7) u11 11) u13 13),(R u98 Z2167 98),Z3615,(R Z6908 u99 99)⟩,⟨Z1159,(R u112 Z2476 112),Z5342,(R (R Z7121 u7 7) u71 71)⟩,⟨(R u32 Z1432 32),(R u113 Z2921 113),(R (R Z6008 u68 68) u116 116),(R (R Z7572 u83 83) u116 116)⟩⟩,⟨⟨(R (R Z404 u68 68) u71 71),Z1905,(R u112 (R u96 Z3310 96) 112),(R (R (R Z6734 u7 7) u68 68) u71 71)⟩,⟨(R Z904 u17 17),(R u48 Z2248 48),Z3703,Z6979⟩,⟨(R u96 Z1232 96),(R u50 (R u49 Z2531 49) 50),Z5547,(R (R Z7155 u7 7) u71 71)⟩,⟨(R u77 Z1502 77),(R u50 Z2966 50),(R (R Z6126 u7 7) u71 71),(R Z7637 u116 116)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R u98 Z1968 98),Z3412,(R (R Z6758 u68 68) u116 116)⟩,⟨(R (R (R Z1040 u68 68) u83 83) u116 116),Z2338,Z3855,(R (R Z7052 u7 7) u71 71)⟩,⟨(R (R Z1306 u73 73) u81 81),(R u113 Z2720 113),Z5692,(R Z7224 u83 83)⟩,⟨(R u96 Z1556 96),Z3046,(R (R Z6168 u7 7) u71 71),(R Z7677 u116 116)⟩⟩,⟨⟨(R u75 Z594 75),(R u112 Z2073 112),Z3519,(R Z6882 u68 68)⟩,⟨Z1101,(R u48 Z2402 48),Z4848,(R (R (R Z7100 u7 7) u71 71) u83 83)⟩,⟨Z1349,Z2807,Z5815,Z7274⟩,⟨(R u96 Z1643 96),Z3121,(R Z6590 u99 99),Z7812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7842 u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u96 Z1649 96),Z3151,(R Z6629 u116 116)⟩,⟨(R u77 Z654 77),(R (R Z2109 u33 33) u57 57),Z3528,(R (R Z6889 u7 7) u71 71)⟩,⟨(R u118 Z1130 118),(R u112 Z2432 112),Z4960,(R (R (R Z7106 u7 7) u71 71) u83 83)⟩,⟨Z1360,Z2833,Z5832,(R Z7281 u116 116)⟩⟩,⟨⟨Z261,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3251,(R Z6719 u68 68)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z2179 98),Z3651,Z6915⟩,⟨(R Z1196 u83 83),(R u112 Z2482 112),Z5381,(R (R Z7127 u7 7) u71 71)⟩,⟨(R u96 Z1452 96),(R u113 Z2933 113),Z6070,(R Z7587 u83 83)⟩⟩,⟨⟨Z459,Z1928,Z3322,(R (R (R Z6741 u7 7) u68 68) u71 71)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u112 Z2273 112),Z3756,(R Z7016 u116 116)⟩,⟨(R u96 Z1244 96),(R u50 Z2642 50),Z5564,(R (R Z7167 u7 7) u71 71)⟩,⟨(R u77 Z1509 77),(R Z2996 u114 114),(R (R Z6140 u7 7) u71 71),(R Z7657 u99 99)⟩⟩,⟨⟨(R u75 (R u67 Z546 67) 75),(R (R Z2025 u71 71) u99 99),Z3452,(R (R Z6807 u68 68) u83 83)⟩,⟨Z1056,(R u48 Z2362 48),Z3866,(R (R Z7087 u7 7) u71 71)⟩,⟨Z1316,(R u118 Z2774 118),Z5707,Z7236⟩,⟨(R u96 Z1600 96),Z3054,(R (R Z6428 u83 83) u116 116),(R Z7706 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1653 96),Z3156,Z6642⟩,⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R (R Z2133 u73 73) u97 97),Z3555,(R (R (R Z6895 u7 7) u71 71) u116 116)⟩,⟨(R u118 Z1137 118),(R u112 Z2436 112),Z5078,(R (R Z7111 u7 7) u71 71)⟩,⟨(R u75 Z1398 75),Z2838,Z5871,(R Z7494 u83 83)⟩⟩,⟨⟨Z289,Z1871,Z3262,(R Z6724 u68 68)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2189,Z3668,(R Z6968 u83 83)⟩,⟨(R (R Z1200 u71 71) u83 83),(R u112 Z2487 112),Z5414,(R (R (R Z7144 u7 7) u71 71) u99 99)⟩,⟨Z1463,(R u113 Z2939 113),(R (R Z6102 u7 7) u71 71),(R (R Z7621 u83 83) u116 116)⟩⟩,⟨⟨Z483,(R u98 Z1955 98),Z3327,(R (R (R Z6747 u7 7) u68 68) u71 71)⟩,⟨Z989,(R u112 Z2286 112),Z3823,(R (R Z7042 u7 7) u71 71)⟩,⟨(R (R Z1278 u17 17) u57 57),Z2648,Z5624,(R (R Z7172 u7 7) u71 71)⟩,⟨Z1514,Z3005,(R (R (R Z6148 u7 7) u71 71) u116 116),(R Z7667 u116 116)⟩⟩,⟨⟨(R u75 Z557 75),(R u48 Z2045 48),Z3488,(R Z6859 u68 68)⟩,⟨(R (R Z1068 u17 17) u53 53),(R u112 Z2377 112),Z3874,(R (R Z7092 u7 7) u71 71)⟩,⟨Z1335,(R u118 (R Z2783 u114 114) 118),Z5731,(R Z7242 u116 116)⟩,⟨(R u96 Z1604 96),Z3082,(R Z6472 u116 116),(R Z7722 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1657 96),(R u118 Z3189 118),(R Z6672 u116 116)⟩,⟨Z697,Z2146,Z3561,(R Z6904 u83 83)⟩,⟨Z1142,(R u112 Z2473 112),Z5164,(R (R Z7116 u7 7) u71 71)⟩,⟨(R u32 Z1420 32),(R u118 Z2869 118),(R Z5962 u68 68),(R Z7516 u116 116)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1896 u33 33) u53 53),(R u112 (R u96 Z3300 96) 112),(R Z6729 u68 68)⟩,⟨(R u50 Z901 50),(R u75 Z2231 75),Z3697,Z6975⟩,⟨(R u32 Z1219 32),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z5505,(R (R Z7150 u7 7) u71 71)⟩,⟨(R u77 Z1498 77),Z2959,(R (R (R Z6120 u7 7) u71 71) u83 83),(R Z7634 u99 99)⟩⟩,⟨⟨Z501,(R u118 (R u98 Z1962 98) 118),Z3335,(R (R Z6755 u68 68) u99 99)⟩,⟨(R (R Z1037 u83 83) u116 116),Z2312,Z3829,(R (R (R Z7047 u7 7) u71 71) u116 116)⟩,⟨(R (R Z1301 u73 73) u81 81),(R u118 (R u113 Z2714 113) 118),Z5679,Z7213⟩,⟨(R u96 Z1546 96),Z3030,(R (R Z6162 u7 7) u71 71),(R Z7674 u116 116)⟩⟩,⟨⟨(R Z588 u11 11),(R u112 Z2064 112),Z3503,(R Z6867 u68 68)⟩,⟨(R (R Z1093 u69 69) u81 81),(R u112 Z2387 112),Z3878,(R (R (R Z7096 u7 7) u71 71) u83 83)⟩,⟨Z1342,Z2795,Z5785,(R Z7266 u116 116)⟩,⟨(R u32 Z1628 32),Z3108,(R Z6572 u99 99),(R Z7797 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z3211,Z6708⟩,⟨(R (R (R Z746 u7 7) u11 11) u13 13),(R u98 Z2170 98),Z3642,Z6909⟩,⟨Z1161,(R u112 Z2478 112),Z5362,(R (R (R Z7122 u7 7) u71 71) u116 116)⟩,⟨(R u96 Z1440 96),(R u113 Z2924 113),(R Z6018 u68 68),(R (R Z7579 u83 83) u99 99)⟩⟩,⟨⟨(R Z405 u68 68),(R (R Z1920 u69 69) u97 97),Z3317,(R (R (R (R Z6735 u7 7) u68 68) u71 71) u83 83)⟩,⟨Z920,(R u48 Z2254 48),Z3704,(R Z6983 u99 99)⟩,⟨(R u96 Z1235 96),(R u113 Z2612 113),Z5550,(R (R (R Z7159 u7 7) u71 71) u116 116)⟩,⟨(R u77 Z1504 77),Z2978,(R (R Z6128 u7 7) u71 71),Z7639⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u118 (R u98 Z1969 98) 118),Z3413,(R Z6761 u68 68)⟩,⟨(R (R Z1041 u68 68) u116 116),(R u77 Z2339 77),Z3859,(R (R (R Z7082 u7 7) u71 71) u83 83)⟩,⟨Z1307,(R u113 Z2724 113),Z5701,Z7230⟩,⟨(R u96 Z1558 96),Z3047,Z6178,Z7684⟩⟩,⟨⟨Z607,(R u112 Z2074 112),Z3521,(R Z6883 u68 68)⟩,⟨(R Z1121 u54 54),(R u48 Z2408 48),Z4853,(R (R (R (R Z7101 u7 7) u71 71) u83 83) u116 116)⟩,⟨Z1353,(R (R Z2810 u51 51) u53 53),Z5816,Z7275⟩,⟨(R u96 Z1644 96),(R (R Z3130 u53 53) u57 57),(R Z6600 u99 99),Z7815⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u96 Z1650 96),Z3152,(R Z6630 u116 116)⟩,⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z2110,Z3531,(R (R Z6890 u7 7) u71 71)⟩,⟨(R u118 Z1131 118),(R u112 Z2433 112),Z5001,(R (R Z7107 u7 7) u71 71)⟩,⟨Z1375,Z2834,Z5849,(R Z7282 u116 116)⟩⟩,⟨⟨Z262,Z1818,Z3252,(R Z6720 u68 68)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u98 Z2180 98),Z3663,(R Z6959 u83 83)⟩,⟨(R (R Z1197 u71 71) u83 83),(R u112 Z2483 112),Z5389,(R (R (R Z7137 u7 7) u71 71) u99 99)⟩,⟨(R u96 Z1456 96),(R u113 Z2934 113),Z6085,(R (R (R Z7599 u83 83) u99 99) u116 116)⟩⟩,⟨⟨Z460,(R (R Z1950 u34 34) u54 54),Z3323,(R (R (R (R Z6742 u7 7) u68 68) u71 71) u116 116)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 Z2279 112),Z3759,Z7020⟩,⟨(R u96 Z1245 96),Z2645,Z5565,(R (R Z7169 u7 7) u71 71)⟩,⟨Z1510,(R Z2997 u114 114),(R (R Z6142 u7 7) u71 71),Z7660⟩⟩,⟨⟨(R u75 (R u67 Z547 67) 75),(R Z2027 u71 71),Z3455,(R (R (R Z6812 u68 68) u83 83) u116 116)⟩,⟨(R (R Z1064 u17 17) u53 53),(R u48 Z2364 48),Z3867,(R (R Z7088 u7 7) u71 71)⟩,⟨Z1317,(R u118 Z2780 118),Z5724,Z7237⟩,⟨(R u96 Z1601 96),Z3075,(R Z6438 u83 83),(R Z7712 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1654 96),Z3157,(R Z6660 u116 116)⟩,⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R (R Z2134 u73 73) u97 97),Z3557,(R (R Z6898 u7 7) u71 71)⟩,⟨Z1138,(R u48 Z2457 48),Z5109,(R (R (R Z7112 u7 7) u71 71) u116 116)⟩,⟨(R u75 Z1402 75),Z2839,Z5872,(R Z7506 u116 116)⟩⟩,⟨⟨Z293,Z1886,Z3264,(R (R Z6725 u68 68) u116 116)⟩,⟨Z883,Z2203,Z3670,Z6971⟩,⟨(R u32 Z1215 32),(R u113 Z2511 113),Z5417,(R (R (R Z7146 u7 7) u71 71) u116 116)⟩,⟨Z1466,Z2946,(R (R Z6114 u7 7) u71 71),(R (R Z7622 u83 83) u116 116)⟩⟩,⟨⟨Z484,(R u118 (R u98 Z1956 98) 118),Z3328,(R Z6750 u68 68)⟩,⟨Z992,(R u112 Z2287 112),Z3824,(R (R (R Z7044 u7 7) u71 71) u99 99)⟩,⟨(R (R Z1279 u17 17) u57 57),(R u118 (R u113 Z2708 113) 118),Z5649,Z7203⟩,⟨(R u32 Z1532 32),Z3009,(R (R Z6154 u7 7) u71 71),Z7669⟩⟩,⟨⟨(R u75 (R u67 Z558 67) 75),(R u48 Z2050 48),Z3495,(R Z6860 u68 68)⟩,⟨(R (R Z1089 u69 69) u81 81),(R u112 Z2378 112),Z3875,(R (R Z7093 u7 7) u71 71)⟩,⟨Z1336,(R u118 (R Z2785 u114 114) 118),Z5764,Z7247⟩,⟨(R u96 Z1605 96),(R Z3103 u116 116),Z6484,Z7728⟩⟩⟩,⟨⟨⟨Z158,(R u96 Z1658 96),(R u118 Z3192 118),Z6692⟩,⟨(R u77 Z702 77),(R Z2162 u34 34),Z3566,Z6905⟩,⟨Z1148,(R u112 Z2474 112),Z5189,(R (R Z7117 u7 7) u71 71)⟩,⟨(R u32 Z1426 32),(R u118 Z2870 118),(R Z5964 u68 68),Z7519⟩⟩,⟨⟨Z372,(R (R Z1897 u33 33) u53 53),(R u112 (R u96 Z3306 96) 112),(R Z6730 u68 68)⟩,⟨(R u50 Z902 50),(R Z2236 u99 99),Z3699,(R Z6976 u116 116)⟩,⟨(R u32 Z1221 32),(R u50 (R u49 Z2524 49) 50),Z5531,(R (R (R Z7152 u7 7) u71 71) u116 116)⟩,⟨Z1499,Z2962,(R (R Z6122 u7 7) u71 71),Z7635⟩⟩,⟨⟨Z504,(R u98 Z1963 98),Z3337,(R Z6756 u68 68)⟩,⟨(R (R (R Z1038 u68 68) u83 83) u116 116),(R u77 Z2334 77),Z3852,(R (R Z7050 u7 7) u71 71)⟩,⟨(R (R Z1304 u73 73) u81 81),(R u113 Z2718 113),Z5684,(R Z7216 u83 83)⟩,⟨(R u96 Z1547 96),Z3038,(R (R Z6164 u7 7) u71 71),(R Z7675 u116 116)⟩⟩,⟨⟨(R Z590 u11 11),(R u112 Z2067 112),Z3505,(R Z6868 u68 68)⟩,⟨(R (R Z1094 u69 69) u81 81),(R u112 Z2388 112),Z4807,(R (R (R (R Z7098 u7 7) u71 71) u83 83) u99 99)⟩,⟨Z1343,Z2796,Z5801,Z7269⟩,⟨(R u32 Z1636 32),Z3109,(R (R Z6578 u99 99) u116 116),Z7800⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z3222,(R (R (R Z6713 u7 7) u68 68) u71 71)⟩,⟨(R (R Z749 u7 7) u11 11),(R u98 Z2171 98),Z3644,Z6910⟩,⟨Z1178,(R u112 Z2479 112),Z5374,(R (R Z7124 u7 7) u71 71)⟩,⟨(R u96 Z1444 96),(R u113 Z2927 113),(R Z6024 u68 68),(R (R Z7582 u83 83) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1922 u69 69) u97 97),Z3319,(R (R (R Z6736 u7 7) u68 68) u71 71)⟩,⟨(R (R Z931 u81 81) u114 114),(R u48 Z2259 48),Z3706,(R Z6986 u116 116)⟩,⟨(R u96 Z1236 96),(R (R (R Z2626 u83 83) u99 99) u116 116),Z5558,(R (R (R Z7160 u7 7) u71 71) u116 116)⟩,⟨Z1505,Z2991,(R (R (R Z6134 u7 7) u71 71) u99 99),Z7641⟩⟩,⟨⟨(R u75 (R u67 Z543 67) 75),Z1977,Z3433,(R Z6762 u68 68)⟩,⟨Z1044,(R u77 Z2340 77),Z3860,(R (R Z7083 u7 7) u71 71)⟩,⟨Z1310,(R u113 Z2725 113),Z5702,Z7231⟩,⟨(R u96 Z1560 96),Z3048,Z6224,Z7687⟩⟩,⟨⟨(R Z617 u68 68),Z2083,Z3522,(R (R Z6884 u7 7) u71 71)⟩,⟨(R u118 Z1125 118),(R u112 Z2428 112),Z4875,(R (R (R Z7103 u7 7) u71 71) u83 83)⟩,⟨Z1354,Z2818,Z5829,Z7276⟩,⟨(R u96 Z1645 96),Z3138,(R Z6608 u116 116),(R Z7819 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R u96 Z1651 96),Z3153,(R Z6631 u116 116)⟩,⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z2115,Z3533,(R (R Z6893 u7 7) u71 71)⟩,⟨Z1133,(R u112 Z2434 112),Z5028,(R (R (R Z7109 u7 7) u71 71) u99 99)⟩,⟨(R u75 Z1389 75),Z2835,Z5859,Z7291⟩⟩,⟨⟨Z266,Z1828,Z3260,(R (R Z6722 u68 68) u99 99)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u98 Z2182 98),Z3665,(R Z6960 u83 83)⟩,⟨(R Z1198 u71 71),(R u112 Z2484 112),Z5393,(R (R (R (R Z7139 u7 7) u71 71) u99 99) u116 116)⟩,⟨(R u96 Z1457 96),(R u113 Z2936 113),Z6087,(R (R Z7602 u83 83) u99 99)⟩⟩,⟨⟨Z471,(R u98 Z1951 98),Z3325,(R (R (R Z6744 u7 7) u68 68) u71 71)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2281 112),Z3760,(R (R Z7039 u7 7) u71 71)⟩,⟨Z1254,Z2646,Z5581,(R (R Z7170 u7 7) u71 71)⟩,⟨(R u77 Z1511 77),(R Z2998 u114 114),(R (R Z6144 u7 7) u71 71),(R Z7661 u116 116)⟩⟩,⟨⟨(R u75 Z548 75),(R (R Z2028 u71 71) u99 99),Z3456,(R (R Z6815 u68 68) u83 83)⟩,⟨(R (R Z1065 u17 17) u53 53),(R u112 Z2375 112),Z3868,(R (R (R Z7089 u7 7) u71 71) u116 116)⟩,⟨Z1330,(R u118 (R Z2781 u114 114) 118),Z5727,(R Z7239 u99 99)⟩,⟨(R u96 Z1602 96),Z3078,(R Z6440 u83 83),(R Z7719 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u96 Z1655 96),Z3158,(R Z6662 u116 116)⟩,⟨Z671,(R (R Z2135 u73 73) u97 97),Z3559,(R (R Z6900 u7 7) u71 71)⟩,⟨(R u118 Z1139 118),(R u48 Z2465 48),Z5137,(R (R Z7114 u7 7) u71 71)⟩,⟨(R u75 Z1405 75),Z2840,(R Z5956 u68 68),Z7509⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z1892 u33 33) u53 53),(R u48 (R u32 Z3280 32) 48),(R Z6727 u68 68)⟩,⟨(R u50 Z898 50),(R Z2212 u11 11),Z3672,(R Z6973 u99 99)⟩,⟨(R u32 Z1216 32),(R u113 Z2512 113),Z5425,(R (R Z7148 u7 7) u71 71)⟩,⟨Z1484,(R u50 Z2957 50),(R (R Z6116 u7 7) u71 71),(R Z7630 u83 83)⟩⟩,⟨⟨Z497,(R u98 Z1957 98),Z3331,(R (R Z6751 u68 68) u83 83)⟩,⟨Z993,Z2295,Z3827,(R (R Z7045 u7 7) u71 71)⟩,⟨(R (R Z1280 u17 17) u57 57),(R u118 (R u113 Z2712 113) 118),Z5662,Z7204⟩,⟨(R u32 Z1534 32),(R (R Z3023 u51 51) u57 57),(R (R Z6156 u7 7) u71 71),Z7670⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),(R u112 Z2058 112),Z3498,(R Z6861 u68 68)⟩,⟨(R Z1090 u81 81),(R u112 Z2385 112),Z3876,(R (R Z7094 u7 7) u71 71)⟩,⟨Z1338,(R u118 (R Z2786 u114 114) 118),Z5765,(R (R Z7259 u99 99) u116 116)⟩,⟨(R u96 Z1606 96),(R Z3104 u116 116),(R Z6512 u116 116),(R (R Z7776 u99 99) u116 116)⟩⟩⟩,⟨⟨⟨Z159,(R u98 Z1749 98),(R u118 Z3193 118),Z6700⟩,⟨Z723,(R u98 Z2164 98),Z3613,Z6906⟩,⟨Z1149,(R u112 Z2475 112),Z5309,(R (R (R Z7119 u7 7) u71 71) u99 99)⟩,⟨(R u32 Z1431 32),(R Z2891 u116 116),(R Z6000 u68 68),(R Z7567 u83 83)⟩⟩,⟨⟨(R Z374 u7 7),Z1899,(R u112 (R u96 Z3309 96) 112),(R (R (R Z6731 u7 7) u68 68) u71 71)⟩,⟨(R u50 Z903 50),(R u48 Z2247 48),Z3701,Z6978⟩,⟨(R u96 Z1229 96),(R u50 (R u49 Z2526 49) 50),Z5543,(R (R Z7154 u7 7) u71 71)⟩,⟨(R u77 Z1500 77),(R u50 Z2964 50),(R (R Z6124 u7 7) u71 71),Z7636⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R u118 (R u98 Z1967 98) 118),Z3394,(R Z6757 u68 68)⟩,⟨(R (R (R Z1039 u68 68) u83 83) u116 116),(R u77 Z2337 77),Z3854,(R (R Z7051 u7 7) u71 71)⟩,⟨(R (R Z1305 u73 73) u81 81),(R u113 Z2719 113),Z5686,(R (R Z7221 u83 83) u116 116)⟩,⟨(R u96 Z1548 96),Z3044,(R (R Z6166 u7 7) u71 71),(R Z7676 u116 116)⟩⟩,⟨⟨Z591,(R u112 Z2070 112),Z3506,(R Z6880 u68 68)⟩,⟨Z1095,(R u112 Z2389 112),Z4820,(R (R (R Z7099 u7 7) u71 71) u83 83)⟩,⟨Z1347,Z2797,Z5813,(R Z7272 u116 116)⟩,⟨(R u32 Z1642 32),Z3115,(R (R Z6580 u99 99) u116 116),Z7801⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3249,(R Z6714 u68 68)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z2176 98),Z3647,(R Z6911 u116 116)⟩,⟨Z1189,(R u112 Z2480 112),Z5378,(R (R Z7125 u7 7) u71 71)⟩,⟨(R u96 Z1450 96),(R u113 Z2928 113),(R (R Z6030 u7 7) u71 71),(R Z7585 u83 83)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z1923 u69 69) u97 97),Z3320,(R (R (R Z6737 u7 7) u68 68) u71 71)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u48 Z2261 48),Z3708,Z7013⟩,⟨(R u96 Z1238 96),(R u50 Z2639 50),Z5562,(R (R (R Z7161 u7 7) u71 71) u116 116)⟩,⟨(R u77 Z1506 77),(R Z2993 u114 114),(R (R (R Z6136 u7 7) u71 71) u99 99),Z7642⟩⟩,⟨⟨(R u75 Z544 75),Z1989,Z3434,(R Z6763 u68 68)⟩,⟨Z1045,(R u77 Z2341 77),Z3861,(R (R Z7084 u7 7) u71 71)⟩,⟨Z1313,(R u113 Z2726 113),Z5704,(R Z7232 u116 116)⟩,⟨(R u32 Z1578 32),Z3050,(R Z6380 u116 116),(R Z7698 u99 99)⟩⟩,⟨⟨(R u77 Z647 77),(R (R Z2107 u33 33) u57 57),Z3524,(R (R Z6887 u7 7) u71 71)⟩,⟨Z1127,(R u112 Z2429 112),Z4900,(R (R (R Z7104 u7 7) u71 71) u83 83)⟩,⟨Z1356,Z2820,Z5830,(R Z7279 u116 116)⟩,⟨(R u96 Z1646 96),Z3141,Z6616,(R Z7820 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13825 ok13825)
