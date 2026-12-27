import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s25117 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043699229632225706000) (lf 57349) (lf 57349)) (node (lf 16040452239) (lf 9371873825534146887724) (lf 16040452239) (lf 16040452239)) (node (lf 14564368595) (lf 9224110701968642834440) (lf 14564368595) (lf 14564368595)) (lf 1702429936701104186)) (node (node (lf 918828892453732493) (lf 9371729699350954491928) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622825) (lf 9372026963314640552008) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961242) (lf 1098955282677858316) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3416479)) (node (node (lf 47830836387863) (lf 9371720694350722990108) (lf 47830836387863) (lf 47830836387863)) (node (lf 1056829) (lf 945844441963970574) (lf 1056829) (lf 1056829)) (node (lf 1810649) (lf 1125990074983677978) (lf 1810649) (lf 1810649)) (lf 3359035)) (node (node (lf 999903581619609742) (lf 9150422816960100646942) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 59929625469003) (lf 141303753916466) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323012656) (lf 945864778902454322) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3449251))) (node (node (node (lf 1543626759) (lf 7600761203478323494936) (lf 1543626759) (lf 1543626759)) (node (lf 11879653521) (lf 9150485876150976970798) (lf 11879653521) (lf 11879653521)) (node (lf 65426781003847) (lf 1098953083654602760) (lf 65426781003847) (lf 65426781003847)) (lf 2072701)) (node (node (lf 927828394321764490) (lf 9371765728147973521432) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16778772667) (lf 9372081016405773746266) (lf 16778772667) (lf 16778772667)) (node (lf 8389369947) (lf 909805195020877838) (lf 8389369947) (lf 8389369947)) (lf 3522833)) (node (node (lf 118209782210711) (lf 9371783744745506291740) (lf 118209782210711) (lf 118209782210711)) (node (lf 2105521) (lf 1071945232067444758) (lf 2105521) (lf 2105521)) (node (lf 16174882985) (lf 1126010965704917018) (lf 16174882985) (lf 16174882985)) (lf 3244363)) (node (node (lf 98967590600869) (lf 9371873817837565493278) (lf 98967590600869) (lf 98967590600869)) (node (lf 114912858300559) (lf 1071972170840522834) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389566517) (lf 130849266565170) (lf 8389566517) (lf 8389566517)) (lf 3359103))) (node (node (node (lf 109962438312073) (lf 9297870665461944008728) (lf 109962438312073) (lf 109962438312073)) (node (lf 16443154597) (lf 7822320307239519846454) (lf 16443154597) (lf 16443154597)) (node (lf 9076798002144061571222) (lf 1125976880844062732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 69826975227999)) (node (node (lf 7674638256168252850316) (lf 8043708241229526974488) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058221) (lf 909815644542287880) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 7305649325995941199894) (lf 16980353181) (lf 16980353181)) (lf 3440925)) (node (node (lf 50029859659795) (lf 7822176178857304195102) (lf 50029859659795) (lf 50029859659795)) (node (lf 13826064583) (lf 130852689133594) (lf 13826064583) (lf 13826064583)) (node (lf 62129722466349) (lf 90167201644580) (lf 62129722466349) (lf 62129722466349)) (lf 3424599)) (node (node (lf 1515689) (lf 7896017203845363302440) (lf 1515689) (lf 1515689)) (node (lf 7583965261) (lf 1157560360539963508) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511255) (lf 1126008766681940038) (lf 69827109511255) (lf 69827109511255)) (lf 6715317483540607893520))) (node (node (node (lf 24740957921293) (lf 9371702677753190219800) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655861) (lf 8043735281518988918842) (lf 3825655861) (lf 3825655861)) (node (lf 14564368585) (lf 1125976880844259340) (lf 14564368585) (lf 14564368585)) (lf 1056889)) (node (node (lf 12147990675) (lf 6862900449926877265948) (lf 12147990675) (lf 12147990675)) (node (lf 12819325111) (lf 891801246301208588) (lf 12819325111) (lf 12819325111)) (node (lf 17114587351) (lf 9224281846451064619030) (lf 17114587351) (lf 17114587351)) (lf 3440941)) (node (node (lf 990895282853224588) (lf 9150368773764572102686) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1486237360156401674) (lf 1071946878649925665) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 132507192090799) (lf 9076707901557701165092) (lf 132507192090799) (lf 132507192090799)) (lf 3285391)) (node (node (lf 103915460010125) (lf 9298059825442386935848) (lf 103915460010125) (lf 103915460010125)) (node (lf 12470404365078758055954) (lf 74770146344968) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1144050111280234678) (lf 1099009158747635820) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 9150296708473952649232)))) (node (node (node (node (lf 155655) (lf 8043744265628499492880) (lf 155655) (lf 155655)) (node (lf 3288703017) (lf 9372080991117006307372) (lf 3288703017) (lf 3288703017)) (node (lf 16443416787) (lf 1071931485487251464) (lf 16443416787) (lf 16443416787)) (lf 140204713140459)) (node (node (lf 43432789811215) (lf 7896017195049270280216) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228341811) (lf 9372062994310682837068) (lf 4228341811) (lf 4228341811)) (node (lf 122610245066955) (lf 6051207674188580175886) (lf 122610245066955) (lf 122610245066955)) (lf 3514795)) (node (node (lf 84022336846697872777953286) (lf 6863008536317934354460) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564857) (lf 1098966829294845966) (lf 1564857) (lf 1564857)) (node (lf 2105561) (lf 134148203626522) (lf 2105561) (lf 2105561)) (lf 3440961)) (node (node (lf 270365) (lf 7600959365160463040542) (lf 270365) (lf 270365)) (node (lf 14832738507) (lf 108862456561734) (lf 14832738507) (lf 14832738507)) (node (lf 16577896691) (lf 1107994367903711282) (lf 16577896691) (lf 16577896691)) (lf 3187075))) (node (node (node (lf 13745036271621) (lf 6420178589958019465240) (lf 13745036271621) (lf 13745036271621)) (node (lf 1378133375302656018) (lf 7379517383576880857140) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 65426780905495) (lf 6051207673089068548108) (lf 65426780905495) (lf 65426780905495)) (lf 68727329366077)) (node (node (lf 1187857) (lf 8043618169236979400728) (lf 1187857) (lf 1187857)) (node (lf 4094124061) (lf 88520216551438) (lf 4094124061) (lf 4094124061)) (node (lf 6241820701) (lf 1125977980355887118) (lf 6241820701) (lf 6241820701)) (lf 3408153)) (node (node (lf 963870386419859607) (lf 8855419025868775440412) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 14228750536) (lf 1125988427595989014) (lf 14228750536) (lf 14228750536)) (node (lf 16107765928) (lf 1126015363751493658) (lf 16107765928) (lf 16107765928)) (lf 3391821)) (node (node (lf 12282355881) (lf 9150566932148176764958) (lf 12282355881) (lf 12282355881)) (node (lf 113813078204559) (lf 1108000967859552338) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664576181) (lf 1099009158747635762) (lf 139104664576181) (lf 139104664576181)) (lf 3506559))) (node (node (node (lf 106507) (lf 6641584554839210524696) (lf 106507) (lf 106507)) (node (lf 65424767508503) (lf 9371909859828724056118) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 7748371178268217606156) (lf 1777753) (lf 1777753)) (lf 115457138711704186097745982)) (node (node (lf 1812127763) (lf 7896161310237346398232) (lf 1812127763) (lf 1812127763)) (node (lf 16980091053) (lf 1107974028146950152) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 9002749780780306956310) (lf 8523604059) (lf 8523604059)) (lf 3408159)) (node (node (lf 85232590957988797898440714) (lf 7379472335485979164702) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14027399367) (lf 141303753916442) (lf 14027399367) (lf 14027399367)) (node (lf 68726792233005) (lf 1125990074983792676) (lf 68726792233005) (lf 68726792233005)) (lf 3539291)) (node (node (lf 163831125213194) (lf 8043600163634562908200) (lf 163831125213194) (lf 163831125213194)) (node (lf 7583965201) (lf 630578716367486984) (lf 7583965201) (lf 7583965201)) (node (lf 1684412239320891446) (lf 9002956974950468698186) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 7822122127965194256400))) (node (node (node (lf 81000834017446539126980612) (lf 7895981166252251250712) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8120639541) (lf 8855419042361449857082) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 8781541968785162420236) (lf 16711884953) (lf 16711884953)) (lf 2105593)) (node (node (lf 14295474329) (lf 7822131141761518780444) (lf 14295474329) (lf 14295474329)) (node (lf 12819292335) (lf 141296640294924) (lf 12819292335) (lf 12819292335)) (node (lf 778329) (lf 1098960780235997206) (lf 778329) (lf 778329)) (lf 3457327)) (node (node (lf 52228882915351) (lf 7379508364282998194206) (lf 52228882915351) (lf 52228882915351)) (node (lf 120410282221707) (lf 1157559255659610148) (lf 120410282221707) (lf 120410282221707)) (node (lf 140203773485263) (lf 9002956954059747770404) (lf 140203773485263) (lf 140203773485263)) (lf 3408241)) (node (node (lf 103365905588364) (lf 9150548923247225389096) (lf 103365905588364) (lf 103365905588364)) (node (lf 120410953392339) (lf 1071931485487054856) (lf 120410953392339) (lf 120410953392339)) (lf 66528305946681) (lf 7527046280379342618640)))) (node (node (node (node (lf 1196170) (lf 9372080975723843518480) (lf 1196170) (lf 1196170)) (node (lf 7583703057) (lf 8855274920576303972398) (lf 7583703057) (lf 7583703057)) (node (lf 1810645) (lf 891787500258377736) (lf 1810645) (lf 1810645)) (lf 140204578791643)) (node (node (lf 81605370723237347941498886) (lf 7379517368183718068248) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 67623924949019) (lf 9372026969911710318676) (lf 67623924949019) (lf 67623924949019)) (node (lf 999920078253867210) (lf 7305649321597894688782) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211535)) (node (node (lf 87421443301523) (lf 7527109337371195686940) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548473) (lf 88520752578582) (lf 1548473) (lf 1548473)) (node (lf 9445732885817342951584) (lf 945864778902454298) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3547567)) (node (node (lf 1319069) (lf 9150485867354883948574) (lf 1319069) (lf 1319069)) (node (lf 1695823) (lf 1107994370789785670) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 1071967769371164722) (lf 16577880275) (lf 16577880275)) (lf 3309947))) (node (node (node (lf 22541666230281) (lf 7379409281792660979736) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987412517) (lf 7822320306140008218676) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609976631447) (lf 9076473701182937939980) (lf 122609976631447) (lf 122609976631447)) (lf 139105067245757)) (node (node (lf 26939175854089) (lf 7600959361861928157208) (lf 26939175854089) (lf 26939175854089)) (node (lf 8389107765) (lf 725156514947497992) (lf 8389107765) (lf 8389107765)) (node (lf 14832853205) (lf 82466727739414) (lf 14832853205) (lf 14832853205)) (lf 3522841)) (node (node (lf 10330573028833030774806) (lf 9372026939125384740892) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1630279) (lf 17247387674) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 137447141638170) (lf 16040943819) (lf 16040943819)) (lf 3227987)) (node (node (lf 1491118) (lf 9298239963929923944478) (lf 1491118) (lf 1491118)) (node (lf 122609439662223) (lf 141303619682412) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905641074869) (lf 7748542346939895201862) (lf 136905641074869) (lf 136905641074869)) (lf 6346364587667236257808))) (node (node (node (lf 221195) (lf 7527028270378879615000) (lf 221195) (lf 221195)) (node (lf 93696104730989123407855638) (lf 7896107285733515526202) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 9076536751577721241612) (lf 8120901717) (lf 8120901717)) (lf 9445881521099734106334)) (node (node (lf 5570256915) (lf 9372026936926361485336) (lf 5570256915) (lf 5570256915)) (node (lf 4228341807) (lf 88520081489932) (lf 4228341807) (lf 4228341807)) (node (lf 8523604047) (lf 909809593067388950) (lf 8523604047) (lf 8523604047)) (lf 3457321)) (node (node (lf 51129237069837) (lf 8855211861385427648542) (lf 51129237069837) (lf 51129237069837)) (node (lf 14027399367) (lf 141298250432548) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574767) (lf 8781541981979301953572) (lf 69826572574767) (lf 69826572574767)) (lf 3440993)) (node (node (lf 4094009381) (lf 7600896320263237877800) (lf 4094009381) (lf 4094009381)) (node (lf 14027448465) (lf 6051171642093026263048) (lf 14027448465) (lf 14027448465)) (node (lf 136905775308983) (lf 9224471026222716846154) (lf 136905775308983) (lf 136905775308983)) (lf 9297861653864642740240))) (node (node (node (lf 112710479093899) (lf 7379481339386699038744) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416639157) (lf 9150666026733141884986) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905995) (lf 909804097791148044) (lf 52232909905995) (lf 52232909905995)) (lf 3227907)) (node (node (lf 116558702772370) (lf 9150296715071022415900) (lf 116558702772370) (lf 116558702772370)) (node (lf 17114325167) (lf 88520215707662) (lf 17114325167) (lf 17114325167)) (node (lf 1056857) (lf 90163309215770) (lf 1056857) (lf 1056857)) (lf 3277107)) (node (node (lf 52228882882575) (lf 9297978755151535980574) (lf 52228882882575) (lf 52228882882575)) (node (lf 129206509461643) (lf 108862456250418) (lf 129206509461643) (lf 129206509461643)) (node (lf 1144046262788374734) (lf 1107975676206350372) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3539313)) (node (node (lf 3288719375) (lf 7896044227642150830124) (lf 3288719375) (lf 3288719375)) (node (lf 1089988771796639890) (lf 738665109035188232) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16712130805) (lf 9371720687753653223440)))) (node (node (node (node (lf 1170955695131000837) (lf 6641530511643681980440) (lf 1170955695131000837) (lf 1170955695131000837)) (node (lf 16174686383) (lf 7600959373956556062766) (lf 16174686383) (lf 16174686383)) (node (lf 48934106587159) (lf 9224281838754483224584) (lf 48934106587159) (lf 48934106587159)) (lf 9372081034555501002938)) (node (node (lf 96217938911371) (lf 7896026202248525037592) (lf 96217938911371) (lf 96217938911371)) (node (lf 137451705696443) (lf 9372026971011221946454) (lf 137451705696443) (lf 137451705696443)) (node (lf 1126021967331868874) (lf 8781388847497343172622) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3408145)) (node (node (lf 118208171548823) (lf 8043618171436002656284) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515697) (lf 891801246972297238) (lf 1515697) (lf 1515697)) (node (lf 892965) (lf 1126008766681628698) (lf 892965) (lf 892965)) (lf 3293511)) (node (node (lf 3557138469) (lf 8043708244528061857822) (lf 3557138469) (lf 3557138469)) (node (lf 61028197556295) (lf 141300801044554) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389599349) (lf 115455969345586) (lf 8389599349) (lf 8389599349)) (lf 3441021))) (node (node (node (lf 110512261243017) (lf 7895918115857467949080) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416622757) (lf 9372080995515052818484) (lf 12416622757) (lf 12416622757)) (node (lf 135804653068439) (lf 909804095509053452) (lf 135804653068439) (lf 135804653068439)) (lf 2089087)) (node (node (lf 82209907429036952849072136) (lf 9371846792941266337816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685107381) (lf 738678858701897736) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 1098960780235325462) (lf 14832804045) (lf 14832804045)) (lf 3293467)) (node (node (lf 7969822190145161576584) (lf 6715371534432717832222) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1468216364308684806) (lf 115459526115354) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 7584194637) (lf 1126035154961088538) (lf 7584194637) (lf 7584194637)) (lf 3391829)) (node (node (lf 12416524453) (lf 7379481348182792060968) (lf 12416524453) (lf 12416524453)) (node (lf 8781650092566125297806) (lf 141304022384748) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1117027414004367540) (lf 9002956972751445442630) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 7895891089861657165840))) (node (node (node (lf 13624254603) (lf 8043537104443686584344) (lf 13624254603) (lf 13624254603)) (node (lf 16577454263) (lf 8043708259921224646714) (lf 16577454263) (lf 16577454263)) (node (lf 8120901657) (lf 945832893065084940) (lf 8120901657) (lf 8120901657)) (lf 9445881518900173848766)) (node (node (lf 14161207443) (lf 6346391615862070296604) (lf 14161207443) (lf 14161207443)) (node (lf 8523341879) (lf 738667313360044044) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 7748524306153106620438) (lf 14967070927) (lf 14967070927)) (lf 3244331)) (node (node (lf 85837127663781805736280076) (lf 7379481342685233922078) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1646729) (lf 1157536165915082788) (lf 1646729) (lf 1646729)) (node (lf 1648379043718479918) (lf 7748542328248197529636) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3539297)) (node (node (lf 7315234829) (lf 7822320299542938452008) (lf 7315234829) (lf 7315234829)) (node (lf 16174948553) (lf 6051207670890045292552) (lf 16174948553) (lf 16174948553)) (node (lf 1144050661371822294) (lf 1126015363751706706) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 7600770206279531741200))) (node (node (node (lf 774704907479523466) (lf 7895990173451506008088) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416622761) (lf 9372062984415078187066) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694859) (lf 8781596011980690964492) (lf 67626072694859) (lf 67626072694859)) (lf 3293443)) (node (node (lf 1237015) (lf 7379454319987958022172) (lf 1237015) (lf 1237015)) (node (lf 516153) (lf 891801246435426318) (lf 516153) (lf 516153)) (node (lf 1827033) (lf 90167201529882) (lf 1827033) (lf 1827033)) (lf 3424565)) (node (node (lf 86441664369572614550765582) (lf 7822257243650597011486) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1053962173263995018) (lf 17247862834) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1144045712696787118) (lf 9076897052742051069988) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3309943)) (node (node (lf 11879702671) (lf 9371783753541599313964) (lf 11879702671) (lf 11879702671)) (node (lf 1531274456747122770) (lf 738665112927502344) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 69827377979483) (lf 7600896307069098344464))))) (node (node (node (node (node (lf 90117) (lf 9298077826646756917264) (lf 90117) (lf 90117)) (node (lf 1071961176731410574) (lf 8855419034664868462636) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832804051) (lf 891787497708077064) (lf 14832804051) (lf 14832804051)) (lf 1702428837122097210)) (node (node (lf 1171471) (lf 6715425574329711493144) (lf 1171471) (lf 1171471)) (node (lf 16711622809) (lf 8855419052257054507084) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357895706) (lf 1107962482066817036) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3449251)) (node (node (lf 47832447000599) (lf 6862972507520915324956) (lf 47832447000599) (lf 47832447000599)) (node (lf 466993) (lf 88520216379406) (lf 466993) (lf 466993)) (node (lf 2105565) (lf 108856349179930) (lf 2105565) (lf 2105565)) (lf 3350935)) (node (node (lf 8191210140627843072142) (lf 9297996769550045495326) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 59928551710733) (lf 141304022384690) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132188794928) (lf 108858899480626) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3473785))) (node (node (node (lf 4764852231) (lf 8043483061248158040088) (lf 4764852231) (lf 4764852231)) (node (lf 16174686377) (lf 8855364992568851546158) (lf 16174686377) (lf 16174686377)) (node (lf 47834326425623) (lf 1125974681821478920) (lf 47834326425623) (lf 47834326425623)) (lf 68727732084845)) (node (node (lf 927837190414786698) (lf 7379535382582227583000) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1548349) (lf 9372063014101892137072) (lf 1548349) (lf 1548349)) (node (lf 6241869853) (lf 945833992576712718) (lf 6241869853) (lf 6241869853)) (lf 3211543)) (node (node (lf 819742003801809042) (lf 8043681221830785957916) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 2105505) (lf 1098966829831716886) (lf 2105505) (lf 2105505)) (node (lf 16711753897) (lf 115455969345562) (lf 16711753897) (lf 16711753897)) (lf 3260747)) (node (node (lf 11544101029) (lf 8043735266125826129950) (lf 11544101029) (lf 11544101029)) (node (lf 131405666967751) (lf 1157555960211685458) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727329169461) (lf 134148204101682) (lf 68727329169461) (lf 68727329169461)) (lf 3383707))) (node (node (node (lf 900812294652559497) (lf 9371657641756916432920) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1098981675520925860) (lf 9150485880549023481910) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076770979996205891734) (lf 738667308058443788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 115457138711704186634747998)) (node (node (lf 7674638256168252850312) (lf 9150512885654113337368) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685058205) (lf 945844441561317384) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 7453223278585886048278) (lf 1826911) (lf 1826911)) (lf 3473693)) (node (node (lf 50031738740763) (lf 8043537107742221467678) (lf 50031738740763) (lf 50031738740763)) (node (lf 14362935495) (lf 134151224066074) (lf 14362935495) (lf 14362935495)) (node (lf 8389501005) (lf 1071946878650040356) (lf 8389501005) (lf 8389501005)) (lf 3539287)) (node (node (lf 1384585) (lf 7379517376979811090472) (lf 1384585) (lf 1384585)) (node (lf 5436448785) (lf 1157562559563251828) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511223) (lf 9224444002425929318470) (lf 69827109511223) (lf 69827109511223)) (lf 6862891436130552741904))) (node (node (node (lf 42333143965709) (lf 6420241640352802766872) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655833) (lf 8043744288718243676218) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 7453376395475658784780) (lf 14564368537) (lf 14564368537)) (lf 1056881)) (node (node (lf 14295474323) (lf 7379409283991684235292) (lf 14295474323) (lf 14295474323)) (node (lf 12819325103) (lf 891789700690919436) (lf 12819325103) (lf 12819325103)) (node (lf 17114587343) (lf 945838392368316438) (lf 17114587343) (lf 17114587343)) (lf 3457325)) (node (node (lf 1302559) (lf 9297942726354516951070) (lf 1302559) (lf 1302559)) (node (lf 1486237360290619402) (lf 1071946882073083940) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 140203907735759) (lf 9224281854147646013476) (lf 140203907735759) (lf 140203907735759)) (lf 3309935)) (node (node (lf 846773498580074636) (lf 9150512894450206359592) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1522263958689046546) (lf 891787497707880456) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 2039929) (lf 1108019656671527020) (lf 2039929) (lf 2039929)) (lf 9297870661063897497616)))) (node (node (node (node (lf 155659) (lf 8855419019271705673744) (lf 155659) (lf 155659)) (node (lf 3288702993) (lf 7379508373079091216430) (lf 3288702993) (lf 3288702993)) (node (lf 16443449557) (lf 1125974681821003784) (lf 16443449557) (lf 16443449557)) (lf 139105067163867)) (node (node (lf 43433863553039) (lf 8043591147639215128600) (lf 43433863553039) (lf 43433863553039)) (node (lf 8254906427) (lf 9372081008709192351820) (lf 8254906427) (lf 8254906427)) (node (lf 138003676356819) (lf 738668406630465550) (lf 138003676356819) (lf 138003676356819)) (lf 3547567)) (node (node (lf 84023517438318590189256710) (lf 7896026204447548293148) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564849) (lf 1157559254183215118) (lf 1564849) (lf 1564849)) (node (lf 1777825) (lf 135247849472026) (lf 1777825) (lf 1777825)) (lf 3473729)) (node (node (lf 270361) (lf 7822320294045380313118) (lf 270361) (lf 270361)) (node (lf 13758980237) (lf 141300532609094) (lf 13758980237) (lf 13758980237)) (node (lf 16846332147) (lf 1126008766681628722) (lf 16846332147) (lf 16846332147)) (lf 3219847))) (node (node (node (lf 22541129293829) (lf 6641539518842936737816) (lf 22541129293829) (lf 22541129293829)) (node (lf 1378133375436873746) (lf 9371765743541136310324) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 103367511432038939215151126) (lf 675616913275142156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852675792889672658288700)) (node (node (lf 9346855575561) (lf 9150422813661565763608) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107771) (lf 10805583898) (lf 8389107771) (lf 8389107771)) (node (lf 8389369933) (lf 891790798793261070) (lf 8389369933) (lf 8389369933)) (lf 3424537)) (node (node (lf 963870386419851410) (lf 9150566931048665137180) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1671368) (lf 90170758299674) (lf 1671368) (lf 1671368)) (node (lf 16644636840) (lf 130849266565146) (lf 16644636840) (lf 16644636840)) (lf 3457357)) (node (node (lf 12215238824) (lf 9298140884738121613342) (lf 12215238824) (lf 12215238824)) (node (lf 122609439694991) (lf 1157560358258262098) (lf 122609439694991) (lf 122609439694991)) (node (lf 134706483601589) (lf 1108016358136594482) (lf 134706483601589) (lf 134706483601589)) (lf 3539327))) (node (node (node (lf 1812062219) (lf 6715371531134182948888) (lf 1812062219) (lf 1812062219)) (node (lf 65425170161715) (lf 9372026953419035902006) (lf 65425170161715) (lf 65425170161715)) (node (lf 5973401685) (lf 738667311950757900) (lf 5973401685) (lf 5973401685)) (lf 115457138711701987074490430)) (node (node (lf 3422740499) (lf 8043744270026546003992) (lf 3422740499) (lf 3422740499)) (node (lf 16980091037) (lf 1125988426656464904) (lf 16980091037) (lf 16980091037)) (node (lf 6376087583) (lf 9076536757075279380502) (lf 6376087583) (lf 6376087583)) (lf 3490079)) (node (node (lf 85232590957989897410068490) (lf 7527046288075924013086) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14564270279) (lf 137449758998554) (lf 14564270279) (lf 14564270279)) (node (lf 13429788193594314162220) (lf 7453376408669798318116) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3318163)) (node (node (lf 163831125229578) (lf 9150404808059149271080) (lf 163831125229578) (lf 163831125229578)) (node (lf 14027448525) (lf 7305541231908302716936) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537855774774) (lf 9224317903835385970762) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 7895909104260166680592))) (node (node (node (lf 95117487743115) (lf 6641611576436974796824) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825541145) (lf 9150566947541339553850) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 9076689873965052117004) (lf 1794139) (lf 1794139)) (lf 2105585)) (node (node (lf 14295670937) (lf 7895918118056491204636) (lf 14295670937) (lf 14295670937)) (node (lf 12819292319) (lf 1157559254048997388) (lf 12819292319) (lf 12819292319)) (node (lf 778321) (lf 1107967979624955926) (lf 778321) (lf 778321)) (lf 3522863)) (node (node (lf 34636696870927) (lf 8043591150937750011934) (lf 34636696870927) (lf 34636696870927)) (node (lf 129206375243915) (lf 1157560355171254308) (lf 129206375243915) (lf 129206375243915)) (node (lf 140203773485231) (lf 9076743930354720194596) (lf 140203773485231) (lf 140203773485231)) (lf 3457393)) (node (node (lf 103365704188044) (lf 9372026945722454507560) (lf 103365704188044) (lf 103365704188044)) (node (lf 133605092925651) (lf 1098953083653931016) (lf 133605092925651) (lf 133605092925651)) (lf 113643749955258445950812216) (lf 7895981161854204739600)))) (node (node (node (node (lf 872488965) (lf 5829873772398985314328) (lf 872488965) (lf 872488965)) (node (lf 11879702701) (lf 9297996778346138517550) (lf 11879702701) (lf 11879702701)) (node (lf 2007253) (lf 9002902895471056437256) (lf 2007253) (lf 2007253)) (lf 138004481663163)) (node (node (lf 81605370723245044522893318) (lf 7527091320773662916632) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8254873627) (lf 9372081013107238862932) (lf 8254873627) (lf 8254873627)) (node (lf 1126021967399051474) (lf 7453223274187839537166) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3244303)) (node (node (lf 100615582834835) (lf 7600896313666168111132) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548465) (lf 738672804677034006) (lf 1548465) (lf 1548465)) (node (lf 1990891) (lf 108858899480602) (lf 1990891) (lf 1990891)) (lf 3211591)) (node (node (lf 1319065) (lf 9298059819944828796958) (lf 1319065) (lf 1319065)) (node (lf 44535523139655) (lf 1126008767151816774) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 1098989367538040882) (lf 16846315731) (lf 16846315731)) (lf 3342715))) (node (node (node (lf 40133852274697) (lf 7526983234382605828120) (lf 40133852274697) (lf 40133852274697)) (node (lf 11363464596172608782372) (lf 7896107282434980642868) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804116164807) (lf 738667307118837772) (lf 135804116164807) (lf 135804116164807)) (lf 9445872513900345000124)) (node (node (lf 44531361898505) (lf 8043681219631762702360) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094009373) (lf 1157502079175065608) (lf 4094009373) (lf 4094009373)) (node (lf 14832853197) (lf 891795194289274902) (lf 14832853197) (lf 14832853197)) (lf 3195163)) (node (node (lf 84628054252200188107210760) (lf 9372080982320913285148) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 47834057990151) (lf 108862456250394) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 1099009158747635738) (lf 16846250187) (lf 16846250187)) (lf 3277139)) (node (node (lf 1333096279248805896) (lf 9372026940224896368670) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 131405532684431) (lf 135250735710316) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664330421) (lf 909835983628353606) (lf 139104664330421) (lf 139104664330421)) (lf 6862873421732043227152))) (node (node (node (lf 5033385995) (lf 7600815246673852039192) (lf 5033385995) (lf 5033385995)) (node (lf 11437512784544570728470) (lf 8043681238323460374586) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 5973385241) (lf 9224110704167666089996) (lf 5973385241) (lf 5973385241)) (lf 9445881521099734106302)) (node (node (lf 5570453523) (lf 9372062965723380514840) (lf 5570453523) (lf 5570453523)) (node (lf 4228341791) (lf 76974471200780) (lf 4228341791) (lf 4228341791)) (node (lf 6375989279) (lf 82470620250134) (lf 6375989279) (lf 6375989279)) (lf 3506473)) (node (node (lf 10478020867438799962124) (lf 9297933719155262193694) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13490512009) (lf 891802896977936420) (lf 13490512009) (lf 13490512009)) (node (lf 62129856700463) (lf 9002902910864219226148) (lf 62129856700463) (lf 62129856700463)) (lf 3473761)) (node (node (lf 3020201997) (lf 8043618178033072422952) (lf 3020201997) (lf 3020201997)) (node (lf 14027432137) (lf 639585917232857096) (lf 14027432137) (lf 14027432137)) (node (lf 140204310421719) (lf 1071972167417954386) (lf 140204310421719) (lf 140204310421719)) (lf 9371648630159615164432))) (node (node (node (lf 112711552835723) (lf 7527055291976643887128) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416639145) (lf 9298239979323086733370) (lf 12416639145) (lf 12416639145)) (node (lf 52232909905947) (lf 9076707888363561631756) (lf 52232909905947) (lf 52232909905947)) (lf 3252619)) (node (node (lf 116560313385106) (lf 9297870667660967264284) (lf 116560313385106) (lf 116560313385106)) (node (lf 17114325151) (lf 738678859104550926) (lf 17114325151) (lf 17114325151)) (node (lf 729121) (lf 891802890870751258) (lf 729121) (lf 729121)) (lf 3309875)) (node (node (lf 52231030431759) (lf 7379535385880762466334) (lf 52231030431759) (lf 52231030431759)) (node (lf 129207314768011) (lf 111061479538738) (lf 129207314768011) (lf 129207314768011)) (node (lf 1144046262788374702) (lf 1125990074984267812) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3211639)) (node (node (lf 4228243471) (lf 8043618180232095678508) (lf 4228243471) (lf 4228243471)) (node (lf 1089990970819895442) (lf 7305649318299359805448) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 16712114393) (lf 7896026197850478526480)))) (node (node (node (node (lf 1006706695) (lf 6715317487938654404632) (lf 1006706695) (lf 1006706695)) (node (lf 11879686313) (lf 7822320302841473335342) (lf 11879686313) (lf 11879686313)) (node (lf 52232641470535) (lf 945830695786921992) (lf 52232641470535) (lf 52232641470535)) (lf 9372081034554964132026)) (node (node (lf 113811198697611) (lf 8043600154838469885976) (lf 113811198697611) (lf 113811198697611)) (node (lf 137451705696443) (lf 9372081014206750490710) (lf 137451705696443) (lf 137451705696443)) (node (lf 1810525) (lf 9002749776382260445198) (lf 1810525) (lf 1810525)) (lf 3440913)) (node (node (lf 118209782161559) (lf 8855274910680699322396) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515681) (lf 891795198249058326) (lf 1515681) (lf 1515681)) (node (lf 958501) (lf 945866977925742618) (lf 958501) (lf 958501)) (lf 3342663)) (node (node (lf 3020201989) (lf 8855364983772758523934) (lf 3020201989) (lf 3020201989)) (node (lf 43435743043599) (lf 1098989370558283850) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867093) (lf 1071972167417741362) (lf 68727597867093) (lf 68727597867093)) (lf 3473789))) (node (node (node (lf 92369178460297) (lf 8043492068447412797464) (lf 92369178460297) (lf 92369178460297)) (node (lf 134702591025317) (lf 7379535399074901999670) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 945832893064888332) (lf 135804116066455) (lf 135804116066455)) (lf 69827243729007)) (node (node (lf 82209907429036952849055752) (lf 7600977376260437671960) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107373) (lf 1157515273314795528) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 1107967979624284182) (lf 14832803997) (lf 14832803997)) (lf 3326235)) (node (node (lf 32437673631771) (lf 6862945487022662680606) (lf 32437673631771) (lf 32437673631771)) (node (lf 1468220762355195910) (lf 141301337702426) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7584194605) (lf 891802890870865956) (lf 7584194605) (lf 7584194605)) (lf 3424597)) (node (node (lf 11342749833) (lf 6715425583125804515368) (lf 11342749833) (lf 11342749833)) (node (lf 8781650092566125265038) (lf 1157559260625666158) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135041812513849524) (lf 9224317901636362715206) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 8043465042451602014224))) (node (node (node (lf 13624270987) (lf 8855193843688383250456) (lf 13624270987) (lf 13624270987)) (node (lf 16577388695) (lf 8855364999165921312826) (lf 16577388695) (lf 16577388695)) (node (lf 14564384981) (lf 76973062111244) (lf 14564384981) (lf 14564384981)) (lf 2105473)) (node (node (lf 10537345171) (lf 6420178592157042720796) (lf 10537345171) (lf 10537345171)) (node (lf 4228243487) (lf 1157515273583230988) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 891795196839772182) (lf 17114587355) (lf 17114587355)) (lf 3260715)) (node (node (lf 10478164998020239958028) (lf 7600842271570151194654) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1663051) (lf 945846092506480676) (lf 1663051) (lf 1663051)) (node (lf 13503584177088541343790) (lf 909817291930681380) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3178861)) (node (node (lf 59926403915789) (lf 7896107275837910876200) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399313) (lf 675614714251886600) (lf 14027399313) (lf 14027399313)) (node (lf 1144050661371822262) (lf 9003083080138081812562) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 7895918111459421437968))) (node (node (node (lf 918820095555379338) (lf 8043564126041450856472) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416622745) (lf 9372080998813587701818) (lf 12416622745) (lf 12416622745)) (node (lf 50033349713947) (lf 9002956940865608237068) (lf 50033349713947) (lf 50033349713947)) (lf 3318163)) (node (node (lf 17044108140563) (lf 8043537106642709839900) (lf 17044108140563) (lf 17044108140563)) (node (lf 516145) (lf 1157533965415399438) (lf 516145) (lf 516145)) (node (lf 1827025) (lf 1071946878649925658) (lf 1827025) (lf 1827025)) (lf 3359031)) (node (node (lf 855771900802154638) (lf 7896044219945569435678) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1053962173398212746) (lf 141303216980018) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1974385) (lf 9224471005331995918372) (lf 1974385) (lf 1974385)) (lf 3375481)) (node (node (lf 16040468655) (lf 8043699245025388494892) (lf 16040468655) (lf 16040468655)) (node (lf 12544308438262711230546) (lf 8781388844198808289288) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 69827377979451) (lf 8043618164838932889616))))) (node (node (node (node (node (lf 155653) (lf 8043708236831480463376) (lf 155653) (lf 155653)) (node (lf 3288719405) (lf 9298140892434703007788) (lf 3288719405) (lf 3288719405)) (node (lf 16443416787) (lf 909801896485994504) (lf 16443416787) (lf 16443416787)) (lf 1702429936633724986)) (node (node (lf 17043571204103) (lf 7379508360984463310872) (lf 17043571204103) (lf 17043571204103)) (node (lf 1531963) (lf 9298140910026889052236) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 1125976880844734476) (lf 121510733439179) (lf 121510733439179)) (lf 3457285)) (node (node (lf 47832447049751) (lf 8043564128240474112028) (lf 47832447049751) (lf 47832447049751)) (node (lf 96718788214909369626001440) (lf 141296774512654) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810593) (lf 115454224252954) (lf 1810593) (lf 1810593)) (lf 3375425)) (node (node (lf 1318945) (lf 9371783745845017919518) (lf 1318945) (lf 1318945)) (node (lf 12249052440094493458444) (lf 909835987185123398) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16175194321) (lf 1071965570347876402) (lf 16175194321) (lf 16175194321)) (lf 3506553))) (node (node (node (lf 4764917767) (lf 6198817661073102192664) (lf 4764917767) (lf 4764917767)) (node (lf 32439284441139) (lf 9298086850338686091310) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003799) (lf 6051171644292049518604) (lf 65426781003799) (lf 65426781003799)) (lf 68727732019261)) (node (node (lf 927837191354318991) (lf 7600896311467144855576) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124085) (lf 9372081028500401651824) (lf 4094124085) (lf 4094124085)) (node (lf 6241820749) (lf 78072573739022) (lf 6241820749) (lf 6241820749)) (lf 3227927)) (node (node (lf 963857191877664914) (lf 8043708243428550230044) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9445588753034933305504) (lf 1157559254720086038) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16644964552) (lf 1098993765584617498) (lf 16644964552) (lf 16644964552)) (lf 3293515)) (node (node (lf 12080971941) (lf 8043744273325080887326) (lf 12080971941) (lf 12080971941)) (node (lf 114912858267791) (lf 1098993768604794962) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852433461) (lf 135247849947186) (lf 7852433461) (lf 7852433461)) (lf 3441023))) (node (node (node (lf 1138699) (lf 6346436649659320827928) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 9371864823832450269238) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 7305649320498383061004) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 115457138711704186634747966)) (node (node (lf 7674638256168252833928) (lf 9298086838244058185752) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091061) (lf 141296371859464) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 738672809508896790) (lf 6376087639) (lf 6376087639)) (lf 3490077)) (node (node (lf 85231410240267290920763402) (lf 9150341752166807830558) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14362984647) (lf 141303619682330) (lf 14362984647) (lf 14362984647)) (node (lf 8389500973) (lf 1098968476816916516) (lf 8389500973) (lf 8389500973)) (lf 3359067)) (node (node (lf 3959808045) (lf 7600878305864728363048) (lf 3959808045) (lf 3959808045)) (node (lf 7583965257) (lf 1126035157578367094) (lf 7583965257) (lf 7583965257)) (node (lf 66528440148023) (lf 945866979670638666) (lf 66528440148023) (lf 66528440148023)) (lf 7526974222785304559632))) (node (node (node (lf 42334217707533) (lf 7379472332187444281368) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639543) (lf 9298122885732774887482) (lf 8120639543) (lf 8120639543)) (node (lf 16711885001) (lf 7748524300655548481548) (lf 16711885001) (lf 16711885001)) (lf 2105599)) (node (node (lf 14295670931) (lf 7526983236581629083676) (lf 14295670931) (lf 14295670931)) (node (lf 12819325087) (lf 945844441829752844) (lf 12819325087) (lf 12819325087)) (node (lf 14966972575) (lf 8781596017478249103382) (lf 14966972575) (lf 14966972575)) (lf 3506477)) (node (node (lf 17044242358287) (lf 9371729702649489375262) (lf 17044242358287) (lf 17044242358287)) (node (lf 120410416455883) (lf 1157555957124677668) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203907735727) (lf 945846088949710884) (lf 140203907735727) (lf 140203907735727)) (lf 3342703)) (node (node (lf 103365905588388) (lf 7896161319033439420456) (lf 103365905588388) (lf 103365905588388)) (node (lf 1522266157712302098) (lf 945830694041632776) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 66528440393817) (lf 1126034055449444460) (lf 66528440393817) (lf 66528440393817)) (lf 9371657637358869921808)))) (node (node (node (node (lf 1161938600137375748) (lf 9371927853336512643088) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7583703085) (lf 7600896323561772761134) (lf 7583703085) (lf 7583703085)) (node (lf 1777877) (lf 7453376393276635529224) (lf 1777877) (lf 1777877)) (lf 139105067163835)) (node (node (lf 43433863667727) (lf 9150395792063801491480) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959840795) (lf 9298239990318203011150) (lf 3959840795) (lf 3959840795)) (node (lf 138003676356811) (lf 78072573542414) (lf 138003676356811) (lf 138003676356811)) (lf 3383707)) (node (node (lf 84023517546404981246148614) (lf 8043600157037493141532) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564833) (lf 1107974028549603342) (lf 1564833) (lf 1564833)) (node (lf 2105553) (lf 137447141163034) (lf 2105553) (lf 2105553)) (lf 3506497)) (node (node (lf 270353) (lf 7896107270340352737310) (lf 270353) (lf 270353)) (node (lf 14832738445) (lf 1071965573770756166) (lf 14832738445) (lf 14832738445)) (node (lf 16443662547) (lf 945866977925742642) (lf 16443662547) (lf 16443662547)) (lf 3244411))) (node (node (node (lf 40133315338245) (lf 6715326495137909162008) (lf 40133315338245) (lf 40133315338245)) (node (lf 1482805) (lf 8043618184630142189620) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 7453160222693544607756) (lf 135804250415303) (lf 135804250415303)) (lf 114852675792889672121417788)) (node (node (lf 26939175854093) (lf 9297996766251510611992) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094074925) (lf 141303619682337) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 9002902898769591320590) (lf 6241755165) (lf 6241755165)) (lf 3473689)) (node (node (lf 1253401) (lf 9298140883638609985564) (lf 1253401) (lf 1253401)) (node (lf 1736904) (lf 141298250317850) (lf 1736904) (lf 1736904)) (node (lf 136355549610152) (lf 134148204101658) (lf 136355549610152) (lf 136355549610152)) (lf 3490125)) (node (node (lf 1425576) (lf 9371927861033094037534) (lf 1425576) (lf 1425576)) (node (lf 131405532717199) (lf 1157562557281550418) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028053) (lf 1126030756914511922) (lf 139104933028053) (lf 139104933028053)) (lf 5756068777307456864272))) (node (node (node (lf 122891) (lf 6862945483724127797272) (lf 122891) (lf 122891)) (node (lf 65424633258007) (lf 9372062982216054931510) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901719) (lf 8781388846397831544844) (lf 8120901719) (lf 8120901719)) (lf 140204578889967)) (node (node (lf 5570224147) (lf 9150548914451132366872) (lf 5570224147) (lf 5570224147)) (node (lf 1564735) (lf 725162012774154252) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 9224110709665224228886) (lf 8523604055) (lf 8523604055)) (lf 3522847)) (node (node (lf 1286173) (lf 7895981169550786134046) (lf 1286173) (lf 1286173)) (node (lf 1646791) (lf 141304022384666) (lf 1646791) (lf 1646791)) (node (lf 1957999) (lf 7748524313849688014884) (lf 1957999) (lf 1957999)) (lf 3375457)) (node (node (lf 1417261) (lf 9371765736944066543656) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 630578721870413832) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672215) (lf 1098989367538319434) (lf 140204444672215) (lf 140204444672215)) (lf 8043483056850111528976))) (node (node (node (lf 112709673787531) (lf 6715398552731947221016) (lf 112709673787531) (lf 112709673787531)) (node (lf 8120639529) (lf 9298140900131284402234) (lf 8120639529) (lf 8120639529)) (node (lf 51133398278219) (lf 9224263826554996965388) (lf 51133398278219) (lf 51133398278219)) (lf 3195139)) (node (node (lf 14295670941) (lf 8043492070646436053020) (lf 14295670941) (lf 14295670941)) (node (lf 17114325175) (lf 1107974028415385612) (lf 17114325175) (lf 17114325175)) (node (lf 761945) (lf 1125982378402873366) (lf 761945) (lf 761945)) (lf 3195187)) (node (node (lf 52231030431771) (lf 6863008537417445982238) (lf 52231030431771) (lf 52231030431771)) (node (lf 129207314800843) (lf 1125990077601628196) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411798191) (lf 9224317882944665042980) (lf 131407411798191) (lf 131407411798191)) (lf 3482023)) (node (node (lf 846773498580074636) (lf 9372080988917983051816) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1089990970954121427) (lf 1107960283042889736) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 13872528070710259286072) (lf 8043555114444149587984)))) (node (node (node (node (lf 2483101701) (lf 6198808653873847435288) (lf 2483101701) (lf 2483101701)) (node (lf 11879702697) (lf 9371783754641110941742) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 7748542312855034740744) (lf 1761367) (lf 1761367)) (lf 9372081034555501134042)) (node (node (lf 96216999387275) (lf 7600878297068635340824) (lf 96216999387275) (lf 96216999387275)) (node (lf 94905178124558541550665754) (lf 9298140915524447191126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967399051466) (lf 7748371179367729233934) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3293455)) (node (node (lf 118207768879251) (lf 7822257242551085383708) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548449) (lf 738678859641421846) (lf 1548449) (lf 1548449)) (node (lf 1982698) (lf 1098987168514752538) (lf 1982698) (lf 1982698)) (lf 3227975)) (node (node (lf 1319057) (lf 7896125284738862252062) (lf 1319057) (lf 1319057)) (node (lf 61028331806795) (lf 945866983227408458) (lf 61028331806795) (lf 61028331806795)) (node (lf 1126035163149394130) (lf 1107996566926999602) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3391869))) (node (node (node (lf 92919001391241) (lf 7600770210677578252312) (lf 92919001391241) (lf 92919001391241)) (node (lf 11363716799950966136882) (lf 9371864822732938641460) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804116164759) (lf 76969169600524) (lf 135804116164759) (lf 135804116164759)) (lf 1153060609606779068)) (node (node (lf 44533509398537) (lf 9150485864056349065240) (lf 44533509398537) (lf 44533509398537)) (node (lf 8389107757) (lf 725162012505718792) (lf 8389107757) (lf 8389107757)) (node (lf 16980353243) (lf 945838390623027222) (lf 16980353243) (lf 16980353243)) (lf 3244315)) (node (node (lf 10330573028833030774792) (lf 6346436652957855711262) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1468220762757857351) (lf 111061479538714) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 137454927306954) (lf 1108019656671526938) (lf 137454927306954) (lf 137454927306954)) (lf 3293523)) (node (node (lf 10920724719606218129416) (lf 9298275992726942973982) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8781650092566125297862) (lf 141303753916524) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135043461982863572) (lf 9224281872839343685702) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 7526956208386795044880))) (node (node (node (lf 614411) (lf 7822176175558769311768) (lf 614411) (lf 614411)) (node (lf 16577405111) (lf 8855355991966666555450) (lf 16577405111) (lf 16577405111)) (node (lf 8120901705) (lf 891789696731332620) (lf 8120901705) (lf 8120901705)) (lf 9445881521099733975230)) (node (node (lf 1237139) (lf 9372080980121890029592) (lf 1237139) (lf 1237139)) (node (lf 8523341883) (lf 141296639623180) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 1125982378402398230) (lf 8523603999) (lf 8523603999)) (lf 3162411)) (node (node (lf 10478164982626875817996) (lf 9371720695450234617886) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1712329) (lf 891802894830452772) (lf 1712329) (lf 1712329)) (node (lf 69826438094895) (lf 9076689887159191650340) (lf 69826438094895) (lf 69826438094895)) (lf 3490145)) (node (node (lf 7315234853) (lf 7527172394363048755240) (lf 7315234853) (lf 7315234853)) (node (lf 16174948557) (lf 639585921125171208) (lf 16174948557) (lf 16174948557)) (node (lf 135805995245751) (lf 1098993765584830546) (lf 135805995245751) (lf 135805995245751)) (lf 6420178585559972954128))) (node (node (node (lf 112711552868493) (lf 7600842268271616311320) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639129) (lf 9372026955618059157562) (lf 12416639129) (lf 12416639129)) (node (lf 52232909840411) (lf 9224281840953506480140) (lf 52232909840411) (lf 52232909840411)) (lf 3260675)) (node (node (lf 116560313417874) (lf 9371657643955939688476) (lf 116560313417874) (lf 116560313417874)) (node (lf 9371806279240076607646) (lf 1157515273717448718) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 106390194915959185433296928) (lf 909817289648668698) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326259)) (node (node (lf 86441664369572614550798358) (lf 7527109338470707314718) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 981897982156300426) (lf 141300800766002) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1080995317913600174) (lf 9003083054849314373668) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3252619)) (node (node (lf 7449468943) (lf 8855274919476792344620) (lf 7449468943) (lf 7449468943)) (node (lf 1089990970954113170) (lf 7453223270889304653832) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 9445854497302812229816) (lf 9371765723749927010320)))) (node (node (node (node (lf 1543577607) (lf 6862891440528599253016) (lf 1543577607) (lf 1543577607)) (node (lf 11879686289) (lf 7896107279136445759534) (lf 11879686289) (lf 11879686289)) (node (lf 65427317907539) (lf 8781596009781667708936) (lf 65427317907539) (lf 65427317907539)) (lf 9298289549712696230074)) (node (node (lf 113811198828687) (lf 9150404799263056248856) (lf 113811198828687) (lf 113811198828687)) (node (lf 137451705696443) (lf 9298239996915272777818) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869909) (lf 9076536752677232869390) (lf 6241869909) (lf 6241869909)) (lf 3457297)) (node (node (lf 100615985488019) (lf 9150422815860589019164) (lf 100615985488019) (lf 100615985488019)) (node (lf 2105529) (lf 909815645481811990) (lf 2105529) (lf 2105529)) (node (lf 16712081609) (lf 111057922768922) (lf 16712081609) (lf 16712081609)) (lf 3162443)) (node (node (lf 3557072901) (lf 9150512888952648220702) (lf 3557072901) (lf 3557072901)) (node (lf 61028197556239) (lf 1107996569813041226) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727597867061) (lf 1098993765584617522) (lf 68727597867061) (lf 68727597867061)) (lf 3506557))) (node (node (node (lf 109961364504713) (lf 8855148807692109463576) (lf 109961364504713) (lf 109961364504713)) (node (lf 12685058213) (lf 8043618185729653817398) (lf 12685058213) (lf 12685058213)) (node (lf 9076798002144061571270) (lf 76973061914636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69827243663455)) (node (node (lf 79724190736521) (lf 7822347312344609701912) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107357) (lf 88519813251080) (lf 12685107357) (lf 12685107357)) (node (lf 16980353229) (lf 1125982378402201622) (lf 16980353229) (lf 16980353229)) (lf 3375389)) (node (node (lf 50029859676187) (lf 7379454321087469649950) (lf 50029859676187) (lf 50029859676187)) (node (lf 1468220762757849094) (lf 10805411866) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 68727060930637) (lf 909817289648783396) (lf 68727060930637) (lf 68727060930637)) (lf 3473749)) (node (node (lf 1384613) (lf 7379508369780556333096) (lf 1384613) (lf 1384613)) (node (lf 5436465229) (lf 1157560360137310318) (lf 5436465229) (lf 5436465229)) (node (lf 1135043461982617780) (lf 1071965570348187718) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 5829873768000938803216))) (node (node (node (lf 1155085) (lf 9150341748868272947224) (lf 1155085) (lf 1155085)) (node (lf 1107989974287310998) (lf 9298086856935755857978) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564384969) (lf 1071933684510507020) (lf 14564384969) (lf 14564384969)) (lf 1056895)) (node (node (lf 12147957907) (lf 6641539521041959993372) (lf 12147957907) (lf 12147957907)) (node (lf 8523341871) (lf 88520081686540) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 9002920917566147346454) (lf 14967070879) (lf 14967070879)) (lf 3309867)) (node (node (lf 12684861581) (lf 8043564129339985739806) (lf 12684861581) (lf 12684861581)) (node (lf 50033081294923) (lf 1157540563961659428) (lf 50033081294923) (lf 50033081294923)) (node (lf 1648386740299874350) (lf 8781559996377811468324) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3244397)) (node (node (lf 90673421238059478307602444) (lf 8043681228427855724584) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728595) (lf 7748308125674411048968) (lf 1728595) (lf 1728595)) (node (lf 1117028513516011702) (lf 9224444009022999085138) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 8043492064049366286352))) (node (node (node (lf 918828891648401546) (lf 9150368770466037219352) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16711622837) (lf 9150539933640156676168) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694811) (lf 9224317869750525509644) (lf 67626072694811) (lf 67626072694811)) (lf 3326211)) (node (node (lf 17044108140551) (lf 8043555121041219354652) (lf 17044108140551) (lf 17044108140551)) (node (lf 499769) (lf 909815644944941070) (lf 499769) (lf 499769)) (node (lf 2105567) (lf 1098968476816801818) (lf 2105567) (lf 2105567)) (lf 3506487)) (node (node (lf 999887088878010510) (lf 8043618172535514284062) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1679437) (lf 134151224066098) (lf 1679437) (lf 1679437)) (node (lf 62129856946257) (lf 9224480012531250675748) (lf 62129856946257) (lf 62129856946257)) (lf 3408249)) (node (node (lf 12819226767) (lf 8855364991469339918380) (lf 12819226767) (lf 12819226767)) (node (lf 1531287651155091538) (lf 9002749773083725561864) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 68727731871803) (lf 9297996761853464100880))))) (node (node (node (node (node (lf 90119) (lf 9298086833846011674640) (lf 90119) (lf 90119)) (node (lf 3288719377) (lf 9372026947921477763116) (lf 3288719377) (lf 3288719377)) (node (lf 1745107) (lf 74774038855688) (lf 1745107) (lf 1745107)) (lf 140204713140467)) (node (node (lf 25840603766799) (lf 7600869289869380583448) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124083) (lf 9372026965513663807564) (lf 4094124083) (lf 4094124083)) (node (lf 138003542139091) (lf 9224443970540092112908) (lf 138003542139091) (lf 138003542139091)) (lf 3482023)) (node (node (lf 47832446984199) (lf 8043591149838238384156) (lf 47832446984199) (lf 47832446984199)) (node (lf 1564861) (lf 1157555955648282638) (lf 1564861) (lf 1564861)) (node (lf 1777873) (lf 7248166938) (lf 1777873) (lf 1777873)) (lf 3408193)) (node (node (lf 270367) (lf 7527172388865490616350) (lf 270367) (lf 270367)) (node (lf 12249124504285802504204) (lf 945864784204152902) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1153054011731607728) (lf 1098987168514752562) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3539321))) (node (node (node (lf 1122313) (lf 6346391613663047041048) (lf 1122313) (lf 1122313)) (node (lf 1378131176279400466) (lf 9372080992216517935150) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 65427317907479) (lf 639588116256112652) (lf 65427317907479) (lf 65427317907479)) (lf 68727329366109)) (node (node (lf 927837191354310794) (lf 7896044216647034552344) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094124077) (lf 9372081032898448162936) (lf 4094124077) (lf 4094124077)) (node (lf 8389369941) (lf 1071934784022134798) (lf 8389369941) (lf 8389369941)) (lf 3277079)) (node (node (lf 963870386017198226) (lf 8043744272225569259548) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 14295867593) (lf 1157560354231730198) (lf 14295867593) (lf 14295867593)) (node (lf 16644964520) (lf 1108000964973576218) (lf 16644964520) (lf 16644964520)) (lf 3342667)) (node (node (lf 12081004709) (lf 8855419026968287068190) (lf 12081004709) (lf 12081004709)) (node (lf 131405532717255) (lf 1157559258746617938) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104664576213) (lf 137447141638194) (lf 139104664576213) (lf 139104664576213)) (lf 3473791))) (node (node (node (lf 1006739467) (lf 6420223625954293252120) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796951) (lf 9371900852629469298742) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798001593970114710) (lf 7453223273088327909388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 115457138711704186634616894)) (node (node (lf 1204243) (lf 9371873814539030609944) (lf 1204243) (lf 1204243)) (node (lf 12684992669) (lf 1157559253780561928) (lf 12684992669) (lf 12684992669)) (node (lf 6376087631) (lf 8781388851895389683734) (lf 6376087631) (lf 6376087631)) (lf 3359007)) (node (node (lf 85232590831888008332066826) (lf 6862963501421172195358) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1646665) (lf 135250735710234) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 1107975676205875236) (lf 7315497005) (lf 7315497005)) (lf 3490139)) (node (node (lf 163830319906826) (lf 7822239234749645635624) (lf 163830319906826) (lf 163830319906826)) (node (lf 5436416017) (lf 5239505895649074839560) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 8781596046065551425610) (lf 69826975031351) (lf 69826975031351)) (lf 7600761199080276983824))) (node (node (node (lf 42334217805837) (lf 7600833261072361553944) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639449) (lf 9371909862027747311674) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 891789699281633292) (lf 14564270233) (lf 14564270233)) (lf 2105597)) (node (node (lf 12147990681) (lf 7600770212876601507868) (lf 12147990681) (lf 12147990681)) (node (lf 17114325179) (lf 1157540562351046668) (lf 17114325179) (lf 17114325179)) (node (lf 17114587295) (lf 9224317875248083648534) (lf 17114587295) (lf 17114587295)) (lf 3359023)) (node (node (lf 34636696870935) (lf 6862999530218191224862) (lf 34636696870935) (lf 34636696870935)) (node (lf 129206509478091) (lf 1098968476816801825) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507191861423) (lf 8781596025174830497828) (lf 132507191861423) (lf 132507191861423)) (lf 3375473)) (node (node (lf 96768634421388) (lf 8043744278822639026216) (lf 96768634421388) (lf 96768634421388)) (node (lf 1522266157846519826) (lf 74774038659080) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 66528440393785) (lf 1126035154961088620) (lf 66528440393785) (lf 66528440393785)) (lf 6862963493724590800912)))) (node (node (node (node (lf 1204363) (lf 9372026932528314974224) (lf 1204363) (lf 1204363)) (node (lf 3288670225) (lf 8043618181331607306286) (lf 3288670225) (lf 3288670225)) (node (lf 16443482325) (lf 7748524298456525225992) (lf 16443482325) (lf 16443482325)) (lf 139105067032763)) (node (node (lf 81604190059559036492267526) (lf 6863008534118911098904) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8254873651) (lf 9372081009808703979598) (lf 8254873651) (lf 8254873651)) (node (lf 138003407855819) (lf 738668407570071566) (lf 138003407855819) (lf 138003407855819)) (lf 3244301)) (node (node (lf 84023517546408279781031942) (lf 7379535384781250838556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2105535) (lf 1125988427059118094) (lf 2105535) (lf 2105535)) (node (lf 1712289) (lf 909835981346619418) (lf 1712289) (lf 1712289)) (lf 3522881)) (node (node (lf 1319071) (lf 8043681222930297585694) (lf 1319071) (lf 1319071)) (node (lf 990906280989769868) (lf 1157555959406379078) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846348531) (lf 111057922768946) (lf 16846348531) (lf 16846348531)) (lf 3277179))) (node (node (node (lf 40133852209157) (lf 6862900447727854010392) (lf 40133852209157) (lf 40133852209157)) (node (lf 64325255864371) (lf 9371783757939645825076) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804653068499) (lf 675616917167456268) (lf 135804653068499) (lf 135804653068499)) (lf 114852675792886373586534460)) (node (node (lf 44531361898509) (lf 9371783742546483036184) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094074909) (lf 137449759055994) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 738672804676976662) (lf 8389369885) (lf 8389369885)) (lf 3490073)) (node (node (lf 48929945346057) (lf 9371927859933582409756) (lf 48929945346057) (lf 48929945346057)) (node (lf 1736908) (lf 10804936730) (lf 1736908) (lf 1736908)) (node (lf 16846282987) (lf 135247849947162) (lf 16846282987) (lf 16846282987)) (lf 3195219)) (node (node (lf 1491112) (lf 9150666011339979096094) (lf 1491112) (lf 1491112)) (node (lf 131406606491847) (lf 141303216980076) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104933028021) (lf 1126035154961088562) (lf 139104933028021) (lf 139104933028021)) (lf 5829855753602429288464))) (node (node (node (lf 5033287691) (lf 7379454317788934766616) (lf 5033287691) (lf 5033287691)) (node (lf 65425170161687) (lf 9372080996614564446262) (lf 65425170161687) (lf 65425170161687)) (node (lf 5973401625) (lf 9002749775282748817420) (lf 5973401625) (lf 5973401625)) (lf 140204578889951)) (node (node (lf 3422773267) (lf 9371909843336049639448) (lf 3422773267) (lf 3422773267)) (node (lf 4228341815) (lf 1157507577001721868) (lf 4228341815) (lf 4228341815)) (node (lf 6376054815) (lf 891795194289471510) (lf 6376054815) (lf 6376054815)) (lf 3424553)) (node (node (lf 33537051025421) (lf 8043555122140730982430) (lf 33537051025421) (lf 33537051025421)) (node (lf 13490512009) (lf 90170758414372) (lf 13490512009) (lf 13490512009)) (node (lf 69826572574799) (lf 891802893421166628) (lf 69826572574799) (lf 69826572574799)) (lf 3408225)) (node (node (lf 3288703013) (lf 7379535391378320605224) (lf 3288703013) (lf 3288703013)) (node (lf 16174948559) (lf 639585915622244360) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672183) (lf 9224444004624952574026) (lf 140204444672183) (lf 140204444672183)) (lf 8855139796094808195088))) (node (node (node (lf 95118293049483) (lf 6862972505321892069400) (lf 95118293049483) (lf 95118293049483)) (node (lf 8120639513) (lf 9371927876426256826426) (lf 8120639513) (lf 8120639513)) (node (lf 67626206978075) (lf 7748542315054057996300) (lf 67626206978075) (lf 67626206978075)) (lf 3219847)) (node (node (lf 98966516727954) (lf 8855148809891132719132) (lf 98966516727954) (lf 98966516727954)) (node (lf 12819226783) (lf 725162012908371982) (lf 12819226783) (lf 12819226783)) (node (lf 1056861) (lf 9003083047152732979222) (lf 1056861) (lf 1056861)) (lf 3227955)) (node (node (lf 34636696838159) (lf 8043600158137004769310) (lf 34636696838159) (lf 34636696838159)) (node (lf 120410416439435) (lf 1157562554194542628) (lf 120410416439435) (lf 120410416439435)) (node (lf 140203773255855) (lf 1071946878650515492) (lf 140203773255855) (lf 140203773255855)) (lf 3506545)) (node (node (lf 1433647) (lf 9371765739143089799212) (lf 1433647) (lf 1433647)) (node (lf 981902380739747986) (lf 1125974681820807176) (lf 981902380739747986) (lf 981902380739747986)) (lf 13872528070710125068344) (lf 9297933711458680799248)))) (node (node (node (node (lf 2483134469) (lf 6420169582758764707864) (lf 2483134469) (lf 2483134469)) (node (lf 11879702673) (lf 7527172397661583638574) (lf 11879702673) (lf 11879702673)) (node (lf 65426915254355) (lf 909801898767892488) (lf 65426915254355) (lf 65426915254355)) (lf 9372081034555501134010)) (node (node (lf 113811198713999) (lf 7822239225953552613400) (lf 113811198713999) (lf 113811198713999)) (node (lf 12752224443) (lf 9371927891819419615318) (lf 12752224443) (lf 12752224443)) (node (lf 1126020867820241098) (lf 738668411462385678) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3375377)) (node (node (lf 100615985504407) (lf 7896044218846057807900) (lf 100615985504407) (lf 100615985504407)) (node (lf 2105533) (lf 88520752775190) (lf 2105533) (lf 2105533)) (node (lf 958573) (lf 1107994367903711258) (lf 958573) (lf 958573)) (lf 3260743)) (node (node (lf 1351717) (lf 8855355976573503766558) (lf 1351717) (lf 1351717)) (node (lf 44535523139599) (lf 1157540566511796298) (lf 44535523139599) (lf 44535523139599)) (node (lf 2007157) (lf 1126010965704917042) (lf 2007157) (lf 2007157)) (lf 3416479))) (node (node (node (lf 110511187435657) (lf 7822131139562495524888) (lf 110511187435657) (lf 110511187435657)) (node (lf 11363716799950966136868) (lf 9372026952319524274228) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804653068487) (lf 891789696731136012) (lf 135804653068487) (lf 135804653068487)) (lf 1153060609204125884)) (node (node (lf 82209907429036952849072140) (lf 9298059816646293913624) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107741) (lf 88519813054472) (lf 8389107741) (lf 8389107741)) (node (lf 14832853149) (lf 82470620053526) (lf 14832853149) (lf 14832853149)) (lf 3277083)) (node (node (lf 10268893321) (lf 6641584558137745408030) (lf 10268893321) (lf 10268893321)) (node (lf 12027664488512367419398) (lf 141300800765978) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 8389533805) (lf 1126034055449444378) (lf 8389533805) (lf 8389533805)) (lf 3342675)) (node (node (lf 11879653541) (lf 9372080983420424912926) (lf 11879653541) (lf 11879653541)) (node (lf 8191291231262545068174) (lf 137449758998636) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135043461982863540) (lf 945864780647383110) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 7600743184681767469072))) (node (node (node (lf 9597722763) (lf 7895963151853741735960) (lf 9597722763) (lf 9597722763)) (node (lf 12819292311) (lf 9298077849736501100602) (lf 12819292311) (lf 12819292311)) (node (lf 5973286937) (lf 909804095509250060) (lf 5973286937) (lf 5973286937)) (lf 9445881521099197104318)) (node (node (lf 1728659) (lf 6198817663272125448220) (lf 1728659) (lf 1728659)) (node (lf 4228309023) (lf 738678858970333196) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 7453376400973216923670) (lf 14967070935) (lf 14967070935)) (lf 3195179)) (node (node (lf 10478164998020239958042) (lf 6862972508620426952734) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1777865) (lf 1157533966891794468) (lf 1777865) (lf 1777865)) (node (lf 1648386740367253550) (lf 9224263839749136498724) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3514795)) (node (node (lf 7315365933) (lf 7600959370658021179432) (lf 7315365933) (lf 7315365933)) (node (lf 14027432081) (lf 675614712641273864) (lf 14027432081) (lf 14027432081)) (node (lf 140204310192311) (lf 1108000964973789266) (lf 140204310192311) (lf 140204310192311)) (lf 6862900443329807499280))) (node (node (node (lf 112711552966797) (lf 7822203197156533583896) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622839) (lf 9298276008120105762874) (lf 16711622839) (lf 16711622839)) (node (lf 67626341195803) (lf 945832894810177548) (lf 67626341195803) (lf 67626341195803)) (lf 3285391)) (node (node (lf 116560313417880) (lf 6862945485923151052828) (lf 116560313417880) (lf 116560313417880)) (node (lf 516157) (lf 88520215904270) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 945846087204503578) (lf 1827037) (lf 1827037)) (lf 3391797)) (node (node (lf 86441664369572614550798350) (lf 7600896314765679738910) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1053955576194228362) (lf 115459526115378) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1144046262788145326) (lf 9224443983734231646244) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3277175)) (node (node (lf 11142328850567662002190) (lf 9297996777246626889772) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1744981) (lf 7748371176069194350600) (lf 1744981) (lf 1744981)) (lf 2056315) (lf 7527109330774125920272)))) (node (node (node (node (lf 4764803079) (lf 7379400274593406222360) (lf 4764803079) (lf 4764803079)) (node (lf 16174686381) (lf 8043681231726390607918) (lf 16174686381) (lf 16174686381)) (node (lf 52232641470487) (lf 9224317867551502254088) (lf 52232641470487) (lf 52232641470487)) (lf 9372076526007534436538)) (node (node (lf 783713206245908618) (lf 9297978751853001097240) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16778756283) (lf 9372026973210245202010) (lf 16778756283) (lf 16778756283)) (node (lf 6241869901) (lf 9224110705267177717774) (lf 6241869901) (lf 6241869901)) (lf 3490065)) (node (node (lf 118209782145171) (lf 9297996768450533867548) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450145) (lf 88520753250326) (lf 1450145) (lf 1450145)) (node (lf 16712081577) (lf 1098989367538040858) (lf 16712081577) (lf 16712081577)) (lf 3195211)) (node (node (lf 99517413531813) (lf 9298086841542593069086) (lf 99517413531813) (lf 99517413531813)) (node (lf 61028197523471) (lf 141301337915474) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528305913909) (lf 1126015363751493682) (lf 66528305913909) (lf 66528305913909)) (lf 3539325))) (node (node (node (lf 109962438246537) (lf 9150296712871999160344) (lf 109962438246537) (lf 109962438246537)) (node (lf 16443220149) (lf 9297996782744185028662) (lf 16443220149) (lf 16443220149)) (node (lf 8191327264458147414166) (lf 1098955282677186572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 69827243663423)) (node (node (lf 7674566190327676371080) (lf 7896134288639582126104) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16980091067) (lf 891801246032773128) (lf 16980091067) (lf 16980091067)) (node (lf 14832738461) (lf 738672805616582678) (lf 14832738461) (lf 14832738461)) (lf 3391773)) (node (node (lf 50031738724379) (lf 7527028273677414498334) (lf 50031738724379) (lf 50031738724379)) (node (lf 118211393167559) (lf 17247862810) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930605) (lf 945846087204618276) (lf 68727060930605) (lf 68727060930605)) (lf 3359063)) (node (node (lf 1450153) (lf 7600869298665473605672) (lf 1450153) (lf 1450153)) (node (lf 5436465169) (lf 1157562559160598638) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 1098987168515063878) (lf 2023543) (lf 2023543)) (lf 6346382602065745772560))) (node (node (node (lf 15944059559941) (lf 9297915701458217795608) (lf 15944059559941) (lf 15944059559941)) (node (lf 1515577) (lf 9371873833230728282170) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 1107962482066341900) (lf 14564384921) (lf 14564384921)) (lf 1056893)) (node (node (lf 14295441555) (lf 6715326497336932417564) (lf 14295441555) (lf 14295441555)) (node (lf 8523341855) (lf 141296639819788) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 9076707893861119770646) (lf 14967038159) (lf 14967038159)) (lf 3326251)) (node (node (lf 14832345229) (lf 8855220868584682405918) (lf 14832345229) (lf 14832345229)) (node (lf 1486230763086635018) (lf 141298250907684) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 140203907735787) (lf 9002920925262728740900) (lf 140203907735787) (lf 140203907735787)) (lf 3211631)) (node (node (lf 97318390243469) (lf 9150485872852442087464) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033618231379) (lf 738665108095582216) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144050661371592886) (lf 9224471030620763357266) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 8855148803294062952464))) (node (node (node (lf 918828892453707914) (lf 9297942723055982067736) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416524441) (lf 9150548940839411433544) (lf 12416524441) (lf 12416524441)) (node (lf 67626072629275) (lf 1071933684510982156) (lf 67626072629275) (lf 67626072629275)) (lf 3350935)) (node (node (lf 30238650343447) (lf 9297933718055750565916) (lf 30238650343447) (lf 30238650343447)) (node (lf 499761) (lf 1157536164438687758) (lf 499761) (lf 499761)) (node (lf 1826977) (lf 1107975676205760538) (lf 1826977) (lf 1826977)) (lf 3522871)) (node (node (lf 999903581619609750) (lf 8855274911780210950174) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 59928820162635) (lf 141303619682354) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129856946225) (lf 909835981346619442) (lf 62129856946225) (lf 62129856946225)) (lf 3424633)) (node (node (lf 16040583343) (lf 9298086849239174463532) (lf 16040583343) (lf 16040583343)) (node (lf 1531287651155116117) (lf 9076536749378697986056) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 69827243499579) (lf 9371783738148436525072))))))
set_option maxRecDepth 524288 in
private def p25117 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39d607c8e749d1f05340b280f901063a44741882510623a4c7478e8d904e069c07b83270a423a32749ce8310620534744882b055e3a4c16488410cbe12bc0ad86c50d121e74315859d1d2b148c41f4e939d123a4c10d8325037a2b5a749c82b0cce19a4420883f01ee16742098aea9d23053407c85ab104a03bc747cadf057208f4748882e95bf077c56f8e8f064a06dc748c28d18853a3e1468adc95bf0a3456f4e8d906620f42a08c4a9d13086c160819f15b62b5c1924e8584360b0472fc19f03c516ae0a680f91cb6397c224846308ce11a422f8949131a262c4c882b3095219840ad86bf0d821a04341874f0e7610641fc41ab82ca03e40168029005602c40c680830026005401381ab0b563a12277c2af09dd3a16054814d001e01ec03c818d010613747448e83104a20c418583071d0e05347424e839cb63a0c06e8467055e25a25b6cb6d16de0c92745c1931cb614241924e89829a08e41548e83104a20c410d8e8505823a1e0cf81e49d0b0c9c07b4e839cb6037406f846708d225a44c5899104d212a42cf8e8182b608dc36087810df139c62c7851489bb020c0c784dd02f506ae0b280f9005200ac058818d0106004c00a81ab0b57097c18483111cfe0a5c5b982a91cee209413c8273105613bc41641ab835605340b280f9005a00a401580a90106009c7408e750b561376738813f09b93a060a680f91cfe39d42d5c825106203c407785ab1cf239ee19380809cf3067c16082429ceb396c2318e74835705340b280f9005200ac058818d0106004c00a81ab06120c4473f829716e639dc412827901dd39de154825f04f609fc13a8937127213be11282cf09de08ca0d5c1ab029a059407c802d005200ac0548083004e39ec040807900b239e41838e7701e203bc73ec413048539de0a680f91cb6118c73b80f49cf3053473f8e791cfe053472d846308ce03d4740813f03be0ae44b94e7b810639ec183830b03c939ee73f8e5f01de2094160821b03c9397e0c98e5b0a12118c23380f5127a3966160821b064908e673f81df057639620d5c14d005a00a401381ab04720534054807900b202040a6816501f2020c72f8e7d027e39ec26e8e791d0303ac72d845f07e213e428084670922263a26ec30d010605f417784f909ba139472d887b0116230273dce7b1cff063c0bd4e7d81f2397c11e81650106077c73880f91cf739ec72f4e7781f239da73dce771cf303c419388309cef03ac72d8e7588ce0cb2738c30d010605f417282ef09f2139472d8e6f914a022c43741df852e077c0bd8e59905e04e44b94b73927609fc41741e18d8a0c14344870c83bf063c0c9882e835706ac1ad81e1029a059401680290056020c01381df00e608e407c814d1cb204fc72f819f065e1044075840710b2209426e849083bf05340ef8239847203bc13f81a483bf02a40a6807b004e020c0158029005a03e40b281e11cb20aa40ef818d0026397c120819f16e60c3c6c98b750cbe12bc0ad86c50d121e7431685170c55364e25e863696eb217c09c89e096e72dcc0bd8325104a142472d4b73831e064c41241ab83be07840a6816501f200b4014802b0106009c72c8b7500b239bc7388e5f16e6067c0d582ef1ced2dd66c98b749ce339d472f8b73033e0bac73b4d93815205341c5807a96eb39bc0138083005600a401680f902ca05340f08e591cbe09041468d8f0a2e364a5b9c28d16ea2dcc1924e599cb239c4184831b047205ec077827f1275396614b8e590612397c0cf8e77927a04e44124e75847209d40774e7385c20a5a738ce5f033e213409c89ce9cdf08e4736c1b90349397e0778e5f01e939ae4ac8139105139a66bd85171ae538b61f38e2d0d45399e35b8e658ec21b6a731cd5f1cc3145c6ad467782961adc33b86db0395397e2318e5a9c1b0d7c70681c89cbb14bc28a41398326119c09c4e5b832604e272cc18f05ca05ea72bc7210e611e463a587909cab38bc1f3441f856e393220cc41f083213d2729c7130cde1c7c1af4e518f461c02325c65d09a2192a727c65d0c95393632f84af060a056c725c7071c931e5c35f4e478cc61604182876b0eda1c2a722c40707e5390e002800302961adc33b872306c51e3639887898eea1e3239fc7a30e7d1d6e3c4875a9c8338347084e3f8482069a277c6f70df21a0434187070d820c14277815a8d4f1d843534a8d8cd6199c3328a8f0aa22a32718c47d1c611c663a587189c7b0d8c70681ca8cff19fc36f467b8dba19e6006867b0cf138ee1b18e0d1bf1380e70183388d231e2c3484e3987ee0cba6f6cded067138de1f38e359c5e0cf2719c66b0cca15c2718c421067a37a4717c7131c5b1e2c39747218eea1c82715c38b065d38a62ce859b045238741f24e278e961cd2712c7610e65388e1a685249c4303540084dff8cce19946ff4e1f87ce08ac70ec7350e961bca6ffcdff0c2d386e3c586ec9c33146c5d84231846208a2700c6690cce380270bc7610de138561b08e13801a1c843ba86709c2301541b04e0f9c160d8a706c6dd1c171d2c3924e0980a60d8a703c3631c0b0cf4701cdf50e3d380620285b49bff0c3c18b82969be337c45dd4dfd83aa2d926fdc057002137e602881ca9bef1b740e54df58f161c4a6f9c7750db137c628b8bae9bdf15042a48a9c9bdb0d1c2924deb87320cf26f4c0d107cd) (q (ReplayFast.packedGroup 6 0xbd6076832f00ef064425f807702c1042601380150026063405980b1005600a40168165035607cc0bd883101f2077c4158eab1cd6022c41a830f060e204c0c888250152042441382ad0a4220f474f8adf02c212ec25f88370dca20ca084c1df060e05940148027002a004c0c680b3016200ac01681ab03e605ec40981911d5a20dc0848161093612dc25f84c1107620cc4208eaf0cbe168c75885fd0c561e643cd86830d0e1cec39583fd08f60e12084c165005205ec0138015031a02cc058802b005a06ac0f98ead106e20c407c81df1d5639ac0458835079a0c3c4098191000a000c000815f00ee20cc2528eaf1d620a14759884305ea197412281090d4619bc359814709923adc41c845d09be144275bc44b07be13d41fc8eb58e9e1e5c39c4eb3879a0c3c16682ed09c620b4288822508ca198441f4eb1859a00140018001105e051417082e70d6620b4421866f04c21974351830502161c3422584cd0eab1a243aa84f49d570b8c755882e9d5f12940ef82cd02f6009c00a8013031a02cc058802b005200b40b281ab03e603e4002800300020c04152882f028a0b8417382e30d6620b44218e6b0cde022c351810b089613342e384f50e9a1d3c34686810f421ca4323838508fe390a756c1df060e05940148027002a063405980b1005600b40d581f302f6204c0c884bb01c6058403780109d570b3417482f1105a210c754c65d04493a9e6aa84231ad51b8e15a872c83bf05940148027002a004c0c680b3016200ac01681ab03e605ec40986e305860644412808301c203b441b8e89104e07741928223107a077c37288330dc312fc37081608dcb12942a086e48dc301c400841df804e00a401680f90056209440982c3002a004c0768e89104e0a9c0ef41dd8cce19a43358841107e20f425382b50b36114429f83ff03ba1cec3c086e09d133a24752c077065d1b8e0b28029004e0054009818d016602c4015802d035607cc0bd882b1062209440986e305460b1c165815d104e21043968833064e20dc0d385a3189e148c2de4ad9889211742328461107220fc41b82690b3e129c11c472d89561524372c1dd070e1b943ab872c8dc70634058802902ca06ac0138015002602cc015802d03e605ec4158ad910260644418882501f202a4192821b04460854413883d1cd60ab4331808b106a3a7c56f8161093612ec25f84c1106e20cc42085a30a92077431786e30eda1e6a56fc19102be2b7a74fc663055a001400180010986138c26f884310720b742a88e9b02121a8c33786b3038a051274dc2610b8e3a5e1828e4f1d071c1473bc7a30f412b7e1e6882b0a22112422e846508c220e441f80f3106e09a400780d70b3e08e403e849d10760d942484ad9802a001400180010cb6199433386691086210441f82b10b3a09a411b86f70d021c1c18282d505b2051408486b313271e2c35149918cb6199433386691086210441f82dd131b0ac4134898b8b3a109a0bdc0f90106063c0bd82eb130f0bbc0d8496990e2022c45849498b86171c46648219ada11ec6b142fd81da0384119c01100e20cba112c2a504c2089418282fd0465205e440808b118d16ae436808b112913be435808b110d137640b808b104107ce07c80830326396c22484f90a021424231846708d2117c0be893d131a262c4c888e30cc2039c4b4859f04d207cc11c84a5094e261c4c982cb064a0584166807712920ab4213c237060a0bf637b87970e0d08e633083ff0e721a043a7877d09ea109c2f541f3843608544a48e6b055a08dc37b86810e0e07cc18241ab82ca03e4014802b016206340418013002a06ac2fb823904be0c241888e7f05fa209413c8273105620b4277829d16e50bf6188830904fe39dc14e893a847306ac0b280f9005a00a401580b1016606340418013002a009c26e85ab104a3a0c41885f70026005411c83071d362b7c56c8e970a4620dc41f82fd0b2e090a56fce9b061e0c1c2fb814d033e209c74f8e9701e108e60098015004e08e456f82b9047a20bc1488c42847305340098015004e001400180ef01ee035c1fb823918863124148847d07ca3a460a587310d6b1dd435a4239834e0a4c11c4e83804e00a407c84dd02ca00b400a8013031a02cc01581ab0b563a0c74842fd88a212a41ff87390e761a04341877d0d8217bc17e815a9d070c1c7414e97861e0c1c20884131d2e18cc15b88409d0717dc14f8e829d4709a47264e91804e00a426e814d1d463a4415c8e829d2317dc7484ea3805200b441880a91d4303bc07b8e9d801e3a66193807a9d230a74741c293105d16ae07c8e5b1d06119c2d583070bee0a7c14989728357059407c802d005200ac059818d0106004c0d5830906220c7473f8e8f104a20c413c882b055e3a62747c27f1d1b09d40d741ab835605340b280f9005a00a401580b1016606340098015004e13747478307061e3a44741882510623a744138e8d1d3f0acc07288370952056c36086c30d061a1c39d86e303ba3a7c12185230b2e20fc22883fe9d3f090419785211b2620f429f88409d3b3a140b280f91d0620c474dc82b055e0c3c1838e99829a03dc74bc411064e104c41984ad02b61b0c343872b070e18dc420853d1d27148441e4e91804e0054009818d016600ac014802d035603e426e8e8f060e059473a8825029a03bc07881bd1cf9) (ReplayFast.packedGroup 6 0xae61e680f90272205475082b9109a0aa40a986bd0d7e1a3434087a10e0e1d3c20c800f01ae01e403d821305820e341c5841f09220ee442c854d0ace15bc42d88610cc617fc324441981f204e440a8ea10572213415480f11d3239ec03984190826214432d8669168a12b4182885d0bd213d220cc059079a084c1608073083e0c942038851076e2ce455584ad067e106442b42b985720a5a351c713067518ce26c851085fb0bf426e45ab879a136414488af0a220d94230832e89df135c288441f89fa13fc192430b89b20f34187830d09660d9445642fd811602247354289896212cc197422f8e0205f4084802d005202c40c680a900260054319822f1062021c0b78871051203941964289801e0bf4442881f051203da164c2f105c60ba43514289855e054c35f86810e0e06a420884131122098420f8305116e196c1648636845f18cc144822f001e0424009801511720c2c18380a91d0e01e226ec835010e21d215dc70706090a2608480130512005445c42898e0203dc31980a91d3908be319800f021202a40098015045e0a2440b807918662b444514289965a16ac56a422f802a004c08480a90c66003c17e821b0e0203e401480b10166063406b80f708c21044193807b15a22b545698c3518760c9429182bb045e0f3428884c309b2138c26f86e104ba1764289858f06f2310461c828f08f222a2117c109002602a4319800f0e0203dc00a82fd04360c9c03d80d718760fdc0e6802901620014001822f03de071c36c86730e620f8c20a8423068a30da117c0a901ee0c9c03d8ad515a20c94151818d09ba13bc0a98e4b09ba0abc0c680a908260c9c03d8ad115aa2b4c61a8c3f064a08bc15d8305051239ba319c70102fa0424016802901620634009801510ca0b34183830f116220c4043887105e20b8c17486330d4522c638088b110ca04240098015116622e60de8c32916703c4054830b060e0c9c743808091631c04077488b820a2252432c70102fa04240168029016206340418013002a222c418881f010e05bc0b8808910e222c407788b310ca067c59688169167085415981530d7a1afc34686810f421c1c10181a90a9a15bc44888b90cba393c124830491171c040848013002a222c07748af879a22b64568510911702a4078888b15a22b5461988a3847a06dc192486d905a021c436488b9146222c59648a3902e39ea445c19f1cf5205e0cf8b2b1cb11d9e1f783f10b261252380c0271ce916ae0cf8078896b12d4045808912b112d64c4808714310bf603c81a718650bd632382e59d060c120bec18f01f2020c457817c848f1e8434687670b0105f6123888b05e60bbc17582e5060e0bd40c780290162063400a85ab102e39bc32e82b509de05f427b82fd02c105f60c780f9010605f2123c88b05e60bbc17582e5061e0b3417a818f021200b4014802b0162063400988a3109e2054430884d1096211c32e82a90116054c42986bd0d7e13941e6868d0d021c04383830504ca091c42e829508ca17fc2fd851110b212d442f48a391160bd40c7810901f200b401480b10106004c45188af89ca05f2451c2f305de0bac17282cd115d18ce40f88b91146224432e82a902a61af435f868d0d021c04383830504ca091c45a82950bee17fc2fd88b3116e16bc25a863291a710941268898915f06342d58969102e39bc26e865d0552054c35f86810e0e0c1413285231186022c43e46a38d4622e2456c34b076d22ae1db83bb111b14c42b9488b81f2020c73f481b8b1e176240cc65d0cc2234a372c28f04551b8615186e105921b9415a88a1113a206c44f82d51d451b9640e88ab111e22bc456826905b23932370c88b1032222444684a302a6113418046b38d161d62351c65d0cdf224444282b511450bd607c8083004e0bd41848e7e8c1f386c35144c18bda0ff6341877e870b0554180c4f50d7e1e5c3a742f5831e03e472d84f902f9093e53e8a3114821984112417b893a05ea0f0c1e102a506ae24d84b7097620ec41b817b898a3ada084c18d016602c4015802902ca06ac084808301f20c2473f817b104a0a0441f8001000a000c00a8279105609cc4168661056a0514359866f0d46042c2268813063a0c4412f824f02be165c2cf859d106e210425d8636856b0b3c112424f831a02cc058802b005205940d58109010603e41848e7f02f62094140883f04f220ac409831b0622097c002800300020ab415882a5104e21040a2807709821acc41981610cde01bc351810b089a077c41b859f094a08e20efc0e3002105ee188825f002a0014001800104f609fc13a828311ae24e449b894501d225042cf845102be0ab41528935028a01dc359893f0cde129435182390215057e33082370dee1a04383877d060a093c2f541098212077c18381650052009c00a8013031a02cc058802b005a06ac0f9817b10260644418882501da20dc17a8827070a20cc18082b502be2104260816086031b94749415f81520e140138015005200b40c680b3016200ac0b281ab03e605ec40981df060e042417a807d00b2057c07688371066129441380f9000a000c0008301054e0ad4417814510820b9c17186b3108639ac337808b0d4620d408584cd1d6e20ec26c860f09290e160b28029004e00540c680b3016200ac01681ab03e605ec40981df060e042407081910dc1))) (q (ReplayFast.packedGroup 6 0x63417e887910fa21dc330817b083221ea119c08902e205bc0c68083048e12d4076823287b311441ec42338a0608ca277c897020a232225ac2150586064407c832505e20b8c1748523103212d421388c7114a225446185c304ca03b445e84510ada230425b84d70a220f4c45d84a5098313d42608750896b0b0c0c88215064a0bc417182e90a46206425a83cd043603b42618899119a233c45388c9119611444a4856c8987041444b817b1135091e0b8808701f2063404182fd044a21e407688770896091c32d86670cd221fc43e83d98b36129c185c4f51d6a0ffa123c3cd043621ec0bd86610a4621f20eec2c3031a020c0ee824709f2140422e846508c220e441f88370cc205ec41d82cd81c206440b081f3057301640084247835220b41238835084e20e4291883f0b8a0c2c15c8838848f06a441682cd0cb61994334866b108620fc41e84d105b2170c2a782471c9d0b360d4882d042a0b0c0c88325059a0bc41718843105e13442618523107e170c076883708a20f642b6883b096e13ba2b6c65d093a17fc231c4f508c6191a261c2c30322085419282f11086197441c80ed106e05ec41d84b7046703841618191046605821ecc4d10cba0f4c1ec8833107a12942a784f51c9e118e73b874c83bb063404182fd03ba13e4280845d08ca118441c883f106e19840bd883b08330384008836f03e507761e682251072148c41f866101da20dc0bd883b04360c3c0ee8e89104d0c2e33285df16910ae641f8661079a086c41d817b01da20da10dc1910ad906ae0138015016602c40158029005a05f40aa81e10212063404181ab02de05c4044821b08321124284845d08ca118423184b5035208540c8830b1132233446482610cc2167c15a815f114e0a8c15c430b842a0644082889d112e198413484c30b3e05ec1928239113612941858892896b22fc0d4888a8833085407c84b508320f342918427035206442f48899119a198415a88a7057a0b8c19286650bbe233c2e18b488bd3041444e84c30bd2199445085df0b822d222f4c191064a0bc417188a1111e170417a889b0adb12dc31944c384d2198415182cb060a227c383859d0d021bdc11b4419842a06440d4889504c2130c29188c30cc20ad445282bd064a199c20c88c489870bc417188c71d52229225ac0f9110e109c231c889020a06a44414427879a137c19f843f088a0eec2c8856d0a29086e043819101f2063404182fd10d6086c22484f90a02142422e846508c221e443e88770cc209a42cf817b047221ec252887305c30d94457421b879a021c0b8816f031a020c291887d0cc209a41128879020a21b4170821b0cce21fc20cc2b11315086e0c8821b0a210b8625b84bb10f605ec43b421b889a09a433084d909c621ec44085c105ea21bc170821b10c60ab418284c10e110bd6134866105e908961e684df067e093c1db83bb0cca19ac44641ab804e005405980b1005600a4016817d02aa0784084818d105606ac0f782151d5606a44168e9502aa06440be80290162063400a8005000600043308269056a08944178093057a1a4c19286730cce1a94420810b05621674226815e844b09a43308191056a20bc15e83250cca199c3358843108220f416c85c30562153c172864a835703e40c680a905fa39ac41589910322148c41f82690356112427c850108ba118456c8839106e21042cf82cb02c208e456f8077894a01dc41941ab832220ac4c88523107e19841e6824f1072089420c81ab0a211066134866109861364271883b1086170416e841905c220bc17ac2a50bfe0bd2170c191057a0b84192441985ba09a4330821b0446209c41e82ad0aa23a5a127c3cd0322137c28884bb045f12fc1974225905606444c88523107e198441682b5105e09a41e68839089a089441b859f047205ec24d86331075089641f882d107217141e681910976144427185df01c60af425d819102c233fc008806f034d078607c818d1cb604e407380e901b6112427c850108d2117c0f0808702de08bc10a824f03521064112826104d2290a112c41908c608943308a7f020a290a127c2bd05c63a2a112c225049e0a94521859f084d118e51d810514a110665148105146508be0c684b5143628745058a210b3e09a4330823902f6129450f8a1706ca07ce3b3849083c305340f9415582fa04240168029005602c40c6801302aa097c0f0822f109e24f447c827b050605bc4de841913bd08be12f827904fe0a044428831103e118c45a41e182aa097c0be8109005200ac058818d002608bc7468825102a05bc25681e1055e212413881ae895b1984331885d0a3a216a184c31106120a5a231c16f08330abc33081e0870b022c0448828845f055413f8279021202a4009801501de03dc007832700f606e4619415582fa042407c802d005200ac059818d0026009c1178155109e24f447c8e5b02e21124231846913b2277c254866107090556117817d021203e4014802b016202cc0c680a90106004c00a802702722094043816f02e20224423815510a50ae61718324847b162c28a415581f204e440a882505722b4456a8c3315a606940d185ab047a084c42c8325186a128c17882e305d20554430884d10961af42ff824d0d1a1e8432342b981f204e415c83cd061a0c3c174884b020a215c22e84df067e14441db84111c55) (q (ReplayFast.packedGroup 6 0x11e40af42cd8cd2199c07480e70b790b2e2e28a98859319a43338665154e171454d42bd89ea17bc1fe8750856b150450442a38cd6199429e8549140d0386334866701c603842de428388260cba140c66b0cca2a1c3338a8b0a6e0cbc11986690cca2a243338a8b04fe28d42ce8413176109fe18e83171cf909d61ac832a84e719ac33481c30a4d097e34586a0849f062474042478cb61df42f742338cd219ac0de8526844b1afc3cb86a884371a1c3b541dd8cd619a4292821b065e14340ee80270cca19ac525821b148a0f043338a4f0a7a12ac3348a4d0cb60c8c190822500ba0e1c394872b0d021a1c3b4879b0b060bfc108862f0fea16740618a2b01ca37ea112c665043629140ee80270a1a0c8c19080c5044a1fd210dc21b04662ec419386650cd2199c28484fd0b6a16242c68bb5173e0d345c5843d08422922119c6650cd229343338a4f0b360c9c523422f81ca004210dc6650cce293c10d8669149a196c1938a470b36114425385ef0efa1a0439c83fe844b19943358a4b0cce293c29e8321062e2ba403281e913dd0776112821b045e077210dc6650cd6292c3338a4f0a7a291429f89ef0cd229342848321063a0c5c136826f04d208cc4e688a11456067c72d81ed01aa01cc00841dd8cca19a45268a4708a2199c527859b0cd6292c112853d148a14fc4f7865b06420c5c2f7877f0d061a6c1ac81dd158e1fd410885bd043606840f6421b80ba01d43fa818d043508e622885ee846709b413789cd00722282117c6650cd6292c3338a4f064e291429e822586b22b1210dc3c9017507ce23f8b9683c308441e4858283bf1e5c3ca41dd8a1a0c8c1908075018906e62c68e0083571a2c35841a1833e149a0becbc3051e2dfa0bdcae903a62d7a0b8c0d502fd05be027835e82bf0a3c0aac0d31c3d04e61f38109801a1ccc3b0867481db11e41f240a98cd2199c12085b680fb2e2c1cd8b0480ef0c040ad402d89fa1994455402b861e13f40c04029805a00a401580b1016606340418015021205f40aa819100fa097c18e80ed00ee2094427816f02e2022442984ad01522154117844909f2140422e846510ae2174082817b1096216413888490b3e08e425282e110a102a61e6831d032212ec23085110436138c26f885910c2215c082884b04ee09c442e88490b820bd442683111ce501de076818d010609e4139828100ee02a40b78171011204e445a8661061219ba09cc28104e609e418e825f01f206840d581b903ba13bc44c8889119a11442cf815f055a21a418c83110271077622e842683730a04139827906320c4412f8887112a230c45e84510b3e057c156813910cd06ae0c88415020a13bc44a8883113a11442cf82390cc2126c25284c31126136417041a1850209cc13c80f908c206840d58427113222244668661056a0c2445341ab850209cc13c8887112a230c33082b5061222920d0c46109760a041398279063a06440828895110622741e6821b0a22226c27188a10b820bd4184888e81530a041398279031a20ac41680a9107d04e60dc8ea503c501de13980ed01060e1443684dd00ee021c082887110f21174112407781da0e1426e827310da0a0413c831d0622097c0c68831105620fc3308139106e11442cf815f055a209c0d0845d107201dc11c41a1879a093c10d883902f620ea09cc38509ba0f34139886d05020c740c884bb08c2144412784e31072210c2ef85c7097609e4188819102c233fc0d3806f03bd03b60c6827b04fe09d414180ed02e2022409c89bd1386277c33082b50612273a09cc28304ea09fc13d831d04be119c0748139079a086c0d081e1138227a44f289e70cc211442cf849d0615068608289c91376271c4e5849d08a2167c11c413993c626fc4e28661056a0c244e840ed850609d413f827b126e24e44a280a98cc20ad41848b7280fb05540be810901f200b4014802b016202cc0c680a90106004c00a8027035604e4412884f010e05bc0b88089108e214c0d0807d0cb6199c3348b7510ba03b41ec885480fb0b0c0c884ad01da215411784f90a02117442b810502f6212c42c82e901c20c94109819103e605841b7836500f9068607c88490342196c333866916ea263442e41a19092213c1e68191095a068442a822f089213e422e846510ae2174082817b04d2167c425885904720ba425384a510be0774428422f90aa0f3410d81e110b205ec42b41a1909e11840d041e1879a064426f822f0a21068642783cd032203e425d851109be215c082884b05d2078419282130342101c67b8423069a33ca0f0c84f05460b1c165884516ea1cb419388508273064407c818d0106396c09c80e701d2112427c85070a1211a422f893d137a27644ef89db010e02242cf866104d204140bd89b913ae08e44e189dd094e129417489e113aa07761658365064a07ec1dc41ab82aa05f40168029005602c4059818d002a009c0f081ab1062021c0b7887103ba03b419641dd842a064444282c903ba0c9432d86670cd222dc4c688b483bb0af416588b70cbe06a433741ab804e005400980b3016200ac014802d02fa05540f08191021203e40c681ab058607740b781710466112427c85010a1211742328461048e085419282f105c60ba427782fd1132233c45389490ada0b3446542fd85e20ba440c82c3059a130a123c08701f2) (ReplayFast.packedGroup 6 0x5fc4d98317027629d40728a91023217dc14e40e58cca19ac18784fd006a03e4191817f136604ec53a80e1016623440b2811301ca016c1b4828316150396072801081671994335830f09fa00d407c832302fe26cc284810101fe2a640ee83e901661102072c6650cd60c3c27e803501f20c8c0bf89b3027629d43338aa5056e12bc3348aa30cb6142418b829b0bee123c08c8a9101ca037c51b88d10b3a09a422c81010c562a643ca844102371a042df877d0bd5046633386650cd62a9415b84af0cd22a8c32d859b08a218ac3cc81178d061cec1ff40e9862e0c840f18281054605ea070c317061e14cc14e40b38baa1452056c2b7095e196c28184fd0b2e06e40c14035806a1a0435f80ad01661994335802b062e0c8411981ed03b2281a059c6650cd600ac18b8321046607b40bd8a0681630e3c1518280815f16741348236815b19943358667154a0adc035c4af006f06240ad40358cca19ac0c4866915461aa401a88d108b209bc09840358cca19ac0358a370efa19a45518667063a0c3c01a811301d62c945488451006e09940ee825d0b1216d201bc31d02262c9418786650cd219ac551865b0bd616fc12e81dd03720b2a01ac02b0cca19a4335850d06460c84056880f018a00d401b852c815b1994334866b154602b454c844d0e9e1b243338aa5095e0624015865b01620be413281dd022e04dc4d984cf09ea05e405980af156502c63be86650cd619a455180ad1532113405887070cce2a9415b81890cb60c5c1878305022617ac2e281dd022e26cc16980e881630c0c33286690cd62a8c32d81130bdd02b6332866b00d628dc3be86691546196c08d81dd04ca044c0758239152101ae38386c90d52199c332866b154a0adc0c4802b0cd22a8c32d850d06460c842ce826900d6234407084e9089a114422a8a9915222a040b98119023626cc0ee82d7060a05e404180c1101e02b4058417388262c92056c66b0cca142418e82fb041e02b44f58179007226cc08c8e5a8163199433586691546038422a8a81089a2a6427486a900d6234413487070d92199c55282b7031200ac32d8acf0232046c4d981dd05ae0c140bc820f016227ac01c8ab281c319943358669154609a43338aa50b3a091a035c26903121164098402b8cce19943358aa50cd22a8c02e806b11a2062c22c826f0056106401586670cca19ac5528669154609fc51b859d02e6004406a80e1164900ae33386650cd62a943348aa304fe28dc2ce802b136601ac468826f08b2017432d831d061e03e407f81dd04ba16fc2f5877d0d021afc158823512610ac60c584af06dd08d633286690cd62a8c03588d104de116432d8667154a09fc51b859d01f200ac4d980ff03ba0c74187825d0b7e17ac3be86810f2a1bdc1588317046a05cc00880e101c62d1454884a70c5617dc148820882e7199c332866b154a19a4551827f146e16740378071140e0a041418172884f1db4368427f863a09fc18b8233048509fe12084270cca19ac01589b300d623443348667063a0c3c13f81b90b6a162412e81dd01fe0b2a213c28300d603540088071082603c2165c6650cd219ac551850909fa2c9c22082ca82e31e04355402b805605c40084419926212bc1b7822502610b36384830480570c8c02b802a82e313f4191830f02e1082614d8a74822b0d341a0402d8cd61994286802d0aed04460c581350176037635587810d3501ae02e806b022203e433586650cce2a943348aa30646004402b805901ba00ac49889b3031212bc1b786c10d061cec0898209059a077408d8a99082611341ff8a908227199c332866b154a19a4551859b0b3a2a440758a36822303e433586650cce2a943348aa30cb6031c08880db022a044c06c89b312622a640ee85df089a171413282d716922eac5c0813d027638a42f5878704a61a2c37f42098cce19943358aa5056e12bc0c4865b0a0613f416b820902b21af4362868d0d121b1c3ce81750c56132c2fb8495153d0826332866b062e0c3c10443c38f461bea166c6650cd60c8c01589b3062e0c3c5a28209827603a614b8a7480d70c8418e8317061e01ac74540dd8cce19943358aa50cd203a4551406b80ba01ac00883230cce19943358aa50cd22a8c32d850309fa0c3c06b80df01ba036c0bf8a91146e16f449889b3094e166c1588aad06de2d14362813d0d122a7c3ce8183892617dc315406b8646199c332866b154a19a455184fd061e015c0c189b300d624c4074c0e9059a01c40378a910502281c2cd81738a922ec2035c18700ba199c332866b154a19a4551865b062e12bc15b836f0d7e1a04383806b140e05cc4f5826d04120c1416b82d303ba39cc53a41738cca19a43358aa3007200d4540880f041605ca035c6670cca19ac55284af030e01741b786bf0d021a640138321062e01ac039880f05020f0c05d820f13d606ec0f241738cd619943338aa5095e0f1c32d845503121d3c27a84cf15321c1c34c82b70a120c7405d80b7004e00cc0b988d1060a396c132811b03b90c060c4813d09960c040ac43d98eae1aba1e0c05b00210e163358665040215ca1b7c2b702b50d9617f874c86331aac3c0875086231a1c34e43098d161d2217fc7a30d8d0bf628484fd01ae035421f42f58b961bb4171c78b0ee50ad61f18e1d044d0a8e33586670cca0a8c15a8aa485c3)))) (q (q (ReplayFast.packedGroup 6 0xdf471c4695817a0282003c42108f21a5400380090d330d8c34bce5707cd1a5621084790d2a002c71b4695884211e470346938f161c4c6f6468d8b1a1452345c7a30dcd1a260d485268d0f0e2c0f6468381a60f8a340cb650a322eba33ac0231c0d19ce30287910e4919c633a800c8cdf37d4376465b88fa0f92325c47d07cd18ce3a586948c5f10a419e461788fa37a2309c671001917a63b087768bab1d843c7459f8b3e2ef22e2ca230a7e28922dec33d0b4f37d436b459f971e10845d141f38b3e07cc59d459f88fa11e459b45818a0613f424a456d88fa29ba2a0c66b0cce00ac54e85fb14d10fee333866507f60fe453385f914c914b6709836289df00b426ec5370055136602984c388fe0d8a1fdc6670cca0fec53144b58a2e2e9a259c1d3039112b602a8e3a8957108c0128454894f170c0aa449b8c0a1e341f34469861219ac3328a5b0aa2297a233c6df0c0a1c0c3c9446581b2004222ac33d089b0034389878b0cd911263c586a2883317ec2fc8e3c88131e2c3af43fb952a17ec54b43f98bfe17f401643d3975e0e645c543bb80aa38321b4c5f913ed0d961c181d906310c8e4f985fb14090c6672081c8861315542a9802a85970224045895c859319ac33289a1133615444ad42b1950a2a0c29f89fa854706241358134850300cc1058061022109fe2d3851484fb15641af8e0b0ec509b61e984b30a2108de331858083c7199c13e85af0be9077615b862c82e713dc27d838e82a7061c1de808d025b13d41b2817881d30624154813f02ad039e0ba848106121b3206dc58d01ae10241f940af84de116427a8319026100b6281802d01b60c5c191805702c21434190805b01ce0314286850306420c5c0f4838f015d039e1ac838f0655036e00881830cce199419184fd062e0c3c06a80d705fa05fc4db8173046e163c14d811314f500b606d834d0059039613681b481b719ac3348524805b19ac33480db005a149206dc321061e1994333850d064609cc061881109fa0eec101827e805b19ac33286670a1a0c8419182730186204411986690a4e036c01583c904220634553865b0a1213f418b854d005a16040d481e30ed6293c504876d04ca03a43c186ad0e7a0c9c54984510bda17bc2df82c90b3e111421e8a3901f20f7409883f911aa12a4073893281b7199c332832309fa0c3c06d8181136d036e06d850d06420c8c13980c301c6199c33280db12660174015850d06420c8c13980c310220f24108866b0a0613f41db8a8f0112054c57f813d02762a8453d849515f60e643098571160d038e1c5805900f5036e3338665064613f41878181136e039400880db01c62352072c6650cce1434190832304e6030c408802b09fa01640378071076e28245458a8f0a820392071c6650cce1434190832304e6030c408805d005608441e48669154e11641378111006227b4096830f09fa06044db80e305fa035c71581dd0bbe06a41db827f8cce1994547802b144e154c3338665151e19ac513857701162c1a123c7570d3d08e610883c9016d08de33486650bb108d6209822586b20cb2104c413065907760b1817301aa04920a9c18d0112134c05b86970d3a1e8c3b686c70d8605dc17b8152830719ac3348e2282e7199c3328669154e142427e831d061e110412e8a9b03ba17140828b2682b70d3c195411b8eae1b1208cc5890a2903ae075892f1242050c47a40eb81d6261409e8a6e8227044c149828d1705045e34586cc82272d341478b30815f0a0415180ae81d704fc09d89ac81630a4c0e440af8cca0c8418b8ae903d202b605687d300ce1fc2056c06300ca240201ac34f007900ae18b802b0a060c8c332866b006a058449840358056199c332866b154a19a4551850d06460c8418e8317061e00d407c80af018a3a2c40788d1015a0a040318ab3006227ac1418aeb0b3a28dc05882a315d102c619083171cbd02b6286802b015a140c1c740af8cca19ac0138117152202bc4688667154a12bc15b81190cd22a8c22c811a815f046405686670cca19ac55282b7095e062401586691546196c286850306420c5c08980eb146e055c36086c50d061a2437c879d015e18bc0cb81ed01610466056803501f219ac332850309fa0c8c187817f136604f454f84070921045e056803501f2199c332866b154a0adc25786691546196c28184fd06460c3c2cd8451022e05fc4d9813d153e125424885f707ba18ac3cc86830231045e33286690cd62a8c2288667154a166c15b84af0312055c08b86c0823706241378135044a055a072c0891609038618b830f053102ce0c484830e8a1a3435e8156815b0d6c3358665015a2a7c332866b061e13f401a80f9064605fc4d984cb027a199c55282b7095e062418b81570d7a1a343a284830bee17f410440ad8cce19943358aa5056e12bc0c480e5016623440898157168a1b14344879d015902ce07286650cd60c3c27e803501f20c8c0bf89b30cce2a943348aa30a12140c08080ff1532077405980e115220fa424984410a66175430b40e184de116415b84af0312196c18e830f0b36055c35f811b04b902ce01a86650cd60c3c27e80f9064605fc4d980ff020203ec3348aa308b203942358667154a0adc2578189050a03840598a910b36055c3608b310d06387c08cc73b07f50396332866b061e13f401a80f90646) (q (ReplayFast.packedGroup 6 0x14643af8d668f3306b429085748ebf14bc000875e8e530d3439483408df70e6c37d47979be607223cac1c90f271a7c114478f86fa0cba3c5c40516ca2d8c2c9860b0b6a17cc243835504111df606787048df71bec19c432987e60ca4235837d1c21122e19783f306ae122c1364761880a0cb23afc23d0a2e35a23aec3470655121e243848b0a211d6606b83f28e530e443af46f7880a0cba20ec59307e9105e116822682a7006c648400182a6105c38780010a32015420e839906be1c7c6fa8deb0a76007c0f781ad03862f7a20ec153082e146400086f70e1e33ca20bc1530a32000437b8055084233cc23d80d11c221c8c3938e170cfe1ca40e581ef036209141158d3a82a7054c1be82750a32000437b8055082e1b743bc8547038e07bc0d882450b961554388841c8e67034c678441d99e62f7c00f874719e1105e38c8e270dd60cbc1fb83e3001237ac67941538a32000437b8421082e109420e8b5519e6054c69d46f78a9a01541a68753068210541c886f706be1c7c171853b03de06b40d881bf048a1ad62e485e30a4a0f3c2c346a586c617a672b83e480031e3c28c80010e1e33ec3c780010e1e146428b852f047a33f2000c5470001054e23d80d300aa0df41c0832f07ee0f9439887370d6a37cc39086e102a60d8a238c51719350006352878f0a32015400084710e1e145c3ae874d0bd233ea395c33b0d9b0d1c19645e98a5e08f46a28c9b01a608040d681b1038609145fe801f0e5619b2238c0010d4a1e3c28c805506fa09d428b875d0d9a1cbc6fa85e90a5e11c2366c37d04ea17a42978bfb0e66007c3ac84548bd30df413a823d17fa351400f876088e31bdc5fd834708a3007c19d40018d4a1e3c28c805500021df41be870f08a21cbc3988df505c637cc39086cd038e07241b081ef050a11ac0d8824519e617242e5833b0bc618e41a385250c3215ec310854a88a31c3c002800100aa17dc1f183e707ee11c4236832d068e33cc19d87150e2e37cc39085e9038e07241af81ef05a20e441c981ad0362148412285c90b96198422886390c9215dc3d48b610ea91df6000877d06561cbc1a38df506761e2a3aecd511aa61c76297823c8d4b1e3c28c80550bee0d340c1875306820e4426f879106be0eec38f871d0e4e0a14171875b0cfe071c0f782d1036209140d68517037e17242e585e30cc218e4292857b079e161c2a5852f07661884155823d0eba18645b38d4503e211ac3524791869a1bda3c7c519082a10843a9878b9aa214bc11e85171aa507ee0fd8781837e06b2388c47b0e2118ce31986dc8eff04241f1477d800a38e41f1453b80aa0d7c13e87270a761dde33f81c68d1f0d34347461b86920d0230cc61b0a2618623bac34d04111dce0fa81c68edb0df414143a5874a1d5a19ac39906691c3600a870c8ed71b2c18247678722058c053472b9bea0b8c395833c8ec30df43a3475f8dee0d7a3aecaf30ead1d661ae83e68eaf0cb4195845b097214423a9c34d06851d461f1874f868e092e1fb832c82a70a34115814b0396092c0a9474d80460e6c702835e8e970ba4192474786560cbc1a383f7067638bc3414745803619e23a0c6790de6089a11dc23b1cd91cee3be81df0c5506de0fd81b703591ce61c6832e8e6b009419d473381a6350a396c421084a3302395c3910b9618e42bc4729851a34ea392c24503611c4e20a839106891c461b18e570dd51c3e23d86eb1cae3842386c01d0cf11c2e10081ac8e13015423d86eb051a1cc40aa8df30e0f09140e581ef03611a3e1c8834080d3006c05580130c261a3c03446f581a6015437a4705851a1ac2381c28d0452072411681cd034d1c0609b80f08dff1d543d446fb86be1be61a386f786fa0caa224c4490cd90b6601182d88deb11ec14683630de308ac37087268dd711ec6f442d987360cf2140c2d91d35039e0c380e680ef062403b418b878e0a02057c18b015d093e157824e8603128c180462f804a18ba151c4530545077632f81dc86df06241b745ef8cc217ba2f6c6610bd905660c4815882af06240ab46478cba191a324c65d0c91190e32e86428c8b197432245eb8cc217aa05dc18d017502de0c680b68b07198c2c14135831604d2098c18b026104ce0c581328c57197c315462d8cbe18b2374c7110dd51b9e3ab87468d971d5c365400d8e060032370c7030de91aee38186ba8d731d2c35c40198eda006236fc76d0e551b663b686e88da31e043a046cf8f461d1235bc7610d6d1b363ba875c8d1f1dd434744f58eb213d2364c75309e91b1e3a884f48d8b1d3c27a46858e9a13d2182c70d060919f6385830480331a1400c400d8cfa0032336c66d001905d60c3817482ef061c0bb40b9831a02e20bcc18702f108e60c6823881d3128c07441e18cc60782360c6671b2509e613c8e788d7f0c2454640c5832a031205fc195017d030e0ca80c2818306540604161832205820bfc18f02fd161e33585868c6f199c31b46598cca19622fac6690be906060c781808caf199432b46558cca1952329c6650ca5194633286508c6b199c31a46b38f021b3a358c22b0d3e0722357c30509ea1acc38746ab8a323712354c70506091a9606983e70e5e1ccc39a878b0ec21d2c3b987230de6172c2e48363044e1344324826905c91a8e18287110e1d1a8611581cb0d3f3994378469d87ca) (ReplayFast.packedGroup 6 0xc5c1878233070a14bc0898bb90a322db2089c50d09fa01f41da83b7070a14bc0708581062e0c8411981e5023e199c332811313e60da44fc411f80fa0504119850d09fa0ed41db83850a5e08040d8884b01c2047c28986690cca0c74187825d05fa176208fc5810cd2199406c811f04b607cc42b83fb10be29bc2e08a6a8283143427e807d076e08cc6fd817a80fb19ac3328233028215dc719852f03de0804434807d109606040ea8b8b160a0e6c4318b3e830321a40c08863165901f618b832103ca21a403e866b0cce19943bb89fd140227fc29e841880fb21a40c0851900f906065ab839b15e90506119886902820f4c0c0851910c106060a0886910a60f4a0a0c2330d0221a433586690a4a0d1c139823300aa0c5c19081e509fa0c3c35f8b5f158a2e2c00a801f06721c5438d8df30e4200341b180c7061205ec6fd8181167e080c0a082c88d7f08cc35f8715105621b628c8b56905708cc139866b0cd214941a38339003e146455d46bf80aa0c5c19081e50cce19946f9872110560d8c1c1837f08d61afc14283f90c32212c184c309038d1afe0e581c9040a1afc0ea86e290d708cc0f2486984662d6428c8b9890cf29b409d892c90cb035c722486388fe0a4c25642b18cd6199c158441988322ee2430cb5907322d5a048c04d0121217e5da81d516d521766fa833890b718ec24d46338c66024a081c97b12da040c41748598bf2261242bc84b05262cfc0ea8b2c80d311a4034485580b20e2c1bb484f868e213a429c2330a322d92428c6290d5d213e1cd80231c0605ba2cfc4fd0a1210f42cf83fb177d21362a481c690970c8418e8317061e2ee40ea8b6c9093015c0f4417b82f607540ec8ada908f18ec5dd48458026007c33d484380aa38f23bbc0550eee0d7a2b8c66b0cca0e9c2b8446788ce072a41fc5d50db5047608e817e8833015420c483783be1b12419ce0f0db920c61198b68905701541af47978f2e1cc2034ca0d0cd619944158a14808f011c034482d975618ec5d6482b8a9e2842413c0490d611e9e10d87a686130c24335866513fa154450048258092071a40fc049051e1ac2181c56f0cb106360c686c90d8e0c440b880b9060604d240cc161058603ca407c4b10929086610c85868eb3113419c472583de1c923a5c39906bd0b061cc853a8427000406d854d037a08cc34781af034606940f7821304e20ba4160853b04060c940f483910e53063c0ca805701411c0e1cc84548d6b138c1da45cb8aaa172a20bc39d065307d429d41b98c56077c15d41b7848a105a06dc0db0d6a06dc00085170b261c0c6d440db8d6a06dc0dc85170d6a06dc2c9800100aa1ca4194874b06c211ac06d875919de03647224759819e093440786a08e970df4203832e8e53145c69985930e07101419682410e0506e628b828d1a660a342c981b9080a0cb41aa83570eb22d042434703834a148c2dc46b58f4206da171c24d019608aa11dc6710d6e051a0dbc00105c606dc5d18ba1037a1a3c0d782e90a2e376c11d81a5034617261608213064906de29782e30002145c11e8ba5174e06f40db43a595ce2b9419241ff96762ce419241b7836e068c0d281ad035e0b040ff827106490b8e39483a5000206f402a86b50e0610840d181a5039a0b040e386d705c61a3c1098233035e091417482710b920c942f1850f0b0e149a381cb8d171e06f434781a3034a06bc10982c104e21d2a20fc51716850e9638180010a5e01542df823d074a07ec0de823303fe06bc0d281a3058209c420f832504ba064c0c7850b01aa205e21e8124843f087c2c3480f83de1a3a3afc62909421aba37dc0230df51ca60f787038d1e000237bc3cf06811ad61ad81150ea61ca41a6841509be1c8c196832b1c4a0fdc25c83cb07c60e3c1dc80c71bf51a3e0de81ac874b0e8c0c181150ea61ca41a683af082a1c8c196832b1c4a0fdc25c845b0a2e1a0c5be851085cb0b9432443298e4e19fc3918e17019e1c0a000c517074a000428c875f00aa1bdc29d8399073a354c2028329018e03646798cc10d6a34ea194cb5716a60154407868f06511dde3bb87268def000406b86f6902b06c4122822a8def1d7c28c8001074a07bc0fa86f70a2e205c1cc830916a6354c40a84050ef2382c19448178b2601541af871f1bea0b8c40a81ad036214540e18245080e164c1f983f10c1610546f585c9003e178c2da8bfc902b164c6a98405036214541f983f1048a182c20a85c90bc616d237bc51706fa0e0c40a86f701ae37ea37bc6f7189d205637b8c9a901f32443c8cdfb18891ad6146824d0d410e963af83a50ebe153402a81ef035a06c41228791069a1d4c08a81bf082a0e441af871f05c61ad23fac28d0d411a3e39381d90eed0e96347853a800314643af800100aa0e946a683990a2e35a429d81ef035a070c3f8cbf70f47007c2a3c76d06be1c7c6fa8339068e082229dc0550a7614e42a38559038e19fc3b243a58a321d7c0008055069a0d041c883a50f46071c2a3853a874b1d4c1a6834109be2d6c5ae81f5074a32523d1c0550dba382c394478b873218ba3afc75f01ae14643d1875f0b26145c28a8d75080a1e2c1f947a38ebe1e862c98e5c82a7007c0a9461b83de072a30ace170ce1122e064800c8653164c2458328857f187c30a82bf0c6d09de13b85f487470e8c30d475f8002))) (q (ReplayFast.packedGroup 6 0x63c0c885ff0bf60db2332c18f032217e4070c0e113050e0e59a8ad107062cf2261c053052211fc261863b0ce50cd61cc832d065e0d1c1be8e53066915660fa8558881f195438e8658843b0874062440b8816103c054465b81a604e2325c051001918fe12d84a68c7b007c19e463380a61c4230fc633039517ae325847d1d2117261bc83cb06f50d9602483648b870d3c1a145c18e4e0d8a2d5c6ef0e6208a41f2822d07ee03d2273c4e70ca90afe29982be8b530d2c196459f88020cb22c0c3e50f1a180a2bcc34d0a510ce63ae83388aeb16242f04573837a06ba2b8c42510b515b60ca819100f515860248acc8a9310940aa4299862a0c3414c45458a2e2c7a2a1c195031e02821d4c195031e0ea4050454180aa014459a45398be216da288c15702ea0bfc35e450d82e20b32284c2b70c55140e30a822a86a70e44050431386a60d020f5c7db01fe1ee20f3c1e7062607aa27cc02307361152223c211079208da06ec26f08b204cc06e80b88887111c27c844289fb034432d42e987160caa150c3450aea15dc29782a084e3108c1f1402b835e0ba4138802a89e7186430f858b0c6d05ee26b817a89df11e435244dd906e18aa25ac6bb0e4d129e10081b0890f06f40d1446988f20f9a231c4e30cad0c0e2718302883b11e434c441988421c421b9c48f08390dc60e181ac82f711740bd436b89ca139c2bc432588fe1812190c1bd0a550c7658a8ab5037706540c981bb00750c5e0ca818f032622fc3dc808910710c3e2478378837313b427884f30bf60b540dc42ed81b210d42c883f084d309a42ce85ea8543138417685d70ca90a7e2b0858684e7161c136c63504cb14bc129c23d0c6d08ce2d482c50a2a14bc31a41c1838209540d7402b805617220c1c02b0ead05f6015848682f700ac1364113805616aa054c02b0a210276015832480fb0a7c18382a0805700ac03e858b013a09cc015807d0b16386204ec51702f501f603e802b0a6637fa034c347066d00ae119802b02260a3c034851916a101a6089817d005708cc05480690a2600ac03e857110da02a403e80690a2600ac71983ad013a14641198af4813b01a4289866b0cca00ac2b981ef1c660e44334809c815301a4289866b0cca00ac2b981ef00fa38cc1d683910ae219a45c58b05013b013401181cb0d261b5a016c023067100ae18b830f05320274016802b063a0f7429b80a916f105f61478b78813b01a40c18589013a2ec428d8272813b0c5c1878299022605f404e85fb00fa19ac19083170a8a150c4fa8a55071607a20bec537013b01a40c1809d0b12145c0be409d82260dac31f863d062e0c3c0c18299063a0f7403e866b0cd2199c1908a730aa2153c5098a5d0406020c1d4809d13061a24333866914ee16fc332850909fa177c51f843f04ca03e412981790d961bf21b5c069030616246f8418386d62ef41b885c30b820dcc18e83dd02260c5c18782990832055423581830b3d0dc61b9837106d62ebc3348667062e0c3c14c853714ed0dce089836b06e50dc61b5811306e20dce1478b7a86e30dac5de831d022619ac3348317061e0dc42fc8299083229c42e084a686e319ac3338317061e0dca1b5c11306d618ec5da854506420c3c089863b176a1064147836b0a6e0c5c14c866b10d627d21b5c1130c760dac5da431d80d2044c18e83710b1a16442348463175e18ec5da4469908e2f02231c31d00d20dc42c8811308320a3c3118462883310645bd446384660c5c187806906e20a6418e85910226199c19081e513ee075442f863b16c90dc618e8069173e118c1b8431d805a00ac18e8537173d0c760168069022619a4332831d062e0c3c2c6829909de2de45d8828f046629e4121859d145d118e2c484b4883318ec5c04371905a2e8a1b6c8671355038609e891e8153044c59f829106e101a603e80690a621452034c0a9022601a40708b79051e0db406b8371967e044c332850309fa2e7c249856c86db02a40898baf00d203845bc828f0a2a031c33486650c762ed42ed824504561bbc6f9836d1bf22cfa1b6c07d0cd6199c234855106da29cc2fc854080d30dc40548baf022601f41908317061e2de414c828f00d20f04101437180fa14541b8801086cf284c50a85f9141d02a628a811301520c5c187829906ce01f433586690cce0c842988b7b051e10643118bbb0b6e118c4fa81a183420792231c537083302a403e853102262dec1478317061e0a641b38667064227dc0f4866702260a3c3358a7308c60e2c03e43f98f4e08da1b3c51504661062054c515022602a41b385f909b90d9e016811301520fe403e866b0cce0c5c187829914e6153c52e836708c714e452b436b822600b431d823306d50dce14c8a7286d714645b540a98a2e02a40bdc519106102a633486670b6a16dc03e851501520dcc11740a980fa145433486670b6e16d41908317015208bc0f2836b02f5106603e85311bf90fee0ec882487a7135416f8462870b153c2a8877686d323644a7813f128d0c2604480870eed0bf608d81568593240403a87d28563056411c83110d8509ce1198b5e83e707bc40a418183de1a820bdc66b0cce05ec4fd8a050a7a280a0bdc1cd0cd6199c6f782b080fb060c03e41418f1237cc0e485490c05047e14981ca82272ee4119851916dd01f628684fd00fa0edc1da8321063a) (q (ReplayFast.packedGroup 6 0x1fec107821113a6147c53440b9816a06540c7818503220db4081813b05521f7405c84e909e213b4229844f08ae11644d189a5131e26a407281e301d6082c12886a3041e08444a18521134d09460c7826b0a46250a105c50b0636063c3d5879f0c8e16fc2fa85970b5a0f0a0f1c50b09fe0c6c18685cd02e3103c2fa40e5831e064416782d512de11bc07540b9831e040c09d81950fba0aa41b68185032205c44a18031041e09ac0f180eb0172269c33183c904160b3c4b7846f13520444135820f0062063c0c88315063e01740308369026a07b43568197084e0392105c26b041502e60ca818f0fba0614287831f0b0e158c14f8999014a25741df82cb05a22aa405c41e386da09ac0ca818f02761f7415481850cba0b541054171831e040c09d81950fba0db405a818503220c54282825102e20be4131826f04ce25bc4d4896b0a3e269c1e4846f01d6078c2df85d1134a133432387a90eaa130410dc5af0c6d078e0c78191027611bc07581950fba0f24154850b030a078c13b84c1135618642cb8bc50c561e6c3ce821b0eaa1904223446f8a1613fc18685cf081e09da0b8c1030276063c0b882d1059e25740d4896e885714dc5db4323831a18da14fc50f063e15942c34171820604ec1288195031e1f7405a818503220c542878505063e05c4103821112ba269c14f85870a4215342b38565131e266407584f3078e134431a864909821bfa0b8c103027609440ca818f0fba0aa41b68185059a05c4153898f0646148c4d443c38c5626aa191c1030276063c1b681950fba061412882a9059a05c4153898f0a42269c351879f0f0e0c5428283230c6e165c2f7432382060aa409d80b5031e064418a831f098226ac0ee862b0b3a14fc4b58e8706d10a9e019813484a3063c3318661134e147c4d441a1884637a2081c191062a14140c98103125a18dc0d0821f8b5e16b407b420b8062083c286813483430644081892d06da24ac1378459032224ac3308505062a18d431b8597031e23b416981950f9a0614287831f0e3a17bc2c387871252084435182a7054a23f40d08906831b13fc18686090232103a081c18f032223b416981950f9a0db428786210556040c495826f08b2063430c82510416081c10888fd120a24a42b2821e84a3188430c845904de197c0c881950f9a063c47684ff030a0c3435186a90f0e1dc434585ed0b7e19642a685991c8e24a42b18565124a241404481f6831b06440c780b509fe0c345db818d0caa03ac0c7819111da135432f81950f9a0614128892904220f2435186af0f0e189c2f74251831e064447684d50cbe06543e681850a1e0c7c2c3854d0c921e943d487ab07fa1a8c2f782070c4e24143aa8567077e24920c6c65f032206543e680b5031e061428785bf0bda1dec3c38e770d46082c103821111fa2414494821f0aca153432280ea820718841b681030c3202d40c881950f9a00ec56580330062248c29188fa807706540c9818d0a4600ea0c6c195032600f2099c04300622b2a081c6210a1613fc18d830d0206196432a85f50a5e162c30e41038556197c0c7819111da0b4c0ca87cd06da02d40c2850f063e064c2df85cf0b9a243409480ff04c62ca432685871252084414686a90786094205ac4ff061a17dc0c686550646173c2e680b50526063c0c981290a0a0c542fb863512fa29b45318a3d020a2c7c31185f1164502d62fb84ff061a19542df86570a0a0c5431a818f030a064c237847d08ee199c33480e10cbe02d409e866b020625ec22786c70da210aa05ac65f031e064c0948195030a064447087c31212245c07f826305ae113c2158b1f0e861cfc31281ab0d521a1405a81328ccf063c0c886888647063428283150bee18d40c781910646199c344c143027e17f447946678bee13fc18686550b7e195c0ca81910cfa199c335813d0f860f241df891b0ac6244a333c6670cd11a060ca818f0fae08444bf467d831e06444c0813d123903860c7819101c119ae0ca818f0fae0f241df897f0ac625da334c18f0322064c40e813d105d199e23b846f0ccb06141b343238bee13fc186818d0caa16fc32b8505062a18d414983228b3315340ca81910f9a111c1df89290ac62492260c13b095e26aa1b6c18f0322064c41d813b10450d9e330826f08b21302191c54d032a063c0c28191032625f43fd8a6d123222a4535865f095e09bc22c85ed0f061e1410d844714d2158c52c84d3077e1d520c6c505062a17dc31a8195031e0644287819301d619741b6866512fa1fec53689191152135425786670b32082c108820f040e0c8c53489d306ce087c28f85210ace29ac5298a5908b200cc1e38089031916660c889190a0a0c542fb863514da12bc15b818f12fa135416f8193115206543fd865d030a19a435187870cd629a42cc8a6b0a3a294c1e384570d5d166628283150bee18d45368193115211642cc85ee8cd706143518771032a111c3fd4669831e25f426a8193115206543fd865d030a09ac13789d314d6147c53483c90a4608dc529876f08ae1d52333c505062a17dc31a818f032203ac1b68665123229b415b897d09aa0b7c0ca87fb0cba143c18f854d0b0e29a42a8821107920d9c0c988a9032a1fec0c7897d030a0c7c1868203010605e451e81a913a600c413580b981720c4433e417981fe098c3b5817886db) (ReplayFast.packedGroup 6 0xec47084a309fe0614186806b016e19642df8366816f053c0578669017219f422c818f032200ec47084a3030a01ac27a81ab04be1d543c2826f032a1f5c0b3897702a20a7c08889570bde0384103808b0b360a9c05b8979020625ca0a8c18f007615340a780af0cd202e433e845903222384251818500d61d543b7815082cf15340a780af0cd202e433e8459031e064401d88e10946061403587550ede03740a8c97f0d0208da09ec1ab02690396326850b09fe0c54282843d088a164c06c861d01ca0fca09dc6590cae174c09d85330a2904ee27f850f076a10cc5ca406b8076063c05784c712ee0374262897b0cd202e433e845904de06543eb84ff062a143c282830d00d6196432b85bf0ba617b43c2813b12e60cfc35a85330263046431b861c80d700ec0c7897f015e19a405c867d08b209bc0c888e1094606543eb80b50a9a044422380e10ede1da415b811b03be04c40ee859b0b3a14f429f897912ce25d4035836881bb143c18f85630b0d02e60a7818f007602bc0c880dd027a02e426284c912f6078c075414f831e00ec05a8191062a141432e865f155e03ac1918982827b063c01d80af0cd2114c22b897912e6040c28e8681031e03740ca87d70a4624ec018826b01761a6c35981b28207063c0ca87d703222384031832712e903760c781950fae0f241e3897f0a3a25ca05cc0af031e064401d88e1094606543eb8669030a1d5436284f50f3a1b4c72481ab017225fc28f851d127625cc13582a6817302bc0c781910076238425181950fae19a405a83150a0a15ec10880b90b2e18dc07081dd0a7a14fc4ba836901ba25e4035896704ce0a9c193897280d7063c0c888e1056e040c02e806a82070c5418f81ed033e0c9c29440dd831e06543eb819111c20c5418f85a306de259c02e81ed032e067c49d803104d606d205cc18f0322238418a8505032614244c1821f0c6d00ee0578191062a14140c9803b0c6e02e410f867c81730644057813d0206132c0c780dd01d619742828315007618dc2cb866904de11642f1819503221f0c48d83c9030a14942f787850eaa127c24e8911064e245201dc195032202bc09e87c30206246c1e48211031e0374075865d0172132c33480b5030a038430c84a1176e00ec33e826f08b21abc3aa86290f0a17ba01dc19503221f0c01d8acb006600c4487852311ed04ce1fc864882530c54282852f09e5040e0c7819101ba03ac32e80b9032a02bc09e87c3099619a405a850f063e064c2c3854d0222192407086190f4a1ea43d584a1176e0ff4081867d0a3e147409988f6820706540c887c3030a09bc22c85ef0eaa18a41df86a31226081c2b3890281bb02e40ca8191015e04f43e184cb016a142c18d818f030a143c18f80dd1236161c14f85630abe04444818913014a040c0708207010e0efc5818b0f0cbe193438e8b0d0bea2c2433e85e50bce214206ec191015e04f433480b50a1613fc18d818f061a064c0a780dd0cfa11bc0f18909025203fc594864d02e103762a68195032204f43e183c90422198c2658669030a116406e81910942044448f414f815e04f40c880b909fe0c3432c86570b7e053c33e81510942247c304810282a302bc3348195032204f43e183c9099619920a7c4ff061a19640ca8191027a1f0c1e482110cc6132c334818f030a0c54282819308de078c4848129122e03fc1318b1f089e17c431b8b230ebe0382081c191062a1414250849d123e2454072c27f0c6d03763aa876f046d02e60ca8191015e04f43e18669031e0bec16f816b02ce0b6c16b80eb1206242414f846f123619f41e480dd006206a447b40af831e064405c897d015e29a407282df05b603ac14f8a0e81cb064405c8919031e25f4287831f015e29a42c3811110ce0adc257854d032622a40728a6b08b209bc08181950ff602d40c2814f01d6135432487a90f561d5435183bf040e29642b38a0e829f143c18f8587032a1fec0c7897d030a0a7c2b18a0f14b2081c26983bf0d5d04c639d85ee82230c54282826c815f064c05c88a901ca29ac22c826f0206064448c81950ff6063c4be8185062a141418f8211079202bc43386350c6e054409882af0566053c51689f3022200c474389d282a3063c4be819105be0634075413182d20f2410886af060a054412383d9047205940984169842205a2057c21108b209bc15b80af02d305b40b4830507b204c2057c2b7095e0f24108845904de1abc0b380ae81cb040c05c81931152064448c81950ff6063c4be80b50a160c6c0c283150a0a083c072826b04c6099c4e98a3d145a147c2378a6901d60f2426a820b0c6e17d429188670b7e294c257845707a5082e0c988a9032224640c7897d030a165c2d885af14c2219c254845309b9040e05c818f12fa02d40c883150a0a197432f8aaf01d6219c304825281cb02e410d820f01ca064c4548191123206543fd818f12fa02d40c283150a0a0c7c18282bb059a091c1ec813b03be1acc529820b13a600c41518a61020618dc433851d095e07740da8a69032e0f2429f80bb13e601740f6420b8172086c10780e50415086e0c7897d03220b7c16b80eb08de28f2107c191017224640c7897d062a141415782b7145a086c433420b832622a40ca87fb030a0c1409d852314a504ee1ec8457054d040e2cb85ad10ce12bc31540e5832a))))) (q (q (q (ReplayFast.packedGroup 6 0x18742c585f501c2158c4bb88350fb202ec4ce40e1856e12bc0ca818f030a064c41e897f0fbe26bc05dc2d1040e09bc17e8304816b026c045818f09fe065418a850f063e0c342c3865912fe266c2c780b70c42187429980b5077102de0c7850f063e161c05d409b811600c40c784ff032a0c542878505063e04a42798587168214cc4bf899b0a820ee404d895f016b027c0e2805703d2254204dcb35032a06440f7809b04fa0df403d8382811700c40c783150a1e141418f830d072202d4045812909e6161c5a08533134e26cc2aa8b3512be0d7410180b7132d022e1c88195031e143c18f80e10b0e0a7c0528af101d21f8c045896281d30c54282826481c3063c05dc3150a0a0c8c4d840af814a02ba05ac3910062063c27f850f0a0a0c7c18686210c3202d42c38b410cb2269c2c7861d0a662cd41ae839d132e2bc405bc729071d02d63108619072200c40c7850b06360654326852f0c3a162c2fa80b515e2080405240b5831e00c40218aab032a02dc05a87d712fe022c14f8956816f06540c787dd134e0a7c16540b5856e12bc0c781850326131c05a80b7077e038414f882901762582070c2b7095e063c0c28193107a26bc05dc4590d8a39240ab40b7832a063c3ea829f0fbd02d615b8195031e06140c982d101161f843d7826f01d2046c0f88304808700c40c78191032a143c18f88e111da1ef402188ef0b0e044447985fd1696186414f85630169010e0c7819111da23840188b3d09fe143c282830d00862d0405b88f30bfa14f429f8b4b11ca236430c86590b1e18742998b35071e01cc05d8391073a150c57840bb89fe06540c781910a1e239c3bb83b9017307bc04f40b7831e06440188b3d00862d0418a85050c6a18dc0c688f509e615442a785330a762cd2021c191031e010c08888f2816b236c05288e7015f022c5784065846609fc07b40438af6063c0c888ed11c200c459e850b063618842fe853f1696236430c864d0a5e18742c585f5168623c42ce88dd007709e42934031832a063c0c880b5015e00ec0a1813f0f7a010c4778211079202dc018854d00ca03ac16a813280cb00c42a680b7032202bc01d8143032a063c09f87bd008623bc1e48663030a0c5428280e1088e1dbc3aa84a1093a23cc47486350c6e182413f4031816e0644057803b028606540c7813f0f7a010c47783c90422198c0c98813016a0c5428280650c6e23cc25082ab006203ac30c82d5176e14f447280b908a6115c474832711c502e60c781930322204c28581850d0a1abc73b826304de191c46f88f10b7e09da018c191015e00ec0a1818f027e02e446e8505062a18dc47982ab094202dc0ca87bd008623bc1e482110cc6064c40980b509fe0614287831f061a196432b80e10b1e187436286c90a66077c188862d0a7a14fc4728369071e079402e819f017600c446b40b98076063c0578143027e064428283150c6e23cc15584a1016e06543de804311de0f2410886630326204c27f8185061a099c05c86590b7e038436386af07fa0b3c13488df08de23c2070c191031e064c409844f08b223ac0f188f0817302bc01d8143031e064409f8505062a18dc479804311de02d430c842a80cb02dc0c880af0076050c0ca818f027e1ef402188ef079208443318193102602d40c2859700ca23cc25082ab0c561e743aa8453089e116447488eb11e216c40f188dd01d6099c0dc40658b2e02dc0c880af0076050c0ca818f027e1ef402188ef0792198c0c98813030a01942d785b311e223a41378459093a0af2032c505062a18d405b8191015e00ec0a18195031e04fc3de804311de08443318193102602d40c2850f063e0c3446e82a504ce02e407584f305aa14cc18286a3048e1eac324855111b6080c041823900ba0e3c0f488e500ca0da205cc505062a18d42c586090a2902de057803b028606440c7813f09fe0c3426284c908ea11cc26388eb01d6239c09d8191015e00ec09f8143031e0c5428280b705560a9447988dd046618da05bc03b015e050c09f818f0322132407584c711ce15bc46d82d10a9a064c40984c511d6078c478826f032a1ef402188ef00d70f2410881851c8d010e057803b027e050c0c781910a1e0c7c2c380430992131c075856311cd010e057803b028604fc05b806b031e0644287831f0b0e044447982ab0942197c0ca87bd0326204c05a850b063606143aa84f50f3a06ac31585970172238c01980e111e2147c2fa80431596193430c40e1831e064c0c8881304de04d205cc0b7031e06440ca87bd0326204c28e852111e2235c1378031026902de0c781930322204c22b845911c61474478406b8076063c0578143027e0644287831f0b0e044447982ab0cbe15340ca87bd0326204c05a818509d60efc1e388e711c603742b3851d01d6236c47882d5040e09bc172403b815e02d40ca818f030a064418a850f0a0a0c7c334803b11c21f5c0a780b90cfa09bc03584eb07920efc4bf89770b0e03742b382730a9a03ac4ab80e105ba081c15b82e480d702bc33480b90cfa1164137814f031e064401d88e1094606543eb818500d603ac26484f5035602dc153813d12e600c4290893a816f02bc33480b90cfa11640c2818f032200ec47084a3029e01ac07584c90eaa1dbc3c2826f032a1f5c4bf85ef0a2e0782035c0af0cd202e433e818f0322) (q (ReplayFast.packedGroup 6 0x2bc206dc0850062065418a850f0a0a0c7c09484f3101a161c5a0853301ce202a057c5f7015a0c5402e8085032200c459e803b032a141405787c301c2072406d80dd0daa0adc09484f30ffe1d6c2a58b410a66039e1c28b3481c306540c880e30a8103760ca81910f8617dc18a850501b60adc19187fc81b706540c887c30946064c3d984cb02b21af43678481165e034c35882d701fe1442057c03b099617dc056805d010a00c40c8850b09fe0c6c0ca830d03260b4c05787ad09460aa40ac86bd05fe3944367817702ea0a542418481017603e41ee8b41025219345a3844104ba234a057c0ad006206440ca80af01c62cd2057c315063e0214018819106360654282830d0166036c05784a1093a11b43e887c903fe101431b40db850e2cba057c0b300760b4c26585f7015a021401881910636065418680af01ce120407c810101fe1d2437387cb0f82045c3d4825d02ee16fc2eb80bb0c860b22057c03b05a602140188191167a2aac27f8195030a143c18f830d07ba02bc17f80db0b0e2d043e780bb070a15f42bf81790fa61a143e08659089e175c3e540db80622cf405cc54d016f010c09440af810a00c40c8803b0a1613fc0ca817702ea02ec07c8101168202bc3e540b380760b4c26585f7015a017404280310a1613fc18d8195061a128c15481590d7a0bfc367817702ea120405d80f9020203fc1ee8b4102521934220825d0fe50226056805d010a00c40c8803b0a1613fc0ca819301021ec43f387ed0f7e0df416984cb0112128c15481590bee1af417f86cf02ee05d42418481017603e408083dd16821fac057c1290c9a1102056c08500622cf40ca83150a1e141418f8ad103d20764056838f07061fa2056c1910062021418f831503d22cf456881d9032a1f9c3f680890bee1efc15484a30076132c1ad80b28113065418a85050c6a2d2c2fe87ee810b00c401d8b3d032a064c05780b7166a02b402c805b01722b445788ab703b2021c0428089007a20941a380350dae217459940ad86fa0c54282830d06f20dd429985310c6a2d2c231856d167a06540c88315063e2b440f4806303b202b447e85f911fd02e602c805b15a202ac57840b786fa06540c8835b00aa0e0c04081cd00f6015c1958af1010e071c36b86dd1bea382c02b8af1069a1bec59940b5819619e2057c031167a02bc0e681d5090e2caa057c031031e00ec0ca850f0a0a02bc05a8b35071e0c2405c8af0816b06440ca8315063e02d407181e8816b00c459e85170a322d0c71f8b2a815f00c459e851705062d0a045c195062a14142fb85fd0c6a200a035c5f10a49019634b8360807701ac045803b0a0a0c5419140438c9a036c5a3403b808600ec154808b00d601940c78031167a13fc0ca830d015e2d0432c858f0c3a14cc59a80b5016e14f405d8af101ba02e602b8543072202e43bb40dd831e0c542878505063e0e3c0f4894a81770e740fa8776816f13fc0ca818f062a143c18f89ab0fc6254c25181e900ba0ac4041839d0772267a05ac2a9032a063c18f830d0a7e07140ec89ab0fc6258c25182b10106080a057c06b00622cf4297861d0b16107a01dc08b00d601942bd818f00622cf4285831b015e193429780b51306187429f858b128e17d45a189810b3a00ec4b340b5822202be021818f12fa128c0ca87d7011601ac0328031167a13fc2878505061a2d0432c809b0a66182459a8983056e14f429f897507760e3c1ce805d0561026e2c783150a0a04c2045c06b00ca010c018818f062a141409484f30c322d04299808b130a154405789568117063c018806500d604a418a850509e614cc0218195063e0c34154809b0946022c3f280b50406020c158805d00c207a44aa40b5831e0c5418f8965038a255434781e481172cd459e808b168102be5a0854f166a06540c7831f061a080c05a87d90a86015c5688383015d02d628283150c6e13fc2878775076902be030838481372cf45a08b35031e26b4045c5510a9e14ea035c031031e13fc1868b4b00d6022c32b809b0bfa17ec4d6409b90b225f2045c18f00622d2c59e806b0c462d0c27f830d011602bc4be89570bf2026c4c240af89fe063c18685fd0bf625744d6809b8caa15ac08c408b831e00c45a58b3d00d6188c5a184ff032a0c3405785fd0bf61f744d6808b0caa026c4cc40af831e00c45a58b3d00d6188c5a184ff032a0c344be87d70bf2022c4c289770caa026e2b4811880d7063c0188b4b0a0a0c5431a8065008613fc18689ab130617fc15489b70cae153404d828b031e065403587e28137064c0c7884104c609bc4b8846f1369022e0f78195031e0e4405740658062063c0ca83150a1e141418f80650c6a2d2c0458587013626ac4c187e30bfe26dc14f856301c202bc4b1409b863e143c0c78505062a019431a80311696022c2c38b3d09fe0c343118b43016a25f42fc809b130902d627f818f061a17f42fd89ad013719542af8118811725fc4d385fd136101960c78031167a0c34045809b0c7201940f7829f133615bc1818b41016e163c310855b0c3a1d8c3b285331c1619fc2a08b35109a0d7a032c09b0116063c032895b01ba257a032c09b0116010c018818f03220c542828193016a14bc05d80e11362019431b40e1831e158c088899e817714bc326818f1556142c18d8195030a064c31084af056e) (ReplayFast.packedGroup 6 0x1441554271819e09c2140c05b04020eb414080a687532ffc564802a874f14cc11e438f838606ba1c2c0530fe90e0e06a8cce87030e6406d437f81aa33021bac0d519ad0dbe06a8cda8213009408441fd84b207f40d8415188f20e640a8436d868e05a2111c52b0446161a1b4c0d519d90426029810904e50d9e298811886c7108442d42958b1214e201bc295006d069612081a486bf16242f885b4857b0fdc2c48e170baa08a415e860286bb09342a440b180a202c219fc47d08f636d2191c47d1b690c6602880551a410c466d385331b1d0c3e23d8e088613138432843058c76119a181c1ef023d0c0606a8b168287109412686710cb61a9c70b810f02860b8a17fc1f5023d06f62488018834b06f40d242fd88f617a409842fb9c4e13f217cc0c703470a340d142f583ea072a179c055051e140a178c5550c090b9623c828f10850a6e02a836281f70c342828315053603ea08fc051023d0b46025802102ca0b4433842d583aa014438242d381aa337a168c6a7021d0b2e2c482ca859f035466a42cd8a6639c2165c5f10b710b262f885d883e711fc1b041a383e6072a015c68f037a069401581a285430ecc10082a1094d0af6310822d0b750aee06a80d719b10ade178856f08c50ace146847b0e1210541a283910dea1c9425642a780aa0a9a158c165051a0372157c1d5038d0aae02a8d1c855310dc1d88344854f384425a814a8437086c11542a5886e0ebc1a242a3809230e214fc41507c101ee05e807a83bb00840ee42958db21b0a0e2c0c703890a2e0ea81d6850f10b41a1428186d605fa098c053026109fe029839b03c6170213ec0d519a109ee1cd867484f307bc3b342778722029a139c4230dd509c60ea826f851a075c34f823084db058c34a426b851e072a0ebc05103ad087e028821e84d3035c68d426786661baa132c0d701aa338a131c0d71a45097e06a8cc284a70094226816884a3380c1af424781ae356211cc1d90391083e0b2820e846f13940bf423382d238bc097421f816a0a34105421b82961ae43794211848a129a107c429021d063600f818c84171b740e4420783de010a0ffc023009619e20f6ce1d07cd078e01181dc83c338d41f141df81aa32fa0eec04b0019075e14681c8838b06bc0d68181848a06020dcc0d5196d06d62118e5502d106ce06a8cd28357108c0af41a988420cea0c6c02517b5062e06a8cc6830b03546644103882a040a0bcc24d05e905b6012816c81d711ec02980ea82ef007c0128bdc82eb1b0430e41718846009419e416d884638d4097416b88f6046c39b83e082d3108c39a416788420cf20acc27b08be396a03cc191032a01e20abc14d0291055606681518846009471b40b5804a02d20a7c6230c0504460128110827b0bc42ed413b832606440774135842e030a099c2f10cad04c623d8360825f0334138404183860102094c4b109720de208dc0530915045e23d80531c29044602980c90891040e31c85e081ff0a4423e815481f7124c00c407f829a073403f40eb82120f92074c04f0df5039e06985aa81cb197414040e1809e13e206ec04d0c3d036e0298418817303442f540b7809e1d32059c457031502161e58084815f015418c40ad8a5e39c204dc3570b3d0246299830e8117016c1d4408985e6139a042c3cd065501ce24c84f7092d0116214833a8087096c0d8403b80b20de2018c6070a2900660ca83150a0a00c404280af0a1e06440568195003207340188b3d00f2016459a805709fe010c045819100320734056819500622cf403c804500b22cd4040837d06be1c7c348805715e2075c02e80850076064c40287f90f8e1edc26582d3038a128c0ac86bd01220bfc07e81748087064401880ad003207340ca8b3d00f2015c5788059166a0e7405b8b40803302b402e8085007606440188b3d155606540c2819300860df42b6805900ae2cd4578837f070200643e687bb0ff6026c15482d30166056440286bd1c92134c1cd82ff0d8a2ccc0ba815b025e2ada00cc04306fa0c5418f8031167a02b42b68059166a0cbc04284ff06360654282830d06ba00642fb84790c6a07fc06d84050cae19545a180730c4614542b48806803300c40c880ad062a0c7c04481e500860df42b68059166a0d7459e832f07ee0e041bf8045032e0174042803b155606540c98b4b01661f1c3db80190ff102ce0188043167a02b41be856d00b22cd402b84ff0a1e022e05c83b880330b4c26582a902b20c0435e86c3089e0bfc72886cf02ea0a5424080fb01fa04bc00c81090d05010e0568085006206440ca819300861fdc3da8801011615b43e28b4b00b202cc59a4043862a021401881950a0a010c057c6351696026c05780db81b617f42fc87fe81b71ff42ff8810815f026c0188b4b0a0a0c5431a8085167a13fc18686570caa02bc039c1950b1201ca057c08500622cf40ca80af00e72d0c31180730ff902be18d8315063e0c3428a8531166a11e40ff84050b6a078c1f6409b80622d2c04281950ff601ce1478b2e808702240568073015e036c04d85410085026e27f830d0a660dec06e809b0cb103762998085032a00c418d83150a0a0c7c186864d074e2d1c59980e5047a202431b84210c3a164c0ff4043815e036c04480ad00e600c459e8b351c221c9c33f81c701ba010c5a040dd83de06540c780bb013e))) (q (ReplayFast.packedGroup 6 0x1844ca8ac9129a06ec20f403d811603240c881950066038c12e81db0a1600d427f826f088a017c57c8b0d004a10a4336867108aa37d47128391007a2c041f183f7011610a4166403d8a660dcc247800f06f500ce0ed826f00be022c07d808106fa01e405b80c900662be457e8b0d16060094214811b0222045c38d834716021d8428b80fc8067022c05b80c904de076c02f81dd0e4e00cc5ce8b91073605ba019c05f0116008413780b70192012c33689930cf21bcc0a281dd0e4e1c6c27f850f076e076c2858035088a00cc5c28361027e0b8c5b8403381160084064805f032a063c0c9820f085201140f580e1062e0d1c019803d158102de13781db01162d1c5998b3515e210a405b407980ae067c03c40fb864203ea07ec08b08522e6c16c8b0881f7097407d83f704de076c285803509fe111402f808b031e14140c9812309220c045c88b8716662e14212816b08f6232c07e89a484bb014412e430183b6022c0f2802509fe14142488019050a048c02f86790cda19c436e8df51c4a0c041f1808b004a017c0ca818f08aa0e4416c8b010c360292180c3e3172903ee0ed850b006a13fc137844501f60a5c045819503220c045c88b8716662e14570842508f61c3c4048063124d0c062a0808b0246076c02f802503ca19b46fa808b059b0094395429f80be022c01281e508910a5e2c983ec81f713fc07d426f89fe00d428581db064211043a9425d80922b42120c02508461c0a11ec39909b108ee02f8678837b022c012801d157d03ee28283210921017e190829f00be03ec00b801305322ae207dc05f15ae005414c8ab080bf0c3418d8321062a0c7c02f83a515ba022c56880fb052e06f400c8533051a11ac738835d15d9017e0dd832103b6004c5618abd011600d428584ff06360c3412e844115921094126805e83b70c84166405f832a0644485805f0fe5051604580210ce21adc0a24081832a0644040414582ca051420c81da846b108c09c42038cf237da0edc02102ca08ea0e6c39108a903de0e9826e811700d41808b2308261e3c01a82030ac2022c01a8b17019e2c42045c03504062b3407b81db006a022c577803504062b341808b23008e08d455a40f7806a2c5407b81cd090d03de01a808b01ee2bba09dc751035103de01a8203159a011c18e40bb804619e2045c03501762c7404580f702760ed207bc035032a063c05d8b1d00b6027c0f78203159a03dc33c86dd07f62c7a07bc03506022c8c0c88193002e2c54120841301ed080e01a80bb163a06540c880e2817700d41808b2306b6067c1dc8203047a14bc03c80570176183430580188407080c01a8b170856006423580af051a2c42101c03504062b321dcc35b084d080e0ec8b1e817700d458f8b1d15de13fc287831f061a2c8405d83b90b0e080c1ce81f50b890ed601a8b19003e0c72190c0d70641076e0ed8b1e860300d42a2429f832a064407181bc832f163c2ee413b8a322c7a091c0cd01922ce201ac411032a06441da81bd01c6048c56e8b2f076a2ddc06881bd08d603e40ca818f0322064c09d8b71011600d457b8abd0036004c3258737060203c409283f7053d04ee0918add02762d3c0cb801307d1065e0918b2f16ee03440de81910326035407883c107ee2bdc1f281e30e6d04ee18a831b0322064c0cb80d5027639f407843e983762af21f3c315061a123c20741238822048c1dac0d9031e06440c983e88103067c04043218322064c20380f0846308c400a86148247048c166c2cd01f5090e1cc82508247048c19880d504850b3616681bc856b108422842438a1613fc0c78193102d048e121819103260354078813b07ee08b4069818f0326048c0928245082a0ad2121cb8707d6142c18d8191062a064c06a813b01e2104c2fa8243069a0c8207dc4ff01f50a660ca819306b200f20cfc29907ce067a14cc31f061a13fc287842d076a10cc1018298886706540c78315063e2124050442d833e06f4219875287d7063c0c980d5087604920cfc1bd033e035c18a831f1bf607a20f2c42308522ea205dc0bb1639067e0cf81e508ca06f20f2c1e506360c3412e857285331a3c0f2419f83ca1a3c18f830d0406003c0f2831b031e064c0cf825d024a003c0c8819301e206f41f58298833f067c0d743e7815a109a14cc51509fe0c54282831f0a5e07a41f3829888570c541868296884f13fc18a8505061a0a7424a8018837b13fc18a8505061a06f20e3c833038d0fa609283e901e106f614b81bc883f0c5418f8686833f067c09d4299853200620f2c315063e079220cc46b050a006205dcb2101762bba208c315061a103e14b8018881b0bbc39c85a901510bbe20684110151085610a81b105de02721fec05b014d08560d7821503610fe6149828f19e10f9e02c849486470f9c68783231b610f9e1f08dbb08fe34421f0c47b08f23462125c24b025d0f6602c8e2087a70a343c981d6879f034433c43c9851a1b7437981d7033208a21e3c0ef01e612ec0b043c38786340467b847919e90f0e410847f08fa35621dfcea7199508661e7856704310a26716810e846f0a2424940a3813e08dc05143bb8dd21eaa1d8c58d07e50ebe2c6840507e105ee196832f02f60fca1a8c3510dee1492072c4cd01c90e16067838485fb034417e42d5819e0b5213dc04f04f509be067826e8557) (q (ReplayFast.packedGroup 6 0x209a033c0670dc50a7614e8c7703a6359214ec1d905390be61a4832c81eb055c07a41e580b6079217ac1ef06e10bae14980d105d50bc6069869885df164400c427b884609ea175c47d09350b7e06980cd1961085e244821685bb01340288c8a85a3162c31885b6839b1c5439881cc859b013c33c42c9819a10720cac023073e16f40ca42c58736001a158c40701390626211810e828f061c0c48146855f117421f42ab873a07d44214129801e38ac1748855025211841d5805e854f01440248c36850f0d2c143427784d6367c23f8d8c84d711ec23e8d96804307d401042538c1e0b8a010c021056108be4c38e7e84470e44014421d80aa09aa10dc2230a4905660ac80f4842f121402f411d85d60472107c25b0255063e16e818e828701540a1413b809204ea0f9c025041d04fe069813e83d303342b841b5819a094a0d3c0cd0369045e068811681d70344075416980a607ca016c04d0059042e26a821c818b162416440bf809a1dca059c3b30681029e067821a814317c42c485b5058a0b2a047c5dd09c2176a035c0550a5900ce19581e900d617c427d8222804f007c2118033003e1cdc063802700920032019c0330142023c683802b0a3233c2047c08f187a00ac28c8c328143009c39b801f018e192a047c38b0e8d00ce00f8737018e009c006864b00aa0aac01580b2805f0f6c05f4029801e080405340278e5e264c063801f084637d401482a702d200bc0858163068e0cf46f58013002a009c1cf83910662003c196832b041208bc04780a70142085c1eb8033018a069c17482a3021b145c6af408f811e0ba40158c24811f00ac6494029855e00543978df5003e108c4c98691018e003c015808f005206c4122810d021e00bc0b18165066e09dc6474029802a000c0f782010052323a047c2af00061cdc37087311be60be2014c1650052023a157c72f0846005400187370dc21cc46f980c7005633c41578cff015a3404163c28f056f1c1c37242a7802a0a9c0158cfa854f007c211801500260a9c0158d430e8e0df41c5870f1ab90abe4c98df5003e0cec126802f02190a9e0158c4c854735bc6ad83991a9d0a7e067828d0405071e02a81c6853b075462441ed9cce052a091c1ed02450a666cc85191a7d0a1628c8cd28503033c1e9420d841a0f142c1425989ae1114280849484ab096412a804082b305641f840318c1200c205ec59107e9022e197832b079a022a051c057017a028a137c01f002619e212ec04d055d092e2108e368493003c06f423b802a1d12110c4bd0c69087616f8646842b13ec283843e81870df419c40978186025c11081ac82a303340a841fb880a0ec2022c025008907ae298828083d30cb403583d500e907961d0837683bb164c00c41db880e0cb20e6c169068e092a0dec4b900bd025e1e88096837710841f141af97f2067e28b8bfc832f0e6c194415b80aa01441514035838600d2060c163012b105409540858b8608940ad831308b612e426f808500bd01b61fb837d05f900fe39c805e806b06b41ac822504ea00d401f83d70022025403680c0832b013417a40e38ea6038c08a41938c5e19bc17141358096059421180b8805b1dcc1cf85a70059025e04b813481e32064078415982b203c20c8c0cd0955063e72783bb03ed030610b80c08307100c197417d8a32344a090c5191a59027e0fd84a704020314090809e80670f5c019417b82f6353c0ec8c4482f707540e98c6682f3034c70b8e250baa08a41f285a30c0505be200805e82d7034409c414582f20b8a0a1c47901a60a3c27783e50e6237cc3c482f1039504fe23d828d054d04ee0e980170cf62092092c28d1a01048e06982288237046c6d382931a0d046e147828d1a61044e0898c61051a3102089c293051e30d2077c1d303aa30f200cc0d7080e0062037c00f026e03bc03782c7078d044612d843b068a0d0c0d881af0a46065c15b85de81fb035409b812481f7108406386ed0de637d4713813a81c70d3426f832b07960192070c2450dc9037e2c68405003102de68e80b38a3233d2054cd29051e3412052c0d3009e0e6c20e401980320fc204ec32f065a0df44274019803205ea045c01905dd020600c840c80f3006410a402b803200aa03ac0190815019600c818280c700640be40618032044a02fc0190151010600c809c807b11e4032403581be0102019c0750439006601984ff062a1414186829d00320c842494033806a076c1378b33011600940c881950066038c12e805f07ce048c59c829f0ce20d1c712824a806b06440ca803301c609740ed826f00be022c064803507ce00f45d48b910846009411d86dd039a06440ca80e315da063c05281ef07f62eca01ec1db006600d41f3805b011603240c8819501c6097402f818f007a0794012835308a900f6137803307ce06440ca80e304ba022c5c38425007a0a640de403d970e06440ca80e315c2022c064805f047604e436e846b00320a1411c8b88806b076c285803509fe09bc222803303220654071825d007a0184031808b0042032402f8321170e050c5b840638116059401080c903220654071805f0852051422482d10492063c0ca87db032620e418a831f016607a44a64061811600f40b280c90322065401980e304ba076c285803509fe09bc222805f031e2e445768145064207943ed80630156) (ReplayFast.packedGroup 6 0x9fa121c5190485094628d8dc88487146c6ea4117845a03d2075c0eb07ee0cbc1be81168483146c65642359ad2145c6b2406180c20ba210ac0d3019a32fa040c081057d0846026831683cb11c464b41a78a2e35120d2c01318a105de6a981758a2e353a0b9c533026503d606883f707be03d20b7c5191bad05ae28d8c7a82c314646e9415f8a32316a045c42102d500ee1c588550076123404541298716079409441398a3614646df41378a32319a099c2e907162154030803a824714646de41218a32360a081c5191955031628c8db68103196418382e702e9018e0b0844500c5019628d8d9c808b382c14d403f8b12019200cc0b70032011401f808101c6040c062812101a6015401a82c308f205f40128151084608d405282e1002a2f3c12284a717d101962f880648243034c65e8cb302be00d45eb40c5818a00d406580b700aa0b0c1478123004a04845f2823101423492090c28f016e01541a881210462043a091c0cb1a222f8c1a8801d04623452062c2ef1969020601f8045003202dc0818081018a00d4056810f00aa034c00a85191a2632dc1208d2a818b031409e410f8a322f9a081c221007d020601f813705de006201fc045003202dc657805519e2032c0818d0105de33dc1e1810f19e600fc0918bde807f01540878cf3019600740358013186600fc67d82a50746020201fc287051e050c15583f719160aa417c803e821f05442118cfb05c2029412284a71915040e0228caf016e006467880cb00aa0bbc67b80e319e6009421180ad19f60e640f083f7066903ce0fe80a2808b006405b8043017a07bc088804501e6040c08780d3026604e401a804303de2fbc172839907362fa431f8bce8273057c161413381a6346418683e1043a1b7436d8e2702f203b415e8d14821f02840994103808a0884079c111008607bc6808cf719e633c4172839906790116088804303de096c2c780ad008a088409b80d302fa03cc01a8be705822fa2079c055002a007c28c86791a561d8c1cc845502061572022ccf319f20b0467d4019816e03cc00c8045021e33fa091c34f0b860a5c1a0410f9a1632ec0658d3901c6069c68b4045803203cc05b804507ba01cc08780e30886048c02a807d006a05cc2108139034a0d2209cc28f08f2298a091c05505be00d409c410f87ba33c468083f907860d74657404581c603cc05b8019008a015401a810f02460d0c02a803503b60d1c0b7417399660d645f180cb0e1a1bca0b7c51b1a2a32e41bb8beb0852032c00a8448824734a46888cb502ee2f9412680cb002a0bca087cd051a0606346588be10852005418e858d080a1d841a98347018e1122022c0b700aa33c46808cf707f232bc171824d01961bb43508df5132607bc0718cf3085200940c980450f16051416c810f07220d1c67d86391916058c2bb832b065a00a46fd858502e605ba00cc0b701e6038c00c8cff1a2e342c69c812301a6069e0af803517d9057e14782108247006467f8d270686085200cc0e3016e03cc0af80190246015401a838e82470f746798cf11a0233f41fc83c30842034c18a8122803302dc071815f027a33cc67b8055006a2f7c00f8019080e076c158832f0a260d1c645837d04a2090c1c88cfb04021e620afc0f301c602dc0af81a7006a069209cc3dd1a1a2f8418f8d03002a007c2108138834b01541048283068e0df40d2847906c21c7c3918df51c2e38942ea82a1051e034c37286050b8e11a2150cbe1056a340a0d2cd191a1a2fbc21080d3002a06920d3c1a702bd084600a801f06bd069e28c80d50022092469141a5803e11220afc0e301e602dc6798cf11a020abc23c8421058a001c0af8c8b042233ea08ac6f9034d03ce05b82a101c6069408a813d0e3a104c07980550002344c2108334871f0c74069851b1a2a2fac2108015003e0d32150c0b703ba349c0008d2283f307e43c040b381660a84290870a86ef2fac00e8cb886e70a3c1afc05505e61c941014181871e06041b840bd886a02f21acccb3061a0b8a1a9c3f304b20fc21a5c6730535053e0e4883f029d0bb6012823480eb162428a881b0c9e182403a85b482b31644203886505da0fc40ac842f0695088628c8d0681430a0c20980a104420d7a1a8c40501420d7c110832e834b069467f43498a3634da161c5191a61001e1cc8006855f0d0c67b421986b2076a10ac51b1a69069628c8d2e827b146c09041378a32348a099c51b1a4904560008cf881e7000469540b78692069405b40658bb617740478133008608541578064818b17c42c4875301e60d440e08437037e031403a80a081e704540d682190af1031612a8041027a06c2038c1371c420354209832f0e0203cc161807080630824209835706aa0cbc1af80a1097a088402f8031087203121a6c77f0e9e112205ec59101b20bb412d80bd0bc2136c40786110a290d2e25b84948693347c28b8d1c8687163400c433d873633ec31f8c8a837b0df41a3824280d701ac389813882c30f2c0de4071897e01c40b0433983a6207a19bc4e30ca10ca628c8c10864307540e98c5a863f11e423f8d04863b146c684431b8a32369a18bc1f504050c5606985a10b4a160214bc415072210720b3c02302cd05be25c816e80c7018c14b4313848a0e3a186c30d051a0a4c6c5430d9a060a3c68c4301880e035c1f742fd849a)))) (q (q (ReplayFast.packedGroup 6 0xdba004c06d01ae01b410c80091a862fec036802d0032357402a808f189a37ec03a408f851a033c00f8013011d01d61588c9880db00246b3802d1aba01d405e806d17f502f60c5802704e633ea05bc47b04f500f621180cd08f2045401e40758012359c6a1802d1aba01d4036c06d19f501d60048d67005a35745fd801f19f601d462680b7198e108c319839b1bf6326205bc47b051a01546fd8c9907360a5c37a82f10182390a03ac01301d5002601a80b700aa02f4004807517e102f6004802d016e02f400c8d3f07320a0438f8df502e2077a05ec035017903a638d872701d102f605e80b717ee007c02a83990a8e08d20b6c293069504360d28bfe817b02dc0048bf1003e0e6405e8c8f032e350205ecdfb188633c40098224816f00b40048d3c80eb007c05b4009801201d405e803500aa0ed405b40bd80ea002401680bc8197008c00f8bd0817b00d41cc8019017a032c00f8bff0986300406ec00117f1032e02a80b7880e0cbc0de832c80eb00b400480dd198601d401a8bf5016e0d446494075873e324c03a8cc3016f0f7405b80cb188e091c6fd40cb851a0094065803b1ab5037603a80d9021a05b4649800b03ea013400f80b7051a1a840ca80c101b905b600f80d91bf6311c0248013080e02dc06786cd0eb1043600f80d9073e324c6fd8c470092004c05b80cf051a023e14f826f03de1bcc40a4075806a2fd202fc11f02f21b6a019c049188d00260048235001200b4019802d0662017a019c10d058207bc1cc81b1048a1bd400c4009805a00246ac8399006a01543f84009801200b4198803300bf356c151805500be35c404780751989023e211816c80eb010c0f78cf9051a11ec421405f9ab6036c00c4033806a00cc00082c103de0b1c00f83b500862ffa019c0d30b162fd400f8183188e07640da85f100660d1c1aa8075082a1d1c19d838d064e1c5c02f82cb1c2e06dc04741d997ea007c6b08421037e06546498dfb01f60b8c12f41bf851a00620c1c01f01a6012413780130dba1bcc3bc800d07f61c6c0f781b1035a09140df8227069a08b46b082950c620952004c02d0a6a00d4004400b819e0062004c009046a0024734800b0662356c15182e502a2001c0f7821a8017002c086839905ca05440f7851700863322005c5950a29002608c81830012002c06983171ab1060e0c181d91ab235ac1cc835283b3060c1ab801f03b10d5e5fa800717fd07660ec8d61058f0e6402a854683b30a3c21083c310b5060e6b18c01073201543d1402d805a350c6b7818306860e820c1c3a1074e00d46bb828f04722fec00f803b0762313201dc04900b2004c33d402d805a00ec0c181d8843733140218d7083b30d0c0ec42178dba085a0ecc03517f20e9c6b982390762312c024826f0dba1bcc163418380760ec4016803b068608e41d38035043601240c180a103b230040ed8d7c869b10842e5863c83b30764024803506620a3c40f8059048a1b5c36e86db007e102413785d517fe06c431d81ef0c0214dc2ab418380922fdc42281828473033c0698cf684370e9c6248c5301423144210863b05d630ca10bc28f0396038633881ef1c2e03840d8420b803e085a0c1cc491ada0a3c02cc049047100ee016809b007635940c18c4b00b238ac17483f7068e08cc7108cc48307034c024803517f2007c009826f0dba1bcc1638d730a6639c40c28d708077026c0168035030614cc738803b0a2e313c6b48bfd1af2012406981db803e004c0c2c4210699060e01a81830a2e0ba41a38e2b07ee35a411981850571060e28b8c4f1af635a45fe804903b20a3c069820a81e30fdc27e409b880e060c06b803503b6026c715835f01e1082e137820a836b141c1ab85f3043500b66a0802d18860e2c14181a6805b00d45f8804903b2004c0d3820906860d1c69f802d036a323c0ef83c08603096c01f421780260d320edc1db01360d540c1805f042e10c418043c99a8a145c6a043c7809230ca1e2cd710a2e35e21ddc01f01150ee662583b78a2e313a1dac01f004a2f620b3c39f02cd0ece1cf85588763104c71543a588fa022a1d1c39f00961d621d0c5171ae90e760e98794871f104c3c780ae871307d400d813a859b006c16643459c160d22176c05305d90cde0ea80b085430a8469e430986120cdc1a2437780aa014405b43258c760c921b7c63b02890d7e7478e5a8423033c146821080430e74010435986b2005400b8bc686b32f440098c2486a7130c00c4351804200621a7c16505db0a4423f80a683e70e4426c415981ae05620c3c0cd05d9025e1e88096819303240f941838712060a096c18702590d2606783c8853f014414f433d85221bc426c422580a603441124335815a351a195cbf7002631220b6c33507ee05b213cc47b00a60a341c286f504f2029a18fc01501d5068671381a08213033408440c38e32382c061431d8a320dba18bc3990a8d030e1cc80c30e950c5606b8db0860f034c1a642f99c4e06ea179c0cd08460d32173c5191b990b7e28c8db280af334c62d80571c410b66067867907910b0e28c8da0857f14645ea42b58a320ad215ec519180d0ad628d8da2855f146428d8de082171e9c085428187320c3a13ac3990a5908960068727061d06760cd819d050101b613a806d04490a966f980e6854314646c740c1848a030214bc0d108f6) (q (ReplayFast.packedGroup 6 0xd22053c0f90a3614640db4099851e031c0248339013206d428d82450dba14641378035007e308204ac07d012a04dc147807d01aa110c05389f103aa31fc0c18c82814f10842118c30812b0a3c06380170092074c19c81b50dba19e404a80d5088627c4083831c812b0a3c0e9801101aa110c4f88519084233aa045c089000e025404580f90a320da2008c049002e004204cc3390a36091428c803f1b7d025628c8c848117012400b85191b8200446764089800e01bc03bc201094e0eb429883fd06d60472037c0c7001234ec6ab837f19e60c3403e805108fa353c1ae8d5500de38ac1fb84130b02188c6a9406f9a9e355c62281e702f627cc40f814f046e09146a984db09ae15d2003c0e3000e0f0400c806f00ee37ec042c4a7048a014404282450112316416a8c768113091428c8d99019e0ce2042cc7d1b3e074c3be40779bf6015e02b8051052601dc6c08db118ca0c8c07b81d3071e36e203bc07718de316411a8c7880ef0a4c0da86dd1c1601d4067826f030201c203acd9b047a3632038cc15047a307202bcdbb18fa367c00b81d301ee015c10f8ddf003e339c0388c1e80df001c1e08019042a356425382451ada0a4c0298d3f019e1ac46fd829c80af0144067867b03ad00de6d682111b9d007614781b480230094179400781c601d400e83c100e637ec00383c10032014423e870b094e0914100854d00fa0a4c50780370022015c62a81d3015e0df428d82831b0d015e044803d0a32015a008c29300a211f403e8d7f18ae021400b81d30022061c0ef89f319a23a140374037852611f406880830692029c35883390d72389c16d81d1039e052427e81f7095200da003c01d078237ec03a815b003211f41498077000e02140458c5503a606d405786dd06fa389c078832e8117022462e839902a2218c1038c2a810b0a4c23e8d7f18ae005c0da8011030e1b746688e270086096c30b80990129001e149847d01a202140038d891b0a3154192883f0369001e0448c5d000e317a044c293002e06d411386dc810b35fc6ca83631b2101de149847d01a2056c1a486b91c16389c0a5861709fa058c20a83f700ee083c042878f02d10216068847d0526052c0428423020a0ce4631408581a230b408b825e80ef0d24713861709fa112c068829308fa1ae40a484a9029a052c2678163028e382c0418085042213640b483bd0112091c5718c6900ee07a417b812c8113112c20a84cf02c60ce407b8245020a0c2c0958b1a810b021463182a50369021620a84230842337c639812b048a0ce203ac01d078237ec18c8075094e006412280890c7e02146c58d9718c2086466a4089810a362c6cb8c611b5e005c01a808a810b0344146822b0dde37cc14681b518ea0844636407580320c64044807504ee362c6cb8c611b5a005c0e98399037a081c0e3407581a20c6414683491c16021412f822d030201d2044c0190112362c6cb8daf070236b2044c01901a20c6414683491c16021412f822d00ea0c6400c80d1011d01d671386b901a201d46f480f507c902166438c75050231b203ac0d108f60cfc63a826f18310116024867b036900760228dfb078201cc1e1807d01660064042807501120fe406082a903fa04440bf897d02120acc6218bf100260072084c0851a7a330c12a828702020d7c45440c181120c2453781090566351c0608d428213358431d8d5c811335241598d62808b37ec112804503fa0224253863f03d609141e180fd803201b41fc807501ce095c084821b00260d940ec8423197e06045ec40e79a9634f40d58cc2811308940368009061a34ec6798d51054e11f41e08d4b02860fdc197837d02d21c8c39086b702ae039a022c07d044a01b41fc8075078201cc1e18089094e006412281ad04ae01ac6a38709014e011420a8163021a03f41df406b88421bac387806b03b1095e0a08d3a83b31c246a041ad83b2352a044c0091a7635446aa863b10b606b453784150112194c12b812a844b35246ab8d010012129c1e08d630e120894210825b1af902d66dd8dcb19ce015405a42158012353200ec215197e2fc469e80330039099e4218d62835b15340048d571aaa3304396836e818311fc149863b01820c141c8855303de0d0454f85210359097e024839c84ab185c07f8731048a37cc18181b0849b14646e042479bf631aa0a0c055051e1b9437986ef1c1638440a08d4e846b0d1411e422780a6382c71383cf04ce136210dcc43043630a2084c109008a32fa112cd491ac6333410dc4230e11086600b8108811711ec0458519003e301a108c3491c16389c18786eb033a0ccc1e741df84d636541dd8c0483b334f46b18d61084203fa022c4790dca0dcc17086f3066601120decdad19aa0e640c841b799020c0461741959a62369c6428c2300a206520dac0490965069628c81979a46366463b8c1b00a2033c0cac26f0691060e61e8c5b03063212016c5191bb2338c6cc802d1bad064e0128423051100ce02a803280d70504398401d88f200740354127803a03aa03cc20f024e3a3c03c418381a6060a064c24d0191062e0098c46830711f4148836282db13bc04ec3f7013905162108306822b093421481450326155435040cd88520dba060c63b08fe05b2016c429005902f60118210811f0c4c14682f50d4101d602883c680db0344399402d851e) (ReplayFast.packedGroup 6 0x36fc6f1811b019a33a2014c0091aa5009e3d08008804b0d0c003401180ee0f02003c0e3000d00060008d6a800f004414c80250022009c01480070e3a090a014c007015a01dc01e8d58804f00440128215018a00a40138242805300a40168519051a01440638dd71ba60454132402d800e05bc134800104c500a612183a7000d0046012800700520044056871d00ee0ad401f8d3c802300940038029002201dc38e84a7048a04e40078d4b04f233ca008c011094e091403b8201003200dc1b880328023001c056871d094e091403b80c7078a00d4008801f01f606fc1154029805200b46c18519007100b60148039005a14646c78035180e005400f80eb1a0d00b6003851b0a320e9c6d14029804a00b402080290a3205f41a48e0b1c4e36cc063813108f61a72014c041004a00b400c851900a20a341a48037038a00a40e18c16808300940208007005a01261d381388083001c01685331ce204a41d38519018e146c6f18c81006a1084024820b184100b6063800f001233cc1bf8051051a00b46a5847b04f2091438481b1020a07bc33b402d818e001c2998e7102523554622817b05f90096012802d008234fc003871d00c90106020802d004a0f0402b8055094e09140038dfb0e3a0064067828d0d62074c0b54057800e1c741284041805a001c01283c1015a3564003803d9ad6084c6b2402d804a085401680c4804f009c003402d804a08546fd8519006a065a012c0250782001c01e802d0e3a0ad4056803f9a82084c6a3402d805a34f201ec02500720f041508019024237ec19082c308f60e640aa80db038e146466981ef0086369201cc0091a75009601283c1003200e401e847b01a60d247058e270d3a04c201ec47b1a9e0a341b28790804f07f40fc81c10be2009c020403985be352a01bc053042100ce06982d506ee0a3460b822b00521bca016c51b0a321c746e64029802a007c1e74027847e0b42012c3c101a6009400c8377011d00961e0802500320ddc6fd82110692034c28c8c7104de305a012c009000e0f041008371094e09140698dfb006602b400c828d04561bcc008826f188e31441098c4a80232fd406e83a8800f038c0088027003200a40038d9f1b1a0ddc13b82931b3207540a780af0eda3672003c0070022009c00c8029004a129c1228085018e00b4372834905aa1bbc35c8e0b1be6371423f816906fa00fa016c02706ee001c0088019005200942538245018e035414683490d62066c05a4025804a367c6c080750e4e19fc05881d51b31009602b80d5018e003c1bb828d004a0d2435c8e0b005a33646d883230e1a13640a58c0f072209b2016c3491c161ae4146802d1b8e339423f81690e1a05241be807b00e100b61a48e0b047a1aaa012c0d51b76372c6738ddd004a030c1a440298022001c0638d6d042a34fc6ac84a7048a1b9417686f302c6382c0f98028804f00440038077042a031406a80270a32146c0508dd4804f00b40b0401181c6004401e8037094e09140138007001e0064039807d007209e403f4039867e36d401c8d7e807b00dc25382450402009c0088007018e0064028807300fa01a413b806b0526020c06a803d006a2f6c0c6831e8107035413e8423030e298c00b80150886315c0798c0480d7001c6cb82cf011200d46054069894e09142a680c701060a3411586ef1be61e24034847d01fe02c408f86050842106c0e7818e80d3031c2538245051a08ac3768df513261bcc7138069001e09e406a8ce0807b108c164803d032501a62538245018e108c0128189025e058c1fb8029065a0e44034403d82c6088a01bc03d006e0044013800700d60cfc039807d007235fc03fc38300fe022600a812680730a4c02880c7012a0d241fb86b91c16389c196832f0296185c1be816906ea1c340808c0d115200e40e2407f806a300a03dc14d00f500f601b8011004e001c035805100fe0354044803d0509022623e8d9119a2108c0aa81cd05d637cc2aa811e80ff014400382110692389c30b842108460354169851b01423372035c011003100de0088027000e031c0078083006e370c6c58b931b6a015400c833f051a0d2413c86b91c16389c0a58149061e37a41f284cf05ae12a41ca8105089604b201bc011004e001c00c8051006e01ac6cb828107321c7c6fa8171059d01ae02882110692146c38c8dd101aa08241b68ce0804f004400380c700fe129c1228089004e34ec6a584790281009e003801100fe129c12280890032004423e84a7048a0804003800f06ee0fe406a80e704f201ac65f8d4704e607f407e802701462fc2044c00f1a92358c13c8d0080ff0044003800f0012354406a8d3b1aae330400c8d4b028609e41fb832f06fa1c24082813e807f031c007829300a202c403f81488023022c0088089000e01dc71583f7013200fc1868d031b06014427e81d50f2d00fe17483471c560fdc06385191a0e046c6d0847d06c608cc6d28cd30a36096c01f8da28133001c0088e2b07ee022c044809502fa38ac1fb809505d20d1c71583f7046614640dc409585f60d22045c08906360224126800700220ba41a38e2b07ee01dc04482330116146c28c8ced06023792045c0c70a3234c46f382f90691004604480070116057c09080110a3206ca045c00703ce022c0448077012a026409b80a70a3230f4617847d0342))) (q (q (ReplayFast.packedGroup 6 0x446ac800f001235940568000803b003c01180130016001400b801900220024056871d1cc60e6c23d824b0789006e05b8018801b358466182530191002e009801b0042002c0078011001a356200dc013003a034c010800f0046004400d802d1ac5008600780110042002200ec0130022003c00e80171ab2002c006c04f001900760078011003a002438e80ad07890076011804d0289005e0078011001214bc0994013801e004400b832b003a00cc012839b0072004c62980a5058a108c0868037185100e61cd8c01014a0b14211810d17b200de02181ef05c900ce0078011001214c40028003004600cc6298c4b006e043408c83b6806f0a3c00a867f0dc20ada019c00f002200242988005002630045fc828f00b219fc00a810d0232067a00ec01d002d007e210809d03c10076007801100121c7400e801307710076007801100121c740d7401b852e006200bc017001e004411c8023005a314c6008d73024a00ea00bc00f0046004411c804d002e006c1468cf6803731245fb82390076359200bc0230012005c0a280ad19fd005e05d86f30dba068a008c03500210036011800d01d1005638d8737006d004600d8011002a0af2008c01b0442006c0078033003a005c65080110686328a008cbd3003e01440688011079e329c36e871d19520cdc6524017801e006c00e8033068601445e9801f194603440068737074e32a414984fd002e0fdc7158c26803b00cc1a1800f004600cc028801b003a00e40688d8d0736151a01cc1ff0dba00e413b827f1b2e02c40ea803e80731c7401c8d91052e366a01cc1ff0dba07d412e803e803b003c00e80c701a20ae40d2401d8066006c007803d03fe1b7401183a70a32010400e85311b4a014409980390526005c62d40399b3e076c630401d8046014400e80391b5a0e946d5404186b604641b3831105fe368200ec01d1b3500f60ff86dd007a02fc0588c090e3a302a01fcd8f052e366201ec1d5180d00760ff86dd06b607d417f838904ba0c4400e403980460144068866d0d22078c38d83cf0ec61b741cf81f500720bfc05f83b302ce09742ae809302160832019c01b056900760998c588037007400d8015021d00760ce801b803a006c00e800f0066007c15f403380a20b6200ec00f003a00cc00c401d81360072017c5310d1900760078023003a00cc09e8209082638ac197802f06fa03bc0f3803d01a630ec1d380ab00fa02a43f3403d81de013430980471be607241d381128073008c1d1403783521d3c0dd401d804600740198be517d2013406985310cda37d428d8beb041204641a381a917d900ce06781ff06910076011839f017a2f9402681f501a6064409d8bd707b22f2200dc51919190046029847b04e9003e007801b01c634ec0088d57192233cc067829100960602007c01b01c634ec67980cf0022355c5f98153192200b40098c45001e353406b80df02ed003e00d80e31a7633cc06780111aae0a3c648804d07ba11f40078d4b02820074384824519820dfc20a81b1025607bc0b181ed0439003e1ee80e30036004415c800f0a6201ba016c28f009a00a60708202804314c4099401b81c6048407181030036038c1a18138803700b4005801a803b0044039801900fa013c07c834f02ca0914117897c803700d4071802d0022008401485191b6e146428d8329002a006c23c804f059a0034296865b0dba1cdc393839701da0d8422584a507fe1cf436f801d070d00866da8021181900b601683b101c600cc06980cf01363442019c0350052038c1478033002e146400d8c10806700845e5402981c60044126402180360054026823b042d0046010801101c634ea010c01101c60482008c0e300220084014871d192235446a584171a9d00a601080e302ed008607181030022038c0198029006e1c7400c83150246008415d40378032031c026828d069208ec0c08039181900a60148019018e0134047402980520062019c0e3006e00b406f80c480530a34067804d005236fc0198c10806f00d4016801101c600dc00c80398b160a3423d82ab1cba048a01bc0d3009a303411d86dd00320a2c6d94033803608c2016c0e302710046071802d00223242016c0e3005a05cc01980cf19e500ce01a8bf319e6311400d828d0076353a016c0e3009100a602682710516304c11d86dc801f003c42a838b00c20de2012c18b17e900461d38240800f00441778006802f005c0224011802207740034011800e035c0088025000e0d0c15a4011804a00441ad8d411a9237ec621801907f211fc1b24025800e035c0168011005200941ad800704020dc407181391bf609243b083af03f60d5404f8258805b004402a8029094e0914100802506b60dc400c80cf051a0b5435881d30332066c3a0801f1bf62f32014c00700220d6c29a868d004a038c09c801106b6001c00c8053019e0a340c080250692382c29a8dfb0a3214540ca858d047a0aba012c01106b6038c0128029094e091400c828d019e08ac37787890de6382c35c8053070a1ac41028e6908fe1364301816904ae05241c98066805300240bb40118052004428d8e6080230044071851b001205d2014c02500520b9c6af4029800e038c02d80110782036401485930a66123c048837b0b920eac0318501010100a600383c101b2038c0088029056a038c28c8de51bc2) (ReplayFast.packedGroup 4 0x4c0088001192a00d40068003000200440058c93001e0d6400c828d08f61c2420a842108463274644825b0086035403c81ef02ba0a940e5400d802200040068c9500270d0c0f2400d806a034c00880010016324c0078009019601541b98c9f015a061464e400b80220004005800f001214c4099803506b1002e01a80010022003c0058c9f019600040088c8b05ba033c1478028801700d4008800f00121e8411c800101962f4400b8c2519160a3401d8c96800300d400980010022003c00580d901be0ac4731400b8022002c0098001001e006414682b102b20032009c09b0001002e000800f0022009a000c00f0022004c0058005000200546b680211ab20e6c00c833d0e4a218a00ac00100160014001801300ba003c008801d003201cc03e83c3051a00541cd830f1c86296439180970d6e385c71287fb029208ac11483e5010e12a4130826702f2093a00ac00b00020074008800f0036006414683c3000a000c6b180151ac2010c01881ef00be357a00ac0230842005471880b90cfe023408f401b8022000400e800b000a000c00780090a9a00941cd801b199a2c4c20e8479051e0b9414d834b03e21c8c3938e170cfe08ac11481c9055a039200fc39b0046007a012c011001e358c661828f026a006200ec02100250006009801d002e)) (q (ReplayFast.packedGroup 2 0x4647804d1a7e003c0018d3d0736002c002800d02da3522006c00f0022000464780031a7a002c0028d3f0012007c19a400b9a7e0a5c678400380020044001800f001214c464781330016008c69f806d188635246a083f90075000e00780110002000a005c03517e1000e6a080090e3a069a000c0010022) (ReplayFast.packedGroup 1 0xac0038011000200140078c8f00060ac469e400580220004001800f001200bc1e440038022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25117 : (runProg 6 (evenMask 217) (s25117,get4 s25117 0) p25117).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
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
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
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
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h74 h77 h83 h85 h89 h98 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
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
  have u115 := (R u116 (R u113 (R u83 Z2605 83) 113) 116)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s25117 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4871,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u83 Z1193 83),Z5487,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u98 Z2164 98),Z6805,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨(R Z299 u66 66),Z4978,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1457 96),Z5785,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2318,(R Z7028 u118 118),Z2318,Z2318⟩,Z3331⟩,⟨⟨Z519,Z5101,Z519,Z519⟩,⟨(R u32 Z1635 32),Z6142,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2477 112),(R Z7410 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3589⟩,⟨⟨(R Z774 u77 77),Z5265,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1932,(R Z6528 u89 89),Z1932,Z1932⟩,⟨(R Z2865 u52 52),(R Z7698 u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4913,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1244 96),Z5548,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2203,(R Z6875 u118 118),Z2203,Z2203⟩,Z3158⟩,⟨⟨(R Z348 u67 67),Z5001,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5868,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2351 48),(R Z7120 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3399⟩,⟨⟨Z557,Z5147,Z557,Z557⟩,⟨(R u96 Z1656 96),Z6278,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 Z2673 116),(R Z7467 u77 77),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3665⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5291,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z2007,Z6638,Z2007,Z2007⟩,⟨(R u50 Z2964 50),(R (R Z7723 u89 89) u118 118),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4935,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u74 Z1353 74),Z5665,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2238,(R Z6945 u77 77),Z2238,Z2238⟩,Z3228⟩,⟨⟨Z403,Z5031,Z403,Z403⟩,⟨(R u96 Z1556 96),Z5998,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2390 112),Z7311,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3454⟩,⟨⟨Z631,Z5201,Z631,Z631⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6334 u77 77),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2750,(R (R Z7517 u89 89) u118 118),Z2750,Z2750⟩,Z3719⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),Z5346,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨(R u48 Z2044 48),Z6704,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3005,(R Z7790 u118 118),Z3005,Z3005⟩,Z4756⟩⟩,⟨⟨⟨Z261,Z4951,Z261,Z261⟩,⟨(R u32 Z1414 32),Z5733,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2279 112),(R Z6991 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u74 Z491 74),Z5062,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1599 96),Z6066,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2433 112),Z7376,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3530⟩,⟨⟨(R Z721 u77 77),Z5232,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6385,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2817,Z7544,Z2817,Z2817⟩,Z3823⟩,⟨⟨Z1138,Z5380,Z1138,Z1138⟩,⟨(R Z2105 u33 33),(R (R Z6782 u77 77) u89 89),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R Z3051 u115 115),(R Z7843 u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4889,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u32 Z1212 32),Z5508,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u74 Z2172 74),(R Z6835 u89 89),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3133⟩,⟨⟨Z309,Z4985,Z309,Z309⟩,⟨(R u21 Z1477 21),Z5815,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2332,Z7054,Z2332,Z2332⟩,Z3337⟩,⟨⟨Z533,Z5127,Z533,Z533⟩,⟨(R u96 Z1644 96),Z6158,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2482 112),(R (R Z7441 u77 77) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3616⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5269,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1955 98),(R Z6582 u118 118),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u113 Z2921 113),(R Z7703 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3866⟩⟩,⟨⟨⟨Z152,Z4923,Z152,Z152⟩,⟨(R (R Z1279 u17 17) u57 57),Z5588,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2209,Z6918,Z2209,Z2209⟩,Z3176⟩,⟨⟨Z353,Z5007,Z353,Z353⟩,⟨(R u32 Z1522 32),Z5883,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2361 48),(R Z7127 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3433⟩,⟨⟨(R Z563 u67 67),Z5183,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6290,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7473 u77 77),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3672⟩,⟨⟨(R u83 Z967 83),Z5304,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z2016,Z6646,Z2016,Z2016⟩,⟨Z2979,(R Z7727 u89 89),Z2979,Z2979⟩,Z3885⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4939,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1370,Z5697,Z1370,Z1370⟩,⟨Z2242,Z6952,Z2242,Z2242⟩,Z3235⟩,⟨⟨(R u1 Z417 1),Z5036,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u96 Z1560 96),Z6022,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2404 48),Z7317,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3462⟩,⟨⟨Z643,Z5212,Z643,Z643⟩,⟨(R u98 Z1845 98),(R Z6344 u77 77),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2754,(R Z7521 u89 89),Z2754,Z2754⟩,Z3741⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5358,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u48 Z2050 48),(R Z6716 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7800,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4761⟩⟩,⟨⟨⟨Z270,Z4960,Z270,Z270⟩,⟨(R u32 Z1426 32),Z5743,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2287 112),Z7005,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u74 Z498 74),Z5066,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1603 96),(R Z6084 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2457 48),(R Z7389 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3540⟩,⟨⟨Z737,Z5237,Z737,Z737⟩,⟨Z1906,Z6392,Z1906,Z1906⟩,⟨Z2827,Z7549,Z2827,Z2827⟩,Z3827⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5405,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2110,(R Z6789 u77 77),Z2110,Z2110⟩,Z3068,Z4804⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z4903,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u32 Z1221 32),Z5538,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u98 (R u74 Z2180 74) 98),(R Z6851 u118 118),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,Z3145⟩,⟨⟨Z323,Z4992,Z323,Z323⟩,⟨Z1485,Z5849,Z1485,Z1485⟩,⟨(R Z2343 u77 77),Z7086,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3384⟩,⟨⟨Z539,Z5139,Z539,Z539⟩,⟨(R u96 Z1648 96),(R Z6234 u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2487 112),(R Z7454 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3620⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5274,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1977,Z6594,Z1977,Z1977⟩,⟨(R u113 Z2933 113),(R Z7708 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3871⟩⟩,⟨⟨⟨Z158,Z4927,Z158,Z158⟩,⟨Z1316,Z5610,Z1316,Z1316⟩,⟨Z2228,Z6930,Z2228,Z2228⟩,Z3191⟩,⟨⟨Z359,Z5013,Z359,Z359⟩,⟨(R u32 Z1532 32),Z5954,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2375 112),(R (R Z7296 u77 77) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3439⟩,⟨⟨(R Z588 u10 10),Z5189,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1765,(R (R Z6308 u77 77) u89 89),Z1765,Z1765⟩,⟨(R u113 Z2719 113),(R (R Z7482 u77 77) u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3701⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5308,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z2021,(R Z6680 u118 118),Z2021,Z2021⟩,⟨Z2988,Z7769,Z2988,Z2988⟩,Z4736⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4943,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1383,Z5711,Z1383,Z1383⟩,⟨(R u48 Z2254 48),Z6957,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3258⟩,⟨⟨(R u1 Z424 1),Z5053,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1574 32),(R Z6042 u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2409 48),(R Z7345 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3512⟩,⟨⟨Z680,Z5218,Z680,Z680⟩,⟨(R u116 Z1850 116),(R Z6360 u89 89),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2796,Z7535,Z2796,Z2796⟩,Z3760⟩,⟨⟨(R u21 Z1100 21),Z5365,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u112 Z2065 112),Z6734,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3035,Z7816,Z3035,Z3035⟩,Z4766⟩⟩,⟨⟨⟨Z282,Z4969,Z282,Z282⟩,⟨(R u96 Z1440 96),Z5747,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2306,(R Z7011 u118 118),Z2306,Z2306⟩,Z3321⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5070,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1607 96),(R Z6110 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2466 48),(R (R Z7400 u77 77) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3559⟩,⟨⟨Z742,Z5256,Z742,Z742⟩,⟨Z1913,(R Z6498 u89 89),Z1913,Z1913⟩,⟨(R Z2834 u115 115),(R Z7559 u118 118),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3832⟩,⟨⟨(R u21 Z1151 21),Z5458,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2133 u97 97),(R Z6795 u89 89),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u116 Z3080 116),Z4812⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u34 34),Z4908,(R (R Z61 u10 10) u34 34),(R (R Z61 u10 10) u34 34)⟩,⟨(R u96 Z1236 96),Z5543,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2193,Z6862,Z2193,Z2193⟩,Z3154⟩,⟨⟨Z340,Z4996,Z340,Z340⟩,⟨(R (R Z1514 u85 85) u89 89),Z5859,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R Z2347 u77 77),Z7091,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3393⟩,⟨⟨Z545,Z5143,Z545,Z545⟩,⟨(R u96 Z1652 96),Z6258,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7460 u77 77),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3649⟩,⟨⟨(R u50 Z901 50),Z5287,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1989,(R Z6612 u118 118),Z1989,Z1989⟩,⟨(R u50 Z2957 50),(R (R Z7713 u89 89) u118 118),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z3876⟩⟩,⟨⟨⟨Z187,Z4931,Z187,Z187⟩,⟨(R u74 Z1347 74),Z5652,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2234,(R Z6938 u77 77),Z2234,Z2234⟩,Z3211⟩,⟨⟨Z378,Z5020,Z378,Z378⟩,⟨(R u96 Z1546 96),Z5974,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2385 112),(R Z7304 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3447⟩,⟨⟨Z616,Z5196,Z616,Z616⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6322 u77 77),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u50 Z2746 50),(R Z7488 u77 77),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3708⟩,⟨⟨(R u83 Z1017 83),Z5330,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z2027,(R Z6688 u118 118),Z2027,Z2027⟩,⟨(R Z2996 u114 114),Z7779,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4745⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4947,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u83 Z1404 83),Z5727,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u48 Z2261 48),(R Z6985 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3262⟩,⟨⟨(R u65 Z447 65),Z5058,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1579 32),Z6047,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),Z7363,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3521⟩,⟨⟨Z695,Z5225,Z695,Z695⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6372,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7539,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3764⟩,⟨⟨(R u21 Z1105 21),Z5375,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u112 Z2073 112),Z6765,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3046 u115 115),(R Z7826 u118 118),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4776⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4973,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1450 96),Z5751,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2312,Z7018,Z2312,Z2312⟩,Z3325⟩,⟨⟨Z512,Z5078,Z512,Z512⟩,⟨(R u32 Z1628 32),Z6134,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2473 112),(R (R Z7406 u77 77) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3566⟩,⟨⟨Z749,Z5261,Z749,Z749⟩,⟨(R Z1922 u97 97),(R (R Z6516 u89 89) u118 118),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2839 u115 115),Z7564,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3856⟩,⟨⟨(R u83 Z1180 83),Z5463,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R (R Z2158 u10 10) u34 34),(R Z6801 u118 118),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,Z3108,Z4851⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1198 u85 85),Z5499,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u98 Z2167 98),(R Z6830 u89 89),(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z300,Z4979,Z300,Z300⟩,⟨(R u96 Z1458 96),Z5807,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2319,(R Z7029 u118 118),Z2319,Z2319⟩,Z3333⟩,⟨⟨Z522,Z5104,Z522,Z522⟩,⟨(R u32 Z1636 32),(R Z6150 u118 118),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2479 112),(R (R Z7435 u77 77) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3613⟩,⟨⟨Z775,Z5266,Z775,Z775⟩,⟨Z1934,(R Z6532 u89 89),Z1934,Z1934⟩,⟨(R Z2866 u52 52),(R (R Z7700 u89 89) u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4916,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1245 96),Z5562,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2204,(R Z6877 u118 118),Z2204,Z2204⟩,Z3163⟩,⟨⟨(R Z349 u67 67),Z5002,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1519,Z5870,Z1519,Z1519⟩,⟨(R u48 Z2352 48),(R Z7121 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3424⟩,⟨⟨(R Z559 u67 67),Z5152,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1657 96),Z6282,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 Z2674 116),(R (R Z7469 u77 77) u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3666⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5293,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z2009,Z6640,Z2009,Z2009⟩,⟨Z2965,(R (R Z7724 u89 89) u118 118),Z2965,Z2965⟩,Z3881⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4936,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1355 u89 89),Z5669,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2239,(R Z6948 u89 89),Z2239,Z2239⟩,Z3232⟩,⟨⟨Z404,Z5033,Z404,Z404⟩,⟨(R u96 Z1557 96),Z6002,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2401,Z7312,Z2401,Z2401⟩,Z3455⟩,⟨⟨Z634,Z5203,Z634,Z634⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6338 u77 77),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u50 Z2751 50),(R Z7518 u89 89),(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z3724⟩,⟨⟨(R u116 (R u83 Z1025 83) 116),Z5353,(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨(R u48 Z2045 48),Z6708,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3006,Z7793,Z3006,Z3006⟩,Z4757⟩⟩,⟨⟨⟨Z262,Z4952,Z262,Z262⟩,⟨(R u32 Z1419 32),Z5738,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2281 112),Z7001,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u74 Z492 74),Z5063,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1600 96),Z6067,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2435 112),(R Z7378 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3531⟩,⟨⟨Z724,Z5233,Z724,Z724⟩,⟨(R (R Z1897 u33 33) u53 53),Z6386,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2821,Z7545,Z2821,Z2821⟩,Z3824⟩,⟨⟨(R Z1142 u85 85),Z5394,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z6784 u77 77),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3052,(R Z7846 u118 118),Z3052,Z3052⟩,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4894,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z1215 32),Z5511,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u98 Z2176 98),(R Z6838 u89 89),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3139⟩,⟨⟨Z310,Z4986,Z310,Z310⟩,⟨(R u21 Z1481 21),Z5816,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2333,(R Z7068 u77 77),Z2333,Z2333⟩,Z3339⟩,⟨⟨Z534,Z5132,Z534,Z534⟩,⟨(R u96 Z1645 96),Z6160,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2483 112),(R (R Z7442 u77 77) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3617⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5270,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1957 98),(R Z6584 u118 118),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2924 113),(R Z7704 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3868⟩⟩,⟨⟨⟨Z153,Z4924,Z153,Z153⟩,⟨(R (R Z1280 u17 17) u57 57),Z5597,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2212,(R Z6921 u89 89),Z2212,Z2212⟩,Z3181⟩,⟨⟨Z354,Z5009,Z354,Z354⟩,⟨(R u32 Z1523 32),(R Z5895 u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2362 48),(R Z7140 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3434⟩,⟨⟨(R Z564 u67 67),Z5184,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z6294 u77 77),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z7479 u77 77) u118 118),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3675⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z5305,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨Z2018,Z6648,Z2018,Z2018⟩,⟨Z2982,(R Z7728 u89 89),Z2982,Z2982⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4940,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1373,Z5704,Z1373,Z1373⟩,⟨(R u48 Z2243 48),(R Z6954 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3236⟩,⟨⟨(R u1 Z420 1),Z5042,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1561 96),Z6026,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2405 48),Z7318,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3465⟩,⟨⟨Z644,Z5213,Z644,Z644⟩,⟨(R u98 Z1846 98),(R Z6346 u77 77),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2758 u53 53),Z7531,(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3756⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5360,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R u112 Z2058 112),Z6722,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7802,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4762⟩⟩,⟨⟨⟨Z276,Z4966,Z276,Z276⟩,⟨(R u32 Z1430 32),Z5744,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2295,Z7007,Z2295,Z2295⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u74 Z501 74),Z5067,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1604 96),Z6092,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2458 48),(R Z7390 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3543⟩,⟨⟨Z738,Z5242,Z738,Z738⟩,⟨Z1907,Z6396,Z1907,Z1907⟩,⟨Z2828,Z7550,Z2828,Z2828⟩,Z3829⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5414,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2112,(R Z6790 u77 77),Z2112,Z2112⟩,Z3075,Z4807⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4904,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1229 96),Z5540,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z6853,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,Z3151⟩,⟨⟨Z326,Z4993,Z326,Z326⟩,⟨(R u21 Z1486 21),Z5852,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R Z2344 u77 77),Z7087,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3385⟩,⟨⟨Z541,Z5140,Z541,Z541⟩,⟨(R u96 Z1649 96),Z6237,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2515 113),(R (R Z7456 u77 77) u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3644⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5275,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1978,Z6599,Z1978,Z1978⟩,⟨(R u113 Z2936 113),(R Z7709 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3872⟩⟩,⟨⟨⟨Z159,Z4928,Z159,Z159⟩,⟨(R Z1328 u10 10),Z5611,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2229,(R Z6932 u77 77),Z2229,Z2229⟩,Z3207⟩,⟨⟨Z360,Z5016,Z360,Z360⟩,⟨(R u32 Z1533 32),Z5956,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2376 112),(R Z7298 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3443⟩,⟨⟨Z590,Z5192,Z590,Z590⟩,⟨Z1783,(R Z6314 u77 77),Z1783,Z1783⟩,⟨(R u113 Z2724 113),(R Z7483 u77 77),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3703⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z5309,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨Z2022,(R Z6682 u118 118),Z2022,Z2022⟩,⟨Z2991,(R Z7771 u118 118),Z2991,Z2991⟩,Z4740⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4944,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1385 u19 19),Z5712,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R u48 Z2255 48),Z6958,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3259⟩,⟨⟨(R u1 Z426 1),Z5055,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1575 32),(R Z6043 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2410 48),(R (R Z7348 u89 89) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3514⟩,⟨⟨(R Z692 u10 10),Z5220,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u116 Z1854 116),Z6366,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2797,Z7536,Z2797,Z2797⟩,Z3761⟩,⟨⟨(R u21 Z1101 21),Z5368,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u112 Z2067 112),(R Z6737 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3037,(R Z7823 u118 118),Z3037,Z3037⟩,Z4767⟩⟩,⟨⟨⟨Z283,Z4970,Z283,Z283⟩,⟨(R u96 Z1444 96),Z5748,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2308,Z7014,Z2308,Z2308⟩,Z3322⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5071,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1608 96),Z6114,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2467 48),(R Z7402 u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3560⟩,⟨⟨Z744,Z5258,Z744,Z744⟩,⟨Z1917,(R Z6502 u89 89),Z1917,Z1917⟩,⟨(R Z2835 u115 115),(R Z7560 u118 118),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3852⟩,⟨⟨(R u21 Z1162 21),Z5459,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2134 u97 97),Z6797,(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u116 Z3092 116),Z4843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4909,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1238 96),Z5544,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2200,(R Z6864 u118 118),Z2200,Z2200⟩,Z3155⟩,⟨⟨Z342,Z4997,Z342,Z342⟩,⟨(R (R Z1515 u77 77) u89 89),Z5862,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2348,Z7092,Z2348,Z2348⟩,Z3394⟩,⟨⟨Z548,Z5144,Z548,Z548⟩,⟨(R u96 Z1653 96),Z6259,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7461 u77 77),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3651⟩,⟨⟨(R u50 Z902 50),Z5288,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1990,Z6618,Z1990,Z1990⟩,⟨Z2958,(R Z7714 u89 89),Z2958,Z2958⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4932,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1348,Z5653,Z1348,Z1348⟩,⟨Z2235,(R Z6939 u77 77),Z2235,Z2235⟩,Z3222⟩,⟨⟨Z379,Z5021,Z379,Z379⟩,⟨(R u96 Z1547 96),Z5976,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2387 112),(R Z7305 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3449⟩,⟨⟨Z621,Z5197,Z621,Z621⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6324 u77 77),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u50 Z2747 50),(R Z7513 u89 89),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3710⟩,⟨⟨(R u83 Z1018 83),Z5340,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z2028,Z6692,Z2028,Z2028⟩,⟨(R Z2997 u114 114),Z7781,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4746⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4948,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u83 Z1406 83),Z5728,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u112 Z2269 112),(R (R Z6987 u89 89) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3264⟩,⟨⟨(R u74 Z486 74),Z5059,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u32 Z1580 32),Z6048,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),(R Z7365 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3522⟩,⟨⟨(R Z697 u10 10),Z5227,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1871,Z6374,Z1871,Z1871⟩,⟨(R Z2811 u53 53),(R Z7541 u118 118),(R Z2811 u53 53),(R Z2811 u53 53)⟩,Z3810⟩,⟨⟨Z1114,Z5376,Z1114,Z1114⟩,⟨(R u112 Z2074 112),(R Z6768 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3047 u115 115),Z7827,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4778⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4974,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1451 96),Z5752,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2313,Z7019,Z2313,Z2313⟩,Z3326⟩,⟨⟨Z513,Z5083,Z513,Z513⟩,⟨(R u32 Z1629 32),Z6136,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2474 112),(R Z7407 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3572⟩,⟨⟨(R Z771 u77 77),Z5262,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1923 u97 97),(R Z6520 u89 89),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2840,Z7565,Z2840,Z2840⟩,Z3858⟩,⟨⟨(R u83 Z1181 83),Z5476,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R Z2159 u10 10),Z6802,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3109,Z4854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z1203 32),Z5501,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u98 Z2170 98),(R Z6831 u89 89),(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z305,Z4981,Z305,Z305⟩,⟨Z1466,Z5809,Z1466,Z1466⟩,⟨Z2326,(R Z7030 u118 118),Z2326,Z2326⟩,Z3334⟩,⟨⟨Z531,Z5110,Z531,Z531⟩,⟨(R u32 Z1642 32),(R Z6152 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2480 112),(R (R Z7437 u77 77) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3614⟩,⟨⟨Z777,Z5267,Z777,Z777⟩,⟨(R Z1946 u34 34),Z6570,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u116 Z2872 116),(R Z7701 u89 89),(R u116 Z2872 116),(R u116 Z2872 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4921,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1255,Z5564,Z1255,Z1255⟩,⟨Z2205,Z6887,Z2205,Z2205⟩,Z3167⟩,⟨⟨(R Z351 u67 67),Z5004,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1520 32),Z5871,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2359 48),(R (R Z7123 u89 89) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3425⟩,⟨⟨(R Z560 u67 67),Z5167,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1658 96),Z6284,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7471 u77 77),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3668⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5298,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z2010,Z6642,Z2010,Z2010⟩,⟨(R u50 Z2966 50),(R (R Z7725 u89 89) u118 118),(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z3883⟩⟩,⟨⟨⟨Z194,Z4937,Z194,Z194⟩,⟨Z1360,Z5679,Z1360,Z1360⟩,⟨Z2240,Z6950,Z2240,Z2240⟩,Z3233⟩,⟨⟨Z405,Z5034,Z405,Z405⟩,⟨(R u96 Z1558 96),(R Z6012 u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2402 48),(R Z7315 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3456⟩,⟨⟨Z639,Z5205,Z639,Z639⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6340 u77 77),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u50 Z2752 50),(R Z7519 u89 89),(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z3733⟩,⟨⟨(R u21 Z1044 21),Z5355,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u48 Z2047 48),Z6710,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3009,(R Z7798 u118 118),Z3009,Z3009⟩,Z4759⟩⟩,⟨⟨⟨Z263,Z4956,Z263,Z263⟩,⟨(R u32 Z1420 32),Z5741,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2285 112),Z7002,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u74 Z495 74),Z5064,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1601 96),Z6074,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2436 112),Z7379,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3533⟩,⟨⟨Z735,Z5234,Z735,Z735⟩,⟨Z1899,Z6388,Z1899,Z1899⟩,⟨Z2822,(R Z7547 u118 118),Z2822,Z2822⟩,Z3825⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5397,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z6786 u77 77),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3055,(R Z7847 u118 118),Z3055,Z3055⟩,Z4783⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4897,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u32 Z1216 32),Z5534,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u98 (R u74 Z2177 74) 98),Z6848,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,Z3140⟩,⟨⟨Z320,Z4988,Z320,Z320⟩,⟨(R u21 Z1483 21),Z5833,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2335,(R (R Z7077 u77 77) u118 118),Z2335,Z2335⟩,Z3341⟩,⟨⟨Z536,Z5133,Z536,Z536⟩,⟨(R u96 Z1646 96),Z6162,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2484 112),(R (R Z7443 u77 77) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3618⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5271,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 Z1968 98),Z6586,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2927 113),(R Z7705 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3869⟩⟩,⟨⟨⟨Z154,Z4925,Z154,Z154⟩,⟨Z1307,Z5603,Z1307,Z1307⟩,⟨Z2223,Z6924,Z2223,Z2223⟩,Z3182⟩,⟨⟨Z356,Z5010,Z356,Z356⟩,⟨(R u32 Z1530 32),Z5942,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2363 48),Z7142,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3436⟩,⟨⟨Z565,Z5185,Z565,Z565⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z6296 u77 77),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z7480 u77 77) u118 118),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3677⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5306,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z2019,Z6652,Z2019,Z2019⟩,⟨Z2984,(R Z7729 u89 89),Z2984,Z2984⟩,Z4733⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4941,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1376,Z5706,Z1376,Z1376⟩,⟨(R u48 Z2248 48),Z6955,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3248⟩,⟨⟨(R u1 Z421 1),Z5044,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1572,Z6038,Z1572,Z1572⟩,⟨(R u48 Z2407 48),Z7319,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3467⟩,⟨⟨Z671,Z5216,Z671,Z671⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z6348 u77 77),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨Z2787,Z7532,Z2787,Z2787⟩,Z3758⟩,⟨⟨Z1095,Z5362,Z1095,Z1095⟩,⟨(R u112 Z2061 112),(R Z6726 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3031,(R Z7809 u118 118),Z3031,Z3031⟩,Z4763⟩⟩,⟨⟨⟨Z277,Z4967,Z277,Z277⟩,⟨(R u32 Z1431 32),Z5745,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2300,Z7008,Z2300,Z2300⟩,Z3319⟩,⟨⟨(R u74 Z504 74),Z5068,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1605 96),Z6094,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2461 48),(R Z7391 u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3555⟩,⟨⟨Z740,Z5247,Z740,Z740⟩,⟨Z1911,Z6398,Z1911,Z1911⟩,⟨Z2829,Z7551,Z2829,Z2829⟩,Z3830⟩,⟨⟨(R Z1147 u118 118),Z5417,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2130 u97 97),(R Z6791 u77 77),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R Z3077 u52 52),Z4808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4905,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1232 96),Z5541,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2189,Z6856,Z2189,Z2189⟩,Z3152⟩,⟨⟨Z329,Z4994,Z329,Z329⟩,⟨Z1489,Z5855,Z1489,Z1489⟩,⟨(R Z2345 u77 77),Z7088,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3388⟩,⟨⟨Z542,Z5141,Z542,Z542⟩,⟨(R u96 Z1650 96),Z6238,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R Z7458 u77 77),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3645⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5279,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1980,Z6602,Z1980,Z1980⟩,⟨(R Z2942 u89 89),(R Z7710 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3874⟩⟩,⟨⟨⟨Z184,Z4929,Z184,Z184⟩,⟨(R Z1330 u10 10),Z5624,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2231,(R (R Z6935 u77 77) u89 89),Z2231,Z2231⟩,(R Z3208 u118 118)⟩,⟨⟨Z372,Z5018,Z372,Z372⟩,⟨(R u32 Z1534 32),Z5966,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2377 112),(R Z7300 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3445⟩,⟨⟨(R Z591 u10 10),Z5193,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6318 u77 77),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7486 u77 77),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3704⟩,⟨⟨(R Z1015 u52 52),Z5310,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z2024,(R Z6684 u118 118),Z2024,Z2024⟩,⟨(R Z2993 u114 114),Z7775,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4742⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4945,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u83 Z1395 83),Z5721,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u48 Z2259 48),(R Z6983 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3260⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5056,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1576 32),(R Z6044 u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),(R Z7352 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3517⟩,⟨⟨(R Z693 u10 10),Z5221,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6367,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨Z2807,Z7537,Z2807,Z2807⟩,Z3762⟩,⟨⟨(R u21 Z1102 21),Z5373,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u112 Z2070 112),(R Z6743 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3041,(R Z7824 u118 118),Z3041,Z3041⟩,Z4770⟩⟩,⟨⟨⟨Z289,Z4971,Z289,Z289⟩,⟨(R u96 Z1445 96),Z5749,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2310,Z7015,Z2310,Z2310⟩,Z3323⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5072,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1624,Z6116,Z1624,Z1624⟩,⟨(R u48 Z2471 48),(R Z7403 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3561⟩,⟨⟨Z747,Z5259,Z747,Z747⟩,⟨(R Z1919 u97 97),(R Z6504 u89 89),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2836 u115 115),Z7561,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3854⟩,⟨⟨(R u21 Z1164 21),Z5460,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2135 u97 97),Z6798,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3101,Z4848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4910,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1241 96),Z5545,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2201,Z6865,Z2201,Z2201⟩,Z3156⟩,⟨⟨Z346,Z4999,Z346,Z346⟩,⟨(R (R Z1516 u77 77) u85 85),Z5864,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2349 48),Z7093,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3395⟩,⟨⟨Z550,Z5145,Z550,Z550⟩,⟨(R u96 Z1654 96),Z6262,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 Z2671 116),(R (R Z7463 u77 77) u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3661⟩,⟨⟨(R u50 Z903 50),Z5289,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1993,Z6622,Z1993,Z1993⟩,⟨Z2959,(R Z7715 u89 89),Z2959,Z2959⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4933,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u74 Z1350 74),Z5658,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2236,(R (R Z6941 u77 77) u118 118),Z2236,Z2236⟩,Z3225⟩,⟨⟨Z380,Z5029,Z380,Z380⟩,⟨(R u96 Z1548 96),(R Z5986 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2388 112),(R Z7306 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3451⟩,⟨⟨Z622,Z5198,Z622,Z622⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z6330 u77 77) u118 118),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨Z2748,(R Z7514 u89 89),Z2748,Z2748⟩,Z3712⟩,⟨⟨(R u116 (R u83 Z1019 83) 116),Z5342,(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨(R u48 Z2032 48),Z6696,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2998 u114 114),(R Z7787 u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4751⟩⟩,⟨⟨⟨Z247,Z4949,Z247,Z247⟩,⟨(R Z1409 u89 89),Z5730,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2273 112),(R Z6988 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u74 Z488 74),Z5060,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 Z1581 32),(R Z6058 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),Z7374,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3524⟩,⟨⟨(R u74 Z714 74),Z5230,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1873,Z6376,Z1873,Z1873⟩,⟨(R (R Z2813 u51 51) u53 53),Z7542,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3813⟩,⟨⟨Z1121,Z5377,Z1121,Z1121⟩,⟨Z2083,Z6772,Z2083,Z2083⟩,⟨(R Z3049 u115 115),Z7829,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4779⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4976,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1452 96),Z5771,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2314,Z7021,Z2314,Z2314⟩,Z3327⟩,⟨⟨Z517,Z5097,Z517,Z517⟩,⟨(R u32 Z1632 32),Z6138,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2475 112),(R Z7408 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3578⟩,⟨⟨(R Z772 u77 77),Z5263,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1924,(R Z6522 u89 89),Z1924,Z1924⟩,⟨Z2843,Z7566,Z2843,Z2843⟩,Z3859⟩,⟨⟨(R u83 Z1191 83),Z5484,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R (R Z2161 u10 10) u34 34),Z6803,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,Z3115,Z4857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u32 Z1209 32),Z5505,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u98 (R u74 Z2171 74) 98),(R (R Z6834 u89 89) u118 118),(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,Z3132⟩,⟨⟨Z308,Z4983,Z308,Z308⟩,⟨(R u21 Z1471 21),Z5813,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2327,Z7033,Z2327,Z2327⟩,Z3335⟩,⟨⟨Z532,Z5122,Z532,Z532⟩,⟨(R u96 Z1643 96),Z6156,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z7439 u77 77) u89 89) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5268,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1950 u34 34),Z6574,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2890 u118 118),(R Z7702 u89 89),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3864⟩⟩,⟨⟨⟨Z141,Z4922,Z141,Z141⟩,⟨(R (R Z1278 u17 17) u57 57),Z5586,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2208,(R Z6890 u89 89),Z2208,Z2208⟩,Z3175⟩,⟨⟨(R Z352 u67 67),Z5006,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1521 32),Z5872,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2360 48),(R Z7124 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3427⟩,⟨⟨(R Z562 u67 67),Z5178,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u98 Z1749 98),Z6288,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7472 u77 77),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3670⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5303,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z2015,Z6644,Z2015,Z2015⟩,⟨Z2978,(R (R Z7726 u89 89) u118 118),Z2978,Z2978⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4938,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1363,Z5692,Z1363,Z1363⟩,⟨Z2241,Z6951,Z2241,Z2241⟩,Z3234⟩,⟨⟨Z406,Z5035,Z406,Z406⟩,⟨(R u96 Z1559 96),Z6020,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2403 48),Z7316,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3460⟩,⟨⟨Z640,Z5211,Z640,Z640⟩,⟨Z1818,(R Z6342 u77 77),Z1818,Z1818⟩,⟨(R u50 Z2753 50),(R Z7520 u89 89),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3739⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5356,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u48 Z2048 48),Z6713,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3018,Z7799,Z3018,Z3018⟩,Z4760⟩⟩,⟨⟨⟨Z267,Z4958,Z267,Z267⟩,⟨(R u32 Z1425 32),Z5742,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2286 112),(R Z7004 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u74 Z497 74),Z5065,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1602 96),Z6076,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2437 112),Z7382,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3536⟩,⟨⟨Z736,Z5236,Z736,Z736⟩,⟨Z1900,Z6389,Z1900,Z1900⟩,⟨Z2823,Z7548,Z2823,Z2823⟩,Z3826⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5403,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R Z6788 u77 77) u118 118),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3056,(R Z7848 u118 118),Z3056,Z3056⟩,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4900,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1218 32),Z5537,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u98 Z2179 98),Z6849,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3141⟩,⟨⟨Z321,Z4991,Z321,Z321⟩,⟨(R u21 Z1484 21),Z5837,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2338,(R Z7084 u89 89),Z2338,Z2338⟩,Z3375⟩,⟨⟨Z538,Z5138,Z538,Z538⟩,⟨(R u96 Z1647 96),Z6166,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2485 112),(R Z7453 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3619⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5272,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1974 u118 118),Z6588,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2930 113),(R (R Z7707 u89 89) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3870⟩⟩,⟨⟨⟨Z156,Z4926,Z156,Z156⟩,⟨Z1311,Z5607,Z1311,Z1311⟩,⟨Z2227,(R Z6927 u118 118),Z2227,Z2227⟩,Z3184⟩,⟨⟨Z357,Z5011,Z357,Z357⟩,⟨(R u32 Z1531 32),Z5951,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2364 48),(R Z7293 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3437⟩,⟨⟨Z574,Z5186,Z574,Z574⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z6306 u77 77) u89 89),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2718 113),(R (R Z7481 u77 77) u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3699⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5307,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z2020,(R Z6676 u118 118),Z2020,Z2020⟩,⟨Z2985,(R Z7732 u89 89),Z2985,Z2985⟩,Z4734⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4942,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1379,Z5707,Z1379,Z1379⟩,⟨(R u48 Z2249 48),Z6956,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3249⟩,⟨⟨(R u1 Z423 1),Z5046,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1573 32),Z6040,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2408 48),(R Z7344 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3510⟩,⟨⟨Z679,Z5217,Z679,Z679⟩,⟨(R u98 Z1848 98),(R Z6358 u89 89),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2795,(R Z7534 u118 118),Z2795,Z2795⟩,Z3759⟩,⟨⟨(R u21 Z1096 21),Z5363,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u112 Z2064 112),(R Z6733 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3032,Z7814,Z3032,Z3032⟩,Z4764⟩⟩,⟨⟨⟨Z281,Z4968,Z281,Z281⟩,⟨(R u32 Z1432 32),Z5746,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2305,Z7009,Z2305,Z2305⟩,Z3320⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5069,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1606 96),Z6106,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2463 48),Z7392,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3557⟩,⟨⟨Z741,Z5253,Z741,Z741⟩,⟨Z1912,Z6400,Z1912,Z1912⟩,⟨Z2833,(R Z7557 u118 118),Z2833,Z2833⟩,Z3831⟩,⟨⟨Z1148,Z5453,Z1148,Z1148⟩,⟨(R Z2131 u97 97),(R Z6792 u77 77),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R Z3078 u52 52),Z4811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4907,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1235 96),Z5542,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2192,(R Z6858 u118 118),Z2192,Z2192⟩,Z3153⟩,⟨⟨Z336,Z4995,Z336,Z336⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5856,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R Z2346 u77 77),(R Z7090 u118 118),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3392⟩,⟨⟨Z544,Z5142,Z544,Z544⟩,⟨(R u96 Z1651 96),(R Z6250 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7459 u77 77),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3647⟩,⟨⟨Z883,Z5281,Z883,Z883⟩,⟨Z1981,Z6604,Z1981,Z1981⟩,⟨Z2946,(R Z7711 u89 89),Z2946,Z2946⟩,Z3875⟩⟩,⟨⟨⟨Z185,Z4930,Z185,Z185⟩,⟨(R Z1333 u10 10),Z5649,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2232,(R Z6937 u77 77),Z2232,Z2232⟩,(R Z3210 u118 118)⟩,⟨⟨Z377,Z5019,Z377,Z377⟩,⟨(R u32 Z1535 32),(R Z5970 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2378 112),(R (R Z7302 u77 77) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3446⟩,⟨⟨(R u74 Z593 74),Z5195,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1787 u33 33),(R Z6320 u77 77),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u50 Z2745 50),(R Z7487 u77 77),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3706⟩,⟨⟨(R u83 Z1016 83),Z5312,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z2025,(R Z6686 u118 118),Z2025,Z2025⟩,⟨(R Z2994 u114 114),(R Z7777 u118 118),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4743⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4946,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u83 Z1403 83),Z5723,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u48 Z2260 48),(R Z6984 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3261⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5057,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1578 32),Z6046,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),Z7362,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3519⟩,⟨⟨(R Z694 u10 10),Z5224,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6368,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R (R Z2809 u51 51) u53 53),Z7538,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3763⟩,⟨⟨(R u21 Z1104 21),Z5374,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u112 Z2071 112),(R Z6764 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3044,(R Z7825 u118 118),Z3044,Z3044⟩,Z4773⟩⟩,⟨⟨⟨Z293,Z4972,Z293,Z293⟩,⟨(R u96 Z1446 96),Z5750,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2311,(R Z7017 u118 118),Z2311,Z2311⟩,Z3324⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5077,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1627 32),(R Z6126 u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2472 112),(R Z7404 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3564⟩,⟨⟨Z748,Z5260,Z748,Z748⟩,⟨(R Z1920 u97 97),(R Z6506 u89 89),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2838 u115 115),Z7563,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3855⟩,⟨⟨(R Z1173 u19 19),Z5462,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2136,Z6799,Z2136,Z2136⟩,Z3105,Z4850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4911,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1242 96),Z5546,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2202,Z6868,Z2202,Z2202⟩,Z3157⟩,⟨⟨(R Z347 u67 67),Z5000,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5865,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2350 48),Z7094,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3397⟩,⟨⟨Z554,Z5146,Z554,Z554⟩,⟨(R u96 Z1655 96),(R Z6274 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 Z2672 116),(R Z7465 u77 77),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3663⟩,⟨⟨Z920,Z5290,Z920,Z920⟩,⟨Z1996,(R Z6636 u118 118),Z1996,Z1996⟩,⟨Z2962,(R Z7717 u89 89),Z2962,Z2962⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4934,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u74 Z1352 74),Z5661,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2237,(R Z6943 u77 77),Z2237,Z2237⟩,Z3226⟩,⟨⟨Z401,Z5030,Z401,Z401⟩,⟨(R u96 Z1549 96),Z5994,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2389 112),(R Z7309 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3452⟩,⟨⟨Z628,Z5199,Z628,Z628⟩,⟨Z1796,(R (R Z6332 u77 77) u118 118),Z1796,Z1796⟩,⟨Z2749,(R Z7515 u89 89),Z2749,Z2749⟩,Z3716⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),Z5344,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨(R u48 Z2039 48),Z6700,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2999,(R Z7788 u118 118),Z2999,Z2999⟩,Z4753⟩⟩,⟨⟨⟨Z258,Z4950,Z258,Z258⟩,⟨Z1413,Z5731,Z1413,Z1413⟩,⟨(R u112 Z2275 112),(R Z6990 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u74 Z489 74),Z5061,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1582 32),(R Z6060 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),Z7375,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3525⟩,⟨⟨(R u74 Z715 74),Z5231,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6384 u118 118),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2815,Z7543,Z2815,Z2815⟩,Z3820⟩,⟨⟨Z1133,Z5379,Z1133,Z1133⟩,⟨Z2084,(R Z6779 u77 77),Z2084,Z2084⟩,⟨(R Z3050 u115 115),Z7831,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4780⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4977,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1456 96),Z5776,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2315,(R Z7027 u118 118),Z2315,Z2315⟩,Z3328⟩,⟨⟨Z518,Z5100,Z518,Z518⟩,⟨(R u32 Z1633 32),Z6140,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2476 112),(R Z7409 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3579⟩,⟨⟨(R Z773 u77 77),Z5264,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1927,(R Z6524 u89 89),Z1927,Z1927⟩,⟨Z2844,(R Z7697 u89 89),Z2844,Z2844⟩,Z3860⟩,⟨⟨(R u83 Z1192 83),Z5486,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R (R Z2162 u10 10) u34 34),Z6804,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3121,Z4858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25117 ok25117)
