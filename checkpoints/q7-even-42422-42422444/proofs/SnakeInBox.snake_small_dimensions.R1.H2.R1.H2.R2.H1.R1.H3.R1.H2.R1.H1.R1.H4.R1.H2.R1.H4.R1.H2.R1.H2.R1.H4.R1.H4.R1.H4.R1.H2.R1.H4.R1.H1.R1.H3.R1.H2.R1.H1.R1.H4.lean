import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s16148 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 882794047985975322) (lf 1138821) (lf 1138821)) (node (lf 3825655833) (lf 945864778902454310) (lf 3825655833) (lf 3825655833)) (lf 6376087583) (lf 1135014318951071772)) (node (node (lf 6346382602072256233604) (lf 1157560360539963508) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1614019) (lf 1974481) (lf 7822131139562495524888)) (node (node (lf 1253401) (lf 9076707886164538376200) (lf 1253401) (lf 1253401)) (lf 131405666967751) (lf 1056889) (lf 9372080991117006307372)) (node (node (lf 12081004712) (lf 108856349114388) (lf 12081004712) (lf 12081004712)) (lf 119311441649815) (lf 3162443) (lf 945844441561317384))) (node (node (node (lf 581641) (lf 111061479538726) (lf 581641) (lf 581641)) (node (lf 32439015923739) (lf 1098987168514752554) (lf 32439015923739) (lf 32439015923739)) (lf 106390194915959185433296928) (lf 900827140340645946)) (node (node (lf 96217938911371) (lf 74769609424904) (lf 96217938911371) (lf 96217938911371)) (lf 5839118407) (lf 1135043461982863540) (lf 9371909843336049639448)) (node (node (lf 1270064576834289691) (lf 78067875872782) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 5436448785) (lf 3408145) (lf 8043618184630142189620)) (node (node (lf 163831125229611) (lf 891795194289405974) (lf 163831125229611) (lf 163831125229611)) (lf 8120901717) (lf 3490139) (lf 1157507577135939598))) (node (node (node (lf 110511187435657) (lf 108862456250418) (lf 110511187435657) (lf 110511187435657)) (lf 4228341815) (lf 1990851) (lf 1144046259834699888)) (node (node (lf 7674638256168252850316) (lf 7231817306008113594376) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 13490495625) (lf 16712130805) (lf 8043591149838238384156)) (node (node (lf 85837127663781805736280084) (lf 9076491716680959082510) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 185823505580115) (lf 3391773) (lf 9298276005921082507318)) (node (node (lf 3288719405) (lf 882790193923702810) (lf 3288719405) (lf 3288719405)) (lf 52232909840411) (lf 3408249) (lf 88520752545812))) (node (node (node (lf 24740957921293) (lf 909835987185123398) (lf 24740957921293) (lf 24740957921293)) (lf 96718788214909369626001440) (lf 16107798700) (lf 7822203192758487072784)) (node (node (lf 47830836387863) (lf 1098953083654062088) (lf 47830836387863) (lf 47830836387863)) (lf 100344237589254090412032012) (lf 14020102025498824769596) (lf 6862999530218191224862)) (node (node (lf 122606218076303) (lf 7748524301755060109326) (lf 122606218076303) (lf 122606218076303)) (lf 102762974726248130400632852) (lf 3195187) (lf 9372081014206750490710)) (node (node (lf 64324987412501) (lf 134148203560998) (lf 64324987412501) (lf 64324987412501)) (lf 8389369941) (lf 878287698908119056) (lf 88520752709654)))) (node (node (node (node (lf 1597579) (lf 1071945232335880218) (lf 1597579) (lf 1597579)) (node (lf 8120639529) (lf 945866977925742630) (lf 8120639529) (lf 8120639529)) (lf 6375989279) (lf 878297596123529256)) (node (node (lf 7527046286980775231620) (lf 7305541231908302716936) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1613893) (lf 2023667) (lf 7600842268271616311320)) (node (node (lf 84628054252200188107194376) (lf 9003083039456151584776) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 131405532717199) (lf 2105593) (lf 7600896323561772761134)) (node (node (lf 30239724216359) (lf 134148203626516) (lf 30239724216359) (lf 30239724216359)) (lf 122609976533143) (lf 3293515) (lf 141296639574028))) (node (node (node (lf 319511) (lf 141303216980006) (lf 319511) (lf 319511)) (node (lf 4094124061) (lf 891820483057057842) (lf 4094124061) (lf 4094124061)) (lf 2105567) (lf 1135014320964337722)) (node (node (lf 927828394321764490) (lf 1098953083653881864) (lf 927828394321764490) (lf 927828394321764490)) (lf 117661167575234) (lf 69826975031351) (lf 6346391615862070296604)) (node (node (lf 102814874558603) (lf 1071934784021889038) (lf 102814874558603) (lf 102814874558603)) (lf 14027448525) (lf 3178773) (lf 9372080995515052818484)) (node (node (lf 1450157) (lf 7748524306153106620438) (lf 1450157) (lf 1450157)) (lf 14564384981) (lf 3440993) (lf 141296773939214))) (node (node (node (lf 900803498022609028) (lf 134151224066098) (lf 900803498022609028) (lf 900803498022609028)) (lf 4228243487) (lf 16712081577) (lf 6346364587667236257808)) (node (node (lf 14161207443) (lf 9002704737087451774984) (lf 14161207443) (lf 14161207443)) (lf 50033081294923) (lf 17114833139) (lf 9371765730346996776988)) (node (node (lf 990895282853224602) (lf 891790796242862094) (lf 990895282853224602) (lf 990895282853224602)) (lf 120410819158163) (lf 3440927) (lf 9372026955618059157562)) (node (node (lf 3288670225) (lf 7305793443383040573466) (lf 3288670225) (lf 3288670225)) (lf 14832853203) (lf 3539321) (lf 10804936724))) (node (node (node (lf 1207006483456327693) (lf 1157555959406379078) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 2105535) (lf 69826572574799) (lf 9372026932528314974224)) (node (node (lf 47832447049751) (lf 909801896485994504) (lf 47832447049751) (lf 47832447049751)) (lf 14832738507) (lf 2072765) (lf 7379517371482252951582)) (node (node (lf 8191210140627843072142) (lf 82466190835732) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9003002018649834406084) (lf 3326259) (lf 9372081028500401651824)) (node (node (lf 1499191) (lf 111055640870950) (lf 1499191) (lf 1499191)) (lf 8389369885) (lf 900827137522073616) (lf 882794047717539862)))) (node (node (node (node (lf 1122437) (lf 10804871206) (lf 1122437) (lf 1122437)) (node (lf 12416639129) (lf 1099009158747635750) (lf 12416639129) (lf 12416639129)) (lf 17114587355) (lf 954870335063883822)) (node (node (lf 3154255887) (lf 639585917232857096) (lf 3154255887) (lf 3154255887)) (lf 117111747322053) (lf 8389599349) (lf 7379517368183718068248)) (node (node (lf 972878685320454280) (lf 76968632827916) (lf 972878685320454280) (lf 972878685320454280)) (lf 8781650092566125297862) (lf 3416479) (lf 9150512897748741242926)) (node (node (lf 1333096279248805896) (lf 82466727837718) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 9076798002144061571222) (lf 3162451) (lf 88520081588236))) (node (node (node (lf 1677860873) (lf 141300398063658) (lf 1677860873) (lf 1677860873)) (node (lf 12685107381) (lf 1098987168514752562) (lf 12685107381) (lf 12685107381)) (lf 2105565) (lf 963882483530252364)) (node (node (lf 1187857) (lf 7231799291609604079624) (lf 1187857) (lf 1187857)) (lf 12101460473106039078920) (lf 136905775538391) (lf 7600770212876601507868)) (node (node (lf 8043492070650799079562) (lf 675618012249899022) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 14027432137) (lf 3424537) (lf 7896134305132256542774)) (node (node (lf 1433647) (lf 84665214222362) (lf 1433647) (lf 1433647)) (lf 14564368585) (lf 3285391) (lf 882794047180668942))) (node (node (node (lf 9597722763) (lf 909834887673495620) (lf 9597722763) (lf 9597722763)) (lf 12819325087) (lf 16644964520) (lf 7822104113566684741648)) (node (node (lf 46731190542357) (lf 882780298319020040) (lf 46731190542357) (lf 46731190542357)) (lf 120410416455883) (lf 139654890143962) (lf 7822347314543632957468)) (node (node (lf 52228882915351) (lf 1098956382188912654) (lf 52228882915351) (lf 52228882915351)) (lf 8929206034056095482002) (lf 3195179) (lf 9298113888429124780108)) (node (node (lf 11879686289) (lf 9002902905366661087258) (lf 11879686289) (lf 11879686289)) (lf 14967070875) (lf 3391869) (lf 115459526115348))) (node (node (node (lf 112709673787531) (lf 1098989370558283850) (lf 112709673787531) (lf 112709673787531)) (lf 2105533) (lf 140203907735759) (lf 6641530511643681980440)) (node (node (lf 100615985504407) (lf 7748515291257270468616) (lf 100615985504407) (lf 100615985504407)) (lf 14832738445) (lf 17114783983) (lf 9150566932148176764958)) (node (node (lf 270353) (lf 3355754516) (lf 270353) (lf 270353)) (lf 1098999269653364932) (lf 3408193) (lf 141296371138568)) (node (node (lf 93696104730989123407757334) (lf 135247849472038) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14832804045) (lf 878304192119652376) (lf 945844442500841494)))) (node (node (node (node (lf 1613957) (lf 107760797122598) (lf 1613957) (lf 1613957)) (node (lf 16711622825) (lf 945863679390810154) (lf 16711622825) (lf 16711622825)) (lf 17114587343) (lf 954870335600754742)) (node (node (lf 3154370575) (lf 9002650693891923230728) (lf 3154370575) (lf 3154370575)) (lf 954873085387358340) (lf 66528305913909) (lf 9371765728147973521432)) (node (node (lf 50031738724379) (lf 945832893064986636) (lf 50031738724379) (lf 50031738724379)) (lf 5436465225) (lf 3383707) (lf 9371900848231422787630)) (node (node (lf 1515689) (lf 945838390623125526) (lf 1515689) (lf 1515689)) (lf 5973401673) (lf 3293523) (lf 1098966829160628236))) (node (node (node (lf 40134926082057) (lf 134151224066090) (lf 40134926082057) (lf 40134926082057)) (node (lf 16980091061) (lf 9076897071433748742214) (lf 16980091061) (lf 16980091061)) (lf 1777825) (lf 963886881576763476)) (node (node (lf 82209907429036952849072140) (lf 9002686722688942260232) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 14027399367) (lf 1144050661371592886) (lf 7822203199355556839452)) (node (node (lf 8043618172539877081226) (lf 9076473702282449567758) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1728595) (lf 3162395) (lf 9371900852629469298742)) (node (node (lf 61026049810447) (lf 909811792090546202) (lf 61026049810447) (lf 61026049810447)) (lf 16711884953) (lf 3482023) (lf 945844441963970574))) (node (node (node (lf 13624270987) (lf 1157555959272161348) (lf 13624270987) (lf 13624270987)) (lf 17114325151) (lf 16174915757) (lf 6346391609265000529936)) (node (node (lf 1243039680132513813) (lf 1098953083654029320) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 981896882577490058) (lf 139654218858682) (lf 9150566931048665137180)) (node (node (lf 86441664369572614550765582) (lf 1098956382188945422) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 64327135158341) (lf 3326251) (lf 9372026969911710318676)) (node (node (lf 168228903354419) (lf 107756703268902) (lf 168228903354419) (lf 168228903354419)) (lf 14698504347) (lf 3359103) (lf 141303753916436))) (node (node (node (lf 95118293049477) (lf 1157560358258262098) (lf 95118293049477) (lf 95118293049477)) (lf 1450145) (lf 1144046262788145326) (lf 6420178589958019465240)) (node (node (lf 963857191877664914) (lf 7453376393276635529224) (lf 963857191877664914) (lf 963857191877664914)) (lf 43435743043599) (lf 9445881518900173848766) (lf 9372026945722454507560)) (node (node (lf 1319057) (lf 115454224154644) (lf 1319057) (lf 1319057)) (lf 65426781003847) (lf 3293509) (lf 141296371286024)) (node (node (lf 135252279746710) (lf 1071964470836232230) (lf 135252279746710) (lf 135252279746710)) (lf 1826911) (lf 878304192388087836) (lf 1157559254720086038))))) (node (node (node (node (node (lf 1204357) (lf 891801247240732698) (lf 1204357) (lf 1204357)) (node (lf 8120639543) (lf 1071965570347876390) (lf 8120639543) (lf 8120639543)) (lf 6376054863) (lf 878294296917508126)) (node (node (lf 7526974222789667537028) (lf 5534653800828964536328) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1630403) (lf 16577896691) (lf 9297870665461944008728)) (node (node (lf 13745439023113) (lf 8781596009781667708936) (lf 13745439023113) (lf 13745439023113)) (lf 114912858267791) (lf 1056881) (lf 7822239238048180518958)) (node (node (lf 11544100996) (lf 115454224187412) (lf 11544100996) (lf 11544100996)) (lf 135804116164807) (lf 3195211) (lf 1157540562082611208))) (node (node (node (lf 188431) (lf 141300800765990) (lf 188431) (lf 188431)) (node (lf 12685107355) (lf 1107994367903711274) (lf 12685107355) (lf 12685107355)) (lf 1827037) (lf 918841538850160698)) (node (node (lf 113811198697611) (lf 882780298318872584) (lf 113811198697611) (lf 113811198697611)) (lf 1468220762757857351) (lf 1135041812513849524) (lf 9372026936926361485336)) (node (node (lf 87421711769747) (lf 78068144308238) (lf 87421711769747) (lf 87421711769747)) (lf 7583965257) (lf 3440913) (lf 7822347327737772490804)) (node (node (lf 1417261) (lf 945838390623158294) (lf 1417261) (lf 1417261)) (lf 8120901705) (lf 3318163) (lf 725164211931660302))) (node (node (node (lf 110512261177481) (lf 111061479538738) (lf 110512261177481) (lf 110512261177481)) (lf 4228341791) (lf 1982658) (lf 1144052856904466556)) (node (node (lf 7674638256168252850312) (lf 7305604282303086018568) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 14027399305) (lf 16712114393) (lf 9371756723147742019612)) (node (node (lf 85837127663781805736280076) (lf 78068144455694) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 185823505596499) (lf 3490077) (lf 9372062982216054931510)) (node (node (lf 3288719377) (lf 891797393312661530) (lf 3288719377) (lf 3288719377)) (lf 50033349713947) (lf 3424633) (lf 141297310679060))) (node (node (node (lf 42333143965709) (lf 1157536168196784198) (lf 42333143965709) (lf 42333143965709)) (lf 1564861) (lf 16913105068) (lf 7822230214356251344912)) (node (node (lf 3691192343) (lf 1107960283043020808) (lf 3691192343) (lf 3691192343)) (lf 14027432139) (lf 2072821) (lf 7822230222052832739358)) (node (node (lf 105014031999119) (lf 8781541969884674048014) (lf 105014031999119) (lf 105014031999119)) (lf 134704470319301) (lf 3227955) (lf 9372026973210245202010)) (node (node (lf 16443187381) (lf 135247849406502) (lf 16443187381) (lf 16443187381)) (lf 6241820701) (lf 878288798419763216) (lf 141297310842902)))) (node (node (node (node (lf 1597587) (lf 1098966830100152346) (lf 1597587) (lf 1597587)) (node (lf 8120639513) (lf 1098989367538040870) (lf 8120639513) (lf 8120639513)) (lf 8523603999) (lf 900827139132686376)) (node (node (lf 7527046286980976582788) (lf 9002641686692668473352) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 5167980613) (lf 16577880275) (lf 6862999526919656341528)) (node (node (lf 119307280507017) (lf 9076897037348888281096) (lf 119307280507017) (lf 119307280507017)) (lf 131406606491847) (lf 2105585) (lf 8855274920576303972398)) (node (node (lf 3691323431) (lf 1098987168514752532) (lf 3691323431) (lf 3691323431)) (lf 135804116066455) (lf 3342667) (lf 725162012774154252))) (node (node (node (lf 581655) (lf 134151224066086) (lf 581655) (lf 581655)) (node (lf 8389107771) (lf 909834881834975282) (lf 8389107771) (lf 8389107771)) (lf 1826977) (lf 954873085252239432)) (node (node (lf 927837190414786698) (lf 1107960283042840584) (lf 927837190414786698) (lf 927837190414786698)) (lf 117661570228418) (lf 1684415537923153974) (lf 6641539521041959993372)) (node (node (lf 102815008776331) (lf 1098956382188765198) (lf 102815008776331) (lf 102815008776331)) (lf 14027448521) (lf 3293461) (lf 8043618185729653817398)) (node (node (lf 12684992653) (lf 8781541974282720559126) (lf 12684992653) (lf 12684992653)) (lf 14564384969) (lf 3514795) (lf 88520215838734))) (node (node (node (lf 900812294115631236) (lf 141303619682354) (lf 900812294115631236) (lf 900812294115631236)) (lf 8523341871) (lf 16174882985) (lf 6420151563962208682000)) (node (node (lf 14161240211) (lf 9076491713382424199176) (lf 14161240211) (lf 14161240211)) (lf 181424653697099) (lf 16980336827) (lf 9150422815860589019164)) (node (node (lf 8117414157133615939724) (lf 909805195020779534) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 133604958691475) (lf 3211559) (lf 9372080998813587701818)) (node (node (lf 7583703057) (lf 7453367395972985421850) (lf 7583703057) (lf 7583703057)) (lf 14832853195) (lf 3187075) (lf 17247387668))) (node (node (node (lf 1207006484530069517) (lf 1098987171535028294) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 1548473) (lf 69826572574767) (lf 9372080975723843518480)) (node (node (lf 87421443301523) (lf 1098953083654127624) (lf 87421443301523) (lf 87421443301523)) (lf 13758980237) (lf 16980549853) (lf 7600878300367170224158)) (node (node (lf 270367) (lf 82466727706644) (lf 270367) (lf 270367)) (lf 990910679573217476) (lf 3359031) (lf 9372081032898448162936)) (node (node (lf 30239992635415) (lf 115454224252966) (lf 30239992635415) (lf 30239992635415)) (lf 14832853205) (lf 954870333050617872) (lf 891801246972297238)))) (node (node (node (node (lf 13221568645) (lf 17247322150) (lf 13221568645) (lf 13221568645)) (node (lf 12416622761) (lf 1108019656671526950) (lf 12416622761) (lf 12416622761)) (lf 14967070879) (lf 963877534318641198)) (node (node (lf 25840603766799) (lf 7231763262812585050120) (lf 25840603766799) (lf 25840603766799)) (lf 112713432342661) (lf 68727597867093) (lf 7600878297068635340824)) (node (node (lf 1269787) (lf 76969169698828) (lf 1269787) (lf 1269787)) (lf 8191291231262545068174) (lf 3449251) (lf 9298086850338686091310)) (node (node (lf 11879653513) (lf 882787994900414486) (lf 11879653513) (lf 11879653513)) (lf 9076770979996205891734) (lf 3195219) (lf 88520081686540))) (node (node (node (lf 22541666230281) (lf 108862456250410) (lf 22541666230281) (lf 22541666230281)) (node (lf 12685107357) (lf 1098989367538040882) (lf 12685107357) (lf 12685107357)) (lf 1810593) (lf 1135019269370642508)) (node (node (lf 9346855575561) (lf 7305586267904576503816) (lf 9346855575561) (lf 9346855575561)) (lf 119310502125765) (lf 135805995245751) (lf 7822131141761518780444)) (node (node (lf 8043618172539944263826) (lf 7305586271203111387150) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 14027432081) (lf 3473689) (lf 7896161326730020814902)) (node (node (lf 34637770743847) (lf 84665751093274) (lf 34637770743847) (lf 34637770743847)) (lf 16711885013) (lf 3309935) (lf 891801246435426318))) (node (node (node (lf 10403029131) (lf 945863684692525124) (lf 10403029131) (lf 10403029131)) (lf 17114325179) (lf 16107765928) (lf 5829873768000938803216)) (node (node (lf 46732801155093) (lf 891787497707978760) (lf 46732801155093) (lf 46732801155093)) (lf 113813212455051) (lf 139654890143930) (lf 8043735265026314502172)) (node (node (lf 86440483642843358226989070) (lf 1107963581577871374) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 1744981) (lf 3244331) (lf 9372081008709192351820)) (node (node (lf 16174686381) (lf 7748542322750639390746) (lf 16174686381) (lf 16174686381)) (lf 14698569931) (lf 3416479) (lf 141301337702420))) (node (node (node (lf 112710479093899) (lf 1098993768604794962) (lf 112710479093899) (lf 112710479093899)) (lf 1515697) (lf 139654084813006) (lf 6715317487938654404632)) (node (node (lf 118208171548823) (lf 8781532959386884407304) (lf 118208171548823) (lf 118208171548823)) (lf 8117504253868195217548) (lf 17114783935) (lf 9372026940224896368670)) (node (node (lf 1319071) (lf 107756703236116) (lf 1319071) (lf 1319071)) (lf 1098999269854716100) (lf 3473729) (lf 725162012505718792)) (node (node (lf 104465954168982) (lf 891820483057057830) (lf 104465954168982) (lf 104465954168982)) (lf 14832803997) (lf 900827138058944536) (lf 1157540563022135318)))) (node (node (node (node (lf 122889) (lf 141300398063654) (lf 122889) (lf 122889)) (node (lf 16711622809) (lf 1098986069003108394) (lf 16711622809) (lf 16711622809)) (lf 778329) (lf 963877534855512118)) (node (node (lf 43433863667727) (lf 675614712372822024) (lf 43433863667727) (lf 43433863667727)) (lf 954875284410613892) (lf 68727329169461) (lf 7822257240352062128152)) (node (node (lf 50031738740763) (lf 1098955282677284876) (lf 50031738740763) (lf 50031738740763)) (lf 7583965263) (lf 3178765) (lf 9372026949020989390894)) (node (node (lf 1384585) (lf 1098960780235423766) (lf 1384585) (lf 1384585)) (lf 8120901719) (lf 3342675) (lf 88520215658510))) (node (node (node (lf 110510650499205) (lf 141303619682346) (lf 110510650499205) (lf 110510650499205)) (node (lf 12684992669) (lf 9076897078030818508882) (lf 12684992669) (lf 12684992669)) (lf 2105553) (lf 1135023667417153620)) (node (node (lf 82209907429036952849072136) (lf 9076473698983914684424) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 14564270279) (lf 2039929) (lf 6862999529118679597084)) (node (node (lf 1286173) (lf 693632410490978318) (lf 1286173) (lf 1286173)) (lf 50033618231379) (lf 3244315) (lf 8855401025763917086774)) (node (node (lf 61026049777679) (lf 945840589646381082) (lf 61026049777679) (lf 61026049777679)) (lf 1794139) (lf 3506545) (lf 1071945231530573838))) (node (node (node (lf 13624369291) (lf 1098986072023400516) (lf 13624369291) (lf 13624369291)) (lf 516145) (lf 16980222125) (lf 7526983229984559317008)) (node (node (lf 1237015) (lf 882780298319052808) (lf 1237015) (lf 1237015)) (lf 981897982089117834) (lf 1711438235534524508) (lf 9372026939125384740892)) (node (node (lf 87421577519247) (lf 1107963581577904142) (lf 87421577519247) (lf 87421577519247)) (lf 46734814781461) (lf 3375405) (lf 9372081013107238862932)) (node (node (lf 168229171789875) (lf 108856349114406) (lf 168229171789875) (lf 168229171789875)) (lf 8191345281055680184474) (lf 3383707) (lf 725164212468531222))) (node (node (node (lf 112710479093893) (lf 1099009161767583854) (lf 112710479093893) (lf 112710479093893)) (lf 2105521) (lf 1974385) (lf 6641539518842936737816)) (node (node (lf 963870386017198226) (lf 7748524298456525225992) (lf 963870386017198226) (lf 963870386017198226)) (lf 61028197556239) (lf 2105473) (lf 9372080988917983051816)) (node (node (lf 12148121769) (lf 134148203528212) (lf 12148121769) (lf 12148121769)) (lf 47834326425623) (lf 3342661) (lf 88519813251080)) (node (node (lf 1107989974287310998) (lf 1098986069003108390) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 6376087639) (lf 900827138327379996) (lf 1157560354231730198))))) (node (node (node (node (node (lf 1597573) (lf 909815645750247450) (lf 1597573) (lf 1597573)) (node (lf 8120639541) (lf 1098987168514752550) (lf 8120639541) (lf 8120639541)) (lf 6376054815) (lf 927848736225869854)) (node (node (lf 7527046280383705464964) (lf 630578717172793352) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1663171) (lf 2007283) (lf 9371657641756916432920)) (node (node (lf 84628054252200188107210772) (lf 9002956938666584981512) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 131405532717255) (lf 2105599) (lf 9150404811357684154414)) (node (node (lf 12080971908) (lf 134148203560980) (lf 12080971908) (lf 12080971908)) (lf 118211661586583) (lf 3244363) (lf 1098966828892192776))) (node (node (node (lf 319503) (lf 115459526115366) (lf 319503) (lf 319503)) (node (lf 12819325083) (lf 1098989367538040874) (lf 12819325083) (lf 12819325083)) (lf 1827033) (lf 927848738104918074)) (node (node (lf 113811198828687) (lf 891787497707831304) (lf 113811198828687) (lf 113811198828687)) (lf 118211393167559) (lf 1135043461982617780) (lf 9372062965723380514840)) (node (node (lf 102814874558611) (lf 891790796242714638) (lf 102814874558611) (lf 102814874558611)) (lf 5436416017) (lf 3490065) (lf 9150539922645040398388)) (node (node (lf 1351112876781576204) (lf 1098960780235456534) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 5973286937) (lf 3375457) (lf 1157509776159227918))) (node (node (node (lf 110512261243017) (lf 115459526115378) (lf 110512261243017) (lf 110512261243017)) (lf 4228309039) (lf 958533) (lf 5756068777307456864272)) (node (node (lf 7674638256168252833928) (lf 7453178234893030866952) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7969930299079227113608) (lf 16712114361) (lf 6863008536317934354460)) (node (node (lf 121506572230797) (lf 78068681326606) (lf 121506572230797) (lf 121506572230797)) (lf 120410953392339) (lf 3359007) (lf 9372080996614564446262)) (node (node (lf 3288702993) (lf 1098962979258712090) (lf 3288702993) (lf 3288702993)) (lf 12765570287955624935450) (lf 3449251) (lf 141297579147284))) (node (node (node (lf 42334217707533) (lf 945864784204152902) (lf 42334217707533) (lf 42334217707533)) (lf 1564857) (lf 138554572898476) (lf 7822338300747308433424)) (node (node (lf 47832447000599) (lf 882780298319118344) (lf 47832447000599) (lf 47832447000599)) (lf 13758980293) (lf 16980549853) (lf 8043591150937750011934)) (node (node (lf 8191210140627843104918) (lf 9002956941965119864846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 134704738771141) (lf 3277107) (lf 9372081016405773746266)) (node (node (lf 16443220149) (lf 107756703334438) (lf 16443220149) (lf 16443220149)) (lf 8389369933) (lf 878294295977984016) (lf 88520752775190)))) (node (node (node (node (lf 106662426919044) (lf 1157559254988521498) (lf 106662426919044) (lf 106662426919044)) (node (lf 12416639157) (lf 1107996566926999590) (lf 12416639157) (lf 12416639157)) (lf 14967070935) (lf 954870334661230632)) (node (node (lf 1171471) (lf 639585916427550728) (lf 1171471) (lf 1171471)) (lf 5704884293) (lf 1990867) (lf 7822230218754297856024)) (node (node (lf 972878685320454294) (lf 639588115450806284) (lf 972878685320454294) (lf 972878685320454294)) (lf 122609439662223) (lf 3285391) (lf 9371783754641110941742)) (node (node (lf 1324087980348211239) (lf 693636808537489430) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 9076798002144061571270) (lf 3391821) (lf 1157507577001721868))) (node (node (node (lf 581671) (lf 141303619682342) (lf 581671) (lf 581671)) (node (lf 8389107765) (lf 909835981346619442) (lf 8389107765) (lf 8389107765)) (lf 1810649) (lf 963880284506996808)) (node (node (lf 927837191354318991) (lf 675614713446580232) (lf 927837191354318991) (lf 927837191354318991)) (lf 1646665) (lf 1684412239320891446) (lf 6715326497336932417564)) (node (node (lf 120407194820747) (lf 1107963581577723918) (lf 120407194820747) (lf 120407194820747)) (lf 16174948559) (lf 3375385) (lf 9371846809433940754486)) (node (node (lf 1548461) (lf 9002902903167637831702) (lf 1548461) (lf 1548461)) (lf 16711885015) (lf 3539297) (lf 141296773971982))) (node (node (node (lf 900812294652502148) (lf 141303753916466) (lf 900812294652502148) (lf 900812294652502148)) (lf 12819325111) (lf 16711753897) (lf 7526956208386795044880)) (node (node (lf 115459056910483) (lf 74769609572360) (lf 115459056910483) (lf 115459056910483)) (lf 181425459003467) (lf 17114751195) (lf 7822338307344378200092)) (node (node (lf 990895282853224588) (lf 945833992576614414) (lf 990895282853224588) (lf 990895282853224588)) (lf 8929206034056162730178) (lf 3326247) (lf 9372026963314640552008)) (node (node (lf 11879702701) (lf 7453376403172240179226) (lf 11879702701) (lf 11879702701)) (lf 14832853147) (lf 3219847) (lf 107762944606228))) (node (node (node (lf 1207006484530167821) (lf 1157559257941311558) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 1548465) (lf 69826438094895) (lf 5829873772398985314328)) (node (node (lf 100615582834835) (lf 7305793433487435923464) (lf 100615582834835) (lf 100615582834835)) (lf 14027432133) (lf 2089087) (lf 9297978755151535980574)) (node (node (lf 270365) (lf 84664945688596) (lf 270365) (lf 270365)) (lf 1098999269854716114) (lf 3522871) (lf 1157502079175065608)) (node (node (lf 65424633258023) (lf 130849266090022) (lf 65424633258023) (lf 65424633258023)) (lf 14832853197) (lf 963877532305375248) (lf 1157533965952270358)))) (node (node (node (node (lf 1155205) (lf 10804936742) (lf 1155205) (lf 1155205)) (node (lf 12416622745) (lf 891820483057057834) (lf 12416622745) (lf 12416622745)) (lf 14967038159) (lf 1135014320159031342)) (node (node (lf 43432789811215) (lf 7305550239107557474312) (lf 43432789811215) (lf 43432789811215)) (lf 117111478853765) (lf 68727597867061) (lf 7896026202248525037592)) (node (node (lf 32437673631771) (lf 882782497342275596) (lf 32437673631771) (lf 32437673631771)) (lf 8781650092566125297806) (lf 3514795) (lf 8043735274921919152174)) (node (node (lf 1450153) (lf 891795194289373206) (lf 1450153) (lf 1450153)) (lf 9076798001593970114710) (lf 3227987) (lf 882794047046451212))) (node (node (node (lf 40133852274697) (lf 141300532297770) (lf 40133852274697) (lf 40133852274697)) (node (lf 12685058221) (lf 9076707920249398837318) (lf 12685058221) (lf 12685058221)) (lf 1777873) (lf 963883583041880142)) (node (node (lf 26939175854093) (lf 7453160220494521352200) (lf 26939175854093) (lf 26939175854093)) (lf 13490512069) (lf 1144050661371822294) (lf 9150296715071022415900)) (node (node (lf 8043618172539944263818) (lf 7453160223793056235534) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 14027399313) (lf 3490073) (lf 8043735279319965663286)) (node (node (lf 25841409253391) (lf 882790193923670042) (lf 25841409253391) (lf 25841409253391)) (lf 14564368537) (lf 3408241) (lf 1157533965415399438))) (node (node (node (lf 13624254603) (lf 1157540566109143108) (lf 13624254603) (lf 13624254603)) (lf 17114325175) (lf 16644636840) (lf 6641530507245635469328)) (node (node (lf 46732801187861) (lf 909801896485896200) (lf 46732801187861) (lf 46732801187861)) (lf 120410282221707) (lf 139654889947322) (lf 9298113862040845713436)) (node (node (lf 86441664234464075638292494) (lf 882783596853936142) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 64327403610195) (lf 3260715) (lf 9372026966613175435342)) (node (node (lf 11879653521) (lf 9002920919765170602010) (lf 11879653521) (lf 11879653521)) (lf 120410684874907) (lf 3441021) (lf 134151224066068))) (node (node (node (lf 112711552835723) (lf 1157559258746617938) (lf 112711552835723) (lf 112711552835723)) (lf 1515681) (lf 139654084812974) (lf 7526974227183351070744)) (node (node (lf 118209782161559) (lf 9002893888271801679880) (lf 118209782161559) (lf 118209782161559)) (lf 1695823) (lf 17114718431) (lf 9372080983420424912926)) (node (node (lf 1319069) (lf 108856349081620) (lf 1319069) (lf 1319069)) (lf 1761367) (lf 3547567) (lf 725164211529007112)) (node (node (lf 135252682408119) (lf 909834881834975270) (lf 135252682408119) (lf 135252682408119)) (lf 16980353229) (lf 963877532842246168) (lf 1157555956185153558)))) (node (node (node (node (lf 188425) (lf 108862456250406) (lf 188425) (lf 188425)) (node (lf 1531963) (lf 909835981346619434) (lf 1531963) (lf 1531963)) (lf 778321) (lf 1135014320695902262)) (node (node (lf 113809185431691) (lf 693629111150739464) (lf 113809185431691) (lf 113809185431691)) (lf 1630279) (lf 136905641074869) (lf 7822347312344609701912)) (node (node (lf 1270046982769180699) (lf 891789696731267084) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 5436465169) (lf 3293453) (lf 9372062977818008420398)) (node (node (lf 163830319906859) (lf 1107967979624382486) (lf 163830319906859) (lf 163830319906859)) (lf 5973401625) (lf 3424597) (lf 141296773791758))) (node (node (node (lf 92919001325701) (lf 107762944606258) (lf 92919001325701) (lf 92919001325701)) (lf 16980091053) (lf 1712289) (lf 1135024766928781398)) (node (node (lf 82209907429036952849055752) (lf 693629111956094984) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 13490512009) (lf 113643749955258445950812216) (lf 7379508363183486566428)) (node (node (lf 15944730714125) (lf 8781343811501069385742) (lf 15944730714125) (lf 15944730714125)) (lf 1522266157846528083) (lf 3293467) (lf 9371909859828724056118)) (node (node (lf 104465417232526) (lf 1098962979258679322) (lf 104465417232526) (lf 104465417232526)) (lf 52232909905995) (lf 3211639) (lf 1098966829294845966))) (node (node (node (lf 909811796654784651) (lf 1157559257807093828) (lf 909811796654784651) (lf 909811796654784651)) (lf 466993) (lf 16913400012) (lf 7600770206279531741200)) (node (node (lf 2080579607) (lf 891787497708011528) (lf 2080579607) (lf 2080579607)) (lf 1679437) (lf 14020102025498824769596) (lf 9372080982320913285148)) (node (node (lf 105014032031895) (lf 891790796242960398) (lf 105014032031895) (lf 105014032031895)) (lf 64327135158293) (lf 3506477) (lf 9372026971011221946454)) (node (node (lf 168229171806259) (lf 111055640805414) (lf 168229171806259) (lf 168229171806259)) (lf 6241869853) (lf 3473791) (lf 88520752676886))) (node (node (node (lf 112711552835717) (lf 1157559260625666158) (lf 112711552835717) (lf 112711552835717)) (lf 2105505) (lf 1657395039200477232) (lf 7379409281792660979736)) (node (node (lf 963870386419859607) (lf 9002902895471056437256) (lf 963870386419859607) (lf 963870386419859607)) (lf 100949364644900102929432590) (lf 1056895) (lf 7822338316140471222316)) (node (node (lf 11611218053) (lf 135247849373716) (lf 11611218053) (lf 11611218053)) (lf 65426781003799) (lf 3211591) (lf 141296371384328)) (node (node (lf 135252682399894) (lf 1107993268392067110) (lf 135252682399894) (lf 135252682399894)) (lf 6376087631) (lf 927848736091652124) (lf 88521021112346))))) (node (node (node (node (node (lf 1204363) (lf 1157540563290570778) (lf 1204363) (lf 1204363)) (node (lf 3825541145) (lf 1107994367903711270) (lf 3825541145) (lf 3825541145)) (lf 8523604047) (lf 963877533244899358)) (node (node (lf 7527046286980976582794) (lf 7231754255613330292744) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1728707) (lf 16443662547) (lf 7527046284777389129752)) (node (node (lf 84628054252200188107210760) (lf 9076743914961557405704) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 113813078204559) (lf 2105597) (lf 9297978763947629002798)) (node (node (lf 12081004676) (lf 108856349179924) (lf 12081004676) (lf 12081004676)) (lf 135804116164759) (lf 3260747) (lf 1157559253780561928))) (node (node (node (lf 581647) (lf 130852689133606) (lf 581647) (lf 581647)) (node (lf 104466222637210) (lf 1098993765584617514) (lf 104466222637210) (lf 104466222637210)) (lf 1827025) (lf 963877535123947578)) (node (node (lf 783713206245908618) (lf 909801896485748744) (lf 783713206245908618) (lf 783713206245908618)) (lf 113263121064130) (lf 66528440148023) (lf 9372080980121890029592)) (node (node (lf 120407060603027) (lf 945833992576466958) (lf 120407060603027) (lf 120407060603027)) (lf 7583965201) (lf 3522833) (lf 9372026952319524274228)) (node (node (lf 11879686285) (lf 7305793441184017317910) (lf 11879686285) (lf 11879686285)) (lf 8120901657) (lf 3408225) (lf 88520215805966))) (node (node (node (lf 756688309946753156) (lf 141301337702450) (lf 756688309946753156) (lf 756688309946753156)) (lf 4228309023) (lf 16712081609) (lf 5829855753602429288464)) (node (node (lf 10403111059) (lf 7748326140072920563720) (lf 10403111059) (lf 10403111059)) (lf 1663051) (lf 9445854497302812229816) (lf 7896026204447548293148)) (node (node (lf 846764701413228684) (lf 882783596853903374) (lf 846764701413228684) (lf 846764701413228684)) (lf 118211795902611) (lf 3408159) (lf 9150566947541339553850)) (node (node (lf 7583703085) (lf 891797393312727066) (lf 7583703085) (lf 7583703085)) (lf 12765561280206010400794) (lf 3506553) (lf 10804838420))) (node (node (node (lf 42334217805837) (lf 1157540566243360838) (lf 42334217805837) (lf 42334217805837)) (lf 1564833) (lf 1957999) (lf 8043735258429244735504)) (node (node (lf 3691241495) (lf 891787497708077064) (lf 3691241495) (lf 3691241495)) (lf 112713566560397) (lf 2072797) (lf 6863008537417445982238)) (node (node (lf 8191210140627843104910) (lf 82465922400276) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 134705007206597) (lf 3309875) (lf 9372063014101892137072)) (node (node (lf 134153036562613) (lf 108856349179942) (lf 134153036562613) (lf 134153036562613)) (lf 6241755165) (lf 878301992559493136) (lf 141297310908438)))) (node (node (node (node (lf 9463472261) (lf 1157560354500165658) (lf 9463472261) (lf 9463472261)) (node (lf 12416639145) (lf 1098993765584617510) (lf 12416639145) (lf 12416639145)) (lf 14967070927) (lf 1135014319756378152)) (node (node (lf 2080514063) (lf 639585916695986184) (lf 2080514063) (lf 2080514063)) (lf 1459212463857270853) (lf 2007157) (lf 8043591147639215128600)) (node (node (lf 7969822190145161576584) (lf 675616912469835788) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 131405532684431) (lf 3350935) (lf 7822347324439237607470)) (node (node (lf 1384489) (lf 82466190966806) (lf 1384489) (lf 1384489)) (lf 8191327264458147414166) (lf 3457359) (lf 725164211797442572))) (node (node (node (lf 1122313) (lf 10804936746) (lf 1122313) (lf 1122313)) (node (lf 8389107741) (lf 945864778902454322) (lf 8389107741) (lf 8389107741)) (lf 1810641) (lf 1135017070347386952)) (node (node (lf 927837191354310794) (lf 675614714251886600) (lf 927837191354310794) (lf 927837191354310794)) (lf 40136939708425) (lf 1684415537855774774) (lf 7526983236581629083676)) (node (node (lf 6862900449933387776138) (lf 675618011981463566) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 14027448465) (lf 3408153) (lf 7822347328837284118582)) (node (node (lf 1417357) (lf 9002956946363166375958) (lf 1417357) (lf 1417357)) (lf 14564384921) (lf 3211631) (lf 88520215904270))) (node (node (node (lf 900812294652559497) (lf 891820489163980868) (lf 900812294652559497) (lf 900812294652559497)) (lf 12819325103) (lf 16644964552) (lf 7600743184681767469072)) (node (node (lf 29139004497941) (lf 74770146443272) (lf 29139004497941) (lf 29139004497941)) (lf 181425459019851) (lf 16309248187) (lf 9298077833243826683932)) (node (node (lf 1302559) (lf 1071934784022036494) (lf 1302559) (lf 1302559)) (lf 8929206032956583854226) (lf 3457321) (lf 9372081006510169096264)) (node (node (lf 11879702673) (lf 7748524308352129875994) (lf 11879702673) (lf 11879702673)) (lf 14967070931) (lf 3375485) (lf 108862456250388))) (node (node (node (lf 95117487743115) (lf 1157555959674814538) (lf 95117487743115) (lf 95117487743115)) (lf 1548449) (lf 1648379043718479918) (lf 6346382606463792283672)) (node (node (lf 118207768879251) (lf 7453367386077380771848) (lf 118207768879251) (lf 118207768879251)) (lf 13758931085) (lf 14093889002892771967038) (lf 9150422816960100646942)) (node (node (lf 270361) (lf 2818883604) (lf 270361) (lf 270361)) (lf 1098997070630109380) (lf 3350935) (lf 725157614459142152)) (node (node (lf 65424633258007) (lf 134148203626534) (lf 65424633258007) (lf 65424633258007)) (lf 14832853149) (lf 1135014318145765392) (lf 909815645481811990)))) (node (node (node (node (lf 13221601413) (lf 107762944606246) (lf 13221601413) (lf 13221601413)) (node (lf 16711622837) (lf 909834881834975274) (lf 16711622837) (lf 16711622837)) (lf 17114587351) (lf 900827140072210486)) (node (node (lf 43433863553039) (lf 7453124191697502322696) (lf 43433863553039) (lf 43433863553039)) (lf 918844288368394372) (lf 8121131061) (lf 9297978751853001097240)) (node (node (lf 50029859676187) (lf 891789696731234316) (lf 50029859676187) (lf 50029859676187)) (lf 5436465229) (lf 3547567) (lf 8855392014166615818286)) (node (node (lf 12416524425) (lf 909809593067290646) (lf 12416524425) (lf 12416524425)) (lf 5973401685) (lf 3277139) (lf 891801246301208588))) (node (node (node (lf 40134926016521) (lf 141301337702442) (lf 40134926016521) (lf 40134926016521)) (node (lf 12685058205) (lf 9002956972751445442630) (lf 12685058205) (lf 12685058205)) (lf 2105561) (lf 981897981551394894)) (node (node (lf 26939175854089) (lf 7748308125674411048968) (lf 26939175854089) (lf 26939175854089)) (lf 110514274869385) (lf 1144050661371822262) (lf 7600842270470639566876)) (node (node (lf 8043618171440365453450) (lf 8781325797102559870990) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 16174948497) (lf 3522841) (lf 8855392018564662329398)) (node (node (lf 61026049810471) (lf 891797393312628762) (lf 61026049810471) (lf 61026049810471)) (lf 14564270233) (lf 3441009) (lf 909815644944941070))) (node (node (node (lf 10403045515) (lf 1071964474259128388) (lf 10403045515) (lf 10403045515)) (lf 17114325167) (lf 136355549610152) (lf 7822122127965194256400)) (node (node (lf 1243039680132481045) (lf 945830694041731080) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 927853687049044106) (lf 138554707230906) (lf 9371909845535072895004)) (node (node (lf 86441664369572614550798350) (lf 891790796242894862) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 64327672045651) (lf 3309867) (lf 9372081009808703979598)) (node (node (lf 16174686353) (lf 3355787302) (lf 16174686353) (lf 16174686353)) (lf 14698569883) (lf 3506557) (lf 141303619682324))) (node (node (node (lf 112711552868493) (lf 1108000967859552338) (lf 112711552868493) (lf 112711552868493)) (lf 2105529) (lf 131957436039342) (lf 9371648634557661675544)) (node (node (lf 819742003801809042) (lf 9076680864566774104072) (lf 819742003801809042) (lf 819742003801809042)) (lf 61028197556295) (lf 17114587327) (lf 9371765736944066543656)) (node (node (lf 1319065) (lf 111055640772628) (lf 1319065) (lf 1319065)) (lf 65426915254355) (lf 3178821) (lf 88519813152776)) (node (node (lf 1107989974287310998) (lf 945863679390810150) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 14832738461) (lf 1135014318682636312) (lf 1098966829831716886)))) (node (node (node (node (lf 319497) (lf 141300532297766) (lf 319497) (lf 319497)) (node (lf 34638576115739) (lf 945864778902454314) (lf 34638576115739) (lf 34638576115739)) (lf 1056857) (lf 1144021519950659638)) (node (node (lf 113810124972175) (lf 74769340989448) (lf 113810124972175) (lf 113810124972175)) (lf 5839069255) (lf 1135043461982863572) (lf 8043735262827291246616)) (node (node (lf 1270064576834273307) (lf 891789696731332620) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 7583965261) (lf 3375377) (lf 7822257255745224917044)) (node (node (lf 163831125213227) (lf 882787994900447254) (lf 163831125213227) (lf 163831125213227)) (lf 5973385289) (lf 3359067) (lf 725162012908371982))) (node (node (node (lf 92919001391241) (lf 141300398063666) (lf 92919001391241) (lf 92919001391241)) (lf 1564735) (lf 9445732885817342951584) (lf 1144031966183538774)) (node (node (lf 79724190736521) (lf 693629112761401352) (lf 79724190736521) (lf 79724190736521)) (lf 14027399365) (lf 13872528070710125068344) (lf 7822230220953321111580)) (node (node (lf 33537051025429) (lf 9002704740385986658318) (lf 33537051025429) (lf 33537051025429)) (lf 185823237144659) (lf 3375389) (lf 9372026953419035902006)) (node (node (lf 130854635831471) (lf 1107970178647638042) (lf 130854635831471) (lf 130854635831471)) (lf 52232909905947) (lf 3252619) (lf 1107974028549603342))) (node (node (node (lf 1155085) (lf 1157560357318737988) (lf 1155085) (lf 1155085)) (lf 1056817) (lf 16913399980) (lf 7600842263873569800208)) (node (node (lf 30238650343447) (lf 945830694041763848) (lf 30238650343447) (lf 30238650343447)) (lf 42336231399437) (lf 1711438235534327868) (lf 7527046288075924013086)) (node (node (lf 105014032031887) (lf 7305793436785970806798) (lf 105014032031887) (lf 105014032031887)) (lf 64327135043605) (lf 3162419) (lf 9372062999808240975958)) (node (node (lf 1482805) (lf 115454224187430) (lf 1482805) (lf 1482805)) (lf 6241820749) (lf 878285499884830736) (lf 141297310810134))) (node (node (node (lf 112711552966797) (lf 1108019659557224564) (lf 112711552966797) (lf 112711552966797)) (lf 9445588753034933305504) (lf 1974511) (lf 7600770210677578252312)) (node (node (lf 963870386419851410) (lf 9002920909869565952008) (lf 963870386419851410) (lf 963870386419851410)) (lf 114912858300559) (lf 1056893) (lf 9372026947921477763116)) (node (node (lf 12148121733) (lf 107756703268884) (lf 12148121733) (lf 12148121733)) (lf 65426780905495) (lf 3539273) (lf 1157533965012746248)) (node (node (lf 3825655849) (lf 909835981346619430) (lf 3825655849) (lf 3825655849)) (lf 8523604059) (lf 963877533110681628) (lf 88521021145114))))))
set_option maxRecDepth 524288 in
private def p16148 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14c18481bd02521c6c37980930cd201c4037846488f3141c282850b0ed214243b38437086209f413b82710192031c0f3836d02921c9c3ac86c3092a1f5a0fdc0150a0a142c0a186a30c8209dc13884790a2e0c2400684b903ce142c28485070a0a10dc214827704d207ec0f9849f04ba03943ae83470e720e4225cc50b0a12141c28287270972141c282850b0ed214243b38495105912e625081fb8a16141421b842904ee09a4241848703f60e4425c430980a2014c18487a88a2f11e4282850b02861a8c214827d04ee09a404681690de6037c0f9825c8a2b0af422744798a2a1f7c28585050fc6145c3d0856d0e361fd418784788adb1f7c3f185170f421414285827b04d206fc2a1c30f08e5145e285850504f609a404681b5037a1c6a28ac7ed0fbd12e63ae80e504b9050e550814301b6142c28285070ed214243b384fb01d62a8c07780ed0192031c37986db0eba097425c839b094e080c123880f10f2213408b81150e6212f418485c903e2145c2b64143954a017c28585050c8209f41388269001a01440298a8102521b6c3798aa71552141c282850b0ed208bc1f4816d09f6050c2a185150bae13722b5c5db0ad52aa608a82270e912a9e282850b0a0e1da4284876704ee09c4247849503ce1c9a552c43704fa09dc0078110954710c413e82711542031c0a44a81886209f41388a80954309f413b8437021917662ec81428f4b142c282843b086209f413d827105e60b5402c805b05a61d8c060814b02521d5433486db0de6025408b87a4953f171c54ec5ab0a6920d640f8835036e21a2418c83110b206dc40d4a8780b20032116c495045920b6425882d04ee09a43fc81f3150d2a6e285850708bd16962d28a998bb6151254bc5610b7b17342de44b78a12141c2828483096a12dc250837503d2077c54ac33f14960762549c05302512a46037800c951f1a9425386a0951b142428385050ed6129c3b04a8b8a16142422b4a8985820a5a543c1eb04b92a1628b8526950714240c7850b08a112962848507086e10c425084a5090e0daa540c053029129fe27d8a7d8b8212fa53dc43b04fa09ec02180c494f3142c284845090ab07b412e45418a82174c2974743874e29da39fc50b0a121144022844e8e73142428284b68d87034c06886c28e5b005400646f780320a6a364c05b001901d603a800c8c3f12fc24783728b6b072c19380bc84bb141428487430a16141c21b843108ba187c12e83a107461ce4396829106d50c8e0e5832708f908b611684e084bb187c285850708ba117c282843104fa09c442a825d0d9201fc0a6425d8a0a14243a1850b0e7e141c3a284fb086e09f413b83e9045e138453b85d104ba082410585110dee1a642da811108fa0114191872c90ab141428487430a0e1d1421b8431091e124c42a4a77845e0fa425f84e10b8229d62e985d08af3168c2bc461f8a0a187c539c48d088529c624384428a6f145c29b4a6f84e209dc0f34a6d886209f4138814c94d7015c09c4a698a16141c22e4a6782b604c2532c0cb00ae0032095c2510256059a280c50107360fec21042ab85060aaa530c33114c104a6134842902cd04960948125001919e611b8175024e052204bc097012a19e2531c4850885298614882c4826b0ec41b64133826a001c09942b385020cac2078a5b056610fc16883b10535297e24481f694bb0a441f882f294b70fac1f6829a8d1319fc049868885670cac159843e94b30a0414c4a5585020a6a529c483096d0ace159831294a30a0c0064a4f80a602022ecc4210a82174c2d345bf8bb6176229dc341024216542df853a949305dc087843704fd2916244844290272044409827e8b63093411345558b621552520c2cb1482067a087c177021d220614084428f6b0b343d6c5850b2906ee0db81bb0f59156621d827d04f601dc060450f8a1e15622a6c2cf1482068224dc50f0a990c2624d850b0a0a11cc13485070a0a09c4184822709a90c2624d888106120c143da488184d2141c2828431085209c41ed848d149d16162df85848937141c282849b14861352433c1ed03b921561b687388937215424d8a45090a212c222883e90ab10c42148a4907b61cf6285850714a1172e285850705ce117229cc13d023e036429c85298b9614a239dc13d023d1cc624a84930b33076c52583408b2f168c2cc450d8b62165a24dca49148a1214244849b10ea143401688668a1b142c284844510aa0ad4227449b84d209dc0fa843108520f6c14283bb0a16141c529849b101a21f422e82d10e621434526822110751cc6440850b0a0a10dc214838d10da0de439d873d08d21cc2286c3750555126e218842907b6294c134827703ea0eec24d850d0aaa111452a850b0a0e117422f82e5034620c452bc1b703392956285850714a2216224dc5090a0e15942cb81d909360d02529c1ed1102142c283844510be2946172845c948b141c2828a44949f089c2694a4d86860774525c5990b46159a524c5070a0a1234522ca4309a51d060f68a448937126424d8740948f04f406c47b5804a00b43da4a4583d61fea28dc5cb0a35290e1388269044d29062ab85898b4616222bbc5cb0aed0e0e2848505070612d251fc50b0a12113a036c13d00d928f6028800c8afb17342be45538b7e154a3f6c029005a1fb22a5c5cd0a951fd63fa81b70fc5) (q (ReplayFast.packedGroup 6 0x7da075c05d008a0a0c050800d0196031c284850704ee09a43f387f301e61f9c0f483630e821f7a05ac10104e20a0c022805d0142003406380cb01e210c413e814d091e1424283850509f610dc2148103016a09741b180e507221d843af80eb0dad02d605085090a0e10dc218827704d207dc24184a1093e05ec1a9836b016a1e0c25b877c81e31424283827704d21f2c3e187d301e203ce12e81f7090612dc1a9849e81e307a40f783630fb103b60b7820b074e041454f84be81d7082c3a140b78906110a05ac2b7009902962848505151d02860bf80190949027e07287fa80bb290c2838505090a134a022c04500ba09c4134822700b2027c037c50700dd027e2838505086210a41ed848d09a50176022827104d2089c02e850b0a0e117416a806f8a0a1352022ca6900b610ec000850b0a12011452e844e808b10c421d82f300830a0c15a8298807b142c282843104fa09c4037803d029a1b6a01eca690a0a1424285876704f609a41388277007a036c0228a490d4610ec13e806f018a19a402085070ed2027c24984950eb21c9c52e874d151600d43b68061021d027e28285090a161d9c13d826904e209dc01e80db008a2924351820b074e141c3b484fb14ed011628385050a161da4284876709f603b435183a7041601142478a76808b141c282850b0ed20fa4117802f013e1d6405080ed0d4614243b383a7041601140678a6f0e4d01160b68044814300f406d850b0a0a10dc214827d04ee09a408981650de6045c05b8762813f010401e80db0a0e14142858769045e0fa4284876709f610dc218842904fa09dc13484930742027c08981650de6045c3b183db067213742ea85130b3a0d8406880b4813f1414284850b0ece141c3b4803d01b608bc1f4843704fa09dc05a83a102da082c0688045821215040a040418082142c282804507b21d8a022c50b0a0a01141fd875d007a036c21b842907fa1d54134827d08021bcc0b48307071e0ce4283876907d2010408982c7083a023404f8669014a1c6c0e180a10a32167c1e340a1807a036c28385050a161da411783e902da09ec13b827104d2147c29f80bb028200bc0818a490d4501160208113058e141c282850b0ed208bc1f485090ece13ec13b8271078a167c28c85cf0089010601e80db0a16141c282842904fa09dc13481650de6010407686a301be097452f84d0808300f406d85050a1610dc13e8277016a1414285804101421d6406887c4808314142858269085200f406d827d02ca1bcc0a880eb0eb203b435180d1008103b601e80db154103ae282850b007a036c13e843704ee02de05080b5821a1a8a050c5050a1609a4214803d01b609f40b286f30c8210dc07080df0eba09741a280a10721010628385050a161da411783e902da01bc284876709f610ec13e827b09260e8426e85d10a2214bc2d3842114d20b443aa831d063219a43a680c514f6010401786f90d46082408440a38a16141c23240a18966110a01ec03d0a22174428385050a161da411783e90a121d9c27d827704e2011611684e10e4e123c0f3403d8a0a142c0b6806f0a121d9c27d843b086e10c413e827b0a5e170401e86a3074e082c0838105005e034406287590cd200d43a6861f052229a201ec43704fa09dc086806f0a0a1424285843b04fa09ec01e8669018a00fc0208456807b1414284850b0ece02dc3ae80b50e4e07140228209007a1be2022c5050a1602d439380b70eba15c40b685070a0a142c3b4822f09f617040e282610b4e10dc13e8277022200f4008827d04ee10dc08880b10a0a142428587670736190427d82710096011400680ed03ce123c25e40458a0a142428587670736141c3b483e902da01bc27d843b0852011437984050492108438d831d14d21d543d280a305a60adc18940458a161414214827d01e2097412082450e921c6c050812a807b09f413b8437022200bc28285090a161d9c1cd85a70a42141c3b483e902da190427d8045007a1d3419284210a0202ec2028763011a1bcc0758129025a003205bc5050a1615c42838769045e05b4284876709f603cc07a86f304ba080c12382610a0a142c05a87270a1210dc13e8277022202dc0e28669007e115a0e2c50b0a0a07240e286f9021f05ec37f40b78a16141402080450cd2072437c40b58ae2151c29785070a0a142c3b4822f02da01bc284876709f610ec13e827b040a12e435184a708360e6c1d1875d0e9a2a8407980f50de60974123826102b202340608669016e142c282843704ee096c0e480b50df2056402286f301e6043a05bc5050a1614243b384a707461d341cd875d083614bc25c86a3040a15c42a385070ed208bc0b6806f09f61e3407980f50de60974123826102b2072405b86f9008a1db2253c5050a1614243b382050a0e1da424a8a7e81db1414284850b0ece03bc076875d094e097225cc20502da0e9c0678104890f14cc23cc5b90a9d0d8e284850514a50c26284850706c6121c24f41fb818e014c00641438b8a14c2091c27d00a22a4a038c43104fa09c4091814880df141428581fb002a1904037800d02861a8c23c848f0a121d9c10583a709f601c42888a7c80e3141c282850b0ed209c40fd80150c8201bc00680c7086209f40a486db045e0fa40a186a308f2123c27d85d109b901be28585070a0a09f413d826900a2) (ReplayFast.packedGroup 6 0x14b2022c0131511010e0b58317013610842d28158807b01e400a805f00a2023428385050c8600f413e843104e2010c01780bf001a19ac02e817103960c9c05d86dd0a3e05240928071024e176c089874b0dea1d942a282430802055a021c04304ee09c42828507086e011421883730eb614243b580b90a0a141c13e8277086e04443538043008a10c41b9875b002a190c13887870fae034408186dd0ff207ec0a440798a0e141453686dd00bb011402185070a0a10dc218827704e20dcc3ad805d01aa03aa02ec5070a0a010c21b804508620dcc3ad85090ed609dc13880b90fad011602f808d0a0e141401e850b0a1213ec13e843b086e10c413d827704e201cc00c805d00a2015c0a586dd02da0254062866b03960c9c19185bb0b56149405d804500c61d4c03c81110d4e00d4068874f14c21d6a04ac2c1089d01e602f801900ba01443c480430fae141c282843100ae09c413e814b0dba01cc284876b087610dc13d8277018a04443b8866b0d4e00cc01a806300c21bec3a787530e0229840bd80a080bb141c2828643001a01e402185070a0a14243b5827d086e09dc1388a3f0fae0b0408886a700ba03b203cc5070a0a09f421b843104ee09c451f82c102221a9c02e875b01a21b74069814c80bb010c21b843106da0d2c1a380c901e20172039c2b5147d017e03c85070a0a1424285827d087609ec02f866b0a2a030a02fc07900be0af402f80110162066c025405f80f2010c28385050a121dac21b843104ee09c404a805f002a01cc3a780a30fae0ad41b980ed8eb602e624c80ea816b122c1c140a38a0e141402f80730e9e09f413b843702221a9c03c80430862034c36e80d10eb60ad41b940738a0a141c13e8277086e044435380430a121dac01e8035016a1e1c0398770812b1414283827d04ee10dc08886a7008610c4138814d012a1b7406880cf0eb61ca41b980a300c21c040bd8a7881470a2428385050a121dac01e876d016a00cc3a786fb0522028a03cc0430a0e141413e843b086e10c413d827704e202e4061866b00f204440a686a70dba025406780eb83ce1ca204ac7890ee202cc3ce40798a0e1414321827d085209a403c86f502d2059c00a81fa80f70b9c02a808280f3141c28280790dba017c21d827b04fa02e4061866b0a121dac01e8437085209dc08886a7002a01ec14480b50e9e03b401986fb01d61e7404a87570b960c4a076c0b90a0a141c21d827b04fa030c33580790dba01ec21b803d0a121dac02f827702221a9c14480b50e9e0054285877101d6114205ac3a7064e072c0b88035017a0ac429385750afd01ee282850704fa09dc21b81110d4e010c21d8431058a0dcc3a7875b006a03443b840798a0e141432180ed1502003403d8079016a1c02076c5070a0a03b43a7843b04f609f405c80c30cd6000c02185070a0a190c13e8437086210a413b82710222052435381fb0196049c01a836d071e1d943c1875b06761d82076c0b9086e10ec162801701a61414283827d0c8610c4214827704e209a408881490d4e07ec0b487c30dea037c0f9874481a7010c28385050c8609f421b843104ee09c408881490d4e014c00680cb026a079c3ad80d30e5103ae28385050dba0344067875b0e520a440bd808a817314142838a8303361bea05ac5070a16068c23240738086141c282843708620a241af807281431ca424c875a80e70dcc3ad404583960c9c05c4043891e141c28285090ed6142c27d8a3f00860114353820b074e12fc2e185c50b6e01cc53d845080e700f4283850509f60c8c33540458e7e0112021c0450a0e1414021873f0d4d010e02f8045005e123c28385050a121dac01e84fb02de082c1d384bf0b86171429180430b6a19aa021c509008a28fc285804308a1011624785070a0a14243b584fb04fa10ec21b827702221a9c51f80b501b603b403982c5008a005428285070d4e190c13e8437086209c40fd81490dba03443ad836b01920e14006812301f101ce28385050a121dac13e8277086e044435383a70416123c27d84bf0b8e16ac29a816f016a036c0838a3f0b8617142d485c10ba61634321843b086209ec1388289061203ac03982910ea602840a680c50dba19ac25c80330e521bec051c17b0145028601e831f0a0e141432184fb04fa10c4214827100be07ec0a486dd07ce108417082c707b61d941de83c1100d01ce28385050c8628fc07584fb091e09f413b843702221a9c284876b016a036c076843104e21d6c14d80d10dba05240a68073018e0282075c293052a1bda05aca3f0a0e1414284876b091e09f413b843702221a9c10584fb074e12fc2e185c50b6e03ac15a8a79016a0a943ab803d06361294283850509f605ec38081c708f902d6282850704fa09dc21b81110d4e142405a40eb947e141c282827d04ee10dc08886a708760b1418480ea81e3142428284b481d710dc214838f0a12141405ac05d090612d202ec5070a0a09dc13481f700ba1d12052c38501f1028600c800c813f0a0c00982b7052d01160228a9a80bb141c2828a8d013e1d82022c05d008a123c14185090a0e141427d8437086210a413e827704e20534050800d018e032c075810d016a19dc35286a707d208bc27085d10a221704078825d06c6080c1c886a1014a0e6c25e40f184ee0a0c022805d014200340638269016e))) (q (q (ReplayFast.packedGroup 6 0xfcc038443f830e084c0c1443b87e209a221bc183046a061203cc3ab00f110c6010802d11a910a61d4841504d10ffe1e9815087bb01640a843c585ca071a1d6c1d7018904361dc810c87470e2c15543698a8204121b0c2ef07450c9e23f847686370fb41f8816685670bc413fc47f08c100f601e84b8828b00f40a2427b807a0eb213bc03d063501e601e807884e300f41594269807a10fa12ec03d04fd08be11b81e683971ab40708672837707a41ba82b682df032c1eb8130824f015c09340f3871607d2042c00f010903c61e1834081db08bc039c0630bb100f62858509007a01cc22782c10852148201ec50b0a1210ec21b8451089e00f419340b586c20b2a01ec03d0a16141413d8269037e150c0de403d81da0a0c01e844281571624166403b80760312037ca75040900f601e806f039605bc418403d80de03b42848505086e10c4055803d0e3a03c405a848302de03ca078c06f01da03c4055806f01da01cc0dd40f390ba0da407941bb903609dc13481f510aa20fa055c06f0a2e142c2848507086e10c413b8269090a123424481f502de206c41f885f06d221740f680ab0e0a124c383416f80e603b2078c07310bd02ae39b846b0e0501be25282890a16141c22f845d01da141421b843104e209a407882c705d602ac246836900de0b4418384d50ab2089c089807103761c6438b86b90e2a19841ee816f07fe09741e241bb837621d41ad87d683770d641af87d280df123405580f1094a145c138826900de089c267805b02ad01be2188289086e0da4234806f07b214640dd87088a3314641ac8837108e088440344698a16141438c871708d21c3a28cc83b1096088440641bb8a16141428c870c8157141c285845d01e20bac28b80ed14f206ec02c8307015629ec0b441bb84f609dc13882690376147c409451988d21c2a078c0f101d91296283850b0512117c53c817b0949145e07682830396145c437873d10b21114531887c8a2f141c285845f035e0b1c285850708ba03b421d843100e60bca078c50b0a0e117c22e843b086201cc0d782f281db03c40e580ed10d103c62858509089e145c16080f1085300b4010877881e3072c2858509089e147428c85170582148c21d84290622141c41a87130e22040c078452385ee148640f801f0efd147e0dc81b70f51147628c8863005a208a116c22d0bb9146639e85178a16142421d8437089e1144193c19b0589072e285850508e905be0e583270b7605ba28ac01903a1140e00f85028a2702bc0548511839e0312281c0291161140600f8029116513ee468801d132513e60db834c89eb008446b44ef803a234a276c88d00422522272c183030a068c0ef83c0869b08841a644e188320c421d7c3af0221137e4db84dd804222f226dc48d050e110a263c1ef03b912fe1438a64897b007c48144b9846a073413f44b7833612ce01088d0894f008446c418d83da063224cc1ed03b112561c680f889230d644bd4129830a060c0ef81a303b204a40ce448b842a11f61da810c88af0cb40b44421833210760f181848247048c20dc5570ace0a9a200c01514790ff60cd82bd08a50f3e156837502fd0dce0fa80f686c30dcc2c54255844204b2045c2c106c1021e0458001010d028626b84d304aa02821e4c00f00990f1e18082b902d10f060cf81fd8252076a0fcc1fd04ca07e21dec22110cd0eb61e483cf087d0e8e00b81d082cb12340b243a18f5a0d021cdc4ed095d05160988175028a10fa1c2c35d067d0e0e0a5845086e7143c0ce4363837206721b0c01314b10d460108884869f008445642a385ee0a8a1a6c1ed0259043e08782cc86970bd40a780ae868f0eec092421988a6113c10c83ad02950cee00d88d0864706d40ce41238032165c2c483c302450c7e02b831d82b6029a18dc223044a09fa184c4f508e50b8616782db86ea0bd415542d9878605a40bf82f506ea0b3c3d6829085af0f0c3da8290856f0d740f08a94856306c40ce42a9890a139426b42a784420a6e0ed819f03be068c0c342998506298a021c24900850a5e00c8a54852b015c063800c80930adc02442938786088416781dd04b6162a148c3c30685025e04b868880bf13fc02f414182da050213ec4fd09dd02f60b880bc82df140c23e410982de0422082c16f0209041e0b7810684c313fc26d425d8b56168212dc56f0ad1091e2d1853c848b168c29542438b461472116c5b90b1d08262d68420840b169c21042038ae609820aac16b02a9054e0b5815282b305ac0ac40a18a0a028205cc179017101ee00b807a83f7006414c41f38502296a062c1790189030e0bc80c283a30a0414b40c182f203020a3c175028d071e14282d6838b0a1c1a6417f85060aa20b4c283054d059e143834e82cb0a1c1a84157850a0b6a088c177022104360bb810c82a30a1416c414d8a0a13e20a5c509098d0116140804482930fbc33c413583ba04a40cf412d83ba04ae0d081298aaa1592093c15b0151021602880bf01090496063815b14d5048e14082cd06820b741a9829a81a7015c069410f8f5a0d0a081c28114c503d610e8a4c81e7124c38c40f1892221b2076c02d105103ae063815b01fd034e0ad80ae817717342d740b983a20302051c46f059616242d940a1882213e204ac417071901e619883ed087d01c60ba814c80bf08bc26f405d9532) (ReplayFast.packedGroup 6 0x3622e2c0ef11050f3e1ad82cb0b02161c2bb850d079e0a3a164c35b051205a415582ad06ea0eac1c8833f084610342c8836b0aee1cbc39a82c9051d170e07785c3018e007c46545c3803e22ea2b9c00b0ae6031c53189bc8ae7002c531899a8a3f26fc063899c85b7168422282db12ee03bc00f88a685b7147c16c85c30ae607b400f82db01de228216dc3c304420a4c16d8a4c8ae7002c531897a8adf002c531451f8a3e129600f857301df15bc1d6819b01de12922e1c97d003e0af445545c194c623222ddc3db023116e6465801b128116de45d801b127116d600e8777004a1dba2d9c025113116be0d782b287430f0c1d0846a8b5b06e40d04085835e02122d5c1b70a9916a600f88b48b4f11144bd45a5888a266a2d1c113019916860058a4487670ecc1b543cf879e0cfa2cfc943054e25122cec9210036227a2c7c5530346067a2c6c93b018e24ba2c5c01b117915fe497801b115915d628f8023124115ce44d80c71139131e4c780c7136112a61be84a9098d15c649b80c7127915a62ca85690b3512d626084b48adf066c15e856f09490a6e2ab8567053515be0868454860f0c1c212456d918e031c45b456b83ca061a2b4c5530acb096c153455f93be03244c7455983c207622aac35f13050c36186830304d1153e1ec853c89eb13d40ee42b183460ac22a3c3c30b36162c17082908a830f0c16787ad0a4114d61ec81508a5b001c03c432f857a0b6203cc21b065e0c1c0b480790555147e28f8966869706c41a5452b86f60a42150c2a10521149e2948a468a4b14a42af450586b6141228fc0c712d914161ac898489eb04841238566892f078424b44f1805a13d2270c027005a251a05fc0bf0101067e110819e89b30eec526442f884610bc18844b987520daa252c003057a0132136c17502f20202061c237046a12941368237046a030c04044a994960cfa0a4c14901111296044833301010e76126825c872b0e541ce44978442076a249c3c304421662235c3c30599071e182815708d6071a23cc2bb070205fa20cc3eb07e205420b2c3d307fe05940ab43ad857a05fa1b8c38b02fd0dbe1b8842d06dd01e603c8156873b249c1af8964872b0d641ad892a823705c408d414580a60512099c1ff02650cb600885348647124c0e341cd86520732107c20f0729092e172851e8493009c252423b8806092202fc3e900bd01fe11d807e84370164282420988320cb2101c3370759043610d810c83e311fc22841cd865607420e4c1cd0379067600a81af030504ce125839d01ca12a40c4810703e215ac29640bd806a0c9405e8208823310a408c411b839200cc103820308f2064208cc119033a212443f813304ea099c0fa882b03da0c8c1108838823309d421c819d029609bc0f3813302e605d425c84d90232046c35584970d6913660b9817509b2125c37281150d8113660b981750a4912e609984b90e8e125c39044b982e605d429384970dc2045c35d4323826605cc0ba872b0dce045c362419d89b213c4244813302e605d421e832310f6110c142828309c221c40ce886a8647111426c84f1091204cc0b98175087a22042218857050a0a0c42884e1109e067617b84b8826705cc0ba8133033a1e3c0bc8323035e021a191c17302ea04cc214819d0f1e202c177832288b710e4219836c86471114400419d833a05cc0ba81330ffa10a4405844510020b942a7419d82e605d409987fd0852202c40287ff0aaa116c165858b0a1e11144008541016a067419181b70f462024187852a8a83068c2a0445b82e605d409988050ffa05cc0ba81330852202c222880108b6150600c81830336151a0cec17902e60c8c0ce87a3036202b222dc17302ea04cc214880b087209d422288010ab2116c22c84d70912052c2a0455985ea0a042ac455582e605d4099880505be155440045598a2a0ad440182f7101211fc221845d099211ca2aac2dd0ffa153e0228547803e1dd22a2c47f088611d4264845c8a87112c2304541889e0ad4295453f8056200a23ac47f08e914f602a82eb02a114de14284428a6b05e40bb85338336011a298c08f0f4514be0cd81828a5700b4401410985f606e405a40bd8a6e2a14084813d0179149e0b981750dde045c36545258db20454378438586f20e12154c3ed055111be1da8110879306e4237436781820f24061407f80fe0fda1b2c36506ce09a2291c2e502a1136624484d88853121427184d686370a1c53841678006000453341658652123418d848d02ca10a40b3452186b60d020fdc28103f5147e1e2840f02a114760bc8175002a020a079c27502e6099c0bb80f701e603e228cc17302ee07a40f580fd0f3d145e1be8a4c8a170dd407c4509888a1fa2283c17902e602a2282c17902e60c1c05440a582e605dc06480a489ab00b43cb4471802a06bc0c3444180ae056c09280c707df04bc1f78070884b0af40b440b9808e013419a80b8872b08340c2432d85060a14238832d06210e4e1ca84250725092620484070c0e096431f4159812609240ac423d888200140f284a1047a061a25cc6050c6e045c2fe44a5804a006c46941ab835a06a412e41a7834e06ac12e432f80b20c1c0e34215865e03120c0c2150301124e00c8a5502a214541d8840f07d60cac13444779322031c4d9446b82d20aac03cc40d00f10fde1fb807088d3)) (q (ReplayFast.packedGroup 6 0x3021c0c20d073907f611081fd033d0df6271842909a610441f583da830b00640c2435f86be27dc4fd835d12e50d7e1af849112f10d7e1af835b141d075e1c98391075605a2060c1d701810c26185830886ef0e0408880f686b305ec229434d85be0b32197c21708a90c1e52c81d1075210ea164c2b908ae113a122c3590aa9035e12280d680871024021404980260122153c05b0a6902f60b880bc853f0a0c51e428b850a2912116c4e309a1076618282aa81b700ac116829901b608b422284ad06fa07bc01484e3090a07641cd40db845a0a6411680db0516007401488d30336138c008818508ee276c0ef835309250a2e01489fe845b036c222822d0831036e0158285088a298c06d427d850a02da06dc0db04fa11b20ecc35303b109f6011801d005223641838950845b00a45058029003a0cbc46c41c1833600440c2413f850a2a1a03cc05900f10366222813f01b212a40168572831f0bdc151828b059505462718462827f111406c84a9054e002c53189ad018e274206cc0d906b6054206cc13f031e03640e083a1005a008416f84a4838300b44f4415182a204fa0a4c003000e05220c7c13f005a04fc0a8835b088a036400383390512126c4f789f105920de40ef833f0042164429384a482a303641d9413f854e0364005844514c628c206cc0d9027e063c0a88445005a08b20a8c4bd00060f0c0a841b386f215a419f418f888a0364005802d14c6278206cc13f097a0a9c0058003031e15a429083c313fe0364275418f854e12f42228a21027e0d6c50e84e307420b7416f8463035e24720a8c5690a4104fe09f84bd06b6000c003818f0ad2148419f83bb02a20b7420d8579053e0a3a0c7c4450016291409f84bd06b6001c19c828903660de4016833f13c2164424284e30a52063c01081df119a291c0cd819d122106ce09f802d13c50696271845e827f0a9c00584450932291425d80d914c6281206cc4bd06b6000c2b4833f06ee14841df8221095207b41de84f9069a007c09a85610ace07040d981a30b7a09140c381df148e036406b813f034a156c2ae85bf153a09f4083820b0955126622284bd06b60a9c005800706720a242578a210932138c2428567031e09142cb81df0a42291c1dd853d1239126619c89db03da12642ac81df14420b2624282c889d7291451a44bd8016298c2d3802d054e002c2228a6313150636242818c895300ac1538445005215bc502439b940e28141be81ef09521214271833f043a164c26985bd073512ee5318a38895b00a450341d98946127c0ef84bb03b22a5c25644af948a288a252c8cf05fa244a24dc00b016e27ba23bc4830982127a236c9ad083300a450243cf83de145a1d9c02d12e10bf60cd819c854f0ce415342eb89c6117216dc3c3059d052629e82eb035e052423842a7854e04ec014801d01de233a153c2a70276111416d852d05fa03bc012801f11210bf62b789ee85b70b6c4f442a782760a9c1ad82fd0226150422283a105b2033417a82dd05be0aac1d583890766007c15e856f11d50ece15c881513de13ac48942fd81de11dc00f88af018e22fa16dc0ef003e23a2153c13b088a15bc4c4413b854e00a409d42c989c6063a09dc2a702760b24077801f11bd0b26153813b05920bf416d84f901de12f217ec13b0b4203bc00f890685930a9c0058445059207b4221847f05fa08841a681350362068c23a84c908bd0bf609d82db81de007c2b642c9827616842b78a3a854f04ec222856f141d07e616e83a0829b09640a6418f8946128420c83b2831b138c251413b831a00a40c6813b0b42063c0fc81ef06fa0adc00580230a5a110c242895083f314b40118952831f06340c780db0b45063e09d852d0ae9063609d800b03f20a9c17e8445031a14b4164825b004a0ef45318958831b000c29682c90936096c24c81df030a063c0c681b1004a007c16d8571036e03bc44742fd83f20a9c09d84a50a5a0bf4012892285fb0d3427c81b1036a24a416dc305064d0a9e0fc813b0b42000c29682db0592143c12d82fd004a0a9c4ad42fd81de16e406385b685b704ec2d081f90a5a009449641f98276000c0fc852d0592143c12d82db054e167c00d80ef11990b6e2c680ef0afe031c2c542c986b6001c2cd857b0a420cfc1dd837502a205fc16e82ad051d07e629680ef0b3904ee0fc8029027507e609d85a1001607e450681ef06fa25dc15b821e83f30b6c1ad85a10276036c0fc82fd03de0df4164833f05ea166c12d81d903be11c41e7801d05be03bc44242fd8016298c17e42db85b604ea17ec44514250b6e077801d113d04ee09d844505b61684005822d05fa11b45318a2488db0d6c23683bd003e159c2cb833f06ea0eb414c88fe88db03bc00f890085fb03bc17e80c7080f007c46242fd81de16a2116c00b043f298c505413b888a0b6c1ad85a1053a000c09d81130a820f0c16c83a1019a0bd418b852105ba0b7c15585930b2a166c1ba83ab0712152c2de855304b60a9c2928025003e17040f6849910ce12bc0ef821f080e06140c7818d08da09f411682fc8b8303bc4714525902224444f082b909d709a40d7819d09d6112c232413b888a0b6c2d085730b8604ec06380ef088a002c00f85c0827707b42d081f905920bd41ad8003000e007c1e782dd05be17140d784710112077c09d84990a4a) (ReplayFast.packedGroup 6 0x10f413c8267105e089c4218145102a03cc3bd82950f260c4c42087af037a0be40da80b30cbd029603e811902e605d41378267044e035405a407d806a023c1ec807d107a024400c8187050209d41378a6303cd01f601a808f018e06ec3c983bb02e605dc42182df059a161c28681c900ae03e43d78375052e00d4052807c852f21143e4835b06790726219843d03760a24179809102e605d409784cb08c506ee0298015035e09b2047c035011e05be0b78840811f00d40dd883d011e211406c80f28377023c16282e5052e040c22d416f805a205209ac26f04ce0f4c08c822701aa05ba08bc05702dd023e064808e81ab09bc133805b044d023e13a817304ce05dc04780f8806b00d4064817302ee03541c380f881eb0b940e840d5806a032413a817304ce05dc1b9408f81ee0e1c0fa4035806a023c09a40ad802214ca047c0d5011e031c14582c4811f02b40478035005a1f1a056c0ad006a00b441540d5806a0a7407a40ad806a0a7405680c7022e02b401a80d5026b00b441240d582e605dc06380f701f20dd40f4848301aa03f60048442815b00d414e80ad022e05dc0b980ad01f20dd407b81e9006a09bc133822702320eec09a802d149a1ff41108810815b00d414e80ad01eb10e4215827502e6099c0bb838d03ea03f201ac0350ade03d41428a630069045e21c842b02e605dc24a40f5822e07a407a411782e605dc07b40f581e6045c0e4817302ee142c430842b0866035440183db078603d408c411781e600d421c842b02e605dc00480f9016e0e3206ac17302ea04bc098821d09b100d621c843306da00d43e787d5022e11143e64035806a031c0e480d501e621aa06ac0c7011f05cc0bb80f7037603e201ac26f04ea079c219843906da07240bc8173006a200c40581e106ba198c37182c5043614c201ac43308720db40e4817304de099c0bb803503c221ac04780cf01aa1a0408a82270d35023e0f0843308720db4137826705a6023c1dd8342811f05d40b986b302f2195c21584330da60f6c10d808f0f790b4e219843906da0d6c42d8117856a07ea01ac26f04ea079c219843906da05e40ba8177054a0d6c1ae885b10d601243c281170ce2195401a82b50d79045e215817902e605d4219817701a204f433d8799022e01ec1ed868e854b05cc0ba86bf0dc6045c08a85988393072443241eb888a21ca0e4c0f30276214c412817702f2012400f8780826b05cc0bb80f9071620940168864815b0a2c0be409986f60dfc43b4091813204d4215843d04ce02440e48313064d0246048800900ae29cc1624099826a07ac0bc8173085610f4188827904ce06fc056809883d70094013881c812305e40b98091054a029c28382f5036207ac09a827502ea09bc13c826709b6113c162812f026208741dd854d102600b441942a5826a0a9415bc81d00561f72152c135005a00a43f541eb826a21840168820816b031c098409181221edc09a802710c1024609a8267039210ac21e8313054a024404cc7a7005a1eca048c09105f2009440e4091834602640f58091016907ae15b82dd0a3a07aa15bc17302ea1adc04986b0813305e40b9865f01321972152c135077e20ca0f5c06309aa1e420bec0c9089d04d618a817d026a07ac012882683d70a0c5398283148a099c09a808d03920a0c21c842b087a10cc1528007083203cc0f542a5835e0a0c1338135011a072421c842b087a10cc1fa80c703d70e440bf82b505e6151209ac135050629ca09ac17d05a60a0c0d18267054a001c02b80f303921eac3d387af0f3e07ac2218135043a04642668474854b05f416981a308a21eac22887b90f5e1e9c0b981750f360e8c152817f0a3204d410e812f02760ad43d842a586ea0a9415b81ed03d61efc1b8879e87470aac1ba82b703da07ac3df83a30f3d0ade15b82990f7911460bc8173061e02a2169c17902e609e413381bf0f76015c05342c5885609bc219826705a505f60be831508a202940b780570589114618a817d05061144003805701e60b12228c3f5018e11421fac17302ea04c41fa844288a309e41338467037e05e40b980a7058905be0b9817502dd0c561338283085609bc2198227023229cc1ed42c5858a1e9a0bec42b08ce10f4046831508a20e8c0be4419800e10ac219805308311146215843d08ce023418a828308721144221848d07220aaa228c0a501e6113e215826f0866099c06382d28877110c2158433091a10661ed8144865b001422142d3844e16ea03ec027108101d603e807482fb009401187dc82af0a240b9817504de10f42198267035e0bcc196815705a20b4c08c817d0262089a0bec0d902fa031c06587f1003a1e020bec11904de099c1134157865a06bc219843d05120bcc0bc817302fa001c06c815701520f4c3c0801b0f7105f60d78433087a0a24179817d05ab121429b42c580521e7a0bec2d5035e05f41968433087a0a24179828508b210e413a844308a61144162814b09620aaa16ac433087a0a240d782f3050a09bc133800d07360b541a143f5885605cc0ba843307b6133c0974145887210ac0b9826f087a099c08c8145044d0efe01387aa8687089c08c42e18b2e16241708342877b0fc41b641d583aa03121d9c94b129e0bdc4a443ab82f6128a1cec2f307ea117a1cdc2850d910e4e008818286670ccc23240c1866e)))) (q (q (ReplayFast.packedGroup 6 0x20a070c0e101d2039433f867d0cda064434140e18396069c20280e1030a1a44349869709fa0c6402f41a78dd61ba4376819188060c6427f805e81eb0b9407a83b114a901de022808b0582039c0e0819b00ee122c02741498346039a02ac055002a0524006407b83360b0403d4031856a00c20c2c69901d21a120bfc325040903e607c817f07c20f8c367417f81f21b341f4875081f30f7c1f283e70da900de01b80390bbd024e30185e501261822079c0f901e6289a082c0d1020905f6003819d08e206bc109822f011105e6141844514c623820bbc4850459018e0318059015a0bfc1e2417586560cd4054403182fe00c40b4417382a60494119807082270c2c089416f832a060a082c20101ca0412067c231019d01ce190807281db13fc18b80ec813f004c1d6808b013e10941d483f1082a0734041416d86a607e20b3c139026208cc1fb4165809a11f40fd4141866e0cca07ec96912d6088406883e306d20502059c01f11f101be07e80b280bf05b41f4806f00bd055e261808282ab020c05b83890555054e0b38294828b0cc404141358462093c03e4087878a148c04380f481230b9c048411985ee16aa08bc47f08e5044e1808082822305841e8813081f3091450c835d12fd03ce2828a1a81d7155c071c247023d010607c80ff076a010206ec2bf03a100c620a81d1065200c2007c283001e039c0cd80ef1522036e15e804a81ab111450b403180620c1a067c031070102de018830c816b00c40b240b38062071a056c03106c9029601881a6813300c40d5409180620c8a01ec0310079023e018827a811b00c413b4087806209c2041c03104d101f6018825c806707fc0728033020a121c0c8407b8032060c28a845908a5018e02c824a80bb015c0b085128093056c07580f9008308440884031806205e40bb80a5009202d201ac48d038900c603e803508560104041805d0872018c1c78113011a00c413a81750866099c0bb80d900f6033c3e8836b010e07dc04c887703de1b1c34a80d10e65021e0208083011a036402e8285016e07aa03ec0630082020c02e816f011e00c40b981750082020c02d812f043a04c41dd805d011a10e4219836b015a00ac3e74063810e010410d806302e605d4041805b02620b44212807c810f0104041805d011a04ec03d4083810602d4020806304de099c113816905a20462041c041016a086c15e807c80830104052407d8b6a00c2020c063011a055c219843d05e602cc020800700a610ea031c07d01aa01f4041807d006205e40ba81770122021c06d879501ba0514071806300ce1922071c17902ea05dc0a2866f00ca191206dc07d02f205d404380e30f2901f6018802301e60a9c018807d0f46086c29f407d81e600c403e8059026a045c3dc407d806203cc1ff80db0f72086c03e40db81e600c406d80b504361eba08bc0db0f5d038e08b80e2828b05d40bb867502f205dc34380610c99045e0bc817302ea045c35780610cb5045e0bc817302ea019c032865281e70244018801d00521ddc073c0110a5d02f61d280bc81c705e40b981750dbe1aa40318658819f219402e8802815b00c40b981770a420d6c2cd825b03ba038c0738680811f00c40148824811b00c401488168107086c056881680fb00ac432407b811e20f202ec0cb00b900c601a8083006a00c43f7821b00f50106007804100f900c601a80310fee0b1c048808d14c602ce004800504d9023601a82c7012200c43fb843d0866138c231810305e5020e3cf80250fb901ee05687dc806300c4247827504de079a02ec17302ea054a018c03500621422020c15704d900c601a817902ea033c3cf80310f16005c02882ef010500c601a80cf0f3e00c41a9805d0fe21f0403d804102320eec1a480b30fb6023429c40b382e605d40594041806a033c3cf805d00821fc2018c03500621e7c067c03502f205dc00d80ce806300c401a805d0fe21f040b9817502ee1f940f08041022e034433d80f30d15045e0ba86bb011b00d43f287e1022e08843ed404180320232018c03500ba1fc43e08177028a01043cf807b0d1a0554046803100261dca0aac1730dc605d435f80350e3e03ce08a87db019602ce02b812e811b09bc13384bf044d01ee01a87c103c21f92020c0350f8201ec046817702f201243b9814501661e2c00b804080f700d40bc817500f603cc3c5415387aa016c09840f3806a05dc0bc87c1028a02cc067c7730092009c3f5405d806a1f04247843908660ce41ae836d00ba0514079808b0ee5023601a87eb011a10ac0ba843d02ee1fbc18982f90d3a1b44067872281e70d7401a817902ea02cc3c5807b002e03cc3ed8091149d05160bc817502ee198c32b80cf0ca1017601a805d0fc903ce0898339006a10ac0bc843302ee1fbc1ed83c30cce00c434f405d806a1f041ae8433091e10e419c836d02ee078434682a502f2198c0b986e3030a07ec2268725074e082c0f0835d01e6166c12d855903b600c4120810700ba054a079c3a704160cfc1a083fb02aa15240a18031020d035601a87b100461fa205ac0ad006a0ada056c029006a00b43f540a5814a007c01a801d0fb9029601a877300521dda047c0d9108901f60bc8175001e020a01ac17902ee02b40b98175014a05f403e80350262023a01ac001001202940be807d023200d4215817904de) (q (ReplayFast.packedGroup 6 0x98c13581f501a105b6451829911ea07841ae80250052124c44988b1007623020a1c02d11b9049e063839a82231214196410f871606ac1b84097805a007c04b88e70532069a04bc01f005a043c0bc809700f20a6422285b2812f025c22282991115025e1418097088a05d204bc111088a0d6c141816114c6242c47f81ed0052009416f88b911320e8423c88c900ae00ec024809712110446222816c821f043c16a844511f9043e44488a511f20b7c087833901b20d6c1d088c3088a23f41448025000a225409c815105d606b4240847f08d204440148311024e22ca087c4db11f5025e1ba81b7021e050c096403b82b60a0c04b830f007504e6019813883570aec02440b3805a02ca055c17108360f0c14680aa817702ec51441a7888a003c47541a587860b8420d419391e623dc27c88c0832302940c1418f804a25620b8c56901e104ee22289d0819f004c06740e9813203a2089c02d0225046e012811a81b7009406d40cf83360b0406740db805a036a009c19b002502b606380ac8233136c09d406580be05c4159847900c902ee2228a3081470bec0dc80a303460d8c084855105ba02ec08c82ea815b056c0974039890a00142718039015906361e1800506a60e841a082dd0b2a163c0a841858b12165c15082da80e70f0c0394127824e034a0bfc28701922a1a0bec379067e164c2ca857d0b0a063a039c13d00e5021e0018007010d049e288812682eb298c454417188fe0e7413f416f94c6283a032c06504fd05b626d828314c624120b0c283148902a602b84db024e0aac054816103ad05ae287856482af055c515416584e606fa0acc1930725055e2228a3281df0cec4a3400f81de0a0c008800e81d70ae407540fd87d603f201bc20d006d00ee0ba803a829b0f0c110825505260d2c27a414783ae00ee0ad803a828b007c477411180ae04420a1c21d068d04e61f8836a822f045c0f84133864e0ac413f411b803e225a051c151034a0b7423d80a2823311ec1e44117893a0012045c04502da022a05ec4850179045617282a68227009401489328217000401840b5819202d2027c0b1009d041e00f802511250416012895481b7007c44a40c1804a255a04fc02d09b901be23f845e80cb044c03740138582004c026810b00c9027608a89b9013a027c082409d9372272c08a81050506004408380d9001f0034008819b084a003c1fe80db013a030208ac4071371041e08389cd005a26e2083c1071396043600c8030820f274c222831b13a9041601689cc81fb0d1425c40f987de04e207ac02d1451023e01088ce810f018c0434035811e00d2076c441139103ae2408218818b03140ea820304e60e0a01dc29500ae034c05481cf0075037617680dc81d305bc03e406f82d20aac1c4814480bf0c1408b847f00be01bc264845d05c60ba40b482bb0105017e02f81d880cf079403e406380b20b9407a852314aa07cc031836c80cb29641de81d080c3018432b80650d99018603080670cc9039602d80cb01690386304800c807f00fc07b40df892e08842b185530b5903461bb80fe819f004c0b240bd86fa0012057c01502f90126063804880bb109c02e40a1849e026202ac28500a9026e24184b4812f0c3c0b4409586c20bbc0d785430339024e001803080e7088407581a080bf105420b8472807b239422288ea800b0014531403989ae10442694037814209340fa4033885a10d41794005831a001411a848509c6127c10b818503a601f411f8447089211fc22c84c308ee00240ab828700160a0c247819d028e00dc26b84d301421044104803d012a053405780ff0182043401c809b006617c431486250c4217e431183a509fe0c5c02f4033806617bc2f585e70bbe178c2f285e90bc208ac1cf81ff01d2034407e403381f201cc27f825f083e18ec307861d0c0217dc068803280e705c40498a7504c218bc30a860f0c3a180431985f70732070c0ff8229017a01ca049c097012608ac317409b8476101430240978126182c08d85f2812705c41cc817e807303e430386310c7a18e431a85ed0c5a189c2ff816b081204541cf80ec806f00140c2845909c6055c0c68235090a127c224819d028e03e410b81d300fa111c240847f098611dc143800b050a123c10e825304a2033c12781770776025c1ed83f9081a103c07f80e501360d9c01b82610b9e175454c81430072181c309861b0bda024c2fa4097843a0a1c0058283050a085c211842f071a026c07f80c1021a00dc13085cf0baa2a640a180390c0e184c30d85ed0c7e17d4205809381be056201cc0390c5617ec30b85f3072e041201cc283050a0e640708119012e024c01c8207020d00de31786430c2a183c30e863d0bee00dc0994185890a138c0c6849f042e0014140828508ba0eac04c819d08a60cc417983ed0552094c0bb4157831a001411a848509c6127c10b815708ba06140c8817b034d00f612b803c834f002c0048099033a0fdc1298259025d0646140828509c612142698177044a0fb405282f2830b138c242849f031a085c002823502ae1174198835882af138c24281d3011a01f426b84d309ee0f342408156826b0fb420680828137002405780a9039e04d2002ca63000a138c22f8485093e11240c14097812e193c323809b0c95046649a8937125e24cc08c893081cb0ee408680ff0826) (ReplayFast.packedGroup 6 0x1184231820309d2139c05f807106de018437e404b89b6283c1418183001a112c02b82d91379011e07089fb006a236407a82dd05be246c00a8051015e294404e403581ea03844fd803505ba0b7c042891a806b003c50282f7002203844fd82cb0b0616042be851b0aee066c07382fd0346246c03580b1008e012c1db82ad05860a8c147837506a600d41af40f5819e236407a82fd123503d606788d900e603844fd89e105be052408440e181c2008403d88d881e727ec06c813f0022236403c809c81db006c46c40e392f627ec06d8a0e81c3043450240d78056281204ec0211409005e04e801713ea136c50482fd01b2005446a843113fe0a7c067409d93ba035c00780e7038227fc0d1823503be27a41e081fd043a00ac04e89970882030a06bc43113fe038406b89f481c300640704017802e0386018807b086227fa020c041097203f41f9813081af0a0c222821e81ab066c27240cf803601ca061c02700e502ae132816480e701cc4a380d5053200141a984db129a01cc4a380371296030c03b83bb068216542c2834d121a02ac1d982ce81870a6403a84ec806f01cc26d894d006e016c49d89430002251c06784451292030c13e800512a625141a981b2806f00dc4a380738502298c03980c281a701dc03a407380e601ec446407380e6123c06a810d128d00de01b8949019f11140694037819e00da06ac4450185034e14c80c2819f136c4a680d9050a004400640c380262542029c0530e5902fe1a9800506bd02ee00989da807b03dc07f803d075d02e62228a0480e7008403940b388fe0baa044c015018e06a40d68089013102b60698215063902961248948812b039408a89f6810322b414a88bc80e7006c4a44063932a04344c9899505321692026c2491119007e013801e806f00844464023800a281200fc0231329004e01b8055020201cc009806300ea00dc00f8289000a01dc1e983cb06d60ed41d880110336013203bc17704a610a203ac01100ea01da00fc01f00c501f6112807c806f00dc1418a63002500de009808100ce02b400a8421090a0254271800508e206740d7846307e2066c23784db0ade12e4052803701f60302052c4f30135019e00a8421014a038c0c3819500cd02b600980810157138c0d7806e810301cc0404089811a035a040c4db01da00b405c891e80ef02642b5807c80eb065c20e404583360704160832f019d00f60cc81808027004c02a80ba803f01ec07a4013802600f4512801f01a900f600f801301c202ec00a8013003e136c238819d035e00a410981e7046e08c401e8045088a063a022c0bb002a004c00f84db08e206740d780290426079c11b8231020a00f6079805101120b7401e8445144e269406d80ad138900f650c899f074202b44e0401f812a02ea009c0bb003e004c0ce803d0336046a01ec471033a084c0f38237035e005403a8157028a02fc0594013817600f4009803d008a02ea01ec01f0176005401880b2803f136c05d803d033a066c238819d0426079c04a8015003e030c0298107088a00941ca896502e224fa00fc471033a084c0f38239012a00b41188029046e06bc00a8051010202240a082dd05e2007c2228077015a02fc4e880ab146d02fe08c829e80ef26bc4d680d9053d007e03b841b0b12007c23588f080ef140c05689c908f2055201ec0bb033a066c01e407580a202fa01ec095003e00f2022c28700ee039c02280c900e902ee05d8101801e018a05dc06300e601ec01680ba81db01ec03140e3802a0642070c985088a25fa06bc15d01f1030601685008027004c03b407d80fa02640ac40b980c601cc0168a29130e28bc51680d905be036c01289c7088a257406b8a3080e7018c007806300f600b403980b900c6004401489a101c2287c0bf80c081c302e450a807300c6004406c813f018101ce031807b005a01cc05c891d143a270c50a898105be036c26d8a1e81b70d6c1d0407380c601ec031801100e612fc05c80da80e702e403980db805a0302039c0b900c6004402b80db01e60dbc0cd80e7038201cc21b81a903ce099410781bf01c60034070844501b2289a071c60d0c32062430840db81ae031c06d80e1805a285206dc0d90052268a06bc0570022066c0738421086e02640af822501f102e6031807b00c6003c01680630382077c07381a30022066c21b80b90052269c01283c103fa257c10e80ec817300b426d80b881a304e40a840b980c60044014819b01ce07040d181df004a025c1e081fd043a02e406889cf01b204ec09f80bc8173068c4b0892512c602e41ad8a570202035c2ab40d1886e015c22089a9135603640db80f90252057c0d4818b037e038204bc1c10336045c039c0110336070421b81e7042e07c2031c01f012e018c472810d003e018c01688e680c7007c04b806311b604340a1406389b6007c04b8073021a00b406880e311f2036c00c806281c700a400c82810246009401688b311860a5444a40d1805a23ea039c88711e201cc01488b1005a23b414180d111de017c14581270325034601488b11146009444982951182088420d813d0786038a039c003005a23b403988ef00be0a2c47988f7036e00a401284f91162224c06888c080e7228c443802d11da000c000816d11e606dc01480251162224c0688073118103460ad810f11ee07b4096821d0882))) (q (q (ReplayFast.packedGroup 6 0x234401cc1c101ce077c0d1800903fa26d2018c01313c9001e003811300e5003614080190019007e03f801e8007000c01e4029800600fa013c003027d009600180fe801b000c006401f800604da005c0090179001e012801e8007009c003800b0072000c014803109dd00e603d8029800e00ac0144037801226d2014c00b005203644f9800f11a20074003402989b601740138029023200d60098a008053002c0208a00804f00ac003400b8052001e00980390192001c013804f13ee04640054027802600e406480070126002e50084f10abe001c01c80c913d6031c4dd822100060352003c003000e00c400980d913b2036401c80c9009e25cc06389b5000e0124005805f0069002e024803501b227e4005807900e6037c0234007806e009c003805301b200e406489d900c2021c00b406181b2276404580458042233201bc02d00a5009e029802d098e001e0228053005a036401c80c70192001c04389b4800f018401680d9004e001c04880d90006088425b84e4804f018c0138915006e068c0fe81e100c900de0738350804f000c20d824704860884003813d0e76009c08e83bb006e053c1ee82dd00da01a40d180b1030e029c0ef81b100cf04ac0ed406392e6008403d889e80c300b401c80c9010e013a022c053005a011400b8039018e00b44d980c9009e008404588ce808b014c01680170072031c06c8061136a018c0228039018e087406480bc808b00e406380c9008a027a031c0030536014c01680610072031c4b6800b0b2e15bc5228033070a147a030c00300af061420d40538026015c05d805101b2014c00189ff024627ca02bc0d900720324009808713e5014e01c80c7002626da024c00302d500e601c80131326004c06c80530092004c031403989b600e40664053931a032c4cc4049805a0a7400180611322066c4c7822109c9010604989f68077279424483c306720cb44ec818d0ad20d7c1a040358a8e005a00ac055002611c40ef89fd09b627dc4ec80151032005c02989b50442106c0ed83c30926091c2c4856302420b3c1e782cd06aa0d5c2a980430341008e01189b68013004c004804107b200ec2a78285006a00cc22280390056264c15382e902e6138201ac01300120b540204009802600e44f28009050a111453189ee801300e400989e5006a004c4eb800506a6004c02489130072279400b82df0076015c19c8139004e05441758945034611fc4f6817d05ee27c40158a41148a13044c8821d047a056c0044049802600ec17e808e8077004c01c803b0092279202bc4db00ae017600989ea80af004c020828501ca0254222816e809f27ac06c89e48083005c020804f00ae00d403b806680af00d41eb803b00ae0bf4278405780720f5c05f83bb068216542c282cd05ba06bc0a8404f808200e401d82fd0965010601d8039009e01044ec802b004213844c988d1024a004410e805d032e1392020c04f0072136c2228033090a138c02080770132078c26284a0809f00e402b801700760eec1e683d7017e01c416f834d0b02161c222851b0aee1434019828f0682001402082ad055e235c1b581a303360ed4027806a80e300e41eb80bf077600ec4ec89f7068216542a98585059e0b3417a82f705ba04cc4fc405d844601f202bc05709b6246202bc039122a00ec19c802b088a243c0198041035206b401380730882023408884208077008c1418a4500a6008c01c800f0092234400e8993019e11e4063828314c6015c02e815b00760c0c05b80c5079a139c18e812502ce118c05580a080930124011405d89b60a0c054805d02d20aac19a814680a7008c038828300a501c6011800f0072046406384fa8013002400580f880830344002402389b600e44f980230082005a011c03913e62804011897480cb040c019403989b6006406e80650072088c112842101d10196086801300320a04032804501860a54030406580260194037c0b913e5019600c828100de0a544ca801d00c901be039801b00cb01ec4694041850a298c05c402381720104039833913b6019424782c7051211c40518023027202cc501406593b6028c2718a0300de05ec08b4041858e01040328994808301c4247805701b20a2419c815b0082008a038c48f00e1019600b8065136e0074469844500e300cc06c82fd00ae008c03a826302be0894234812e80cb036c16f801d122e0bf44694061818200ac1a740518026279a025c049021a2762024c283088a011e5318032806b1114019c0e1006a011c502800f11b20a0c26d8a0f13de27840198a1108fe0074184899b08f20f1c04180650b5e139c0d181ad08ba012400d83ed07ee26f40a98072808f00cc5088097094d00d60198a11002e017c50280e113f6136c50780d9006a2364008813f018500d60198a11002e017c04e4033806a28140618033002e038402c8047133602d40798a0e808f035c01ac033002e01e4039800f01d900ce07089fb13c200d446c80470042281414180f509b6283c06c840108ce27bc01981a3035201244de805714a200744cd80ad01560222024c5470a1e067a019c4db141e058414189fb01b2100416380510066012421f804b0296117c16484e705e50126163828313f6136c50780d9080200cc46c800101c600744de899b02b601240b380eb0269014626d8a0f050627ec06c84011236) (ReplayFast.packedGroup 4 0xb4009897311a200041e081e1004200cc14c801e8003004c468801d005a136c009800b11a227dc00080170006006c039814d006d000e26d80131326068c468800b002e27dc0f48003029e006c039815b136a0f0c05f853a8017004c005801f096600b4009803913c9002e009800f00f203ba003c0230059001601a8013088a00cc0028013002e0a6400f8007011e00b414c8009031a137a003c4db09e1001600984450066136c016819b00ea098c0078011005e0024002800b01a608742d8825104a603f4272809b004a010400340358026111416a8032805b011c00f802d00260112016c013007e005c0098035005a0bf4488896f05be036c00489b0807f004c023803f003d011e009804a806b136c00989de805b00b400989d8805b0434016801f00f60112016c02d003d008e1108036803f014401a80470176007c009801713e600640918022808f00d400984450066004c00f8017017600240c689b6806b136c01a401f858e007c00980a500b20a140068a6300dd007e009801700a2276c00880e70336139410e8221136e016c1ec801f054d0106027807b008e004c00b804f0092279c4f882fd12260de44f282df05ae0024020404f8026233a024c01309b627aa023c013004e00444674041802626ca01fc011004e030a01ec033088a)) (q (ReplayFast.packedGroup 3 0x136c002800109e2000c01640058026023a001c01900260a04001802b004202040138123002d000e14e802100990006002803109b600b4009800100aa005c23881df103227dc00381db00ce159c12385890b2e00244da8003031a00ec00a803280070f0c07882910242047c16d846b0a560e5c1f38042800300b4009800b002e0004017801b13ca003c00f803d00ea136c01682630022004c4fb84e509c200ac4c98163000626d4220824d049e00a418f400380ae00b2000c0130006000200dc0130007001c018400189b600b400988d10016005c4fb800113ca008400e801b003e264c0398283052a06944da40018062) (ReplayFast.packedGroup 0 0x2003400080030216007a001c00100f6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16148 : (runProg 6 (evenMask 217) (s16148,get4 s16148 0) p16148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h74 h82 h83 h85 h89 h115 h116 h118 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u125 (R u118 (R u113 Z2712 113) 118) 125)
  have u54 := (R u118 Z2734 118)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s16148 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z6310,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1419 32),(R Z7598 u83 83),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2405 48),Z4184⟩,⟨⟨Z294,Z6704,Z294,Z294⟩,(R u113 (R u65 Z1695 65) 113),(R u118 (R u116 Z2878 116) 118),Z4930⟩,⟨⟨Z565,Z6861,Z565,Z565⟩,Z2009,(R u48 (R u32 Z3283 32) 48),Z5508⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R Z7229 u74 74) u85 85),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,Z2224,Z3661,Z6002⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R Z6418 u83 83),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1483,(R Z7657 u85 85),Z1483,Z1483⟩,(R u48 Z2471 48),Z4516⟩,⟨⟨Z340,(R (R Z6752 u74 74) u85 85),Z340,Z340⟩,(R u3 Z1783 3),(R Z2994 u114 114),Z5046⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z7040 u74 74) u83 83),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R u48 Z2045 48),Z3393,Z5603⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z7334 u85 85),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,(R u48 Z2254 48),Z3739,Z6108⟩⟩,⟨⟨⟨Z185,(R Z6498 u89 89),Z185,Z185⟩,(R u32 Z1573 32),(R u113 Z2518 113),Z4720⟩,⟨⟨Z403,Z6783,Z403,Z403⟩,(R u116 Z1860 116),(R u116 Z3080 116),Z5122⟩,⟨⟨Z694,Z7080,Z694,Z694⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3452,Z5705⟩,⟨⟨(R u32 Z1203 32),(R Z7424 u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2310,Z3859,(R Z6170 u74 74)⟩⟩,⟨⟨⟨Z261,Z6570,Z261,Z261⟩,(R u32 Z1642 32),(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4819⟩,⟨⟨Z519,(R Z6826 u85 85),Z519,Z519⟩,Z1946,(R Z3184 u54 54),Z5236⟩,⟨⟨Z765,Z7138,Z765,Z765⟩,Z2159,Z3555,Z5862⟩,⟨⟨Z1317,(R (R Z7575 u83 83) u85 85),Z1317,Z1317⟩,(R u48 Z2360 48),Z3980,(R Z6246 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6334,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1431 32),(R Z7605 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2410 48),Z4260⟩,⟨⟨Z298,Z6722,Z298,Z298⟩,Z1712,(R u125 (R u113 Z2930 113) 125),Z4971⟩,⟨⟨Z591,Z6878,Z591,Z591⟩,Z2019,(R u112 (R u96 Z3309 96) 112),Z5534⟩,⟨⟨Z941,(R (R Z7245 u74 74) u89 89),Z941,Z941⟩,Z2233,Z3668,(R Z6036 u74 74)⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R Z6436 u83 83),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u32 Z1522 32),(R Z7688 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2475 112),Z4548⟩,⟨⟨(R Z348 u67 67),(R Z6761 u74 74),(R Z348 u67 67),(R Z348 u67 67)⟩,(R (R Z1815 u67 67) u115 115),Z3018,Z5058⟩,⟨⟨Z652,(R Z7049 u74 74),Z652,Z652⟩,(R u112 Z2058 112),Z3412,Z5652⟩,⟨⟨(R u118 (R u82 Z1134 82) 118),Z7363,(R u118 (R u82 Z1134 82) 118),(R u118 (R u82 Z1134 82) 118)⟩,(R u112 Z2269 112),Z3760,(R Z6120 u83 83)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6522 u89 89),(R Z189 u67 67),(R Z189 u67 67)⟩,(R u32 Z1580 32),(R u116 Z2672 116),Z4736⟩,⟨⟨(R u65 Z447 65),Z6790,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1873,(R u125 Z3132 125),Z5137⟩,⟨⟨(R Z720 u74 74),(R Z7098 u83 83),(R Z720 u74 74),(R Z720 u74 74)⟩,Z2116,Z3463,Z5749⟩,⟨⟨(R u32 Z1218 32),Z7444,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u125 Z2327 125),Z3864,(R (R Z6190 u74 74) u89 89)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z6588,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R u96 Z1647 96),Z2795,Z4900⟩,⟨⟨Z531,(R Z6831 u89 89),Z531,Z531⟩,(R u118 Z1958 118),(R u125 (R u118 Z3193 118) 125),Z5248⟩,⟨⟨Z775,(R (R Z7176 u74 74) u85 85),Z775,Z775⟩,Z2183,Z3561,Z5871⟩,⟨⟨Z1360,(R (R Z7580 u83 83) u89 89),Z1360,Z1360⟩,(R u48 Z2364 48),Z4012,Z6254⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z6402 u83 83) u85 85),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u96 Z1445 96),(R Z7627 u83 83),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2430 112),Z4396⟩,⟨⟨(R u3 Z306 3),(R Z6737 u89 89),(R u3 Z306 3),(R u3 Z306 3)⟩,Z1749,(R u50 Z2957 50),Z4992⟩,⟨⟨(R Z617 u74 74),(R (R Z6959 u83 83) u85 85),(R Z617 u74 74),(R Z617 u74 74)⟩,Z2024,Z3331,Z5563⟩,⟨⟨(R (R Z1015 u18 18) u52 52),(R (R Z7321 u83 83) u89 89),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,Z2238,Z3697,(R Z6050 u83 83)⟩⟩,⟨⟨⟨(R u3 Z146 3),(R Z6456 u85 85),(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u96 Z1546 96),(R Z7702 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2479 112),Z4600⟩,⟨⟨Z353,Z6769,Z353,Z353⟩,(R Z1844 u52 52),Z3028,Z5065⟩,⟨⟨Z666,(R Z7056 u85 85),Z666,Z666⟩,(R u112 Z2067 112),Z3434,Z5681⟩,⟨⟨Z1148,(R (R Z7411 u83 83) u85 85),Z1148,Z1148⟩,(R u112 Z2279 112),Z3823,Z6130⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6538,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1601 96),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4744⟩,⟨⟨Z472,(R Z6808 u83 83),Z472,Z472⟩,Z1899,(R u125 (R Z3152 u117 117) 125),Z5165⟩,⟨⟨Z737,(R Z7104 u83 83),Z737,Z737⟩,Z2135,Z3519,Z5800⟩,⟨⟨(R u96 Z1241 96),Z7458,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u125 Z2337 125),Z3874,(R Z6206 u74 74)⟩⟩,⟨⟨⟨Z277,Z6618,Z277,Z277⟩,(R u96 Z1651 96),Z2821,Z4908⟩,⟨⟨Z544,Z6841,Z544,Z544⟩,(R u118 Z1970 118),(R u125 Z3248 125),Z5304⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R Z2187 u74 74),Z3615,(R Z5964 u74 74)⟩,⟨⟨Z1385,(R (R Z7586 u83 83) u89 89),Z1385,Z1385⟩,(R u112 Z2385 112),Z4080,Z6266⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z6411 u83 83),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u96 Z1457 96),(R Z7645 u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2435 112),Z4488⟩,⟨⟨(R u3 Z317 3),Z6745,(R u3 Z317 3),(R u3 Z317 3)⟩,(R Z1762 u114 114),Z2962,Z5001⟩,⟨⟨Z628,(R Z6964 u83 83),Z628,Z628⟩,(R u48 Z2035 48),Z3341,Z5571⟩,⟨⟨(R u116 (R u82 Z1030 82) 116),(R Z7325 u83 83),(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,(R u48 Z2247 48),Z3704,Z6090⟩⟩,⟨⟨⟨Z161,(R Z6482 u85 85),Z161,Z161⟩,⟨(R u96 Z1558 96),Z7794,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2483 112),Z4652⟩,⟨⟨Z377,Z6776,Z377,Z377⟩,(R u116 Z1850 116),(R Z3050 u115 115),Z5108⟩,⟨⟨Z670,Z7066,Z670,Z670⟩,Z2083,Z3441,Z5692⟩,⟨⟨Z1164,(R Z7415 u83 83),Z1164,Z1164⟩,(R u112 Z2287 112),Z3830,Z6142⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6556,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1608 96),(R u118 Z2776 118),Z4769⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z6815 u83 83),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R Z1922 u117 117),(R u125 (R Z3157 u117 117) 125),Z5184⟩,⟨⟨Z749,(R Z7115 u85 85),Z749,Z749⟩,Z2144,Z3525,Z5849⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7568 u83 83) u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u125 Z2341 125),Z3880,(R Z6228 u74 74)⟩⟩,⟨⟨⟨Z290,Z6648,Z290,Z290⟩,(R u96 Z1655 96),(R Z2838 u115 115),Z4923⟩,⟨⟨(R Z560 u67 67),Z6848,(R Z560 u67 67),(R Z560 u67 67)⟩,Z1990,Z3262,Z5414⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7220 u74 74) u83 83),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2203,Z3639,(R Z5980 u83 83)⟩,⟨⟨(R (R Z1410 u83 83) u89 89),(R Z7593 u83 83),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,Z2401,Z4148,Z6284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6314,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1420 32),(R Z7601 u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2406 48),Z4192⟩,⟨⟨Z295,Z6715,Z295,Z295⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2921 113),Z4935⟩,⟨⟨Z567,Z6865,Z567,Z567⟩,Z2010,(R u48 (R u32 Z3284 32) 48),Z5525⟩,⟨⟨(R (R u82 (R Z932 u81 81) 82) u114 114),(R (R Z7231 u74 74) u85 85),(R (R u82 (R Z932 u81 81) 82) u114 114),(R (R u82 (R Z932 u81 81) 82) u114 114)⟩,Z2229,Z3663,Z6004⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R Z6420 u83 83),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u125 Z1502 125),(R Z7658 u85 85),(R u125 Z1502 125),(R u125 Z1502 125)⟩,(R u112 Z2472 112),Z4520⟩,⟨⟨Z342,(R Z6754 u74 74),Z342,Z342⟩,(R (R Z1786 u33 33) u51 51),(R Z2997 u114 114),Z5053⟩,⟨⟨Z645,(R (R Z7041 u74 74) u85 85),Z645,Z645⟩,(R u48 Z2047 48),Z3394,Z5625⟩,⟨⟨Z1095,(R Z7336 u85 85),Z1095,Z1095⟩,(R u48 Z2259 48),Z3756,Z6110⟩⟩,⟨⟨⟨Z186,(R Z6502 u89 89),Z186,Z186⟩,(R u32 Z1575 32),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z4732⟩,⟨⟨Z404,Z6784,Z404,Z404⟩,(R u116 Z1863 116),(R u116 Z3092 116),Z5126⟩,⟨⟨Z695,(R (R Z7095 u83 83) u85 85),Z695,Z695⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3456,Z5706⟩,⟨⟨(R u32 Z1209 32),(R Z7425 u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2313,Z3860,(R Z6172 u74 74)⟩⟩,⟨⟨⟨Z262,Z6572,Z262,Z262⟩,(R u96 Z1643 96),(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4831⟩,⟨⟨(R u3 Z520 3),(R Z6827 u85 85),(R u3 Z520 3),(R u3 Z520 3)⟩,(R u118 Z1953 118),(R u125 (R u118 Z3189 118) 125),Z5240⟩,⟨⟨Z767,Z7141,Z767,Z767⟩,Z2170,Z3557,Z5865⟩,⟨⟨(R u82 Z1348 82),(R (R Z7576 u83 83) u85 85),(R u82 Z1348 82),(R u82 Z1348 82)⟩,(R u48 Z2361 48),Z3984,(R Z6248 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6338,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1432 32),(R Z7609 u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2411 48),Z4276⟩,⟨⟨Z299,Z6728,Z299,Z299⟩,(R u50 Z1724 50),(R u113 Z2933 113),Z4980⟩,⟨⟨Z600,Z6881,Z600,Z600⟩,Z2020,(R u112 (R u96 Z3310 96) 112),Z5538⟩,⟨⟨(R u3 Z944 3),(R Z7262 u74 74),(R u3 Z944 3),(R u3 Z944 3)⟩,Z2235,Z3670,Z6038⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R Z6438 u83 83),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u32 Z1523 32),(R Z7689 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2476 112),Z4564⟩,⟨⟨(R Z349 u67 67),(R Z6762 u74 74),(R Z349 u67 67),(R Z349 u67 67)⟩,(R (R Z1817 u67 67) u115 115),(R (R Z3021 u51 51) u57 57),Z5060⟩,⟨⟨Z658,(R Z7050 u74 74),Z658,Z658⟩,(R u112 Z2061 112),Z3418,Z5658⟩,⟨⟨(R u82 Z1138 82),Z7366,(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R u112 Z2273 112),Z3763,(R Z6122 u85 85)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z6524 u89 89),(R Z190 u67 67),(R Z190 u67 67)⟩,(R u32 Z1581 32),(R u116 Z2673 116),Z4737⟩,⟨⟨(R u65 Z450 65),Z6791,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R u125 Z3141 125),Z5145⟩,⟨⟨Z721,(R Z7099 u83 83),Z721,Z721⟩,Z2119,Z3500,Z5752⟩,⟨⟨(R u32 Z1221 32),Z7445,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u125 Z2329 125),Z3866,(R (R Z6192 u74 74) u89 89)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6590,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u96 Z1648 96),Z2796,Z4903⟩,⟨⟨Z539,(R Z6836 u89 89),Z539,Z539⟩,(R u118 Z1960 118),(R u118 Z3201 118),Z5250⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7177 u74 74) u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R Z2184 u74 74),Z3572,Z5872⟩,⟨⟨Z1374,(R (R Z7581 u83 83) u89 89),Z1374,Z1374⟩,(R u112 Z2375 112),Z4024,Z6258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z6404 u83 83) u85 85),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1450 96),(R Z7630 u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2431 112),Z4400⟩,⟨⟨Z308,Z6738,Z308,Z308⟩,Z1751,Z2958,Z4994⟩,⟨⟨Z618,(R (R Z6960 u83 83) u89 89),Z618,Z618⟩,Z2025,Z3333,Z5564⟩,⟨⟨(R u82 Z1027 82),(R Z7322 u83 83),(R u82 Z1027 82),(R u82 Z1027 82)⟩,Z2239,Z3699,(R Z6058 u89 89)⟩⟩,⟨⟨⟨Z158,(R Z6458 u85 85),Z158,Z158⟩,⟨(R u96 Z1548 96),(R Z7709 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2480 112),Z4616⟩,⟨⟨Z354,Z6770,Z354,Z354⟩,Z1846,Z3041,Z5066⟩,⟨⟨Z667,Z7059,Z667,Z667⟩,(R u112 Z2071 112),Z3436,Z5687⟩,⟨⟨Z1159,(R (R Z7412 u83 83) u89 89),Z1159,Z1159⟩,(R u112 Z2280 112),Z3824,Z6134⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6542,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1602 96),(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4751⟩,⟨⟨Z475,(R Z6809 u83 83),Z475,Z475⟩,Z1901,(R u125 (R Z3153 u117 117) 125),Z5173⟩,⟨⟨Z745,(R Z7105 u83 83),Z745,Z745⟩,Z2136,Z3521,Z5816⟩,⟨⟨(R u96 Z1242 96),Z7461,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u125 Z2338 125),Z3875,(R Z6208 u74 74)⟩⟩,⟨⟨⟨Z282,Z6642,Z282,Z282⟩,(R u96 Z1652 96),(R (R Z2834 u115 115) u117 117),Z4909⟩,⟨⟨Z545,Z6844,Z545,Z545⟩,Z1972,(R u125 Z3250 125),Z5309⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7217 u74 74) u83 83),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R Z2188 u74 74),Z3617,Z5966⟩,⟨⟨(R (R Z1407 u83 83) u89 89),(R Z7588 u83 83),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u112 Z2387 112),Z4084,Z6268⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R Z6412 u83 83),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u96 Z1458 96),(R Z7649 u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2457 48),Z4492⟩,⟨⟨Z320,(R Z6748 u74 74),Z320,Z320⟩,(R Z1763 u114 114),Z2965,Z5005⟩,⟨⟨Z634,(R Z6968 u83 83),Z634,Z634⟩,(R u48 Z2038 48),Z3372,Z5583⟩,⟨⟨(R u116 (R u82 Z1031 82) 116),(R Z7329 u83 83),(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,(R u48 Z2248 48),Z3706,(R Z6102 u74 74)⟩⟩,⟨⟨⟨Z180,(R Z6484 u85 85),Z180,Z180⟩,⟨(R u96 Z1559 96),Z7830,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2484 112),Z4668⟩,⟨⟨Z378,Z6777,Z378,Z378⟩,(R u116 Z1852 116),Z3052,Z5116⟩,⟨⟨Z671,(R Z7069 u83 83),Z671,Z671⟩,Z2084,Z3445,Z5694⟩,⟨⟨Z1167,(R Z7416 u83 83),Z1167,Z1167⟩,Z2295,Z3831,Z6154⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6558,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1629 32),(R u118 Z2780 118),Z4775⟩,⟨⟨Z512,(R Z6819 u85 85),Z512,Z512⟩,(R Z1923 u117 117),(R (R Z3179 u54 54) u61 61),Z5189⟩,⟨⟨Z761,(R Z7116 u85 85),Z761,Z761⟩,Z2145,Z3527,Z5852⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7569 u83 83) u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2343,Z3881,Z6234⟩⟩,⟨⟨⟨Z291,Z6690,Z291,Z291⟩,(R u96 Z1656 96),Z2840,Z4924⟩,⟨⟨(R Z562 u67 67),Z6849,(R Z562 u67 67),(R Z562 u67 67)⟩,Z1993,Z3264,Z5417⟩,⟨⟨(R u82 Z920 82),(R (R Z7224 u74 74) u83 83),(R u82 Z920 82),(R u82 Z920 82)⟩,Z2204,Z3641,(R Z5986 u89 89)⟩,⟨⟨(R Z1411 u83 83),(R Z7594 u83 83),(R Z1411 u83 83),(R Z1411 u83 83)⟩,(R u48 Z2402 48),Z4152,Z6288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6318,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1426 32),(R Z7602 u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2408 48),Z4224⟩,⟨⟨Z296,(R Z6718 u83 83),Z296,Z296⟩,(R u113 (R u65 Z1704 65) 113),(R u125 (R u113 Z2924 113) 125),Z4936⟩,⟨⟨Z588,Z6866,Z588,Z588⟩,Z2015,(R u112 (R u96 Z3300 96) 112),Z5529⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u114 114),(R (R Z7235 u74 74) u85 85),(R (R u82 (R Z933 u81 81) 82) u114 114),(R (R u82 (R Z933 u81 81) 82) u114 114)⟩,Z2230,Z3665,Z6018⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z6422 u83 83),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u125 Z1508 125),(R Z7664 u85 85),(R u125 Z1508 125),(R u125 Z1508 125)⟩,(R u112 Z2473 112),Z4524⟩,⟨⟨Z346,(R Z6755 u74 74),Z346,Z346⟩,Z1796,(R Z2998 u114 114),Z5055⟩,⟨⟨Z650,(R Z7044 u74 74),Z650,Z650⟩,(R u48 Z2048 48),Z3397,Z5635⟩,⟨⟨(R (R Z1121 u18 18) u54 54),(R Z7340 u85 85),(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,(R u48 Z2260 48),Z3758,Z6112⟩⟩,⟨⟨⟨Z187,(R Z6506 u89 89),Z187,Z187⟩,(R u32 Z1577 32),(R u50 (R u49 Z2530 49) 50),Z4733⟩,⟨⟨Z405,Z6785,Z405,Z405⟩,Z1866,(R u116 Z3093 116),Z5127⟩,⟨⟨Z706,(R (R Z7096 u83 83) u89 89),Z706,Z706⟩,Z2110,Z3460,Z5707⟩,⟨⟨(R u32 Z1215 32),(R Z7431 u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R Z2319 u61 61),Z3861,(R Z6176 u74 74)⟩⟩,⟨⟨⟨Z263,Z6574,Z263,Z263⟩,(R u96 Z1644 96),(R u118 (R Z2786 u114 114) 118),Z4869⟩,⟨⟨Z522,(R Z6829 u89 89),Z522,Z522⟩,(R u118 Z1956 118),(R u125 Z3190 125),Z5242⟩,⟨⟨Z773,Z7155,Z773,Z773⟩,Z2176,Z3559,Z5868⟩,⟨⟨(R u82 Z1351 82),(R (R Z7578 u83 83) u89 89),(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u48 Z2362 48),Z3988,(R Z6250 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z6340,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u96 Z1440 96),(R Z7610 u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2428 112),Z4288⟩,⟨⟨Z300,(R Z6735 u83 83),Z300,Z300⟩,(R u50 Z1729 50),(R u125 (R u113 Z2936 113) 125),Z4984⟩,⟨⟨(R Z614 u74 74),(R Z6888 u83 83),(R Z614 u74 74),(R Z614 u74 74)⟩,Z2021,Z3324,Z5541⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7294 u83 83),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z2236,Z3672,Z6040⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z6440 u83 83),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1532 32),(R Z7697 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2477 112),Z4568⟩,⟨⟨(R Z351 u67 67),(R Z6766 u83 83),(R Z351 u67 67),(R Z351 u67 67)⟩,Z1818,(R (R Z3023 u51 51) u57 57),Z5061⟩,⟨⟨Z659,(R Z7051 u74 74),Z659,Z659⟩,(R u112 Z2064 112),Z3432,Z5671⟩,⟨⟨(R u118 (R u82 Z1139 82) 118),Z7367,(R u118 (R u82 Z1139 82) 118),(R u118 (R u82 Z1139 82) 118)⟩,(R u112 Z2274 112),Z3764,(R Z6124 u85 85)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z6528 u89 89),(R Z191 u67 67),(R Z191 u67 67)⟩,(R u96 Z1599 96),(R u116 Z2674 116),Z4742⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z6806 u83 83) u85 85),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R u125 Z3143 125),Z5158⟩,⟨⟨(R Z723 u74 74),(R Z7100 u83 83),(R Z723 u74 74),(R Z723 u74 74)⟩,Z2130,Z3506,Z5785⟩,⟨⟨(R u96 Z1229 96),Z7453,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u125 Z2331 125),Z3868,(R Z6194 u74 74)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6592,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u96 Z1649 96),Z2807,Z4904⟩,⟨⟨Z541,Z6839,Z541,Z541⟩,(R u118 Z1962 118),Z3211,Z5256⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7189 u74 74) u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R Z2185 u74 74),Z3579,Z5956⟩,⟨⟨Z1375,(R (R Z7584 u83 83) u89 89),Z1375,Z1375⟩,(R u112 Z2376 112),Z4028,Z6260⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z6406 u83 83) u89 89),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u96 Z1451 96),(R Z7643 u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2432 112),Z4416⟩,⟨⟨Z309,Z6739,Z309,Z309⟩,Z1753,Z2959,Z4996⟩,⟨⟨Z621,(R Z6961 u83 83),Z621,Z621⟩,Z2027,Z3337,Z5567⟩,⟨⟨(R u116 (R u82 Z1028 82) 116),(R Z7323 u83 83),(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,Z2241,Z3701,Z6062⟩⟩,⟨⟨⟨Z159,(R Z6460 u85 85),Z159,Z159⟩,⟨(R u96 Z1556 96),Z7774,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2481 112),Z4628⟩,⟨⟨Z356,Z6771,Z356,Z356⟩,(R u116 Z1847 116),(R Z3046 u115 115),Z5070⟩,⟨⟨Z668,Z7060,Z668,Z668⟩,(R u112 Z2074 112),Z3437,Z5688⟩,⟨⟨Z1160,(R Z7413 u83 83),Z1160,Z1160⟩,(R u112 Z2281 112),Z3827,Z6136⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6544,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1605 96),(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4755⟩,⟨⟨Z478,(R Z6810 u83 83),Z478,Z478⟩,Z1906,(R u125 (R Z3155 u117 117) 125),Z5176⟩,⟨⟨Z746,(R Z7108 u85 85),Z746,Z746⟩,Z2139,Z3522,Z5834⟩,⟨⟨(R u96 Z1244 96),Z7465,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2339,Z3876,(R Z6222 u74 74)⟩⟩,⟨⟨⟨Z283,Z6644,Z283,Z283⟩,(R u96 Z1653 96),(R (R Z2835 u115 115) u117 117),Z4912⟩,⟨⟨Z548,Z6845,Z548,Z548⟩,Z1977,(R u125 Z3251 125),Z5312⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7218 u74 74) u83 83),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2189,Z3620,Z5970⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R Z7589 u83 83),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u112 Z2388 112),Z4100,Z6280⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R Z6414 u83 83),(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1466,(R Z7652 u85 85),Z1466,Z1466⟩,(R u48 Z2458 48),Z4508⟩,⟨⟨Z330,(R Z6749 u74 74),Z330,Z330⟩,Z1765,Z2988,Z5029⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6973 u85 85),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,(R u48 Z2039 48),Z3378,Z5585⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7330 u83 83),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,(R u48 Z2249 48),Z3710,(R Z6104 u74 74)⟩⟩,⟨⟨⟨Z181,(R Z6494 u89 89),Z181,Z181⟩,(R u96 Z1560 96),(R u112 Z2485 112),Z4688⟩,⟨⟨Z379,(R Z6780 u83 83),Z379,Z379⟩,(R u116 Z1854 116),Z3075,Z5117⟩,⟨⟨Z676,Z7078,Z676,Z676⟩,(R (R Z2105 u9 9) u33 33),Z3447,Z5697⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7420 u83 83),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2306,Z3852,Z6158⟩⟩,⟨⟨⟨(R Z244 u85 85),Z6560,(R Z244 u85 85),(R Z244 u85 85)⟩,(R u32 Z1636 32),(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4776⟩,⟨⟨(R u3 Z517 3),(R Z6820 u85 85),(R u3 Z517 3),(R u3 Z517 3)⟩,Z1924,(R Z3181 u61 61),Z5192⟩,⟨⟨Z762,(R Z7119 u89 89),Z762,Z762⟩,Z2146,Z3533,Z5859⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7570 u83 83) u85 85),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2352 48),Z3884,(R Z6242 u83 83)⟩⟩,⟨⟨⟨Z292,Z6692,Z292,Z292⟩,(R u96 Z1657 96),(R (R Z2866 u52 52) u54 54),Z4927⟩,⟨⟨(R Z563 u67 67),Z6853,(R Z563 u67 67),(R Z563 u67 67)⟩,Z2002,(R u48 (R u32 Z3274 32) 48),Z5474⟩,⟨⟨(R u82 Z921 82),(R (R Z7225 u74 74) u83 83),(R u82 Z921 82),(R u82 Z921 82)⟩,Z2205,Z3644,(R Z5988 u89 89)⟩,⟨⟨(R (R Z1412 u83 83) u89 89),(R Z7595 u83 83),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u48 Z2403 48),Z4160,(R Z6298 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z6324,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1430 32),(R Z7603 u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2409 48),Z4232⟩,⟨⟨Z297,Z6721,Z297,Z297⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2927 113),Z4957⟩,⟨⟨Z590,Z6867,Z590,Z590⟩,Z2016,(R u112 (R u96 Z3306 96) 112),Z5530⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u114 114),(R (R Z7239 u74 74) u89 89),(R (R u82 (R Z934 u81 81) 82) u114 114),(R (R u82 (R Z934 u81 81) 82) u114 114)⟩,Z2231,Z3666,Z6020⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z6434 u83 83),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7670 u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u112 Z2474 112),Z4532⟩,⟨⟨(R Z347 u67 67),(R Z6756 u74 74),(R Z347 u67 67),(R Z347 u67 67)⟩,(R (R Z1814 u67 67) u115 115),Z3009,Z5056⟩,⟨⟨Z651,(R Z7046 u74 74),Z651,Z651⟩,(R u48 Z2050 48),Z3399,Z5649⟩,⟨⟨(R u82 Z1133 82),Z7353,(R u82 Z1133 82),(R u82 Z1133 82)⟩,(R u48 Z2261 48),Z3759,(R Z6118 u83 83)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6508 u89 89),(R Z188 u67 67),(R Z188 u67 67)⟩,(R u32 Z1578 32),(R u116 Z2671 116),Z4734⟩,⟨⟨(R u65 Z443 65),Z6786,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1871,Z3101,Z5132⟩,⟨⟨(R Z718 u74 74),(R Z7097 u83 83),(R Z718 u74 74),(R Z718 u74 74)⟩,Z2113,Z3462,Z5744⟩,⟨⟨(R u32 Z1216 32),(R Z7435 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R Z2320 u61 61),Z3863,(R (R Z6182 u74 74) u83 83)⟩⟩,⟨⟨⟨Z267,Z6576,Z267,Z267⟩,(R u96 Z1646 96),Z2787,Z4884⟩,⟨⟨(R u3 Z529 3),(R Z6830 u89 89),(R u3 Z529 3),(R u3 Z529 3)⟩,Z1957,(R u125 (R u118 Z3192 118) 125),Z5247⟩,⟨⟨Z774,(R (R Z7175 u74 74) u83 83),Z774,Z774⟩,Z2179,Z3560,Z5870⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z7579 u83 83) u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u48 Z2363 48),Z4004,(R Z6252 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6344,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1444 96),(R Z7615 u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2429 112),Z4308⟩,⟨⟨(R u3 Z305 3),(R Z6736 u85 85),(R u3 Z305 3),(R u3 Z305 3)⟩,(R (R Z1734 u2 2) u33 33),Z2946,Z4986⟩,⟨⟨Z616,(R Z6919 u83 83),Z616,Z616⟩,Z2022,Z3328,Z5559⟩,⟨⟨Z989,(R (R Z7320 u83 83) u85 85),Z989,Z989⟩,Z2237,Z3684,Z6042⟩⟩,⟨⟨⟨Z141,(R (R Z6450 u85 85) u89 89),Z141,Z141⟩,⟨(R u32 Z1535 32),(R Z7698 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2478 112),Z4584⟩,⟨⟨(R Z352 u67 67),(R Z6768 u89 89),(R Z352 u67 67),(R Z352 u67 67)⟩,Z1822,(R (R Z3025 u51 51) u57 57),Z5064⟩,⟨⟨Z665,(R Z7055 u83 83),Z665,Z665⟩,(R u112 Z2065 112),Z3433,Z5680⟩,⟨⟨(R u118 (R u82 Z1140 82) 118),Z7380,(R u118 (R u82 Z1140 82) 118),(R u118 (R u82 Z1140 82) 118)⟩,(R u112 Z2275 112),Z3820,(R Z6126 u89 89)⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6534,(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1600 96),(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4743⟩,⟨⟨Z471,(R (R Z6807 u83 83) u89 89),Z471,Z471⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R u125 Z3150 125),Z5163⟩,⟨⟨Z724,(R Z7103 u83 83),Z724,Z724⟩,Z2134,Z3512,Z5788⟩,⟨⟨(R u96 Z1235 96),Z7454,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u125 Z2333 125),Z3873,(R Z6198 u74 74)⟩⟩,⟨⟨⟨Z276,Z6616,Z276,Z276⟩,(R u96 Z1650 96),(R (R Z2810 u51 51) u53 53),Z4906⟩,⟨⟨Z542,Z6840,Z542,Z542⟩,(R u118 Z1969 118),(R Z3235 u61 61),Z5265⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7215 u74 74) u83 83) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R Z2186 u74 74),Z3613,Z5958⟩,⟨⟨Z1376,(R (R Z7585 u83 83) u89 89),Z1376,Z1376⟩,(R u112 Z2378 112),Z4044,Z6262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z6410 u83 83),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1452 96),(R Z7644 u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2433 112),Z4476⟩,⟨⟨Z310,Z6740,Z310,Z310⟩,(R Z1761 u114 114),(R u50 Z2961 50),Z5000⟩,⟨⟨Z622,(R Z6962 u83 83),Z622,Z622⟩,(R u48 Z2032 48),Z3339,Z5568⟩,⟨⟨(R u82 Z1029 82),(R Z7324 u83 83),(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R u48 Z2243 48),Z3703,Z6066⟩⟩,⟨⟨⟨Z160,(R Z6468 u85 85),Z160,Z160⟩,⟨(R u96 Z1557 96),Z7779,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2482 112),Z4632⟩,⟨⟨Z359,Z6772,Z359,Z359⟩,Z1848,(R Z3047 u115 115),Z5107⟩,⟨⟨Z669,Z7064,Z669,Z669⟩,(R u112 Z2076 112),Z3439,Z5689⟩,⟨⟨Z1161,(R Z7414 u83 83),Z1161,Z1161⟩,(R u112 Z2286 112),Z3828,Z6138⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6554,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1607 96),(R u116 (R Z2680 u114 114) 116),Z4761⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z6811 u83 83),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R Z1920 u117 117),(R u125 (R Z3156 u117 117) 125),Z5182⟩,⟨⟨Z748,(R Z7109 u85 85),Z748,Z748⟩,Z2142,Z3524,Z5837⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7567 u83 83) u85 85) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u125 Z2340 125),Z3878,(R Z6224 u74 74)⟩⟩,⟨⟨⟨Z289,Z6646,Z289,Z289⟩,(R u96 Z1654 96),(R (R Z2836 u115 115) u117 117),Z4920⟩,⟨⟨(R Z559 u67 67),Z6846,(R Z559 u67 67),(R Z559 u67 67)⟩,Z1989,(R u125 Z3253 125),Z5362⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7219 u74 74) u83 83),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2192,Z3632,(R Z5978 u83 83)⟩,⟨⟨(R Z1409 u89 89),(R Z7590 u83 83),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u112 Z2389 112),Z4116,Z6282⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R Z6416 u83 83),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1478,(R Z7653 u85 85),Z1478,Z1478⟩,(R u48 Z2466 48),Z4512⟩,⟨⟨Z335,(R (R Z6751 u74 74) u83 83),Z335,Z335⟩,(R u3 Z1774 3),(R Z2993 u114 114),Z5037⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6983 u89 89),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R u48 Z2044 48),Z3392,Z5601⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7333 u85 85),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,(R u48 Z2253 48),Z3733,Z6106⟩⟩,⟨⟨⟨Z184,(R Z6496 u89 89),Z184,Z184⟩,Z1572,(R u112 Z2487 112),Z4692⟩,⟨⟨Z380,(R Z6782 u89 89),Z380,Z380⟩,(R u116 Z1856 116),(R Z3078 u52 52),Z5120⟩,⟨⟨Z677,Z7079,Z677,Z677⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3451,Z5704⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z7421 u83 83),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,Z2308,Z3854,Z6162⟩⟩,⟨⟨⟨Z247,Z6564,Z247,Z247⟩,(R u32 Z1640 32),(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4818⟩,⟨⟨Z518,(R Z6822 u85 85),Z518,Z518⟩,Z1931,(R (R Z3182 u54 54) u61 61),Z5213⟩,⟨⟨Z764,Z7128,Z764,Z764⟩,Z2156,Z3553,Z5861⟩,⟨⟨Z1307,(R (R Z7571 u83 83) u85 85),Z1307,Z1307⟩,(R u48 Z2359 48),Z3976,(R Z6244 u83 83)⟩⟩,⟨⟨⟨Z293,Z6702,Z293,Z293⟩,(R u96 Z1658 96),(R u118 (R u116 Z2867 116) 118),Z4929⟩,⟨⟨(R Z564 u67 67),Z6860,(R Z564 u67 67),(R Z564 u67 67)⟩,Z2007,(R u48 (R u32 Z3280 32) 48),Z5505⟩,⟨⟨(R u82 Z926 82),(R (R Z7228 u74 74) u85 85),(R u82 Z926 82),(R u82 Z926 82)⟩,Z2209,Z3660,Z5996⟩,⟨⟨(R u32 Z1418 32),(R Z7597 u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2404 48),Z4168,(R Z6302 u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16148 ok16148)
