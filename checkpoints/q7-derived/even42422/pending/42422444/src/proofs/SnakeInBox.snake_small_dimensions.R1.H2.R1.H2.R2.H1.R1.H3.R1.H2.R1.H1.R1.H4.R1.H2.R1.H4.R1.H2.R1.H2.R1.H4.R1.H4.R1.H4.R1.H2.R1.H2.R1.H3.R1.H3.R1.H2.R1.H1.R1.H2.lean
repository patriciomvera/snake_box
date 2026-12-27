import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s26136 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 9372026932528314974224) (lf 22541666230281) (lf 22541666230281)) (node (lf 8389107771) (lf 9298077857433082495048) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 15570108424) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445854496202495295672) (lf 9002893903664964468772) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14429905049) (lf 9371927859933582409756) (lf 14429905049) (lf 14429905049)) (node (lf 178126521466949) (lf 10804641800) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810649) (lf 137448349712396) (lf 1810649) (lf 1810649)) (node (lf 3318163) (lf 16375513138) (lf 3318163) (lf 3318163))) (node (node (lf 160531650773029) (lf 9371729708147047514152) (lf 160531650773029) (lf 160531650773029)) (node (lf 121509793849485) (lf 141302814277670) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906726091) (lf 115454224252942) (lf 15906726091) (lf 15906726091)) (node (lf 3522871) (lf 1062957271447289924) (lf 3522871) (lf 3522871))) (node (node (lf 3288702993) (lf 9150485876150976970798) (lf 3288702993) (lf 3288702993)) (node (lf 119861130461395) (lf 1157562556744679498) (lf 119861130461395) (lf 119861130461395)) (node (lf 16577880275) (lf 909811792090644506) (lf 16577880275) (lf 16577880275)) (lf 3441009))) (node (node (node (lf 95118293082253) (lf 8855419023669752184856) (lf 95118293082253) (lf 95118293082253)) (node (lf 1564735) (lf 8855365009061525962828) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 1107993268392067080) (lf 6241869901) (lf 6241869901)) (node (lf 139105067163867) (lf 8707809048879858073636) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 6107144219) (lf 8043564129339985739806) (lf 6107144219) (lf 6107144219)) (node (lf 57729259987013) (lf 134151224066056) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990887) (lf 9076707888363561631756) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 16778215494) (lf 3326221) (lf 3326221))) (node (node (lf 31338833174565) (lf 7822347321140702724136) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535523139655) (lf 14093533217) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788191944845393964) (lf 945866977925742606) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3227975) (lf 9076897070334237114436) (lf 3227975) (lf 3227975))) (node (node (lf 7717969971) (lf 9372062977818008420398) (lf 7717969971) (lf 7717969971)) (node (lf 134704470319301) (lf 1126034058066739316) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641205941) (lf 945840589646643226) (lf 136905641205941) (lf 136905641205941)) (lf 3473785))) (node (node (node (lf 1187857) (lf 8043537106642709839900) (lf 1187857) (lf 1187857)) (node (lf 17114325151) (lf 9371927887421373104206) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 1126015363751493640) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 16509747238) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537051025421) (lf 9371864810638310735902) (lf 33537051025421) (lf 33537051025421)) (node (lf 1663051) (lf 270350) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 84667093172238) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 137454792163436) (lf 3391773) (lf 3391773))) (node (node (lf 59926672416805) (lf 9372026945722454507560) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 141301337702450) (lf 1712209) (lf 1712209)) (node (lf 7584178255) (lf 738675003834531866) (lf 7584178255) (lf 7584178255)) (node (lf 3539285) (lf 1099008059235991622) (lf 3539285) (lf 3539285))) (node (node (lf 34638307680295) (lf 8043618185729653817398) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401685) (lf 135247849177096) (lf 5973401685) (lf 5973401685)) (node (lf 13798732086666477846614) (lf 8707908122574102265882) (lf 13798732086666477846614) (lf 13798732086666477846614)) (lf 3441023))) (node (node (node (lf 679963) (lf 7896107269240841109532) (lf 679963) (lf 679963)) (node (lf 1548473) (lf 9372081014206750490710) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 738667309400621068) (lf 17114587351) (lf 17114587351)) (node (lf 1153061709118619870) (lf 1098989367538040870) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 10551960982613844549646) (lf 9298140884738121613342) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 59928551710789) (lf 1157532866709061658) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789159081) (lf 115454224154638) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211559) (lf 1098989367538040882) (lf 3211559) (lf 3211559))) (node (node (lf 1062952877763625100) (lf 9298086849239174463532) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16174948557) (lf 115454224416801) (lf 16174948557) (lf 16174948557)) (node (lf 9445818463007429755056) (lf 945840589646381082) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3260771) (lf 9224480033421971603530) (lf 3260771) (lf 3260771))) (node (node (lf 12416622745) (lf 8043699252721969889338) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 90163309215752) (lf 16711885001) (lf 16711885001)) (node (lf 9372063017957162926262) (lf 11006263332) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 7600842263873569800208)))) (node (node (node (node (lf 1188972293469110281) (lf 7379454317788934766616) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 4094009373) (lf 9298086864632337252424) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356763) (lf 16778215432) (lf 138003676356763) (lf 138003676356763)) (node (lf 69827377979483) (lf 1044925280483328036) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 117659959279768) (lf 9372062967922403770396) (lf 117659959279768) (lf 117659959279768)) (node (lf 125908377247941) (lf 1318920) (lf 125908377247941) (lf 125908377247941)) (node (lf 1777873) (lf 8560172032700990390284) (lf 1777873) (lf 1777873)) (node (lf 3482023) (lf 111063828348996) (lf 3482023) (lf 3482023))) (node (node (lf 125905692598437) (lf 9297978760649094119464) (lf 125905692598437) (lf 125905692598437)) (node (lf 130306155323533) (lf 409633) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930667) (lf 135247849472014) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473729) (lf 8560199085085080240196) (lf 3473729) (lf 3473729))) (node (node (lf 7583703057) (lf 8855364992568851546158) (lf 7583703057) (lf 7583703057)) (node (lf 1744981) (lf 1098993766457311314) (lf 1744981) (lf 1744981)) (node (lf 66528306159669) (lf 1098962979258777626) (lf 66528306159669) (lf 66528306159669)) (lf 3539313))) (node (node (node (lf 94568470151309) (lf 6346391615862070296604) (lf 94568470151309) (lf 94568470151309)) (node (lf 4228309023) (lf 9371900864724097204300) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 129749620408328) (lf 6241820701) (lf 6241820701)) (node (lf 9372081034555501002938) (lf 9003056033251550101540) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 50031738740763) (lf 8043600158137004769310) (lf 50031738740763) (lf 50031738740763)) (node (lf 48933166948361) (lf 137449758998536) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 9002956940865608237068) (lf 16443580645) (lf 16443580645)) (node (lf 3293455) (lf 134153975529546) (lf 3293455) (lf 3293455))) (node (node (lf 57727112224777) (lf 9298086847040151207976) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302214727) (lf 17248878696) (lf 5302214727) (lf 5302214727)) (node (lf 139104396091597) (lf 1126010965704917006) (lf 139104396091597) (lf 139104396091597)) (node (lf 3490121) (lf 1044946171204288582) (lf 3490121) (lf 3490121))) (node (node (lf 64324987412517) (lf 9371846808334429126708) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443449557) (lf 76966753566728) (lf 16443449557) (lf 16443449557)) (node (lf 9298276040563618513108) (lf 1107970178647900186) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3244411))) (node (node (node (lf 26939175854089) (lf 7600842270470639566876) (lf 26939175854089) (lf 26939175854089)) (node (lf 516145) (lf 9372062995410194464846) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 1099008059235991560) (lf 6376087583) (lf 6376087583)) (node (lf 9445872513900345131196) (lf 127550328553510) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10478164998020239958028) (lf 9371873817837565493278) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1486246157188956235) (lf 10805100558) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 66527500509225) (lf 882795691481792526) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522845) (lf 107756837699634) (lf 3522845) (lf 3522845))) (node (node (lf 90673421238059478307602444) (lf 8855220876281263800364) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465169) (lf 107762944622660) (lf 5436465169) (lf 5436465169)) (node (lf 7583948847) (lf 738675005982015514) (lf 7583948847) (lf 7583948847)) (node (lf 3539291) (lf 1126034055449444422) (lf 3539291) (lf 3539291))) (node (node (lf 135252682408119) (lf 7822347328837284118582) (lf 135252682408119) (lf 135252682408119)) (node (lf 5973385289) (lf 10334978056) (lf 5973385289) (lf 5973385289)) (node (lf 140204444672231) (lf 9003074042152501477402) (lf 140204444672231) (lf 140204444672231)) (lf 7600761199080276983824))) (node (node (node (lf 14295670937) (lf 7822347314543632957468) (lf 14295670937) (lf 14295670937)) (node (lf 1515697) (lf 9298276025712291807322) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 76969169698828) (lf 17114587295) (lf 17114587295)) (node (lf 2105473) (lf 1062964968028782630) (lf 2105473) (lf 2105473))) (node (node (lf 999903581619609754) (lf 9372026940224896368670) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 59929625468997) (lf 1098966830100152346) (lf 59929625468997) (lf 59929625468997)) (node (lf 8855486620552901755048) (lf 409614) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424553) (lf 1108000964973576242) (lf 3424553) (lf 3424553))) (node (node (lf 3154436111) (lf 7600878309163263246382) (lf 3154436111) (lf 3154436111)) (node (lf 16174948497) (lf 141302814277702) (lf 16174948497) (lf 16174948497)) (node (lf 7852679251) (lf 10335174682) (lf 7852679251) (lf 7852679251)) (node (lf 3211625) (lf 9224435001823744327762) (lf 3211625) (lf 3211625))) (node (node (lf 1531963) (lf 8043735281518988918842) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 1044925280483049480) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528306077753) (lf 115459727441956) (lf 66528306077753) (lf 66528306077753)) (lf 8043618164838932889616)))) (node (node (node (node (lf 1155085) (lf 7600842268271616311320) (lf 1155085) (lf 1155085)) (node (lf 12685107373) (lf 9298122893429356281928) (lf 12685107373) (lf 12685107373)) (node (lf 138003407790235) (lf 127550328553480) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727731871803) (lf 1125990074983956516) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10330573028833030774792) (lf 7600815249972386922526) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 125358554316997) (lf 10805100552) (lf 125358554316997) (lf 125358554316997)) (node (lf 1712289) (lf 1044912086343794700) (lf 1712289) (lf 1712289)) (node (lf 3178761) (lf 135253084520516) (lf 3178761) (lf 3178761))) (node (node (lf 125355869667493) (lf 7896107275837910876200) (lf 125355869667493) (lf 125355869667493)) (node (lf 130306960629901) (lf 17248583748) (lf 130306960629901) (lf 130306960629901)) (node (lf 59930564993069) (lf 1126007667169984526) (lf 59930564993069) (lf 59930564993069)) (node (lf 3178821) (lf 9224281871739832057924) (lf 3178821) (lf 3178821))) (node (node (lf 11879686289) (lf 9298113871936450363438) (lf 11879686289) (lf 11879686289)) (node (lf 12544200349672429731908) (lf 1157559260223012968) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 66528305913909) (lf 7453367395972985421850) (lf 66528305913909) (lf 66528305913909)) (lf 3342709))) (node (node (node (lf 918828892453732493) (lf 7895918118056491204636) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8523341855) (lf 9150666036628746534988) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 1044946171204288520) (lf 14832853205) (lf 14832853205)) (node (lf 68727732084845) (lf 9076897052742051069988) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 120409073885339) (lf 9297996769550045495326) (lf 120409073885339) (lf 120409073885339)) (node (lf 128107132035269) (lf 10805673996) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 9076861010750892507148) (lf 15906676933) (lf 15906676933)) (node (lf 3490065) (lf 129756465823826) (lf 3490065) (lf 3490065))) (node (node (lf 128105521160357) (lf 9298113868637915480104) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302181903) (lf 17248977012) (lf 5302181903) (lf 5302181903)) (node (lf 139104127393965) (lf 1108013059601661966) (lf 139104127393965) (lf 139104127393965)) (node (lf 3244363) (lf 1126010965704917062) (lf 3244363) (lf 3244363))) (node (node (lf 12416622757) (lf 9371900851529957670964) (lf 12416622757) (lf 12416622757)) (node (lf 1761367) (lf 945832893064773640) (lf 1761367) (lf 1761367)) (node (lf 9298262528114529304756) (lf 9002920919765170602010) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3416479))) (node (node (node (lf 82209907429036952849072136) (lf 7379517370382741323804) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 466993) (lf 9371927890719907987540) (lf 466993) (lf 466993)) (node (lf 8523604047) (lf 882782497342078988) (lf 8523604047) (lf 8523604047)) (node (lf 2089087) (lf 1044942872669356070) (lf 2089087) (lf 2089087))) (node (node (lf 8117414157133615939724) (lf 9298113863140357341214) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129207314800843) (lf 127554154201102) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621361843598065704) (lf 1044925280483049486) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3490079) (lf 111055641034802) (lf 3490079) (lf 3490079))) (node (node (lf 103915460010125) (lf 7600896322462261133356) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965257) (lf 1044942876494856260) (lf 7583965257) (lf 7583965257)) (node (lf 1648386739964330030) (lf 8707601877799440515098) (lf 1648386739964330030) (lf 1648386739964330030)) (node (lf 3440993) (lf 9002956974950468698186) (lf 3440993) (lf 3440993))) (node (node (lf 3825639449) (lf 9298113876334496874550) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 909811792090447880) (lf 5973286937) (lf 5973286937)) (node (lf 136905775440055) (lf 9224470999834437779482) (lf 136905775440055) (lf 136905775440055)) (lf 7379409277394614468624))) (node (node (node (lf 116560313417880) (lf 7896161312436369653788) (lf 116560313417880) (lf 116560313417880)) (node (lf 2105521) (lf 9372081028500401651824) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 9395650572) (lf 761945) (lf 761945)) (node (lf 1056881) (lf 1099008059235991590) (lf 1056881) (lf 1056881))) (node (node (lf 270361) (lf 6715398561528040243240) (lf 270361) (lf 270361)) (node (lf 100344827939109294114897932) (lf 11007172644) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 14093533198) (lf 1925227) (lf 1925227)) (node (lf 3277107) (lf 1108013059601662002) (lf 3277107) (lf 3277107))) (node (node (lf 12752126127) (lf 9297978763947629002798) (lf 12752126127) (lf 12752126127)) (node (lf 7718215763) (lf 141303753916486) (lf 7718215763) (lf 7718215763)) (node (lf 7986896947) (lf 115459056353306) (lf 7986896947) (lf 7986896947)) (node (lf 3178861) (lf 9003074085033454960744) (lf 3178861) (lf 3178861))) (node (node (lf 138001528610971) (lf 9150566947541339553850) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072694811) (lf 107756703236104) (lf 67626072694811) (lf 67626072694811)) (node (lf 113643749955258445145505848) (lf 135250937036836) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9371846788543219826704)))) (node (node (node (node (lf 42334217805837) (lf 9298059816646293913624) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685058205) (lf 9372026963314640552008) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029609626) (lf 945863679390810120) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114248065300118170422165562) (lf 9002920925262728740900) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 2080612379) (lf 9297915704756752678942) (lf 2080612379) (lf 2080612379)) (node (lf 179226167279687) (lf 127554154201096) (lf 179226167279687) (lf 179226167279687)) (node (lf 1892581) (lf 7748542315054057996300) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 15570108486) (lf 3326217) (lf 3326217))) (node (node (lf 161631296618535) (lf 9298059825442386935848) (lf 161631296618535) (lf 161631296618535)) (node (lf 8707854109071898132620) (lf 2105414) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 129749620408334) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293509) (lf 8707908145663846449220) (lf 3293509) (lf 3293509))) (node (node (lf 3691421747) (lf 9371909855430677545006) (lf 3691421747) (lf 3691421747)) (node (lf 14564368595) (lf 1157560360003092588) (lf 14564368595) (lf 14564368595)) (node (lf 13724918087124272185396) (lf 9002893898167406329882) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 3309943))) (node (node (node (lf 43433863667727) (lf 6715371533333206204444) (lf 43433863667727) (lf 43433863667727)) (node (lf 17114325179) (lf 8855392031758801862734) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 1126010965704917000) (lf 14832804045) (lf 14832804045)) (node (lf 68727329366077) (lf 13556596774) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 981886983952629915) (lf 8043681222930297585694) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 127557309112516) (lf 88521021014030) (lf 127557309112516) (lf 127557309112516)) (node (lf 15369543845) (lf 84664945688590) (lf 15369543845) (lf 15369543845)) (node (lf 3424537) (lf 129757942218856) (lf 3424537) (lf 3424537))) (node (node (lf 127555698237604) (lf 9298122875837170237480) (lf 127555698237604) (lf 127555698237604)) (node (lf 13960339658) (lf 17249026170) (lf 13960339658) (lf 13960339658)) (node (lf 9298240007368015970476) (lf 1126029657402867726) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3391829) (lf 1126015363751493702) (lf 3391829) (lf 3391829))) (node (node (lf 16443154597) (lf 9298239976024551850036) (lf 16443154597) (lf 16443154597)) (node (lf 14967038163) (lf 115454223958024) (lf 14967038163) (lf 14967038163)) (node (lf 69827109511255) (lf 8707809043382299934746) (lf 69827109511255) (lf 69827109511255)) (lf 3539325))) (node (node (node (lf 936845490254913676) (lf 9371765730346996776988) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1564857) (lf 9372081013107238862932) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 693631310979350540) (lf 14967070927) (lf 14967070927)) (node (lf 115457138711704186634616894) (lf 127550328717350) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52231030431771) (lf 9298122870339612098590) (lf 52231030431771) (lf 52231030431771)) (node (lf 128657491853515) (lf 10805788698) (lf 128657491853515) (lf 128657491853515)) (node (lf 128108608430249) (lf 1125990074983677966) (lf 128108608430249) (lf 128108608430249)) (node (lf 3260709) (lf 135247849635890) (lf 3260709) (lf 3260709))) (node (node (lf 846773498580074636) (lf 7600977387255553949740) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448521) (lf 1157560357318737988) (lf 14027448521) (lf 14027448521)) (node (lf 132507057856721) (lf 10335076378) (lf 132507057856721) (lf 132507057856721)) (node (lf 3539297) (lf 9003074068540780544074) (lf 3539297) (lf 3539297))) (node (node (lf 8120639513) (lf 9372062982216054931510) (lf 8120639513) (lf 8120639513)) (node (lf 16711885015) (lf 1098962979258581000) (lf 16711885015) (lf 16711885015)) (node (lf 9372063017957968363734) (lf 90164651409444) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 8855193839290336739344))) (node (node (node (lf 12282224793) (lf 9298122869240100470812) (lf 12282224793) (lf 12282224793)) (node (lf 46734412161093) (lf 141300800765985) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827033) (lf 115458116829196) (lf 1827033) (lf 1827033)) (node (lf 2105585) (lf 13556596786) (lf 2105585) (lf 2105585))) (node (node (lf 1319065) (lf 7895990182247599030312) (lf 1319065) (lf 1319065)) (node (lf 121509793849541) (lf 2105382) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007723) (lf 16778215438) (lf 1007723) (lf 1007723)) (node (lf 3424565) (lf 1126035154961088562) (lf 3424565) (lf 3424565))) (node (node (lf 3288719401) (lf 8855274920576303972398) (lf 3288719401) (lf 3288719401)) (node (lf 12470512453668972429395) (lf 1157552661139882058) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16577896691) (lf 135250265948186) (lf 16577896691) (lf 16577896691)) (node (lf 3285391) (lf 9224480052113669275756) (lf 3285391) (lf 3285391))) (node (node (lf 1126004373065261210) (lf 9298239979323086733370) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 121510733439179) (lf 13153894408) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238745) (lf 7453367401470543560740) (lf 136905641238745) (lf 136905641238745)) (lf 8855391997673941401616))))) (node (node (node (node (node (lf 40133852274697) (lf 9372062961325334003728) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094074925) (lf 9371864833728054919240) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066907) (lf 15838576648) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056315) (lf 9224254832549881741348) (lf 2056315) (lf 2056315))) (node (node (lf 1499295) (lf 9150666010240467468316) (lf 1499295) (lf 1499295)) (node (lf 117111747322053) (lf 17247092744) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 882782497476739084) (lf 1810641) (lf 1810641)) (node (lf 3350935) (lf 16509747250) (lf 3350935) (lf 3350935))) (node (node (lf 160532187643941) (lf 7379517376979811090472) (lf 160532187643941) (lf 160532187643941)) (node (lf 130305886871693) (lf 141303082745894) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250187) (lf 127550328553486) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 1098986069003124804) (lf 3350935) (lf 3350935))) (node (node (lf 7583703085) (lf 9298059828740921819182) (lf 7583703085) (lf 7583703085)) (node (lf 133055269994707) (lf 1157552661676752978) (lf 133055269994707) (lf 133055269994707)) (node (lf 16846315731) (lf 945840589646479386) (lf 16846315731) (lf 16846315731)) (lf 3457393))) (node (node (node (lf 112710479126669) (lf 9298239960631389061144) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228341807) (lf 9150512914241415659596) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 111055641034760) (lf 8389369947) (lf 8389369947)) (node (lf 140204578660539) (lf 9002956954059747770404) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 50031738724379) (lf 8043591150937750011934) (lf 50031738724379) (lf 50031738724379)) (node (lf 40136939708425) (lf 141303619682312) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 9224281840953506480140) (lf 1990891) (lf 1990891)) (node (lf 3162383) (lf 115462277578826) (lf 3162383) (lf 3162383))) (node (node (lf 22542605918217) (lf 7896134297435675148328) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523139599) (lf 14094180434) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507057873069) (lf 1044946171204288526) (lf 132507057873069) (lf 132507057873069)) (node (lf 3293511) (lf 9224471022924181962820) (lf 3293511) (lf 3293511))) (node (node (lf 11289920815357227335731) (lf 9372080992216517935150) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 14295916741) (lf 1157562559563251828) (lf 14295916741) (lf 14295916741)) (node (lf 136905641074869) (lf 1044919782925189146) (lf 136905641074869) (lf 136905641074869)) (lf 3506553))) (node (node (node (lf 9346855575561) (lf 9297915703657241051164) (lf 9346855575561) (lf 9346855575561)) (node (lf 9371806279240076607646) (lf 9150666037728258162766) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087639) (lf 1062977062656868360) (lf 6376087639) (lf 6376087639)) (node (lf 139105067245805) (lf 16778215462) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237069837) (lf 7896134291938117009438) (lf 51129237069837) (lf 51129237069837)) (node (lf 50033081294923) (lf 1318926) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 909811792090447886) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440925) (lf 135256305746036) (lf 3440925) (lf 3440925))) (node (node (lf 59927477723173) (lf 9372062974519473537064) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465229) (lf 141302814277682) (lf 5436465229) (lf 5436465229)) (node (lf 7584178223) (lf 90170288537626) (lf 7584178223) (lf 7584178223)) (node (lf 3359063) (lf 1108015258624950342) (lf 3359063) (lf 3359063))) (node (node (lf 65424633258023) (lf 9298059833138968330294) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401673) (lf 137447140868104) (lf 5973401673) (lf 5973401673)) (node (lf 13798732086666477846582) (lf 9003056027753991962650) (lf 13798732086666477846582) (lf 13798732086666477846582)) (lf 3506559))) (node (node (node (lf 679987) (lf 9371846795140289593372) (lf 679987) (lf 679987)) (node (lf 1548465) (lf 9150666044325327929434) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 7453223273088327909388) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099733975230) (lf 1107996566926999590) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12819095707) (lf 9371927861033094037534) (lf 12819095707) (lf 12819095707)) (node (lf 42336231399437) (lf 88521021374490) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835670185) (lf 129749620146190) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227943) (lf 1126010965704917042) (lf 3227943) (lf 3227943))) (node (node (lf 8707709976289488437388) (lf 9371873825534146887724) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432081) (lf 115459526115398) (lf 14027432081) (lf 14027432081)) (node (lf 1990771) (lf 1044919782924927002) (lf 1990771) (lf 1990771)) (node (lf 3309923) (lf 8707908153360427843666) (lf 3309923) (lf 3309923))) (node (node (lf 16711622837) (lf 9371864826031473524794) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 882795691481792520) (lf 14564270233) (lf 14564270233)) (node (lf 9372058511608756486326) (lf 107763145932836) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 9297942718657935556624)))) (node (node (node (node (lf 1188989885655154697) (lf 8855193843688383250456) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 8389107757) (lf 9371873840927309676616) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 107756703334408) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827377979451) (lf 1062939679261245476) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1253401) (lf 9372080982320913285148) (lf 1253401) (lf 1253401)) (node (lf 116561924391109) (lf 2105352) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105561) (lf 9002893890470824935436) (lf 2105561) (lf 2105561)) (node (lf 3514795) (lf 115461874925636) (lf 3514795) (lf 3514795))) (node (node (lf 125906229469349) (lf 9371765736944066543656) (lf 125906229469349) (lf 125906229469349)) (node (lf 130306960629957) (lf 1318962) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722712141) (lf 945863679390810126) (lf 62129722712141) (lf 62129722712141)) (node (lf 3506497) (lf 8707773037675025088580) (lf 3506497) (lf 3506497))) (node (node (lf 11879702701) (lf 9150512897748741242926) (lf 11879702701) (lf 11879702701)) (node (lf 64327135158341) (lf 1157559258746617938) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329415221) (lf 1107970178647736346) (lf 68727329415221) (lf 68727329415221)) (lf 3178869))) (node (node (node (lf 112160656195725) (lf 6715326497336932417564) (lf 112160656195725) (lf 112160656195725)) (node (lf 8523341879) (lf 8855401037858544992332) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 134148203790344) (lf 8389369933) (lf 8389369933)) (node (lf 9372081034554964132026) (lf 9224416962136467374116) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6107389979) (lf 9297978755151535980574) (lf 6107389979) (lf 6107389979)) (node (lf 57729259970569) (lf 141304022384648) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 9224317869750525509644) (lf 15638241477) (lf 15638241477)) (node (lf 3408145) (lf 135253487173706) (lf 3408145) (lf 3408145))) (node (node (lf 89464347826477860678582280) (lf 9371873823335123632168) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 43435743043599) (lf 15838576673) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091565) (lf 1044950569250865166) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539273) (lf 1062960569982206022) (lf 3539273) (lf 3539273))) (node (node (lf 93091568025198314593337380) (lf 9371864822732938641460) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832804037) (lf 693631310173929480) (lf 14832804037) (lf 14832804037)) (node (lf 9298276040563618513076) (lf 1125984577425817626) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3277179))) (node (node (node (lf 44531361898505) (lf 7822203199355556839452) (lf 44531361898505) (lf 44531361898505)) (node (lf 499769) (lf 9372081009808703979598) (lf 499769) (lf 499769)) (node (lf 6376054863) (lf 1126029657402867720) (lf 6376054863) (lf 6376054863)) (node (lf 9445872513900345000124) (lf 134148203626534) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537361549) (lf 7896161313535881281566) (lf 10537361549) (lf 10537361549)) (node (lf 1486246157188972619) (lf 17247551502) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1621361844068098120) (lf 90164651393038) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3359007) (lf 909834881834975282) (lf 3359007) (lf 3359007))) (node (node (lf 97318390243469) (lf 9371729710346070769708) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448841) (lf 141300398080068) (lf 5436448841) (lf 5436448841)) (node (lf 8523472943) (lf 7453223280784909303834) (lf 8523472943) (lf 8523472943)) (node (lf 3318163) (lf 1126035154961088582) (lf 3318163) (lf 3318163))) (node (node (lf 3825655849) (lf 9298086854736732602422) (lf 3825655849) (lf 3825655849)) (node (lf 8120901717) (lf 84665750994952) (lf 8120901717) (lf 8120901717)) (node (lf 140204444672215) (lf 9076861018447473901594) (lf 140204444672215) (lf 140204444672215)) (lf 7895909104260166680592))) (node (node (node (lf 14295670941) (lf 7896134290838605381660) (lf 14295670941) (lf 14295670941)) (node (lf 1515681) (lf 9372063002007264231514) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 945832893064986636) (lf 778333) (lf 778333)) (node (lf 1056895) (lf 1098993765584617510) (lf 1056895) (lf 1056895))) (node (node (lf 1318945) (lf 9372062969021915398174) (lf 1318945) (lf 1318945)) (node (lf 59928551661581) (lf 1157559254988521498) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150634525732254580904) (lf 13153894414) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522857) (lf 1126015363751493682) (lf 3522857) (lf 3522857))) (node (node (lf 12752126127) (lf 7822239238048180518958) (lf 12752126127) (lf 12752126127)) (node (lf 8855378520966094717072) (lf 129753177489478) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7852679219) (lf 107762474844186) (lf 7852679219) (lf 7852679219)) (node (lf 3228009) (lf 9076897078030818508882) (lf 3228009) (lf 3228009))) (node (node (lf 67624193450011) (lf 8855392020763685584954) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626341195859) (lf 1062939679260966920) (lf 67626341195859) (lf 67626341195859)) (node (lf 66528305946681) (lf 127554355527716) (lf 66528305946681) (lf 66528305946681)) (lf 7600959357463881646096)))) (node (node (node (node (lf 24740957921293) (lf 9371765728147973521432) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685107357) (lf 9371909869724328706120) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675210) (lf 129749620244488) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69827243696219) (lf 7748542328248197529636) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 1515673) (lf 7895963155152276619294) (lf 1515673) (lf 1515673)) (node (lf 47834058006599) (lf 17247551496) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445732885817342951584) (lf 1062926485121712140) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211529) (lf 137452107808836) (lf 3211529) (lf 3211529))) (node (node (lf 125356406538405) (lf 8043681228427855724584) (lf 125356406538405) (lf 125356406538405)) (node (lf 8707854109071898132676) (lf 573473) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 111055641034766) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195205) (lf 8707809066472044118084) (lf 3195205) (lf 3195205))) (node (node (lf 16174686381) (lf 9371900848231422787630) (lf 16174686381) (lf 16174686381)) (node (lf 12544308438262711230546) (lf 1157560359734657128) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727329169461) (lf 7748515301152875118618) (lf 68727329169461) (lf 68727329169461)) (lf 3211639))) (node (node (node (lf 25840603766799) (lf 8043492070646436053020) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325111) (lf 9372026965513663807564) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 1062960569982205960) (lf 14832853197) (lf 14832853197)) (node (lf 68727732019293) (lf 409638) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 120409073901723) (lf 9371783745845017919518) (lf 120409073901723) (lf 120409073901723)) (node (lf 128107668906181) (lf 1157554856002420748) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 9224434963340837355532) (lf 15906676901) (lf 15906676901)) (node (lf 3522833) (lf 134154512400466) (lf 3522833) (lf 3522833))) (node (node (lf 101166882300068) (lf 9371900844932887904296) (lf 101166882300068) (lf 101166882300068)) (node (lf 6375989263) (lf 16509747233) (lf 6375989263) (lf 6375989263)) (node (lf 9298240007368016167116) (lf 1126027458379579406) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3293515) (lf 1044950569250865222) (lf 3293515) (lf 3293515))) (node (node (lf 16443187381) (lf 8855419039062914973748) (lf 16443187381) (lf 16443187381)) (node (lf 65426781003847) (lf 114696) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040562678857908) (lf 9076707896060143026202) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3441021))) (node (node (node (lf 82209907429036952849055752) (lf 7600878299267658596380) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 401441) (lf 9298239993616737894484) (lf 401441) (lf 401441)) (node (lf 6375989279) (lf 945832893064790028) (lf 6375989279) (lf 6375989279)) (node (lf 8523833463) (lf 1098986069003108390) (lf 8523833463) (lf 8523833463))) (node (node (lf 1302559) (lf 9371900839435329765406) (lf 1302559) (lf 1302559)) (node (lf 1053962173398221003) (lf 129753177489422) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136905372803303) (lf 1062939679260966926) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178789) (lf 127550328717362) (lf 3178789) (lf 3178789))) (node (node (lf 130304812884133) (lf 8043618180232095678508) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436416017) (lf 1157552660737228868) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 9002749782979330211866) (lf 1974385) (lf 1974385)) (node (lf 3473761) (lf 8707908148962381332554) (lf 3473761) (lf 3473761))) (node (node (lf 8120639541) (lf 9371900852629469298742) (lf 8120639541) (lf 8120639541)) (node (lf 8120901657) (lf 945840589646282760) (lf 8120901657) (lf 8120901657)) (node (lf 136905775308983) (lf 9224480007033692536858) (lf 136905775308983) (lf 136905775308983)) (lf 8043492064049366286352))) (node (node (node (lf 14228553880) (lf 8855392004271011168284) (lf 14228553880) (lf 14228553880)) (node (lf 2105505) (lf 9372081032898448162936) (lf 2105505) (lf 2105505)) (node (lf 729169) (lf 107761535320076) (lf 729169) (lf 729169)) (node (lf 2105599) (lf 1108019656671526950) (lf 2105599) (lf 2105599))) (node (node (lf 270353) (lf 7379481348182792060968) (lf 270353) (lf 270353)) (node (lf 114912724082885) (lf 909817295487451172) (lf 114912724082885) (lf 114912724082885)) (node (lf 893035) (lf 15570108430) (lf 893035) (lf 893035)) (node (lf 3309875) (lf 1126029657402867762) (lf 3309875) (lf 3309875))) (node (node (lf 12752126127) (lf 9371765740242601426990) (lf 12752126127) (lf 12752126127)) (node (lf 6107619411) (lf 141304022384710) (lf 6107619411) (lf 6107619411)) (node (lf 8255332435) (lf 127553684439066) (lf 8255332435) (lf 8255332435)) (node (lf 3244397) (lf 9224435013918372233320) (lf 3244397) (lf 3244397))) (node (node (lf 104466222637210) (lf 9298140900131284402234) (lf 104466222637210) (lf 104466222637210)) (node (lf 67626072629275) (lf 4697931784) (lf 67626072629275) (lf 67626072629275)) (node (lf 113643749955257345633878072) (lf 137449960325156) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9371864802941729341456)))) (node (node (node (node (lf 1207006483456327693) (lf 9371846792941266337816) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 16980091061) (lf 9298276015816687157320) (lf 16980091061) (lf 16980091061)) (node (lf 9224362949183415074970) (lf 1044942872669356040) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 114248139087094465260372026) (lf 9076707901557701165092) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 32437673631771) (lf 6862963501421172195358) (lf 32437673631771) (lf 32437673631771)) (node (lf 179226167328839) (lf 141302814277640) (lf 179226167328839) (lf 179226167328839)) (node (lf 1925349) (lf 8560199054298754662412) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 15838576710) (lf 3178765) (lf 3178765))) (node (node (lf 161631833489447) (lf 9371846801737359360040) (lf 161631833489447) (lf 161631833489447)) (node (lf 8707854107422429315212) (lf 13556596769) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788193594314408012) (lf 134148203790350) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3342661) (lf 9076843027138708570180) (lf 3342661) (lf 3342661))) (node (node (lf 3959857203) (lf 9150666020136072118318) (lf 3959857203) (lf 3959857203)) (node (lf 121510330785989) (lf 1157562559026380908) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724936101522781667380) (lf 9076680874462378754074) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 3408249))) (node (node (node (lf 1216014782356914191) (lf 7379454319987958022172) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12819292319) (lf 8855401038958056620110) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 1044950569250865160) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672658419804) (lf 14093533222) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 119859250954395) (lf 8855337962174994251806) (lf 119859250954395) (lf 119859250954395)) (node (lf 127557845983428) (lf 2550407182) (lf 127557845983428) (lf 127557845983428)) (node (lf 9003074085041038983332) (lf 10334978062) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490073) (lf 134155988795496) (lf 3490073) (lf 3490073))) (node (node (lf 127555698294953) (lf 9371909852132142661672) (lf 127555698294953) (lf 127555698294953)) (node (lf 122059751022794) (lf 107762944606258) (lf 122059751022794) (lf 122059751022794)) (node (lf 9298226494919463764140) (lf 1108019656671526926) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3424597) (lf 1062977062656868422) (lf 3424597) (lf 3424597))) (node (node (lf 1098981675520925860) (lf 9372026952319524274228) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16577650899) (lf 127550328258568) (lf 16577650899) (lf 16577650899)) (node (lf 69827109511223) (lf 9002956948562189631514) (lf 69827109511223) (lf 69827109511223)) (lf 3359103))) (node (node (node (lf 114361021759633) (lf 8043618171436002656284) (lf 114361021759633) (lf 114361021759633)) (node (lf 1564849) (lf 9298239994716249522262) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 84671790792716) (lf 17114587355) (lf 17114587355)) (node (lf 140204578889951) (lf 129749620408358) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 10551960966121102983182) (lf 9371909846634584522782) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 128657491869899) (lf 17248239642) (lf 128657491869899) (lf 128657491869899)) (node (lf 128108474212521) (lf 311310) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309861) (lf 137447141326898) (lf 3309861) (lf 3309861))) (node (node (lf 1062952877965025444) (lf 9150503889449974857772) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16174948559) (lf 1157562556342026308) (lf 16174948559) (lf 16174948559)) (node (lf 132507057856689) (lf 84665751093274) (lf 132507057856689) (lf 132507057856689)) (node (lf 3162467) (lf 9076861044835752968266) (lf 3162467) (lf 3162467))) (node (node (lf 12416639157) (lf 9372080996614564446262) (lf 12416639157) (lf 12416639157)) (node (lf 14564384921) (lf 1107970178647539720) (lf 14564384921) (lf 14564384921)) (node (lf 9372063017957968363702) (lf 909817289648685092) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 6862963493724590800912))) (node (node (node (lf 14429708441) (lf 8855419025868775440412) (lf 14429708441) (lf 14429708441)) (node (lf 1459212463857270853) (lf 141303619682337) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827025) (lf 127552744914956) (lf 1827025) (lf 1827025)) (node (lf 3187075) (lf 14093533234) (lf 3187075) (lf 3187075))) (node (node (lf 1319057) (lf 8855220874082240544808) (lf 1319057) (lf 1319057)) (node (lf 130305886871749) (lf 17247551526) (lf 130305886871749) (lf 130305886871749)) (node (lf 876619) (lf 107756703334414) (lf 876619) (lf 876619)) (node (lf 3506485) (lf 909834881834991684) (lf 3506485) (lf 3506485))) (node (node (lf 3288719377) (lf 9371783754641110941742) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 1157554860163170378) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846332147) (lf 137449289236506) (lf 16846332147) (lf 16846332147)) (node (lf 3309935) (lf 9224480056511715786868) (lf 3309935) (lf 3309935))) (node (node (lf 137451571470490) (lf 9372026955618059157562) (lf 137451571470490) (lf 137451571470490)) (node (lf 121510733439131) (lf 573448) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360920) (lf 7748515306650433257508) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 9298113855443775946768))))) (node (node (node (node (node (lf 40134926016521) (lf 8043483061248158040088) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094074909) (lf 8855365006862502707272) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356811) (lf 16375513096) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827377979507) (lf 909817289648947236) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 1761439) (lf 9298239962830412316700) (lf 1761439) (lf 1761439)) (node (lf 125907840344261) (lf 88521021014024) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105565) (lf 7453367388276404027404) (lf 2105565) (lf 2105565)) (node (lf 3416479) (lf 16778215474) (lf 3416479) (lf 3416479))) (node (node (lf 160532187676709) (lf 7822239234749645635624) (lf 160532187676709) (lf 160532187676709)) (node (lf 130306155323589) (lf 134151224066086) (lf 130306155323589) (lf 130306155323589)) (node (lf 137454793089226) (lf 129749620244494) (lf 137454793089226) (lf 137454793089226)) (node (lf 3408193) (lf 1107993268392083524) (lf 3408193) (lf 3408193))) (node (node (lf 3288670225) (lf 9371846805035894243374) (lf 3288670225) (lf 3288670225)) (node (lf 133055538430163) (lf 1157554860700041298) (lf 133055538430163) (lf 133055538430163)) (node (lf 2007157) (lf 1044919782925025306) (lf 2007157) (lf 2007157)) (lf 3482023))) (node (node (node (lf 112711552868493) (lf 9372026936926361485336) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228341791) (lf 9298086866831360507980) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 115454224416776) (lf 6241820749) (lf 6241820749)) (node (lf 9372081034555501134042) (lf 9224317882944665042980) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 3959676955) (lf 7379517371482252951582) (lf 3959676955) (lf 3959676955)) (node (lf 57729796874311) (lf 135250735710216) (lf 57729796874311) (lf 57729796874311)) (node (lf 133056612319460) (lf 8560235083095773691916) (lf 133056612319460) (lf 133056612319460)) (node (lf 3211535) (lf 127556905664586) (lf 3211535) (lf 3211535))) (node (node (lf 57727112241189) (lf 8855364989270316662824) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523106831) (lf 17248698450) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127639757) (lf 1062960569982205966) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342663) (lf 9224480030123436720196) (lf 3342663) (lf 3342663))) (node (node (lf 1482805) (lf 9371765743541136310324) (lf 1482805) (lf 1482805)) (node (lf 16443416787) (lf 1126035157578367094) (lf 16443416787) (lf 16443416787)) (node (lf 139104664330421) (lf 1062934181703106586) (lf 139104664330421) (lf 139104664330421)) (lf 3187075))) (node (node (node (lf 26939175854093) (lf 9371702679952213475356) (lf 26939175854093) (lf 26939175854093)) (node (lf 516157) (lf 9298239990318203011150) (lf 516157) (lf 516157)) (node (lf 6376087631) (lf 1099005860212703240) (lf 6376087631) (lf 6376087631)) (node (lf 139105067245757) (lf 107756703334438) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10478164998020239958042) (lf 8043708244528061857822) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 58829174317131) (lf 1056782) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642281) (lf 1098962979258581006) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473693) (lf 137455329034356) (lf 3473693) (lf 3473693))) (node (node (lf 59926403915789) (lf 9372080988917983051816) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465225) (lf 141303082745906) (lf 5436465225) (lf 5436465225)) (node (lf 8523751503) (lf 738675004639838234) (lf 8523751503) (lf 8523751503)) (node (lf 3424599) (lf 1126029657402867782) (lf 3424599) (lf 3424599))) (node (node (lf 11437512784544570728486) (lf 9371846809433940754486) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8120901719) (lf 738675003700232200) (lf 8120901719) (lf 8120901719)) (node (lf 13798705064518622036022) (lf 9076843004048964386842) (lf 13798705064518622036022) (lf 13798705064518622036022)) (lf 3539327))) (node (node (node (lf 12147990681) (lf 8043699236229295472668) (lf 12147990681) (lf 12147990681)) (node (lf 1548449) (lf 9298239996915272777818) (lf 1548449) (lf 1548449)) (node (lf 17114587343) (lf 7748371178268217606156) (lf 17114587343) (lf 17114587343)) (node (lf 1153061709118423230) (lf 1126010965704917030) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 14966579355) (lf 9150666011339979096094) (lf 14966579355) (lf 14966579355)) (node (lf 59929625469003) (lf 1157536165243994138) (lf 59929625469003) (lf 59929625469003)) (node (lf 9150666052579048063176) (lf 134148203528206) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309863) (lf 1044950569250865202) (lf 3309863) (lf 3309863))) (node (node (lf 1433647) (lf 9372026947921477763116) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 115457378631750) (lf 16174948553) (lf 16174948553)) (node (lf 7986913395) (lf 1062934181702844442) (lf 7986913395) (lf 7986913395)) (node (lf 3342691) (lf 9003056058540317540434) (lf 3342691) (lf 3342691))) (node (node (lf 16711622825) (lf 8855364999165921312826) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 909817289648668680) (lf 16711884953) (lf 16711884953)) (node (lf 2039929) (lf 11006427172) (lf 2039929) (lf 2039929)) (lf 9371756716550672252944)))) (node (node (node (node (lf 1188989886728896521) (lf 9297915701458217795608) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8389107741) (lf 9298113886230101524552) (lf 8389107741) (lf 8389107741)) (node (lf 120410684874907) (lf 4698030088) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732068443) (lf 1098968476817080356) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 1261056277933719577) (lf 6420223629252828135454) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 125358017413317) (lf 107762944606216) (lf 125358017413317) (lf 125358017413317)) (node (lf 1777825) (lf 909804095509413900) (lf 1777825) (lf 1777825)) (node (lf 3547567) (lf 129755526299716) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 8043618178033072422952) (lf 125906229502117) (lf 125906229502117)) (node (lf 121509793800333) (lf 2105394) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478797) (lf 1044942872669356046) (lf 68726792478797) (lf 68726792478797)) (node (lf 3522881) (lf 9002920942854914785348) (lf 3522881) (lf 3522881))) (node (node (lf 11879702697) (lf 9298086850338686091310) (lf 11879702697) (lf 11879702697)) (node (lf 64327403610181) (lf 1157554862176436328) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867093) (lf 1125984577425653786) (lf 68727597867093) (lf 68727597867093)) (lf 3277173))) (node (node (node (lf 112161729937549) (lf 6862900449926877265948) (lf 112161729937549) (lf 112161729937549)) (node (lf 4228243487) (lf 8855419052257054507084) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 135247849635848) (lf 6241755165) (lf 6241755165)) (node (lf 9298289549712696230074) (lf 9003074047650059616292) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 102815008792731) (lf 9371765731446508404766) (lf 102815008792731) (lf 102815008792731)) (node (lf 99135754527527676485877768) (lf 88520081391628) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 8707908114877520871436) (lf 15638241445) (lf 15638241445)) (node (lf 3440913) (lf 137452510462026) (lf 3440913) (lf 3440913))) (node (node (lf 89464347826477860678565896) (lf 7896161319033439420456) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5302214671) (lf 17248911468) (lf 5302214671) (lf 5302214671)) (node (lf 132507057627309) (lf 1062964968028782606) (lf 132507057627309) (lf 132507057627309)) (node (lf 3162443) (lf 1098989367538040902) (lf 3162443) (lf 3162443))) (node (node (lf 11363716799950966136882) (lf 8855364995867386429492) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443416773) (lf 9395339272) (lf 16443416773) (lf 16443416773)) (node (lf 9298276040563618382004) (lf 7748542322750639390746) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3375485))) (node (node (node (lf 44533509398537) (lf 7895990175650529263644) (lf 44533509398537) (lf 44533509398537)) (node (lf 499745) (lf 9298122900026426048596) (lf 499745) (lf 499745)) (node (lf 8523604055) (lf 1126034055449444360) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513899808129212) (lf 135247849472038) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506572230797) (lf 8043735266125826129950) (lf 121506572230797) (lf 121506572230797)) (node (lf 120410416455883) (lf 141300800765966) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098088) (lf 909817289648668686) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3408159) (lf 945863679390810162) (lf 3408159) (lf 3408159))) (node (node (lf 130304007577765) (lf 7527091331768779194412) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965261) (lf 1157536168062566468) (lf 7583965261) (lf 7583965261)) (node (lf 1648386740367212622) (lf 7748371185964799000602) (lf 1648386740367212622) (lf 1648386740367212622)) (node (lf 3375457) (lf 8560235117180634153034) (lf 3375457) (lf 3375457))) (node (node (lf 3825655833) (lf 9371873831031705026614) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 882790193923571720) (lf 5973385241) (lf 5973385241)) (node (lf 140204444672183) (lf 9224434971037418749978) (lf 140204444672183) (lf 140204444672183)) (lf 8855139796094808195088))) (node (node (node (lf 12080873624) (lf 8855364982673246896156) (lf 12080873624) (lf 12080873624)) (node (lf 2105529) (lf 9298276037806919712880) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 1098955282677284876) (lf 778329) (lf 778329)) (node (lf 1056893) (lf 1108000964973576230) (lf 1056893) (lf 1056893))) (node (node (lf 270367) (lf 9372080983420424912926) (lf 270367) (lf 270367)) (node (lf 100344827939109294114947140) (lf 1107974029354909722) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579047833768) (lf 573454) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3391789) (lf 1062977062656868402) (lf 3391789) (lf 3391789))) (node (node (lf 12752126127) (lf 7896026214343152943150) (lf 12752126127) (lf 12752126127)) (node (lf 1728595) (lf 141303082745926) (lf 1728595) (lf 1728595)) (node (lf 8255365235) (lf 10335338522) (lf 8255365235) (lf 8255365235)) (node (lf 3309929) (lf 9224471030620763357266) (lf 3309929) (lf 3309929))) (node (node (lf 67623924949019) (lf 8855401027962940342330) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626341195851) (lf 311304) (lf 67626341195851) (lf 67626341195851)) (node (lf 113643749955258445950943288) (lf 129753378816036) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 8043681215233716191248)))) (node (node (node (node (lf 42333143965709) (lf 8043618169236979400728) (lf 42333143965709) (lf 42333143965709)) (node (lf 16980091067) (lf 9371927884122838220872) (lf 16980091067) (lf 16980091067)) (node (lf 8191345281055680184474) (lf 134148203626504) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 69827243499579) (lf 8560199067492894195748) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1777817) (lf 8043537107742221467678) (lf 1777817) (lf 1777817)) (node (lf 1468220762757857351) (lf 111061479538696) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 942187) (lf 1098955282677547020) (lf 942187) (lf 942187)) (node (lf 3227913) (lf 13556596806) (lf 3227913) (lf 3227913))) (node (node (lf 125356406571173) (lf 8855337967672552390696) (lf 125356406571173) (lf 125356406571173)) (node (lf 8117504253868195217548) (lf 1318982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930605) (lf 115454224416782) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227973) (lf 9002956971651933814852) (lf 3227973) (lf 3227973))) (node (node (lf 16174686377) (lf 9150548926545760272430) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262711230532) (lf 1157562558757945448) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 13724936103172250681428) (lf 8560172040397571784730) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3252619))) (node (node (node (lf 43432789811215) (lf 8855148809891132719132) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325103) (lf 9372062994310682837068) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 1098989367538040840) (lf 16980353243) (lf 16980353243)) (node (lf 68727732019261) (lf 13153894438) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 102265185861787) (lf 7600959365160463040542) (lf 102265185861787) (lf 102265185861787)) (node (lf 1044953874766045380) (lf 1157559254048997388) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16443547845) (lf 9076897039547911536652) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 135254024044626) (lf 3375385) (lf 3375385))) (node (node (lf 1044936280432255140) (lf 8043744278822639026216) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 122059751022794) (lf 16510099574) (lf 122059751022794) (lf 122059751022794)) (node (lf 9298240007368016167084) (lf 1099008059235991566) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391821) (lf 1062964968028782662) (lf 3391821) (lf 3391821))) (node (node (lf 12685058213) (lf 9371927873127721943092) (lf 12685058213) (lf 12685058213)) (node (lf 12618104422856315822150) (lf 3355557896) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 2023543) (lf 9224281848650087874586) (lf 2023543) (lf 2023543)) (lf 3473789))) (node (node (node (lf 96767761850508) (lf 7822239228152575868956) (lf 96767761850508) (lf 96767761850508)) (node (lf 96718788214909369626001440) (lf 9372026969911710318676) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 1044912086343335948) (lf 8523603999) (lf 8523603999)) (node (lf 69827243728959) (lf 111055641034790) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 34636696870927) (lf 8043744273325080887326) (lf 34636696870927) (lf 34636696870927)) (node (lf 119860593524939) (lf 141303619682318) (lf 119860593524939) (lf 119860593524939)) (node (lf 136904835915977) (lf 1098968476816801806) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195173) (lf 129749620408370) (lf 3195173) (lf 3195173))) (node (node (lf 130303739076749) (lf 7527172396562072010796) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965201) (lf 1157554859760517188) (lf 7583965201) (lf 7583965201)) (node (lf 7584194665) (lf 9076536759274302636058) (lf 7584194665) (lf 7584194665)) (node (lf 3490145) (lf 9003056054142271029322) (lf 3490145) (lf 3490145))) (node (node (lf 3825541145) (lf 9371927874227233570870) (lf 3825541145) (lf 3825541145)) (node (lf 14564384981) (lf 1044919782924828680) (lf 14564384981) (lf 14564384981)) (node (lf 135805995245751) (lf 11006165028) (lf 135805995245751) (lf 135805995245751)) (lf 7379454313390888255504))) (node (node (node (lf 14228553884) (lf 9371900838335818137628) (lf 14228553884) (lf 14228553884)) (node (lf 9445588753034933305504) (lf 88520082333708) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 9395814412) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 2105597) (lf 13153894450) (lf 2105597) (lf 2105597))) (node (node (lf 1319071) (lf 7600842277067709333544) (lf 1319071) (lf 1319071)) (node (lf 130306155323595) (lf 1157552658589745188) (lf 130306155323595) (lf 130306155323595)) (node (lf 8255283307) (lf 15838576654) (lf 8255283307) (lf 8255283307)) (node (lf 3326259) (lf 1108019656671526962) (lf 3326259) (lf 3326259))) (node (node (lf 1556655) (lf 7600896323561772761134) (lf 1556655) (lf 1556655)) (node (lf 7718232147) (lf 1157540566511796298) (lf 7718232147) (lf 7718232147)) (node (lf 8255332403) (lf 129752707727386) (lf 8255332403) (lf 8255332403)) (node (lf 3211631) (lf 9224480049914646020200) (lf 3211631) (lf 3211631))) (node (node (lf 137451705696443) (lf 9371927876426256826426) (lf 137451705696443) (lf 137451705696443)) (node (lf 104575551798932480008470554) (lf 115454224154632) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775554793) (lf 90164651507748) (lf 136905775554793) (lf 136905775554793)) (lf 9298086833846011674640)))) (node (node (node (node (lf 1207006484530069517) (lf 9371864807339775852568) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12684992669) (lf 9372062992111659581512) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956382669815962) (lf 1062957271447273480) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204713140467) (lf 9224281854147646013476) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 50029859676187) (lf 8043555122140730982430) (lf 50029859676187) (lf 50029859676187)) (node (lf 1646665) (lf 129753177489416) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 8707773006888699510796) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 16375513158) (lf 3244301) (lf 3244301))) (node (node (lf 161631833538599) (lf 8855355982071061905448) (lf 161631833538599) (lf 161631833538599)) (node (lf 8707854109071898083468) (lf 13557309514) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788193594314407980) (lf 135247849635854) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162439) (lf 9224416979728653418564) (lf 3162439) (lf 3162439))) (node (node (lf 7717953587) (lf 9298239972726016966702) (lf 7717953587) (lf 7717953587)) (node (lf 134705007206611) (lf 1108019659557224564) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028053) (lf 9224254827052323602458) (lf 139104933028053) (lf 139104933028053)) (lf 3424633))) (node (node (node (lf 1216014783430656015) (lf 7600815248872875294748) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 17114325175) (lf 9298122896727891165262) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 1062964968028782600) (lf 16980353229) (lf 16980353229)) (node (lf 114852675792889672658288700) (lf 15838576678) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 119859250970779) (lf 9298059819944828796958) (lf 119859250970779) (lf 119859250970779)) (node (lf 127557846040777) (lf 10804838414) (lf 127557846040777) (lf 127557846040777)) (node (lf 16577798375) (lf 84665750994958) (lf 16577798375) (lf 16577798375)) (node (lf 3522841) (lf 137454523727976) (lf 3522841) (lf 3522841))) (node (node (lf 1044936280432255140) (lf 9150566937645734903848) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14899871951) (lf 141300398063666) (lf 14899871951) (lf 14899871951)) (node (lf 9298240007367613317292) (lf 1126034055449444366) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3473749) (lf 1099005860212703302) (lf 3473749) (lf 3473749))) (node (node (lf 1499191) (lf 9372062981116543303732) (lf 1499191) (lf 1499191)) (node (lf 16577716439) (lf 129749619949576) (lf 16577716439) (lf 16577716439)) (node (lf 66528440148023) (lf 9076743924857162055706) (lf 66528440148023) (lf 66528440148023)) (lf 3383707))) (node (node (node (lf 936845490254913676) (lf 9297996768450533867548) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1564833) (lf 9372026971011221946454) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 693631313126834188) (lf 14967070879) (lf 14967070879)) (node (lf 140204578889919) (lf 134148203790374) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10551960982613844549658) (lf 8855419026968287068190) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1679437) (lf 141297579343898) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 3355754510) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326245) (lf 1044946171204288562) (lf 3326245) (lf 3326245))) (node (node (lf 1062946280693858444) (lf 9371864818334892130348) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448465) (lf 111061479538758) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011597390000) (lf 882790193923670042) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3195235) (lf 9224434997425697816650) (lf 3195235) (lf 3195235))) (node (node (lf 12416639145) (lf 8043681238323460374586) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 1125984577425457160) (lf 14564368585) (lf 14564368585)) (node (lf 9372063017957968232630) (lf 945846087204519972) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 7379472327789397770256))) (node (node (node (lf 1499289) (lf 9150566931048665137180) (lf 1499289) (lf 1499289)) (node (lf 178125984563269) (lf 141303753916449) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105567) (lf 134149814779916) (lf 2105567) (lf 2105567)) (node (lf 3219847) (lf 15570108466) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 9150368779262130241576) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 111061479538726) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255266891) (lf 4698030094) (lf 8255266891) (lf 8255266891)) (node (lf 3359031) (lf 945863679390826564) (lf 3359031) (lf 3359031))) (node (node (lf 7583703087) (lf 7600959373956556062766) (lf 7583703087) (lf 7583703087)) (node (lf 133605361361107) (lf 1157559258209747018) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 882790193923768346) (lf 16443662547) (lf 16443662547)) (lf 3375473)) (node (node (lf 137451705688218) (lf 9372062984415078187066) (lf 137451705688218) (lf 137451705688218)) (node (lf 121510733373595) (lf 13556596744) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302812229816) (lf 8560172045895129923620) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9371900831738748370960))))) (node (node (node (node (node (lf 40134926082057) (lf 8043492068447412797464) (lf 40134926082057) (lf 40134926082057)) (node (lf 8389107765) (lf 9150512912042392404040) (lf 8389107765) (lf 8389107765)) (node (lf 122610245001371) (lf 16509747208) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827377979499) (lf 945846087204782116) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1761463) (lf 9372026939125384740892) (lf 1761463) (lf 1761463)) (node (lf 125908377215173) (lf 270344) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810593) (lf 7748515293456293724172) (lf 1810593) (lf 1810593)) (node (lf 3449251) (lf 13153910852) (lf 3449251) (lf 3449251))) (node (node (lf 99517413531813) (lf 8855256902879259574312) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724033677) (lf 141303619682342) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 134148203626510) (lf 1941613) (lf 1941613)) (node (lf 3440961) (lf 1126007667170000964) (lf 3440961) (lf 3440961))) (node (node (lf 7583703081) (lf 9371864819434403758126) (lf 7583703081) (lf 7583703081)) (node (lf 133055538446547) (lf 1098993765584617505) (lf 133055538446547) (lf 133055538446547)) (node (lf 68727597867123) (lf 1062934181702942746) (lf 68727597867123) (lf 68727597867123)) (lf 3506545))) (node (node (node (lf 112711552966797) (lf 9372062965723380514840) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228309039) (lf 9371873843126332932172) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 127550328717320) (lf 8389369941) (lf 8389369941)) (node (lf 9372081034555501134010) (lf 8707908128071660404772) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 6107160603) (lf 7600878300367170224158) (lf 6107160603) (lf 6107160603)) (node (lf 57729259986953) (lf 141303753916424) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 8707809035685718540300) (lf 15906709733) (lf 15906709733)) (node (lf 3244303) (lf 129755928952906) (lf 3244303) (lf 3244303))) (node (node (lf 57727112241161) (lf 9150512894450206359592) (lf 57727112241161) (lf 57727112241161)) (node (lf 52232104534087) (lf 15570108449) (lf 52232104534087) (lf 52232104534087)) (node (lf 130307900154029) (lf 1107996566926999566) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457353) (lf 945866977925742662) (lf 3457353) (lf 3457353))) (node (node (lf 33538661834789) (lf 8043618184630142189620) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564368581) (lf 1157562559697469558) (lf 14564368581) (lf 14564368581)) (node (lf 134705544077493) (lf 1098962979258941466) (lf 134705544077493) (lf 134705544077493)) (lf 3219847))) (node (node (node (lf 44531361898509) (lf 7379472334386467536924) (lf 44531361898509) (lf 44531361898509)) (node (lf 516153) (lf 9372026966613175435342) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 1126027458379579400) (lf 8523604059) (lf 8523604059)) (node (lf 9445872513900345131228) (lf 115454224252966) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736280076) (lf 9298086841542593069086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1486246156383649867) (lf 2105358) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 62129453998121) (lf 11006148622) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490077) (lf 137455463252086) (lf 3490077) (lf 3490077))) (node (node (lf 11068532865974057410572) (lf 7600842279266732589100) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7583965263) (lf 141303619682354) (lf 7583965263) (lf 7583965263)) (node (lf 8523751471) (lf 7231862351899992031258) (lf 8523751471) (lf 8523751471)) (node (lf 3359067) (lf 1108019656671526982) (lf 3359067) (lf 3359067))) (node (node (lf 16577454263) (lf 9371864823832450269238) (lf 16577454263) (lf 16577454263)) (node (lf 5973401625) (lf 84664945688584) (lf 5973401625) (lf 5973401625)) (node (lf 13798732086116386258998) (lf 9224416956638909235226) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 7379400270195359711248))) (node (node (node (lf 14295474329) (lf 9371864809538799108124) (lf 14295474329) (lf 14295474329)) (node (lf 2105533) (lf 9372026973210245202010) (lf 2105533) (lf 2105533)) (node (lf 14966972575) (lf 9395552268) (lf 14966972575) (lf 14966972575)) (node (lf 1153061708849987774) (lf 1044950569250865190) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14966841503) (lf 9298239963929923944478) (lf 14966841503) (lf 14966841503)) (node (lf 59928551710733) (lf 1157540563290570778) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052579048063144) (lf 137447141064718) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326247) (lf 1098993765584617522) (lf 3326247) (lf 3326247))) (node (node (lf 3288719399) (lf 9372062976718496792620) (lf 3288719399) (lf 3288719399)) (node (lf 14027399313) (lf 127554154201158) (lf 14027399313) (lf 14027399313)) (node (lf 8255348851) (lf 1098962979258679322) (lf 8255348851) (lf 8255348851)) (node (lf 3178857) (lf 9003074072938827055186) (lf 3178857) (lf 3178857))) (node (node (lf 16711622809) (lf 9371873833230728282170) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 945846087204503560) (lf 1794139) (lf 1794139)) (node (lf 66528440393833) (lf 111061680865316) (lf 66528440393833) (lf 66528440393833)) (lf 9371765723749927010320)))) (node (node (node (node (lf 1188989886728962057) (lf 7527046284777389129752) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12685107381) (lf 9371900862525073948744) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855771) (lf 111055640870920) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732002875) (lf 1107975676206039076) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 10330573028833030774792) (lf 7379454321087469649950) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 125358554284229) (lf 141300398063624) (lf 125358554284229) (lf 125358554284229)) (node (lf 2105553) (lf 945832893065248780) (lf 2105553) (lf 2105553)) (node (lf 3383707) (lf 134153572876356) (lf 3383707) (lf 3383707))) (node (node (lf 98967590600869) (lf 7600959370658021179432) (lf 98967590600869) (lf 98967590600869)) (node (lf 130305886822541) (lf 13153894433) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478765) (lf 1098986069003108366) (lf 68726792478765) (lf 68726792478765)) (node (lf 3547567) (lf 9076707919149887209540) (lf 3547567) (lf 3547567))) (node (node (lf 11879686313) (lf 9371873826633658515502) (lf 11879686313) (lf 11879686313)) (node (lf 64327672045637) (lf 1099005863232700520) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867061) (lf 882790194058133530) (lf 68727597867061) (lf 68727597867061)) (lf 3309941))) (node (node (node (lf 112161730035853) (lf 7822131141761518780444) (lf 112161730035853) (lf 112161730035853)) (node (lf 8523341871) (lf 9371927886321861476428) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 945866977925742600) (lf 8389369885) (lf 8389369885)) (node (lf 9372076526007534436538) (lf 9224434976534976888868) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 120407194837147) (lf 8043618172535514284062) (lf 120407194837147) (lf 120407194837147)) (node (lf 99135754527527676485861384) (lf 9395511308) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 9076842996352382992396) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 127557442535506) (lf 3457297) (lf 3457297))) (node (node (lf 128104984289445) (lf 8855392010868080934952) (lf 128104984289445) (lf 128104984289445)) (node (lf 6375989319) (lf 16375513121) (lf 6375989319) (lf 6375989319)) (node (lf 130307497500845) (lf 1098993765584617486) (lf 130307497500845) (lf 130307497500845)) (node (lf 3195211) (lf 1107996566926999622) (lf 3195211) (lf 3195211))) (node (node (lf 11363716799950966136868) (lf 9371873829932193398836) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 9003002018649834406084) (lf 76970511663112) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9150688575524852891828) (lf 8560199061995336056858) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3391869))) (node (node (node (lf 82209907429036952849072140) (lf 9297942725255005323292) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1056829) (lf 9371909876321398472788) (lf 1056829) (lf 1056829)) (node (lf 6376054815) (lf 9395355660) (lf 6376054815) (lf 6376054815)) (node (lf 9445872510601273245884) (lf 945863679390810150) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14832345229) (lf 8855392005370522796062) (lf 14832345229) (lf 14832345229)) (node (lf 129207314784459) (lf 115459526115342) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621357445551554600) (lf 945846087204503566) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3440927) (lf 1098986069003108402) (lf 3440927) (lf 3440927))) (node (node (lf 130304007577741) (lf 9371765739143089799212) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436448785) (lf 945863684692525124) (lf 5436448785) (lf 5436448785)) (node (lf 1648379043382935598) (lf 8560027925209495666714) (lf 1648379043382935598) (lf 1648379043382935598)) (node (lf 3408225) (lf 8707809069770579001418) (lf 3408225) (lf 3408225))) (node (node (lf 8120639543) (lf 8855392018564662329398) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 84667093172232) (lf 8120901705) (lf 8120901705)) (node (lf 136905775440087) (lf 9076897047244492931098) (lf 136905775440087) (lf 136905775440087)) (lf 6198817656675055681552))) (node (node (node (lf 14228357272) (lf 9298086840443081441308) (lf 14228357272) (lf 14228357272)) (node (lf 1450145) (lf 9372063014101892137072) (lf 1450145) (lf 1450145)) (node (lf 778321) (lf 1125976880844161036) (lf 778321) (lf 778321)) (node (lf 1056889) (lf 1126015363751493670) (lf 1056889) (lf 1056889))) (node (node (lf 270365) (lf 7379472340983537303592) (lf 270365) (lf 270365)) (node (lf 100344237589254090412032012) (lf 11006148641) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052578913616040) (lf 13556596750) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457325) (lf 1099005860212703282) (lf 3457325) (lf 3457325))) (node (node (lf 1441967) (lf 9150404811357684154414) (lf 1441967) (lf 1441967)) (node (lf 50033618231379) (lf 141303619682374) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896979) (lf 111061009776666) (lf 7986896979) (lf 7986896979)) (node (lf 3342697) (lf 9224480037820018114642) (lf 3342697) (lf 3342697))) (node (node (lf 138001394393243) (lf 8855419042361449857082) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072694859) (lf 3355754504) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445950812216) (lf 134151425392676) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8855337954478412857360)))) (node (node (node (node (lf 42334217707533) (lf 7600959361861928157208) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685058221) (lf 9298239987019668127816) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 135247849472008) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114248139091603013227069530) (lf 8707773020082839044132) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 1269787) (lf 8855193846986918133790) (lf 1269787) (lf 1269787)) (node (lf 179225630408775) (lf 115459526115336) (lf 179225630408775) (lf 179225630408775)) (node (lf 23757471850) (lf 1125976880844423180) (lf 23757471850) (lf 23757471850)) (node (lf 3293449) (lf 14093533254) (lf 3293449) (lf 3293449))) (node (node (lf 30239724216359) (lf 9150485872852442087464) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707800064226900869260) (lf 1056838) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722466349) (lf 127550328717326) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260741) (lf 9224317900536851087428) (lf 3260741) (lf 3260741))) (node (node (lf 16174686353) (lf 9298122879135705120814) (lf 16174686353) (lf 16174686353)) (node (lf 119311307530437) (lf 1157559260491448428) (lf 119311307530437) (lf 119311307530437)) (node (lf 13724936103172250681396) (lf 8707745992987516633114) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3277175))) (node (node (node (lf 43433863553039) (lf 9371657643955939688476) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819325087) (lf 9372081008709192351820) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 1107996566926999560) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 573478) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 119857371906203) (lf 7896107270340352737310) (lf 119857371906203) (lf 119857371906203)) (node (lf 118761216090308) (lf 1157562552583929868) (lf 118761216090308) (lf 118761216090308)) (node (lf 16443547813) (lf 738675003700232206) (lf 16443547813) (lf 16443547813)) (node (lf 3408153) (lf 137453047332946) (lf 3408153) (lf 3408153))) (node (node (lf 127555161366692) (lf 8855401018067335692328) (lf 127555161366692) (lf 127555161366692)) (node (lf 122059751022794) (lf 17248993398) (lf 122059751022794) (lf 122059751022794)) (node (lf 8855504637150434525356) (lf 1108015258624950286) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3277139) (lf 1098993765584617542) (lf 3277139) (lf 3277139))) (node (node (lf 16443220149) (lf 9150666023434607001652) (lf 16443220149) (lf 16443220149)) (node (lf 14564384979) (lf 111055640576008) (lf 14564384979) (lf 14564384979)) (node (lf 69827109511283) (lf 8560235090792355086362) (lf 69827109511283) (lf 69827109511283)) (lf 3506557))) (node (node (node (lf 114359947894924) (lf 8855256896282189807644) (lf 114359947894924) (lf 114359947894924)) (node (lf 1564861) (lf 9372062998708729348180) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 6051225687487578062860) (lf 14967070935) (lf 14967070935)) (node (lf 8523800671) (lf 115454224416806) (lf 8523800671) (lf 8523800671))) (node (node (lf 52228882915343) (lf 8855401012569777553438) (lf 52228882915343) (lf 52228882915343)) (node (lf 128656686547147) (lf 10335035418) (lf 128656686547147) (lf 128656686547147)) (node (lf 136904835915945) (lf 1107975676205760526) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227941) (lf 134148203790386) (lf 3227941) (lf 3227941))) (node (node (lf 130304812884109) (lf 9371846803936382615596) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448525) (lf 1157559257807093828) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279994892218925104) (lf 9224110711864247484442) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3514795) (lf 9224416983027188301898) (lf 3514795) (lf 3514795))) (node (node (lf 8120639529) (lf 9372026953419035902006) (lf 8120639529) (lf 8120639529)) (node (lf 14564384969) (lf 1062934181702746120) (lf 14564384969) (lf 14564384969)) (node (lf 140204310323383) (lf 882795691481808932) (lf 140204310323383) (lf 140204310323383)) (lf 7600815242275805528080))) (node (node (node (lf 1302681) (lf 8855401011470265925660) (lf 1302681) (lf 1302681)) (node (lf 1613893) (lf 141300398063649) (lf 1613893) (lf 1613893)) (node (lf 1827037) (lf 111060070252556) (lf 1827037) (lf 1827037)) (node (lf 2105593) (lf 573490) (lf 2105593) (lf 2105593))) (node (node (lf 1319069) (lf 7822203205952626606120) (lf 1319069) (lf 1319069)) (node (lf 114912724082829) (lf 1318950) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742795) (lf 16375513102) (lf 7315742795) (lf 7315742795)) (node (lf 3391797) (lf 1126034055449444402) (lf 3391797) (lf 3391797))) (node (node (lf 1450033) (lf 8043618181331607306286) (lf 1450033) (lf 1450033)) (node (lf 7718264915) (lf 1044946175029739594) (lf 7718264915) (lf 7718264915)) (node (lf 7718199347) (lf 134150754304026) (lf 7718199347) (lf 7718199347)) (node (lf 3244399) (lf 9224471044914414518380) (lf 3244399) (lf 3244399))) (node (node (lf 1126004373065261210) (lf 9150666026733141884986) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608357357961242) (lf 409608) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554777) (lf 882795691616272420) (lf 136905775554777) (lf 136905775554777)) (lf 9371873810140984098832)))) (node (node (node (node (lf 1207006484530167821) (lf 9371900836136794882072) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16980091053) (lf 9372081006510169096264) (lf 16980091053) (lf 16980091053)) (node (lf 6241869909) (lf 1098986069003108360) (lf 6241869909) (lf 6241869909)) (node (lf 140204713140459) (lf 8560235096289913225252) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 3959660571) (lf 7379481342685233922078) (lf 3959660571) (lf 3959660571)) (node (lf 44535120453701) (lf 141303082745864) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925351) (lf 9002920912068589207564) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 16509747270) (lf 3293453) (lf 3293453))) (node (node (lf 1384489) (lf 9371864816135868874792) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 17248632906) (lf 1695823) (lf 1695823)) (node (lf 13429734148749316948012) (lf 137447141326862) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3211591) (lf 9224434994127162933316) (lf 3211591) (lf 3211591))) (node (node (lf 3959873587) (lf 9372026949020989390894) (lf 3959873587) (lf 3959873587)) (node (lf 14832804051) (lf 1157560360539963508) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028021) (lf 909811792090808346) (lf 139104933028021) (lf 139104933028021)) (lf 3449251))) (node (node (node (lf 1216014783430770703) (lf 7822176177757792567324) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 17114325167) (lf 9371909873022863589454) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 1098993765584617480) (lf 14832738461) (lf 14832738461)) (node (lf 114852675792889672121417788) (lf 16375513126) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1286173) (lf 8043699237328807100446) (lf 1286173) (lf 1286173)) (node (lf 1044953874766045380) (lf 8657354766) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16510681319) (lf 882790193923571726) (lf 16510681319) (lf 16510681319)) (node (lf 3375389) (lf 134156257230956) (lf 3375389) (lf 3375389))) (node (node (lf 1417261) (lf 9298239969427482083368) (lf 1417261) (lf 1417261)) (node (lf 14899863754) (lf 17247551538) (lf 14899863754) (lf 14899863754)) (node (lf 8523751531) (lf 1126035154961088526) (lf 8523751531) (lf 8523751531)) (node (lf 3490133) (lf 1108013059601662022) (lf 3490133) (lf 3490133))) (node (node (lf 31339772796967) (lf 7379535399074901999670) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568621101266) (lf 134148203331592) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69826975031351) (lf 9224317877447106904090) (lf 69826975031351) (lf 69826975031351)) (lf 3408255))) (node (node (node (lf 417819) (lf 9371783744745506291740) (lf 417819) (lf 417819)) (node (lf 2105535) (lf 9372062999808240975958) (lf 2105535) (lf 2105535)) (node (lf 14967038159) (lf 90169349013516) (lf 14967038159) (lf 14967038159)) (node (lf 140204578693311) (lf 945866977925742630) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 86441664369572614550798350) (lf 9150566932148176764958) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 59928820162635) (lf 882794047985975322) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803241) (lf 4697931790) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162407) (lf 1062960569982206002) (lf 3162407) (lf 3162407))) (node (node (lf 1062952877965025420) (lf 8855364991469339918380) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027432137) (lf 141300800766022) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011328954544) (lf 84667093270554) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3228003) (lf 9224471026222716846154) (lf 3228003) (lf 3228003))) (node (node (lf 16711622839) (lf 9298059835337991585850) (lf 16711622839) (lf 16711622839)) (node (lf 14564368537) (lf 11006148616) (lf 14564368537) (lf 14564368537)) (node (lf 9150697582724241866934) (lf 1098968476816818212) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 7379481334988652527632))) (node (node (node (lf 1761433) (lf 9298140883638609985564) (lf 1761433) (lf 1761433)) (node (lf 178126521434181) (lf 141296639508488) (lf 178126521434181) (lf 178126521434181)) (node (lf 1826977) (lf 135249326424076) (lf 1826977) (lf 1826977)) (node (lf 3252619) (lf 15838576690) (lf 3252619) (lf 3252619))) (node (node (lf 1315079681447624741) (lf 9297942731852075089960) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 130306960629963) (lf 115459526115366) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846266603) (lf 111055640870926) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 1044942872669372484) (lf 3424567) (lf 3424567))) (node (node (lf 3288703017) (lf 8855337970971087274030) (lf 3288703017) (lf 3288703017)) (node (lf 133605361377491) (lf 1157560357721391178) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846348531) (lf 84667093368858) (lf 16846348531) (lf 16846348531)) (lf 3408241)) (node (node (lf 4094124061) (lf 8855355999663247949896) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139035) (lf 14093533192) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302006923448) (lf 8707745998485074772004) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 9298239956233342550032))))))
set_option maxRecDepth 524288 in
private def p26136 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x418e35b808ca02f415c28386730cee276433c89d70cea276c334848f04e609c480b885901de10bc1068fc30c8209443d787b70d0a1a2c3bf86c70aae03241aa801100ba1f9a80bc6790cea411c299853520ae141c339867713b2275c33490170be61e74343878120be1f9c830c18906aa155a812c2070c81405e0ec81d3102601944d24fc3841a10bc2f986410f361ec63d887ae82cf19cc33b89d902ce242c0eb836d0cf219d482385330a6a415c4ed8669202e274c83090250be6163c4d28fc320be1f9c00080691025417e247827304e2417a7e1c6790cee2a6c1d18fc2a04b19a433a867313b619dc4ec905706da059c48581d7202e274c33c90470a66123c24583cf204a2712830c6730cf2275c0c38675208e14cc29a90570a0e19a4247827304e21e7434387810aae0d543f3905f804a017280bc58d0796109c2f98393202e1e6a82ecaf505013f9e33d86d302092bd638d89739f9604120b3c1670afa3ed238ccfe702351b7636d86838e961c620b3c67320ba19e433a90470a6a09b40b3906081ff2bd45a980ff0dba1a0c14041678ce619dc4ec89c5079e19e44eb83510cea415c28389db0cd209c412f858f03a617cc3ce8b070d0e1e042ab816702da25ca82ec6790cea411c29985350ce619dc4ec89db04da417c82e5061a012269282fc6770cea123c245857d0b52129414184d90569417680489a520b7163c59850598f3e1eca82bc6730cf2275c33b89d909862714260848f0916415c25882be8d7b1a3435e5057a0ae19cc33c89d70cee276426189c5098a242c82385070cea276c334826d0a6a14cc80489a50b1e081c82c82770506274c1e584270c821ecc343873b07294166339867713b219e44eb84c3138a1304247848b057d415e339867913ae19dc4ec84c3138a1304247848b056a19e433a9047095e14cc29a867313ae19dc4ec84c3138a131448584c104e209b4141901d0b6541565ca8b7907de2e0a813c501093e126c33c86770cea123c27384e5020e409c29e5053898a2ca2823c501208d414621780c8a09f09f4826c4970e22412e3d2875aa093163c0dd89a4a08f19cc33c89d7091e11f4138825f02e20cec4b98549139941162c18fdea0872e140318b448dbf003436f86918f4a1a427efc6750ce61894207867e8dcf1b9c7ef8298a08309c412f816aa07f06e42d5503d8ce61194249503b831e041c09950398cde0f1422184748be30f1433781cf044e16f412a85f12037406c383503786be409281ac8f1019140ce23e833ca063097c23e80e8a05f12ac148502d88ea19643dd874ca0571bdc0d748b5916a1052814c4ad0225409614182b6a03f0d6422c9025203e124c16683dd87ba0a42813c28308720c522b0c6790ac1409621884330521408e3828254a04315542a7501f86b20cda45ac3810706160c20c489f916a00dc01a889e916b22d4019897ca03b041c09e45e18a0a12922eec5dd094217823acc68d0eb1406e343879c91e311d436087b10e9d107e485822f11e10dbe20f836e8ddb1ec4376436f88860dba80cc0f7087e009c068436f87820dbc23a83910e9e405e3d887388eab1a2c3aa84748f771ef43dd501589560a3a809c4ff0a751bbe27186008d8b1b14377501189fe14da807c18f042e041c0ac500d819206bc361879f0df1402e2bf84a4a013041c803c2170375401625384a4a00712cc25c8312a00313fc2524fff961a2c2c13a4af795ee2be413a46a58d4a1e9c3974fcd892e3f3408c4ffd8d4e1c827fdc20d1ff11e1637186a78f2a1a9a362c7850d893fe6336842f04aa03243828ff78f621b027fac2550f061e143844ff387460e127f8c7950f511d1e23a87470f7a1d323a1c7bd0e851dc63d287709fdf06e408a4fed8cf219d43398a4b0a8e29127cdc5811f353f667ec82968e471d2c3914feb89920a627f4c11902063f9e7e086de8d071a0c38d4fe59f4e0a5a7f1c6830dcd3f86373829b1fbf1a0c3924fdd8f4e1a927eac32b1fa93f6e33c867709ca139c14e811f052e04647ecc7230e961b927ebc29d05420a345ac4fd589ee3e967d284968e631e543984fd389e6125a7e5c6830db93dfe33c86751f952d0617e829095bb12f45cf83b316dd19fe7bf867f1682018456e4f7f8cfe3dfa7e8c4970ec21cde3bc87369f9f125c7e6c6e10f4e1d727e5c2fb0a653dfe0318f7e9f3305a408e467f8cfe19d433985831f32189a7e4c32916e13f1e15082969f3719dc3398f9a9f8b0b9c7dd4fc3891e122c15b84ee9f831e943694fbf8f4a1a6a7dec3a300e93eee27b8fb98d020b227dbcf870e613ed633b8675074a16a2378c7790de13ece27d8b1e9f6316fc4d04fa58ec60b2c399c74b0e651a0639984970d021d8a33fc6750ce6128c27f85031f3218a45968b1f09e23e943af867f0e620f9c1658faf865a2b1a7d2cb1f090a11f420a83e709e2128c24f849b0cee19cc7d28b311f2a2cdc2ec83b116323eb61948fab85963ea614d8fa79f1e1cba7d2c6770cea16a41c483a116223e8e1708fa185920a047cfc72d1f3b1e943884f9b877617627ccc25f04ce07ca7cbc2e105013e562b284969f27125c14d8f918eba3e3e3d3871e9f1b19fc7c5c75f092d3e265b7832916f93e1e3ca875e9f0b1e9c3704f839f0615dc2b48b469f072e2c2b58b409f030ca41654f7f80be2b9a7bec4f31659) (q (ReplayFast.packedGroup 6 0x842c7853d1355008633a86790a72055433b8673146a28cc138826d004204f448f84c5172212bc29984a30e4e16aa010c6750cf214e400885070ce628cc334848f08fa09c412f84c1094e14cc27f85010fce219c01087f301e606241aa85570f0e1a2c358804f02e20cec4c38037144d1f9e3398675146e19a4242847d04ce097c077842f041a19043db868b0d8e031c04b81f90832278c0518a2e8e4f19d433c85390a0e19dc3398a35146e28cc33481d7030e1314393802110ce10bc1068fc30c8211cc3da85570f431a243c147278cee19cc51a8679146613140c381d70a0e19a43f9802b06aa155c3c086870f3a17cc1e5806b145114f633a80110ce619dc51a8a37091e09cc138858d145201ac0348867103a03bc217820d01920f4c0ec86c10d0a1adc048853d123e00042d9c05b0fe514f633a826d0cf240ec29cc53d093614e22d6c27104ce0562277c27104ce056a276c0bf027e1454009803115650abe277849909d9059e5498a8f05422a6a07fc5b3093a16b206bc6730cf2275c82189c506a219dc4ec84c30cea276c07f894f0a2a19a40c185570f021a1c35c80d71026076407883cf011903fe339867913ae19dc4ec9043138a130c0b3867513b609c413380ff0b1e269415789c70a262e340ad86790cee043408384ee855f19cc33b89d901ae204c0ec80f1208627141e7867913ae22b415780250fce062483589d4855f22b4339867713b219d44ed80ff0b1e269406b881303b219e44eb9043138a130c1e7835102ce123c242827104ce0c740b1827701fa041c157890b0e56061c09686eb8d1a1baa07fc6730cee276406b881303b203fc33c89d72086271426183cf06a2059c33a89db0cd2123c2428b970be6144c3d089c70d121c9c45682af20ca09dc18e48ad8ce6035c4099043138a000c82f87e681af22b4339867913ae19dc4ec9043138a130c1e781670cea276c334827104ce41cc834806900ce269442c820703a617cc06b879b02c61a1407e902aa0d322b4339867713b219d483489daa0e703fc45686730cf2275c33b89d902ce19d44ed894f0a2a2e5c834c58f00d2269207fc8ad0ce619e44eb867713b2410c4e284c306a219d44ed86690b0a03fc25484e5094216ac834894f0306145410585570efe1a143d78641085e01ac42c506981fe12a433b86750cf2410c27284a10b5613bc136903aa0cb0044339867913ae19dc4ec9043138a130c1e783510cd207642f9879d0d0e035c07886ad10b200843f3818900a5035e00886730cf2275c33b89d92086271426183cf0cea276c3348fc301ae144c3f38025138d03fe2c288ad071219cc33c89d70cee276482189c509860f3c0b3867513b6123c2428b8d0a2a144c4a789c720ca0c740088025004e1f9c42c80d703ae074c48589a5020e03fa832c3ad115b19cc33c89d70cee276482189c5098619d44ed89d30b1a22b41479015096a2e42456c6750ce6276c33b89d913a6163433c89d7208627142618167091e12141369069138e0c74008907720e62e5c28a894f004a009c3f3885920ca22b283bc485091e059c339867513b619e44eb9043138a41a44e3831d002219dc4ec84c304e209b45c68515129e009401387e710b222b40eb81d3121640744d250738cf219dc33a84a90b52128427250698a2609e45aa504382ce19cc33b89d90cf2275c33a89db091e122c83489c70a2641cc4e9858d172e41d415f84a9208541d625a8290a0e719cc33c89d720d2271c1a6867513b6144c21581670cee2764334848f091641bc13b82bd098241c43f381890aae1dfc342873505e2005442c806b075a26942c78b96a0e3123c139827100b541be245848f056d41a624590370ce619e44eb867713b241a448584c503ae19d44ed8669091e122c4e9858d0796109c2f9879b0d0a1ce41ca8277056d41a60b386770cea123c245827104da41a48378b9720e2130415f813d05060a140dc85b2a0e341a40b3906f172e2e3426d907102ce19dc33a90438b5215f48215071891640da837c6730cee276433a89db0916163481b89d2a0d3123c2459069056d035e33a867313b60834217867913ae0d540c480f30cee2764334827301ad22b633a867313b60834217867913ae0d540c480f30cee276433482730b1a0f2c06bc5f30f361e7434286870d821ab43a880c7009e11d404b80d7206222b2834c6730cea276c834867713b219a413b828313a616341e5842720de13042f9879b0d0a1ce41ca506f8cea19cc4ed828313a619dc4ec858d050a19e44eb8515129e09c4136813d020e16cc2aa8b90a0db014c835c6ad0d0e1ae404750698ce619e44eb867513b614544a7867713b209b4832c1d703a6242c81d89a493ab004401287e701e6275282bc299209309fc823cf9d0e3927561aa805282cf19cc33b89d90cea276c136826720ae059c25984a7095e41245c84167a0ae411c28386730cee276433c89d70cea276c334848b090a14d4299816713aa11c423983cb079e0f4c4e989c510260a0c1d7858500ce216410686410f5e1a1482f877f0fce405e0c4855693ab059c33c8675208e14cc28386730cee27644ed86690916121423e90170b0a16342c789d3134a0ebc034806b05f6204c42c80f1085e083483286850d821ebc062863f012e10544ea83f120cf0fcc5ba50658ce619dc4ec81d901e2) (ReplayFast.packedGroup 6 0xe541c8863f0b260db430189bd082629ac30883f107de0fac4fe80c515ca2224056806511d6209c06e82470119080633b8673084e19a41338245041a0804105888913fa259c80c8097016202b453588eb08920c9c33dc4750e9a1a3c36580dc864f19cc33b867914de123c23e834706430cdc524424d871212c44d2830f05f609dc16e84270cf219dc33a866904e2099c2c683cb072a1ce439d86850d0e1d3c3d986410c760934106820b064203fc2d481b90946056429a43218cd22dbc5be8ab509fa0c84163872d0cf61a6c00f432186420c9c23a49a58712271c4ec853d09de19cc247848b04e209b450184b3094e0ad44d2858d16ae2e4413c84c5026a246a4d2c9a51621280e29e86750cf213bc33b8673091e11f4299849f0a020cd4598858d1492280c4d28b4b06522d32501c6790cee123c24589e3856e13924ecc53d0cf219dc3398a6f0b1a2cc24e3c4b10521269633b8673091e122c13b8279056a28723c9c7a70f2514f6433853c930f12dc2d5453d89de19e433b86750ce6123c245848508fa09c413682b713aa261c4608a19143a2694257853d0a6613fc28081b9094604f47da891b0826131482a8a14934b122c24782b7138e275433b867504e209b44d2813d037212dc07f85ab074a15e44ec48c182ce0aac46049d988fa122c1df8673138e284c5b68b8507662e624c3c9d50916123c15b84ef0cf219dc339827104da2a3c5a58b53054e286450e89c7098a2d5448d89870a792756245848f056e19e433b867509520abc27286f9094240fa4e3c6790cea19cc50f851314311b7636e827e934b123c24582bf0cf219dc33989a5171a29bc50c89c5899225024d5c4b702252696247848b057e19dc3398b8d16aa2a7c155894f1439261e0dc813c92bb2d641708b7e929f131448d490b8cee19d4033806501fd206e247848b057e19e433b8673104a209c485881a923f001454d490b8986059c5a988c185462da2456c6790cee0abc3398a6f104a250450c84c9000e2a6a433c3ad20e9207635d808c8df309c413681328def2d1c0318b8a8d8717c413e46ab850217c636e8102835f1a3435941ab84e206ac33980210cea28dc33c8a3304ce058c0d745b380022a6a277c1ab004213bc01086730cea28dc33c8a33035f257428a8b2c835700843398677146a19d451b8679146606bc48f84c5035625740888515095a2e3226ccf91092d06ae26c81b90cee19cc51a8679146606bc48f84c5165219cc33b8a350cea28dc598858d1452136408681ab0cf228cc0d7891f030e075c008802104e209b412f84e7097a05b44c38b2d0c7201ac0e4886701ae03bc1138ff889b319dc3398a350cf228cc0d7891f098a19d451b89ab0226163c25b84ad172106be0d586730cee28d433a8a37035e163c2c689ab1452041c035802e835f19cc247827304e206bc2d9420781de40320d7c0210ce619d451b8679146606bc083895d0a2a06e45cb41af8cf219cc5198355031203cc0d5801101fa19dc51a8675146e19a44d5820703a6136440e81af0dee1be434286870d561c14361804f04aa17c482888668be319dc33a867304e6032c033903101fe230406a8aea89b319dc3398a3507a6074c33a8a37040e03cc07e81af0dee1a1483141ab8cee19cc51a8679146606ac262891f09b217c408486770ce628d433c8a330986280c01084c1091e122c15f8291075a15545cb47f384e209b409d45f189b219cc33c8a33004219d451b895d0a2a2e5c276c4b71fdd13663398677146a19e451981ab098a247c26c87f3004219d451b858f0b1a26ac514810712ba13b4035886689b3123c139827100b906ae01086770ce628d433a8a370cf228cc0d589ab0be222b408384d912ba219c28a8b9700d6163451448ad915a12b4010827104ce057c08845f18ce606ac0dc89aa89b319cc0d589ab004219d451b86791466123c1398271020e257402e84ed0fe506ae45684ad004219dc3398a350cea28dc136825f034a163c0d58b970b562d142bc8b990cfa2c0a0d5c6770ce619d451b81a5115a12b433c8a3304da097c28481ab0b5612842b1857909ca072406b8497053a069433a867701fe0e243ad867b0e2209ec0cc83ad167906ae3398679146619d451b85090cee28d40e982070b1e069445684ad01fa19a448581ab0dee1be434286870f361ecc2f985ed08e20f3c31e8a030ada125c08984d90be1242e45686770ce628d433a8a370b1e19e45198509121617c424b8f830ae23e6c5cf490b84da097c25e8b07173e19f60e481c301ad17c63ae867d0e3e1b8433b8673146a19d451b858f14f6081c45684ad0cf228cc247827304e2139c272811f053a017458387f30232046c0c485f105322dba456c267004209c43398679146619d451b8b8d0a2a057c4ae48139706018c5a145ad892e3edc16340218cee19cc51a8679146619d429c8021102616b42578533093e403c2739053123d16b601086750cf214e413882670b5a05643398677146a19d451b858d1452204c01086790a7228cc083810d123e14cc2629027165116b640980210cea19e429c86730cee28d451985ad020e043448f8533098a127c2738b90902719d43398677146a28dc4d5853d20b516b633a86790b5a14e23f3c27d0e4f1b74080453d8cf219dc33a84af0b56128c29940218cee19cc51a8675146e))) (q (ReplayFast.packedGroup 6 0xaf4339824d16d22a6c5bc8329141624ac00287f6804312c410086790cee19cc247848b08fa09c4136825f00420a3480a84e5055e009c17d83a3097a0cd481d83bf02da092c58c82530586152450c829314b90b0e3398a3f135e163c56e8b8a84a726144c782931331092e33c86770ce629bc52485491341008625880230cf219dc33a8673091e122c242847d0042295c81b83a309de14cc27f8501066a104c5248a6b05862d7c1988acc8043130401186790ce619a4247848b04e609c412982ed00420c3c81b805d14aa293c3fe80f306aa06242ab877f0f021e0c34286870d121ebc35c879d0e120bc44d8824b069a0d0c0ec81cf103e020406b43438ce619a40468342869b19cc33483d30bd60d0e40f806500f6020443a88d301ae08341148254849719cc33482f113620d34320824b041a17cc43a83d306850d36339866908e210bc2f9887503b20d0e032881e85e3163c0e9846f08e217ca176c4c1096209dc10086790cee19d4247848508fa09cc13882dd0a7240bc29983a3093e13fc280833509ce104c1a182ed0d0a1dfc178805d201e416c33c86730cd21f9480b89ba85e319d433c82dd05e214e2193c20d0191094e011820107ea130425882770cf219dc33a848f0916121423e827304e211cc81b83a309de14e4299842b093e13fc280833509ce104c1a182ed0d0a1d3c3bf825300ba0bc60aa86f884a70f1433c86730cd20bc4225847501e6094c2ab880085e329043fb80f3064d0bb61a1842b0ce619a439a87af08de16cc17882ed00220b0c80789ae868719e4339834d0686291a2d9c6790ce6299c4da834d201e00441784473876219e433a86730cd2123c242847d04e609c452a89c705f60c3c02e87fd01e60d540c485570efe1e0c34286890d821d4c1938a510706104c20a84ff0c4e025c0588875085e083406243f5898212c433c86770cea19cc334848b0942128c27385330a6a40dc82f8a550ffa0d540c485570efe1e0434286870f5e1e7423983f5149d11ce3398669091611f41368473077e16d42ea900901ae26c40e7858f0bd911ce339866904da0dfc5289009084626c4237c58f20490fd6339866904da0f1480489b10b1e074c2f94327884640e2100c0230cf219dc33a86730cd2123c245848508fa09cc138853d095e08041d682fb061e0a3c52a8a570b52017415e85790af615f43fe84c1077e104c07983550312155c5278a510f06108c34487532071080633b8673091e122c15b89d502ce080450e41679182059c5a582a716a508064ea802304e209b409d86730916123c15b8a0f074a27541268812804719dc33a8673091e122c23e83890402008c2c682b7166212bc07f85a913aa0c9c2bc857d048a0efc1268b6916a62a6c5c98b8305460ecc50943278cf219dc33a84af0b52128c29a424d8cf219cc12684c31389093633c8673129e2862122c27104da407206fc4c50b65009e33c86770cea129c272849f0a69008e10089a5084e0e2433c86770ce629bc122824d104e0f34037832701be004418180270046032c4b38803030619dc3398669091e11f41399031066e23ac5248453006a11d402783910ea5037e19386770ce619a4247848504e609c4133831501a2140404b836f00b20b6c5248803015e02c447589fd08a600d4112847501be0fae105874c86df123c81943278ce619dc33c8a6f091e09cc1388355064e200c181805886431ae43cf8750849b091433b8673040226942138321111208341b7824c87231a24357436f8cee19cc444867914de19a4247848b00ee23ac15b8a1d00fe0f241a88a5f089e40d40088391091e121418a86770ce6034c1b780b7059a29221c8c48f090a0c5416086770ce601dc475836f14920b34535809d08922b84062838b0d920fd4346874886df19dc339848f091609cc13882b700ba2874401807f006a297c1498aca849b19dc3398201064222241068245084e0e2433a8669090a11f4133825f0c821edc34586c7018a025c12684af0b5215ec2be81f7082e27f40518a6a864319dc339890b00ca26f42c9824d96de2d5c247848b056e19dc3398a1d05462a8a122c6770ce603bc0788889104e242c0328a7b0b2626f2100c9a50cee19cc247827304e20c3c126820101e6017440142018cee19cc126838909620a3c4d2830f040211b423983c1079a297c4138321012e19cc33b867914de19a4247848b04e609c4040807b00ba0af406b88eb100613041148244864319cc126867704020f0452f83cd104e11cc236867914de0e24258828f134a0c3c17d84270cd2123c245848508fa09cc138826701a2222410683210832180c31f87af0d0a1dfc02e82bd1006130480b43218cee19cc53586730cee19e45378669091e122c1398271010201ec02e82bd01ae23ac40184c104520274122c1890aae03743be820b8f7a1b2a100c24d134a0bec13b84270cd208041058245064e11d2122c9a504ee0bec126820107120c3c242827304ce11bc19080d104890c8633b8673091e11f41b78a6b072223ac2298320872302bc03b806e86df19dc339848f08fa11141904245884e19dc3398669090a11f41228a6b082a10641b68603072218fc82c873a848b0e2433b86730cd20dbc2248a5f11d601ec037420b884e19dc3398669090a11f43a6874f0ea21a3c34286870d961b0439c87af0d72) (q (ReplayFast.packedGroup 6 0x7641e9808d01be17ca0c1c42f041a1904062813d8f6e02a63ab86c680f312d4252404d809a220442f80a9106d013602688b3013a27d2023c4b5008d01a656d8b3903da2c3202ecff50aad0136051809b11c501160dc8158804301e4026802100ba2ad2010c13d009a19cc33c84850cea29c433b848f008a03fc1d680210639011633c8673009a1214022888700d629542d9867714de242c41281d907a604f403c867514e219a4247848b00420c7413b84b5072a0a3c39c82bd0d0a13043cd85f280bb19cc33c848f04e209cc026805d100201e40348aa2827b19cc33c848f04e209cc026805d100201e429e8aa300d22ad203cc6730cf20114443867514e219dc537858d0b1e0d32034c04315a9012e38882808043141c0104047895e0c72022c6730cf201341388267008e01140ac8964808b19d4339867914e210bc07780450d0a1b04193804d091e09cc13880130305012625c828e808f011434286c10cea19cc33c8a71085e03bc026867714de123c139827100ba20040248a550096163c4dd832700262594083804700d222b2023c6730cf201143428049008e2952025c6790ce60114342804914aa1ebc360867514e2083421786690c7a190428386030ce619e4247827104e6013402e88010cea29c4106842f01de121423e8327018a005404b81ab063a0eb41d1841717160fc453340498ce619e4247827104e6013402e88010f5e1ce4360867514e2083421780ef0cee29bc33484850b1a0f2c3208507064e0e5400a8277063a06aa023c6730cf2123c1388273009a017440080450d0a1cd4360867514e2083421780ef090a11f48378277050613bc00a834f018e0bbc04b867f05822adc20c8342808b19cc33c80ef0cee29bc35b8045104a0f4c0ec808c808b01343398679091e09cc13881830ce619dc33c8a6f027a29741e2874f0d9a19d4538842f01de01343348045048e073c06b807911d2113c23a80e10096011c53f40458f3619cc33c8045137619dc537813d14ba0f14024874f0e0a1b3433a8a71041a10bc077804d0cd2099c12f825505da17bc2de80d700f223a4227822508ea27ec0f98097040e036c0258a7e809319e43398251030a06044a089650ce619dc33c8a6f0cd20bb402485f2827b19cc33c804513761e6c382867514e20834077804d0cee29bc334848f04e609c403d808111d2035c0e7822904aa0bb4034805d14aa20041e58185030217cc4a089650093130412240458e0a1b3435b86750ce619e4538820d01de013433b8a6f0cd2123c139827103a61754412813d08da0f1452e807b010223a406b822904aa016440080490cf219cc124804501c201ec47440498ce619e433b8a6f027a0f1452e846d0d6e175441281d30e0a1b3433a8a71041a03bc026866900f6020447480d704520954070804914fd081e3a786cd0cea19cc33c8a71085e03bc026867714de19a4247827304e216f406b807911d2113c23a80db008e060e02c8800827b19cc33b867914de074c33a8a710b1e19a43cd85f3027a130433986770cf229bc0d280bf009a123c139827104da017440080150356060c247848b057e0a0c03a413d898219cc33b867914de074c33a8a710b1e0834217804d04e209b410380fd14fe04f409489408bab074c07783d3011916ce33a86730cf229c42178427110e01ac52a44738cee19d41d0842b8afa16a2197c79f0d710806383825482f7406c12a404da0e219cc33c8801009a20940bd8a1900062a0c54986790ce6123c23e833d0662291a0bdc48b091e0adc10090330ce619e4400867714de013441283d301e2004433a8a710cd2291c820899f006e05ec565804f065e0ca43578acd0d120bf43a984ef085611d2237c0f120d90fd607887a30d1620721a6ca5500d626ea1a1c3f314cd0bc6345873e840319cc33c848f04e209cc02d8801091611f41a48353069e291c50c84ef066e0bf415b404d802219d4339867914e219dc5378669091e09cc138807700fa01fc10088e901ae177452e805b110e03b40e78229078a113c2de8801085e08347fd9035009a2a9a176c6750ce619e4538867714de16342c78a5500d226ea161c68d0e01092e3de86fc840319d4339867914e219dc5378067121629542c686730cee19e4537807d00fe035c2ee8a5d0b7a2e7a0a4c8f1018d037e3d180278eae1aea011c17d0aad008633c8677091e122c136820100420adc01182af004e40ec245848f056e037c58c8b1105462a2a06fc6770ce6287482d89a88047122c2478021056e080401186790cee19cc139827102ce286450e8a0f04962e442c789a900d2206c0a4891b01be016c3f841498042059c245848f056e19cc33b8a1d0402092c5c8858f135219e433a827104da04f412284b3029214d2125c021091619cc24782b702ce19dc50e827104da060e09d824c829319cc011848b091e008415b8a0f0cee2874100847d0a020cd450581491352163c7c4414981fa19cc33c8a190cea123c242806b020e218c29c895701de10bc1068315030600440a486c5064d008633c86770ce6123c245827304e209b42588021057a0a34187805d049629bc50e8803058604ec4a142c3898e247a125c4b1091e122c01082bd051a0bec23e83350042123c24582bd096209c4139828d061e017417d826d0276092a129cb6906522de2125c48f0916) (ReplayFast.packedGroup 6 0xa6247ec2ab179d23ee2f3859891d70cac7d482c6915b07bc45648d389720452460c36300b522b60f8827491130c34148488186e60b2a42fc04300391e9e15182988f4b018c6fa479f825204023cac17d040101e62bd80788f1b08440af478b89720a423bcc2c7053a0b7414640bb819602ea3b9c2e7058d1d5e195829a8e97032c03a44758f4211d2193c0f1064d04f6077813c88d319cc234418381de060a394c0d71fb502461e6809081bf19bc06f434d81e20d322eac66d0ba9008e33880228ddf19dc37740c781de031a062c0ef0189196633586588bdf19bc2f7405381e6014a027c0f3009d155e3388556811b03c4046463d8cda18f2320c66d0c8118ee336863a8c7f19b431f47038eae1ca2368c7570da11bd638186f48d431c0c35046998e061a6234fc74b0d3d1a5e3a586968e8b1e7c3a2473b8f3e1cea37fc79f0dfd1da63bc878c8ecf1e543b9469d8f2a1a723b1c7a70ed11a4e3d386928ea71e943c5474f8f4a1d9a24bc763092d11d63a984748e9b1d3c23a470b8e9a11d212ac70b04a91c2638482549027194c27c855081b703b406d40dd81da0372028c0f300a1038607680e08d0b13e4409435186a21a122f9c6730be5169633a85a480b303ec02c48278ce24182412c69b1fd9015e07d805680ab03ec02a405b81f6016a068c0f701a1157e33c855e8abb19e42ae481f8a023dfa327c6750c9d180633b86008ccf19cc33345ff8cee17fa2fec6770bf917ee33b85fa81d303d407446658ce61992331c6730cc5198633986608c9b19d4326464b8cea192a324c6750c91191e33a8646832f03ec0cb4759843a4062383c12b04aa1c1c374c79f0dd11c3612a84750eb21c32387c2550e1e1c3240ec1250235206e27e84f51d4d204e2798ec0867f0cfc4098ef90aee3dba409c5730aea3ba23bbc4fd07660fbc7d5433f8ade15c42b68eea8673125c7c3877682eb0cfc23d833882df05bc12d817490070b8413e480189f613cc5bd47fd89f60b1a3fbc2970fe33e3c36a475b8eb6125a3f2c3e71f491ef633b8673004229242618a0a8f5f411c14c479d9f4e0b2a2c5c5870b1626da025c71d0f4a012a38fd049052d1c46823827c8e0318c428d46e781ae3e6a13dc2a104f51aa63a586a8850f123c245828705691b86388870081af035c37084c10fe61b9c37080d781ae128424f8fde8dc32b1c139847d091e0cf4138825f02d6035c24f86790cea19cc136826703ea1c7c3d48783131e26344c489750dc2182c25e879d174d1c7e133825f03ea2b1c139847d091e0cf4138816b00d21c02370c6e116011b9e138825f158e05ac139872709821b9a365c5e70b89131633c86cb0e3e13242628a048e3f19e433b8a43098e281a370cac70f06035c24f90450cee19cc25f8b69172a2de429f860905961cbc3d3871f0dc20a6c7cc83b1037a17723d5c12702351e760e4879c8f53103416d479d92d219dc339898f0b76262a3cbc4fb05951cfe33a867308161892395c7790f2d09363bc87aa81af035c12f827102e612f437387f30e56035c25e87f30dce2b1c0b4824c8e57204c393c6770e4d093612f827102e611f4247833d0cf219dc580872b0ec2093436585470e7d1b2e33c86770d95035e563848b08fa09c4136825f077e07240b9827301ae2cda395c33115f51c9e393872b11fa130c479479b927a130c4894783865a0cc45af478185c23eea3bec1690eb91dee08286d3892e412c36943f187e2419c57343f187e20fbc57247758cf219d40108a650c1627ba3b2c4f30df91d7e2b384f90c623f4c30c8ff10ebd1d8633c86730d151d767ec811c8ea31e543bb4749a09a0a0239fc4c91485186e30d8f8d0f511ce627c8f928e4f19e433b87268e6b29244c5854714851b26391829a849b19dc3398021049a1b242638a1c8e57131426389808e4f266c47d84c912fd1c4634d86790ce627942a389e68e0b1d747ca47018cf219cc4ba897b0a8a25e237ec761092d1b9e247848b05791b367e7811a8cfb2cdc138825f04da099c57b867d1ffd1b2e49289270986243a364c6770ce609344a140d78cee19cc06b42bb8cf219dc4c58989098625f206bc2bb01ae16ec2dc896c81af19cc33b82bb01ae16f44cc46c78f4e1dd2362cfe102391b063b284968d771d7424b46b98c2a184412346b785ba3ee235ac32916d91ace1708ae08d6325242a289468d5f0a8413e469b8a961524010468f892e3e4414b468d89de19e433a8a210a8a256428a8a248d1725f4505854714091a2650089550a2a27fa343c89f0fd5024607781d501211a163388187098e155a02cc19100b119fe27d854f058e1ccc3bd45f388b6199a1b4c461077d0aee4b78fb11329065e1b4819700b50ae615c8489057517b61af8433092516962d2843b0c9517ae33a81e30b3e17f22eac20d0c7d16ce10586b488d3129c23482410cce199429ec57f097a4002239c4b105190fae1eb845f06b2124a1e2c47507d603821cac531138d0d361e3808c819303cc00a842d01910d0e2be83a507090c9e0ec83d3064311d4190808c85df1b9c08d42ed8e4e09fa139c16915f1091e138825f091e11f419e8171048d094617e802a84931acc387872a848f19d43398a4b004215244d142458eae1ac2047c0f1011d08962bc84a9040f12f4252413d885e0c9c09e8640835712d423940df81e2)))) (q (q (ReplayFast.packedGroup 6 0x19dc33a848f090a11f430187bd004229a427a81490c16182430286330c6a18c405680c703ee0c4c5168413048e3ee42158b7c848f19e4247848500f20c4c3ad8f9d08fa28b4209802101ae19dc339838906fa2a8c2ec8a2b0b720a045ac41f7851e0eb47dc8b7c818f008403c86790cee123c242847d14c627dc5188419016202cc18c809711062394008823108aa031c0e9cad50d7d02b60a487bd0042182c30186790cee02b453989f6815b05243de80210c12180c242847d04ce097c0568097083207dc3ba40ad853a1ef416e814914d20a3427a8021015a11440e98021130a2d320e9ca6909820a7416e828d06fd02b6534829d05ba0524146824707e20f3c1a586330cd21d340568ff703a50fc653b82e114f1091e3598ae483a7180c14e87bd14d200840a486090c6618d40e986310982091c1bfc2e11295091e242847d0826008406b86790cee19d43398b4d16ae0b9c2be85a9018e2a8c2ec88770b7225720e9c2dd0cf221ec14680c705d60b9c5a640ad94d2052431983cf0cd20d2c385820b0eaa0b7431887bd00421824301829d0cf2121423e81d3048e104c3ba828d015a257446e865501b9091e0a487bd0042182433c8247015a02c446e823101b9091e16e8a69029218c43de80210c12182c301829d0cf219dc33a8775051a25742dc89ed06fe2a8c2d489eb04f22d5a0e9c7a30c0601e406b848508fa16d42f781d903a6091c2f08412848f19e441080651365052653484f50f7a008430186790cee19d4334848508fa29b41e78a8f0826299412386b9088e0fc43ad89f9012e1dc428d851d069610840a48885015a19ec473414981de082400c81488cf703b4118867a95ab082c06e4a8f8cea19dc33c87bd14da0a7453484f50982035c5478ad5094a158c2be875b0ee2146c16e828d12ba179c5be82e116ad2b5625180d7094a180c03c8504951f19d433c8603053a035c33b86730b02176453989f90d722994551828f02cd29ce133825f03e929a603c8b2c8f7b2a3c14e8a690aaa01e427e848f08fa1ad419a89850f7929a62618a8f0cee19d43398a7300f215545348ad50ca62e6256ac60300f2035c2f0c5810bc129a630180790cee19d4242847d170a104c1f78a68959b1d4c3ad4ab7820e056a547c4c1129601e45bd829d156e2a3c03c8b7b09ea130c14e86fd0ed20a3c1c4859515970eb45be4a8f8ae6159c5474ab78c622df455ac3ad051d2ace0e186c4954f049408c47358aca125a373caa70dce1cd2553c27104da099c12f8ffe9547121423e837b08252a7e5928a9b80c62c323b7cfe30edd2a4e25784a4951f2dd40d58b7c8d1f0a8434745c18bce170239fc5830e7d2a2e27c849695072bd413e4a7f8e460a5a03cd04100f129ee36d81008d9715943654a6f82d20462535c56b0eb5268625984a493371ec43a64825a09a09fa39ac06316491a6e34d86790cee19cc39a481f8b861cac37e47839672194c59b47618a7e125a394c71902011c9e35d876309a109ce3c182728d630ca427d86ad9fca0b1a03cc6ad1f5e01e4253827104da099c12f8b19158e2bdc139c2730e511ab640f8b1e8c271a6439245478cf219cc3584079903e2c7c247848b08fa207c19a8079057a1d8215dc05103b20f4c356832f011d01e640f848f08fa0cd414e8b19065201e415d8b2880f32ca4247847d103e0cd44128b1906520a7427d86130e4e1ef42a380791672261630286091f49258e16e85ac80f319dc33c8a430962035c33a848b08fa13fc299853500f2129418785830afe403c1df89ad1476163c2dc8b9e8d371a6c33c86770ce6266c2a289a092972de45af82a11699184e245848f056a11f440f8335130918365b98b5b05422e52123c60d0c26091a358c9630d62252a4b1c69b0cf219cc4af854712c5299e15087e693c7140418182d6903f278c1b7848b091e207c15a898582ce1d82393c7270d3613123b0c6790ce61d8434d897f0a8a26124f1c81f01ae19e433b848f0916129c4f1481f8962207a388c2a10e21297e82382968e231c4414b4a5d8a020b5a52bc0d1043201ca528c21d02bd293e2aa89a90a3d26d62c189b49493179c26644e9853a13a2523c3b3053529061d98964946f0ca41634a35806e0142519c4e30b5d28be0e1811a94530ec4513c3890705287e1d88a1d881e262250ac05b005926de17089b69427085c0c58274941f179c2684a0b8716166a503c5e70b2d280e7c584970e621c8c3bc49fd86560b1a4fdc2a317a927d61d9829893cf0f9c4c489e5876225924ecc389070927563168627047a17ca10ac62f0c4a085432741df83be17f23bcc32b0ef20a5a4e2c2e1137b3e2c24b87310d0626de16483e7136d26ee1d19014936f0e141c48280936b103c1c249b1873e0e124d7c583070926a63b8875a934b160c7f9499f87460e0a4cac3a10705262e16583e7070d26262c183869303125c19586c892fb0ca42d648819f161cc4440497b8e460a624bcc555099d0aa615488f0819b02dc07b80cd092525d62fe82ae92df01840318d7e92db1a8438d462b83b21c32314c62b094618a24b4c1230201259e26c896586520a6a14ac329052925661f382ca92af0a741c4901492ab136414c494f87120a424a4c2e10b59200e8268802928f06a4082494389561292493cf9f058d247e0918fcc92270a8414c490b854e) (q (ReplayFast.packedGroup 6 0x18be2bf84ff0c5d227616c835705b5220e27f857b0c8618b243fc4330631219615581290f3e133c42ec7630da90d6e1ad855e908f12e41d182908cf710cc024835f0cf520a63d4840d0b13128c1c342158a060852249c3570b06124c2c189890b120e12410c27d058a0a5a400c39720291fce279875a8fbb0e641db83808f8f136c22c82d88f7b12f44a147a39f161d4481047838922121c189876e8eeb0514080476f81f603dc015476189f23f3239fcacf081a2ae2393c1230fcd1be657182a315091bde2fa85aa879f18c42b383ce83a7074c06246f5811a0cbc10046ef895217d427546ed827e0412373c2ab05422a420b0c155022905760ae826302c11b861988fc68d7f13ec51b4033806608b4070418d83ba063409d40e9846e03a41dc845d070d1ae621b841682a7054c0a681fc8d6b052c0a881fc8b4b086c2d246b38c86189a1cac39501fd1ab61ec85fa8d471a44006469b86ba116419e402d86060554016467f8cfe0cb41988ed08d1b10d4326467f99fa0ca467f467d88b6188c331467b88ae09d41eb83d5009117c622b85f08cf30b8c13e46778c62166a33ac99b0c7919ce1718927050119a67df86a28cab0aac13e46358086003218dc3650abd0c5e18d8483062d18ce151827c8c1b162c2684605881626222f8c3d708f917b619682ca8bc3063c10881fc8b6f14d429b821b087a192a2c7c2a1099e163614b858b8e461db229dc49f093214ec29a83610abd16261ea858788be09d22a8c40b05b1151e7c28f8f053216f408d451d8ba6077a28dc3d90bfd144e1dd8581070513be0f286ee828f1bb40a344db85f6297200cc21f0a62193200bc017002a00643ee4017908e005c3e344c9824e13443b7811a898b102c4d744c3861e0a32249c43308720e12247c02f0056064402d448b89fe4012010c0211425033601080cc890b0084456447d804217b21f5c02107d510ae010901e84eb008424941fd804209d20fdc1fb04ae07f2133c5bf0aa1008601082670a061cfc54f442385ba0a5618f82d684e7035c470409d813a2172138c6830f1d09b62cd89730f21099e37387830cf9097e2f8827e84a71154118902c835706ac35d41f790ca22fc04d89e082cf103c05b40a390522274051889a826b0fbc7dc4069824e0462010c16700d2008409a8b18804301a4010416784e209b4133825f15ed059619486ac826b09cc563402180422ca2085c56d092d035e4f9809b10fd01e627b85ac80d307dc03484db0fe501a60348b1f03ee01e425686f8815b1b4c081407980f212dc09a407980f204d425c80ad04a62e32056c0ad021607dc09a806909723ecc08f807902ca2d540b380d6850b0b8c2d640d7893a01e406b86770ce61c9c2f38b990bb20ec424b8723052a2db20b3c2a116d905960b280ad8216123c0348485026a400c25c8fb300f22e5c5ab82e1149e059c056410b83ee04d4085849b166201e42b38569050a15545cd904517090a1633c86770cea0a144dc858914d904d60fb827104da04d2142c6790cee162a0fbc06903ee3ebc58f41f78846099c138807902b601a4247847d066a29a433c8675090a0a144b08a450aaa145c0fb8a24850b108c133827100f2056c034848f08fa0cd45348485085614643468313050a12ac2628b288857108c133827100f2056c034848f08fa0cd45348679090a257c2aa85130d1a07de0fb83128673204c2b68338884701a425c84ad084610aa223c68304fd10ae03c8b8d16f6123c245847d066a0ad435a84c48847108c0348b1e884712b425c842304a72d4c170848f00d2121480184ef095a12dc5c88079100219e433b867508fa0cd41298a25058e288c51087330b0e1d82211c42305c212e458844238aaa123c0348485200612b425c86790cee122c518891d09920ad44ff4421819600ba1f8c2e104fa1a0c27b8496879f26a4290437f898e0402034ca9b00d22c921b7c3e70c310d2e7e78f98854b048c1774287881a0b620b8c609116501a624d873f04e2099c12f836f0f5207e403481710dc1091e17e82d6845f0e941c141659f5e0b04010848f08fa0cd42aa84c100f23df42c286790cee19d41388267148a290c2c685870b1e28e47c589ad050e1d442629021021605940ad84bb0a8e0a2428c8a2083ef12ac59441ab8ec625e20a4c32b0d59031e16e86ac8043123c23e8335163e29a401084c10cf2122c15e8b190aaa0ca450240ad8cf219d44ff851514010086138825f0042123c23e833502da1a6a010c0ad0ce600842bf80d7029102b60568246804302b414e84c1004218345d3828f0bce0eb45d14021804215ec2c181f70bce1bda010c675018e0f9c339862903d2130c01086770c4a13c40fb85e70b7616dc0d58b6f0b56069436086f503462cfa0d5c4c3004207dc2dc85e7091e11f419a84c10cf2122c0b38b1f16620ca40d583bf147507de247847d066a130c01080c7088e0f3c05686790cea19a453e8b7f16e23f241528fd7148a0b74211867f0eaa08bc3e18658818f130c01080c70b6e07dc59b424796e60a9c55541f7818e158c06b8673029319dc2ec80870bb5031e53484f3053a031c16e828d163e0b8458840c79f7202b45c0829d00f2123c24280c706260a3c565838901ae19dc33985e716fe15fc2ec83b107462dd47e88378818f0a74260828d129502b614e80790cf2) (ReplayFast.packedGroup 6 0x68a20ecccd07b2334a20dc4fd19f107fe288850d020a07fc3b486d887b313dc1708748879f0494150825e878f0a8c091825e86df018c66e4301860209d21a7ccf919ee33c467a83850c620dba19cccf909ea33d2199c40b028e058c180821485770b7416c427388460a020c6c0f10319095627987a284a719c415d405d81e60172122c4f3149d08c60768252835713cc0d5422389ee25220ffc569141507de2b28a0683bf159447d413d841a04f20e8c57d1329060e17d87c6830319b40c141718a0222ca09cc4b5156904de09c8269026d05861598800828f140c2a840eb885e1752013c4b3004d0326259816081870f8427740ab87b21472054c4b10985029611c867c803310f400c40a389720a32050c54709a102761f383b1070d026e155827e81330cc40b486c4812315b40b84053883a11dc20d404d8ea21b8a018c18b02d5009e0aa8110802b116c33240138c9e122c325400780a6001c055800700a60284029800701ea03dc053882c800f03dc003885b00a603d4052400780a6026404d8013002a001c07a8223114209bc12e816c802b03ec07a80530132026c3e9802701ee19c4336827311c214a429588bf0062005453a401381f603d4029809901361f4c013847f01ee09740c08189014609cc291852b00261994333857f0c59004e07d80f500a6026404d87d3031209cc01380f70302028c29688bf0a56201c12281ff0a0e02442ea87b701520322003c0f500a6026404d81ff100a03ac07b8265090e001c2368471078e0f341e983d111aa233411888b90b96249c026870f11be180c304859d0c95001e07a80530132026c40280270a0e03dc00981cd03b20744454823111461734026809d048a201c31486090baa1edc3d687bb0186113446a85d3000e077c13940c381f603d4029809901361f4c075875506aa196413985b5000d0276013848d04ca121c2f5859f0c5e192a009c0fb01ea014c04c809b0fa607fc40280270a0e123407580f70922408c12a88331172051c009809d0e1a201c216842903ee2334294828304e60afc260805c813b03d40298099013611fc2488333067a2312009c0eb013207fc81181470e1e1ee4384839101f603d4029809b0fa6009c283847f01ee0974061804f08d6004c00a80a303ee14c4122863f0c0602720a3c0fb01ea014c04c809b0fa607fc013850701ee0d3c1aa81f704e614b40518013028d030e384870d0722030c0274327885e190204cc05301ea0264457405d83120d5402e42bb86aa11d4413427381ea03dc43d809b11b9001e07a80f700a611fc12e8663009a123413585ff100a03ec26f84dd057609cc00080070fd90aee07a80f71082026c44a42739552194c552423180a608c44f8424580a603d407b8272846303d407b887c80e303dc07c838900e1081630e8942840313e419c41d58b020eec1c3418d87a618aa0b8c6530b8d058e280830305b104b61d080d98afa0e1206bc5711f1503560928a66818313d41e7409f87662aca04ec66501230244308860b11c502460b888ae80a703d407b80b915b1009e07a80f701722b6402980ab004d014e01380f501ee014c050882c80a7029c013c09f092209bc02980f9013e205401389f107a6076404880f710b603ec3f480f5115e03ac132848704de06241aa809d01ae193432780d501b2081410480c1134e254c2378001156e243206ac0f9102a03ec3f480f5115e03dc11880d5045a08a402682bb12ee27044588001031a243206cc1890de902760c483d303b2083404e80d90de902762178355064d009e048809f01f2205407b885b01f61fa407a88af013a123413580eb04ca121c32b802703aa07340e8890d1382269c30a85cd13de01341aa8455025a193c2fe84ef01ae16d44ee842f07a2094a096c0f9102a03dc42d80f5115e03ac2c285a30b3e27a406b8429079a19d2048c09f092209bc33880538aba27ba013c09f12ba195c4a580f9102a03dc42d80fb0fd203d4457809d091a09ac0758265090e09bc12a90230402091401388330f621ba44ee8955121a000404889e90c7a193c30080d70982137421785d5025a27bc07e83550a2a014c4a9801102c5255604f895d0cae252c04e895492bb03d445780f7046208a402685cd1381195e07b809f10b603d44578265090e081410689a70cae035a4aac0f9102a03dc42d80fb0fd203d4457848d01d6095481180270f6220cc4ee84ef0c7a27a41e6808c9067009c1e888328c7b16142ce80d7085e18f24a5c0fb0fd206140c4890d0c2a27ba493c48d01ea07540e888951146168c27748df891a09ac07a87c50f7219642da85fd0b0a167446f45cb88fe09742e586668caf167c32741df81ea03dc04d85cd009a03ec3e9835503fe123407585eb03be201c47086290b0a2e9431e87b70cae1d522e6c47f04ba173433348df8c7a2382419c003011d027e04f8832916311fc12e861f044a199a419c0f501ee02960528832813b180c23f825d0cca027243ec87d0136237a403c09b085e2382402c0f501ee03e4403809b10091856248826f09be158204ec0f501ee013424382650c061934304809d01ea22bc07b809910b5182607a80f70c2a182c139409d81ea03dc304809d116124762b8856b1c6110de1508954815f02bc068c43701a123961ef83ae91670bec16c450f8a1e166a456c5791525))) (q (q (ReplayFast.packedGroup 6 0x230679584a71e5122fe79984a71e6922e670384ad1e6522ce27b8fa2916315dc2b58e07096e3cda457cd55095a37121bfc2eb028a0dfa188c4f91ed10c2618483108c7b13cc31e482d905a12bc2538eba915322a425784a71e7922a679d84a91e81228e20881629143096c0ad489588220b620f6c1ed1d4122062f286510bb1216e42d84b5096237223cec32b0f3a1d5a31ec5550c79198e3318dfa90fb0ec43ab487b90f612e42588e1690f73c2c2598df890b736642578d96908321047aa84ab1e19210625484b51e1120ce41984b3096e3d62419ce17095e3862403c807096612bc2538e28902b20cc2568814906720cc6a747e98fd212b425b8f54906712a46a94815896e370a403c815100d20b675c84a91d7d205625684b71ee1201e71684a91c4d200e40384b31005201e7a984ad1c2d201675384a71d49200e2538e149003200425384a91eb120067a984af1ea91fb634f86da8fd338642548e148fcb12dc25a8d468fa71f4c25784b11c011f4e6ff84b51c591f1e3e38e2309663d9a3e3c4b7095e38823dcc7b91c4612e478a47b9896e12d46fd47b78f6e388c2568f648f6f12dc2548e1e8f4732a425b8c648f131e2425784b11e291e2678984b51ecd1c3e2058dd08e13354c25c8d988dd71c243ad412b82561bac3c4470d85d61aba087c13b021d1c267ce86ae8e0f15ac2ba8f6c8deb15ac72346e988220b6a33ac2a30ce91b8e6bd84f51ae90a5616e8295052d1b5e0d281028d8b070c177467d89e639fa0ffc577071606a40ff467594be18ca331c4b11c41137e09484de8caf0a8c14b464f855604a43f3437f892e3e2c3ad86830ece3f041bf827c8c8f15a42bb8d068c8313cc758463f85461c7a31ec54f009a2a9a317c12502522fd21bfc37f0a3d18a614e828a8a2f0a847e08f9d0e9e04043578517099d17361c4825e86230c4413a4521824a048c5dd446f819601ba20ec4830872123a017c029118200ba20dc21702b508660dd821900dd0dbe27d8966869f106c67742798252097a0bfc219042e18a41318219042e016c0144121820a1444319407180e206941b7841d0712048413c8ccb19be344c0bf846f1a3109e6090834f094e171c13c438f83c201ba13cc49d07120e141f38383076210dc24b8d230e460a6413c8fb8869f0d3c67784f719e90d3e1c4849d070a0f9c1c183b1092e1c8c14c82791f7233ba19cc02906c60c4a14fc6310c3107ae27d83291f49075e27e843682ff12741c2814387ce1e020a0c1050a421d9c36b412199da12741c4838307620e142058cc7034a048425389e3063e336c14d871d1f1e3f0435d8103024a13e46994121893a0e241c2840b034a09dc25d812119ca34d469e84f50eb63f040818123177d048624e8389070a102c1c6838f0672069424e8383070a0f9c206840b098205041d8836d0eb61bf424b8fc1049a1c8c082810305360a640bf812302420a7c5de8143158a2b041a78cbb19f207ac318870d08a2185a0a0c3b115762afc6718cb919ce13d4318875b0dfa125c7e08753049a1c8c08281030b2e186414c81430282075c0f582a30e0d11be2538d17024a040c7e084fb0eb511560818fc109f21d6a1b7c5cd06dd07fe22a81ff08dd18ae189848e8c5300bc1b180288c3b08cc0fe430185ee0c0230ac4f70546200a308c4f305c225f22c3c2db113a161a305c49d0709182624e83828bd713cc24b45d5873e033c03a45d381f203dc03645cb886a191a2cfc3bb0bbd14760ab814f03f90cce27d849680e3107403883330712147427d874b0b9514761c4859f092e1c8c24e8383076225942e9829886670e2428e838b19e101c62e6833300e213e467c4071871212741c183b1071201c424b8723093a126c1c283f9080210341db827505ee0b5c18f85d5053633022eac05f07620c7c14d8cfc8b9b33c41c58cf68b97330c2d1c05f19fd107620e85c706de107467684970e463e2c398849d19de0ca44b283b1131513be4b284dd87621f941c3441d86de331c20e833309e613e468f85cd1a710cce24e849b0666102c16d889d08ca0cf220ec4970d0609fc26e841d1a360a8c5df44dd8b9a33b220ec4970d0609fc20e8d1905462ef220ec4970d0609fc22a81a90b4633f21ecc2a304fd0dbe1b784ef083a172c6978d2109f60f6426e45cb8b8e1b047e585d5094e172c68b812519fa040c0d48d1a8b97129c24b86830b9609fa2eac5d5092e1c8c68c8d25065222044b245d5892e1a0c13f83d91a26174e1518bb68b8f13ec677441d9996333427d84970e460ca420e8297094e0a84668450d8db6040a277c4ef0a1a171c27985cd1a59171e24b868304fe0a8c5dc450d8b8e13cc28685cd894e278c18f871f0b970a8467945c7892e1a0c031827f0b470a8c5da4431886210e416c451d8a3a34ba2cfc38900ea032c660859d80be33f22a8c27f1f3e0b2a26ecd2d0d82129c7e584dc8a8f070c365436f86de3382295cd31094e34da277c4ef1a2914a620583848a471c7414c451d80c21d2c662451984fe411c4fa45158546415a0a3c40b028e124c16d450f8d0613f424b450d80c63412277c06319f9137e081859109a113766958d010987049423ac1a9020511c60d4826d88aa09b4237c2810e361c5c7e587690a1e0412136c5110a1a09b222ac6fd0d821d243b48fcb0b361464082442d837a) (ReplayFast.packedGroup 6 0xdec0dd8089006207e40098313005207240b5833709ce005e00b805f0df22b7a2b0c2cd000e09ac07a80f704ba03e425e81c9020f041c044400784ca097400381f301ea03dc05b455d859a03dc07c83a300dd14c61d185128a5f0bec239452d86620a5a293c03d0f0a0462273c4bd0afe1244137848b0ab90fd6582848d04d609bc07c8601171e2a8409d82a7024e202448b83d303b20fd42f74173892209bc2af826b027609740b9818d157a2a04568868b024e24542a2891a88930cf416b43558392022219dc4ff11590cd62bb8335152e0cd42b58aa10ae20e942898b34866b15ac2b8833506762e741d285710aea2e944da805f15d90cee2b58575066a0eec28983a51742287402f8ae8866b15dc07a80f915fe2b3c0b48335011206f45678b6315fe11fc07d849104de097407c8173067a0cc43f0881100061d7219ac577159e0ec40d08b6301322bfa00bc18d01f603dc5568ad3002e1a22086c10d0dce2d22166c06316450afe1958abc82db179c264410d8dce2d441538a8c806300c423f826b01f60994248826f04ba0cd40b682bf02aa2c7457b8ac3156204340b487e100862a2215fc26f01f603dc132815f00560b74137825d02da11fc248833504d603ec13280f9163a2bdc58a8ac309f604340b4814910221f840018a8883f313fc4d04031806209bc132876f02b10436194832d1591041e1bd806e806300c4137826502b2056c1878b3b04d603dc13280f900c62d3c2e9806f074a06ea066c1a500bb0e243554031820e0334243849104ee0c5413280f501ee097402e810d00620b3400380b703e500c613b848d09220afc12e8031031a2af456881271501063607d80f50d0d043608386e680bb099413780cd02be14bc13581070276121c2488277062a14c4296810d091a180415f850704ba00c437380fb01ea03dc07c89151012223c41d8919122e1f54479867103120764217820d06aa08b40c6805d0892114c3cd82cd121d041e066827704ca09bc0af85270a5e14b40868159020e1234135849103f212f415b897483f3123413589a109ce17f42c087d0821b09bc1328159020e06e40894107820e174a066c33b02aa09dc3c181f90fbe03dc07c85d300de0334086837b059a0df4252825d006209ac07a825d01f202240e484bd0bae15823efc2770fa3123407b848701f2174c03781b9075d1586373826f0922158413b848d056e23d43e8868b15a20cc45b346e78dce2a641518b6683f3123423f80f504ca124412e82cf0a0607e23e8c49104ee123415b86e70aaa1a2c4bf854b14311a1e44f86870fbe00e43e8468781f603d434348f5892211fc19e8277091a0adc5698a9d16d60a8c198868a86770cec16e826504de056c1818a2c819b123423f80f504ca124412e8007019a07ca0fcc007019a07e219dc487092209dc160831506260554135826f15e204cc23f849105820cec137825d02da09ac1328a8915ee2b0c1968169024623d2516c13f152a2bcc57e872705462d72515c095075201ba37dc3a7075609d2138c09b04e2077a324c1e5031e04ea2a1c2a120ad127e1718fa081b3192434680d90c99042608381090b610ab614982ac884b126424f8532879712e4088439d831e29421b8c0631611080e1dd8a1c839f2c2402f8ad681b30e7406c41ad824a0a84388858f052e1c7c38e87251f1e10947e0874f1fc6040c268811b0232080c0e783cb0b2206640d686fb05e20e4c2a183710d7518760ed861c81171a5c341800f04fe022c1c480728d8b0ecc3624a2582463fa21eac43107a9288e21982cd08311f163298d5485870b0c3e245378afa0e0c25a8a00887715ec2d885a907c2078c2ff435d80560d74247421f8a6e14cc10f843b0c950f561ea8586940328041474a2185c63ee2509c0cb0055282e1b28532940f227481e82da940b07d411b80b68be317c417c83eb05b5280614885f1070927fe0318e3a93f338ec4fbc0631c6527ce17e828c93e305a471a49ef828a04124d5c1b9135527b6065802e854b0a8c152441786b2105a129c0f304a50176338805c846319ac118494389f63a9a3f2c2c112851c263f28708828f140c0a3467b8cf61e2a2e0c5650b8104f6336813c8a9f12a42a749a78952269a383c5770e0d060e2808182936f13dc4db49eb819602d20f0c1e1037527a60c7821f02bd278610881f28c4b190c3124635855604a431a49dd824a1ca24e0c1a5011601ca37bc4ad094e38ba2a7c5790ded13a62a784e89373190c80944e99f1e3e1414b84e90231225628188948dd3140c37449b3897a402a4d7c2a1024a0bba4d6cc6d1bbe032473844eb89d606542ae49a98a0208924d3c5790bea16a214fc4f5053d265627a8e9a931714042ae49899d4213f474a498589f23a824bbcf99197514ee25086431106189c29d825b0be513a608f84e892e70904333409189f202422a7c5530a9d237632188dd1105258632185b092bf070c7cc495d89f230224aac4f91d6d254e75184fd1d6d252e27c8eac929313ec27c8f5c928713ec27c8db4924f15c42bb8e6c82f705ec2f7472b8dca046a048c6fd0e56024220bc48308f60d7c20b82d491f715e447d490d8a06402a47dc5f50b5d238e2fa85d887e70fcc16448e19d6e15d473d48df9d0615b474248dd8c4a235611c8666919b16c42d4851b83c6146a462c56d1b19)) (q (ReplayFast.packedGroup 6 0x142c175814509ea1d6c24b8fbf1f3a1dc4391801d04fa147c14d8041053a154c18f836a8a4700341d281d7001a0234254849d070a26d41f387810a1715d42b883bb1ee9075e006808d095212bc25a858500be075c78c8dc106860e941ea89b503b20f9c4008f73195a15d427e8a2083af003404684b7095e161402f83a50a161f4c6a88e0b07aa26d40eb88328a1712bc02f8d75001a12d4257808d07620e944da83d50a163c7c7858f010aea13f460e8497054e25ea285c00d095e02341d289b507aa12741c283e70a163d14795857509fa07645108c928a1700344da808d07aa0ec425782a105321c7434881d703b2327461986351a49075e150808d07620a6438e8f9d0d5e0b8c0eb84af03b232ca0ebc57503ad0f5624e849b081a0f541c2400d801a12bc08cc0631d61035615087af0e19003602f80631ae2018c046800d03b231e202ac2ab0252145c291400d823212a425b84b500c600440068dfb028a342c60c8efd057204dc0218129054e1f54477819100a9003617580d517ce0aac00640d585d605143278c2501aa2fd2203c0631d150466031811883b3032c03f85a6811b018c117808d023312a4757408d8dce142c031822f0e7e12dc2c2808d0f720764174800d84fa1c4c7c2869317ce333c7038ddd0e22049c08c803700190ba624d82dd05d60b5c3938c64811b1b9c285840700c608bc39f84b5011a30643cf86db1f821a7c3b58f170822225416e8d0b10be321c0658a2b016e039416841d985421bea046c063045e1b9c39f84070a1612a425b84b5057204dc0468c2517ea0a8409287150fce13d416e8895188102362c2812905561e7c32782ed12221b5436d82e907821a4c0458393001e16843a089170d7a0764046472781960d72285c40700be018c117873f095212dc25a8d931b6e353402f806317a6358415587150e4e142c432440780be018c1178d7100c608bc25b84071bd11dae2ba87f2880f04fc031822f0e7e05143738063045e31e4065842114560b4420380e5016d1cfe2578eb08dcf08bc25780631d6208bc25a806309e61b9c7454715824a277438a81008dcf08bc25484b700c6017c37382dd05c20bac6d68f4d1c2632642108c2f027e397c3cf89dd0e2b3f040d0875a8dcf08bc03186e71d2d1bee2548f330df30aac61245a780de169c03646e7845e12a403186e705460a8461d46e7845e1b9c378c0631d451b9e13e86df8e2a1cc435f4601889a18021e8c36700b507160e5811703890c860788429064104ae1a88005098e04aa047c22908a60382001c003039a0f4404746dd99ce0cac732460b87360a441cd860a8d6b1254475422f8afa08ba193c20d064d1386077842f133603aa0cac19509c20c6a345c2b320291a262fc81e8878b114c1e2468787ca079c2fe46018b7e19622d8c6710f29074e22781d28187379474d814518e9011e1af84e3018617fc2bc80470b6104ee30081370276063c276467b82d233e2339c20f046a063209ac5730269191e03180611b0109362aa84f312f2147c3b3876a82e3136c2588171049a14ba30ecd070c8e15d469781471a7917c62b784d913e90cd61d083348bdf0cc42f4c1690a4d17861ac81e88baf04945f882a117e5174e04a81e88b67018c74145878dba04122b0ce7f03523afa21cc43900e915760318de8871f0e3c0dd45519bd214de0318de08a3b3ac40318e7e89cf0e8c003444585460cac2a8438d871a1114478449387120ec42a14213816e084c0fa434b89f20d2a248cc4517d206a4608448d8b06122a243c81b129213dc75644858446388223fcd7108fb018c6b4444986561d5c7d283b107ce0e02003c007070510ae7f0811887eb083c0c64007800e28021f5c0070df50f5600383d4869b001c5034337800e161a19ac0070a6d0c26003861c8603001c2f842ef800e0c220a3c007028d0b460038300859f001c28e42cd800e1ad20a9c00702a50afe003867a84eb001c249426f800e1782010c007004109ae003848484cb001c23e425d800e0faa126c007085507f6003903c83d3001c13a418d800e07f202cc49909ea18c42b386fd0ed209342ca88810c2d0096012805882e71254339416b8fda217a086c4f5092d041e258828e81f713cc4a140f9895e26e207bcfe70e5903d636f811a8063048c081401391fe24a401c8898800f2c2c58a82cd01ea03dc07c80070026041a00bc37b0111004e0098491091a157416682b5021a005c23f833700be09ac137813b04ba06f40e485b50a260e241d283f500622d445bb80db15a100c60188a8d152a2a0406dc32b0e3d00c607d80f501f200c40b5812709921f54404888f05de17a41a68035089e16cc06d416b857e2bf2018c0fb01f21fac40b8001121d005e137825d059a05ac0038013092212342ae82b508160434018840d06da11fc0b9818d1446005a0b9c05f0e7d00c623f825d05a219940b94017892211fc2244013800e0b3407a80f701f2041c00982cd0aba001c19a826b04ba06f40e48513097a1604248848d056e09ac07d80f704ca121c137825d074a174c32581a5037612b42528031081a0b3c280898b05a205ac015815f002d00c6278848708fe03d407b8419016a07a40d186f10df9004e16684910aba123415b800708fe09ac07d80f501ee0994243826f04ba03e42c1840b081e158403783a50ba6) (ReplayFast.packedGroup 6 0x3c341898f1107761aec7c586311e1e1e4c7f885d50c31035e02a84b906f60ec420783fb080601640068439076e0eec0d281e9023215c406b875b092e1d9c3a9872305320a7414582dd060e0b7c70c82891c390b7e3ad8fc10ef6040c0a284c7193e1c046514119897200347b08e1b0aea1dec09f814503ae3282046c05900aa3a9a02cc49d081a0f541c3405580b2023416f8119001a110c258849d1fe60e8c1f3838307621e7469a856b00a9110e16084b107ef12747f9840f090d046616f84b100b2046216fc0631d1613ec16f42e5892e1c8c24e84ee85bf0034189808d092e1c8c4f284970e6612741c383e71f01050e08181251c690236743805900c612c475884b1097212ac006849d1e823cec705856b03523fcc2078f4509fa1d6c7e08103025230a202cc2df011a01640a186db0e663f0427b82e5001a018c5358f3685cb13dc006849d1fe60e8c1f3840307f60e0c16483b705ba0b9c0f4828b06ce29ac5098c9485bf023402c81431f8213dc006806305be0b945358d2e85cb1d6c2ba8571093a3fcc1d1840f0a2634fa16fc05902861b6c39986d51f1e13dc24e832b05960f9c224805902861b6c39984f706560b1c16f82e505961b547c78fc1001a018c02f875b0eae0a5c2ba856b08860f0c1fb8b89170e1d1a046c05902863f0427b808c889321f41c3408d801a02343ad83138ae215ac31482031e410236006806314d63c5202cc06306263a2c22484ad062613dc006849d00b202341dd8513143a0e1c1c483e70c523f5468785951a2118a62ba856b1e45023627b8313089212b402c800d093a02347908571092e343c3918fd5013a1d5a046c4f7062611242568059093a15ac3ad84970d761d4c3918793011a0e242ca8629076228741c383e71faa3442314c757053218a41538c210c6b1b2c0cc81de8c5312b4686459589ee15ac7c58ff1092e1c8c3ad8753093a18c42cd819b053e0f9c4f28386811b13dc1898449095a15ac24b872300b212744f2838280b3003424e8eff1e0615ac3ad86bb1f161d4c3c98ff100b23c142ca8389070a26d41c183e71e0e0ec404645d5833e1b2a2cac5e70ad6077c2ca81990c621b2c50f8f0680b312741dd8513143a0e1c1c48f0707ce0162224c313001a12740318dfb1bee38042b584f70eb6125c7c587530e463fc422483890baa0e1c1d88757199117562b580631bf60f9c2078e030c620a7c285c19b0b35112627b84970e461124664431389ee003424e84ab09720c4c2858ff3074610e42078513034a38247068e11123a383c2e2c631159a07da285c4b90ab90c4e25c84ab09ee018c18987b91c3e333c2b5832b092e1c8c14b82a717cd0c4e25c84ab09ee003424e8ff3074610e41f3840f0706144c0d283b1123a142c7ea831319a9142e3ce8cd0862713dc7ea875b19ae33643a982898c6207da0a1c00d00c6050c0d2819d03520c4c255800d00c610e47b2850b00ea0a2461f879f027e05142108ca88a17003403180cb195205141738244887312741d18383067301fc039431385823c541898c1f12d2394a189c507027e051464580cb0842175419c41438a0e0b040068105020604fc0a2814303b312ac07e81d901961084014802f06c6098c1348313037610e20ecc4ab18e5050e07e8507001a127403184bb03ae31e47f983a30286144c2b8856b1969050e07e8507097613dc0a1812907ce075c5d78fd51751050e1f380fd03ae329420183fb0285075e0658421005e0a241318269037601d20a1c49d07460e0c1d883b703d2050c648879d18a9050e183842081ab15ac369408d8d96067c14f4055892e3ee439182dd0c520a62020c3a3136900360eb804109ee035402a800d011a12d41dd81431e0a0d0c0ec857107ce142c6414143801a02341dd804101aa01540eb83b1096a0d0c0ec83e7081e050c2ba85711e49050e27b879d1f720b9c6284041811a003406a83d500aa01040eb83b1096e12d46fc834303b20eec2078c851df63c3c78881450ae213d43bd875b092e1aec0cc8fc10e461e4c2e28feb0201035602a804103ae003404683b1096a017c1dd83431b1e366c1f3857101aa36442058d9d09ea125c3918299054e2f3206acfd5197d015602081d7001a02341d8805f01aa0154170864f077636a41a185710285015631a800d011a0eec06a8041095212dc25a805f00aa35246d4808705722f3c09b8d5f02520aac0e1890280ab023400680d50082075c1d884b7093a017c15086fb05321c747ce827f071214a46ab805517b918d606a837f80be35ba06ac04103ae003404683b107aa18d41bf82a101aa0a6438e8f9d04fe0e244da86e70df715d427a84368dcf0764651437f8c6a023400683d50082075c25b86bd0ae238141a181d9081e323479884f506fd1af61dd8f2e8c6b01040eb800d011a0ec417085a10aea15c432783bb0c69193e15087af0d5d18d67a585a7874a26d22d0c4f7093a2712291c4971f3a147e39989b68083075c006808d095212d402f80411b2a0eec0ec834307aa3c6c64483e71e1215c47e2450b85ce3ee2020c1d7001a02341d884a9093a017c0208da306860e941dd83e71b8a15c43c08daf0a52371c27a84970e461e9c5ea436b94ae01ba020c1d7001a02341d884a9095e12d42c283d50a463ca43f48343076e0ee40ec840f07f607a464d83171eae))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac040895b01be203a176c2e3143a0e1c1c183e707123e8427e8ec48593127424d84990dee0bb44d08d391e8a0b247b942ed9c2238ac66c82c986561c42144c49d1379066e1f38fb8805f098c13481ba803b00bc0318ea300c6007474b8055033606ae194871083370154150819b001a018c16e82e3035606940d48ca90e9610841c48c3f027e04a417641ab80aa00340cd806305420b8c16e801f18f104660948118803f03f4210813f07ee0e242c3401d833603f402a800d00c6007417082e3117e007c2538f65194a06a41fb83890861007e0cd8055001a018c7b38ca70352007a00ec00d00c600740a0c56b1d65007603181ab0039017615181230d850076031801d1d61007e07e8c3d07ee39a41c483c6803b015400f861109ee066c07e8055001a018c02f8b6516c20a2479b801d01fa3094091805d07ed007e03183111cad00766478145020a050436d86390c6e1a7c3418733003e00747cb8773059203141a4838c8623184402a42df89ee0b84375419b805e0154006806303360b7c18883d5092a15ac7a887c71a5e0fc6170814887ab127424d84990576384c6908e5f13420cc40b482551e9d0c4624e849b0932018c79388b11c0e26841f88f3485d30ca4170871085770ca453f83328337018c3db88b90ad6066c7098e1f0652129c242419b893a126c24c89a1095a3d8c3088f4c81eb0bac15d402f81ea018c75783fd0622066c25684a700aa09dc006849b00c60ba461f8be7005e0c745d8889505d605140608c4085d30ff4188819b095a129c14f80f500aa09dc006849b00c60a8c1ea82e905ba0c7433a802f063e1edc374856b021a3892174c055053e0a8c1ea86db07fa12b4006849b00c6225416b8707063e125c33a84f505d214444a38f6c87fb0c440cd84ad094e0a7c02a8277001a126c0318f671c4215ac0178c3d063a0a8c44a83d515163da2188c3fd09360b6416d831f05ba0a7c02a806303af19d45ff419b894e0a7c02a800d0936018c44e84110e0e075c16b831f05ee1aec7c78657187a018c24d889d0822015414f81d705ae0c7c0068707094e0bdc35d8f8f0cae310461f829b07623e2c7f8875b0ea60f9c24e84990ebe18c40cd86170b2e19442dc85e50bb23ad217bc4f30621075e0068707095a129c03182dd05ee075c7b48e2519563db40a281a915060a8c62041d789f21d6c24b8fc107aa0a8c25684a7001a018c0eb8be7176227bc61e443198760f1c733402f81fa09dc06583f7071210c41d78489012a123c03682dd034a05fc14081bb0e3609a47e586ed005d0fde3a5838f819605fc1c742bb828a2a0a14fc0631d2d06ae2538eae81eb015403180f5053e06ac15d83f7184a04a422a42bb835603d402a800d00c615ac3838c3f112a0b7415d43f787ee225479c43f785ba2ffc15dc2ab02521b0a0d5c1ab0ab90a7e02a800d035603d403182a108721c1c15d83f7053d10e63748895063e0b7438843f781ae2ffa1eac49b06271c8c3418297084609f216fc2a10df10aee24d82958d761bac7c78294835703f402a800d00c606ac45881a10ad618741508e6b06621df20d5c49d093612644d082bb03561a0c320849685770b7416b831f0e4e0aec6968c3d1cd2329c02181270bd10aee175825518d605a4629429f89f23892144ce0703523cda0ecc2ab02871eac26486e50b22111a07ac19d0332066c0d28055001a018c07a84b303ae050c3898f850f5639ac0d48ddc8287126c0d581430575075e5f381a9187d050e13b84c105720aac04d838900ea01cc058807d137d03d613b84c10572069424d84bb01fa050c14482dd05b2225416b85cb0e4e03d40eb81d90556026c1c4859300ea02c44ef41d9984a30f43868bb083af1c4c7c281d903ae13d461e428983561c4c1448f8503b10a266128c3d0e2213d418f86e9188107663898f8f0d061eac72b8e69021a195c737831f0dd106ae35781aa82871d6c3608f8b1f3a3f8c7f8814305ba1bac0d5c6f904f9050e24d82d9112a0b5c1f387270356075c0a1861883af39bc3d58c40835709dc26084bb01fa3d9c3d1870d1e6d050e14f8593013630f207acf6705d61e8a02ac05500c603d425c8e8a81eb015403180f50f12198c2b581a91d1612ac2588f63187a04a479a81198206035c36940f580aa018c07a8dfb0f7212ac2b58e1f17ce381c6ee8127054e06aa07ac05500c63a2c2558055001a018c08c819903523d946978f37187e39ac31782a701ea2774021813f03ae32a208cc055001a018c08c813f028a075c63c4119895601540318eaf020a046438a8495011904660318055001a39ac2b5808d9f821fca02ac0550962023402c83f680ab016402a8e8881af04a415381030daa3e3c3b182970a82133a046c05900aa035c04684b1094e3c22046c05500b2035c420856b001a023408c8f09095a37e40d486d3020a04fc0a281d8823301642558ea481af016402a80d71df612c425c8059001a12747958f2d1c0a15ac0d48ff30746103c1c18f310b8a1af206bc05900aa003406b887b011a12c4786831303521d6c7e0814281af016402a800d093a035c7f98385070e3c34189838907620eec3ad86bb1e1e1d4c3c9863481af016402a800d093a0f9c20780d707060e241d18f0d06263c443ad8f8b0c621d4c7f8850b0c31035e20783e700b2015400683b101ae) (q (ReplayFast.packedGroup 6 0x3d40908ca1003e0b7402e8e628243007402a857101bf0a8c3d3838d0e3a1b6c24b8f9d0241036e00e809b07760edc038808100b201540068f2d01be308c35e80db1e6226d421b8389191a068c13882eb1e520a04256871b1c0a3f2c13c40db80b2308c7968277093a126c24c860301b60e241c282891c0a26842568f2b0b963ca415c85fb0c620aac2f38a1a85130a2446085e706650a2627a86d304f3040c0918e5481b7068c13886311e52166c256878f0f2238143418fcb020a0a0409f814505ba1084646409b80e2020400e805900aa003424e8a1d07060e240ec80db1e5a308c79881a30c62166c3b486d90e2e0a0404d82dd05d63ca464684ad08421bb470241a39e56230425982ab04f2381206dc00d003a01640388a1d03b212741c183890102015406d81a309f230e20d1c00d003a01640388a1d03b212741c1838901020154151827f071a1c4c37286f30f1e3e3c14c81a3058a0a247af8e650b320f1c2f28e1d069612b40de87ab1ead0a26006801d00b201c450e81d9093a0e0c1c4808109ea0a242cc859b0bca183c216834a858b3d8473184f5078e077e7ad84b31c35068e006801d00b201c450e81d9093a0e0c1c4808100aa068c7af8e6503be0f1c7ab84ad1c39068e27a81a3051320cc06b8800834716642cd85bd0c1e068a06dc4970dfa0e343b482a301b630d433b8c3883b315d42b58f5e81b70a841518c31094e30ca038c081003a015424e80db03b201c414483bb0a2628741c3838907ce0b141648575092e0b941c6832b05420a8c5dd84a717790b2600e8055001a0b241518445071a34f42b58496859300346268bc30ad60cac17242c580b213f4162871f05463022162c4fd06560b1436e8bc300ba0b22038c57103b2036c00e805900aa00341fe84370862125c172838d06560a8c5de84b300e110c627e894918123b1472184a7054605b475e43fd86520b9427e83fd0e3e0a5c1c4871d136a3e7413e82e319010ff615082a31806129c600428981b6007402a800d05120fdc1fe849705ca0e3419582a317810a2602a828905c6076406d801d001a28744da83b1071210dc65884a7196a32bc2b58430886f28740658167810a059a218c2a1086e0b1438f428983b2036c00e8055001a110c1fb843109fa0a22221ca1d136a0ec41c4864f05021c4c7c787570a5510c669f8f790656129c3888f7487fb13f476343f78aea15ac7bd41d981b6007402a800d0b420b8412f85750ae215ac7bd8a1d07621ad469d40db81b6003400e80df00aa076463a4333855604a4081885d09a1076617184fb0511067e24e86830a3d036e006801d01be015424e849b0932036c4d0819f0b42396a0cfc00d00aa007406f80db093a126c24c89a1033e12b42d08c291e760aac0b68f430776144c50e83891e8a143c13f416d838605b20cfc5a11e81037e2ba85710ad63d241018f4681b7020402a800d01b615ac0068055003a020406d81d9033e168406f425f89ee12741dd83330a25037e0408055001a097c0de8081003a015400681c301be040c36d86d90d061da41fe838907ed0ff62cc85e506963d0c61684a701363cfa1a5c49d0932167a0cfc1d9033e06f400e849d093237640e18e0f0776178c50e83870ca238441f384fd0c3507666f28055003a16840408055001a076412fce5b17e6129c72c83f7055604a42e641d981be050e38c810281bf04940918c27094e30a206dce0d185639741fb812307121aac12f82e1055622a2040c01d00aa003424e81a50332067404080df01b6050c0ec834b0352032c3a5806d0712397403f8a1d070e3d241f384fd1f423e8c16e88a9084204fc4ee434b819601b46ec8ccb00fe28741a58e1083b331840d48c94828712b424e849b093226842d08f411cb63cec0ec8c2881b7037c040819d0332007402a800d093a126c24c80db134212b40a182a105461684621433385c20e241c3831187ce3e820a1c4ad093a126c24c89a1034a16841c686e5062238f460181431d710c4624e849b0932268407e8807135a1eac62440db81be067400e8055001a036c0d48311071a0cca188c2a30542311425385a11891036e06f8081033a069400e8055001a036c15082a317d2129c2d08bea81b7317c3a5838901b601c206fc081033a06640d2801d00b2015400680df06220ff40d48c6301962f9403682a31bb601fc1c68143143a125c40184f51c390ff602c8e19186a0a8c730838d02461caa188c059095a0d241888ea886930a841518c30862312b402c8e3917fa050c75240df8332007402c8055001a3cb406f84ad0691020600e805901020c4474a43499e52308c0ec8e54862302040ce801d00b20154006831103523aa2188c059093a126c24c831113420d2415080ab071a121c24b43d5906613d47af438d893a1c8c34182ed05310d2625680591d490c4602c8de685db0ec4513827e81bf3cb40d48e048157287424989b48103067400e805505c6020405580df1bca1bac6f584a70b4237b206fc49d093612644d084ad01be1bac2d08eb881bf127424d84991342168474d40ab893a126c24c84f709fa02ac4d084ad1d823a6c75c8a1d0762193a055cde51be637b450e84a70762193c6f5408180aa0b8c0cc801d00b209dc006849d03520bb41d880811d3a193c416408181fa0044283814502ba0c5c25d894d0982) (ReplayFast.packedGroup 6 0xc7c164430981de03cc07682e30656006c334803a860313dc3ce40098c120a3a003c37116422a1c003849d095612e45938aef025200241d8899e800f2a1c1b88b2106022abc1d18371164203c4079828f05222d04003829d061e16042be85830016121c5998b2f0d2e1cd2180ca8701e203bc0798309053a002c34a869d00360b74180829086130a3c180c37107462c8216bc72705ad0b2607980ed058f00ec7fe829a801303c4079890b0c260022162c0f101e6002c3098656821b159c08642b988ae106211dc233047602d2155c4f707e10a9609781108133070c04c428985063db42b68f6a850715cc2b78f7a84f30cac4b1829084ef13ec2f64271841e0c22137c45906ae07a2136c66108b611841c041dd8466045408981dd04dd097e25e88e284330cac14b419f87463fcc251849d05b2067c14741df88c6119c414419f85060e141c084a30601067619684fb05c60b1a090c1c30f55046615387f70f3d037e0d0819d0285026e092808d8d761d6c7c28fc10232046a03cc32900f1021e03981db01b5015627986bb1f1e14b200ec329052d003602f801d00c635c40068055095a026a006c01d011a0154256805f01be021c0068121033e077c6d8856b0bd5077e043808d003a003402f825f03be16820cfc38d033e367a090c05f001a00740468055095a037c0908683071a09fc6d38bcf0712144c6d4816d1abd048610c8121092d086600e800d00be15d42b581df1ba207de1dd86048243017c00e808709ea051c6bd408780aa12b424e849b09322684046801d00c6017c6dc8dc11b4a0a841c686e50eda04846e58d6517ae049c3d5808709a1048602f8063001a007424e849b093201544d084ad1b8237242b5808d1b723694150838d092e1e643b685e7099604840e18d6483bf15c42b58dce8347017c6b641218a7e170a06fc0df054227ea06fc8fd1b45026e00e809180be35ca02ec06300be35c202ac01d00c6017c6b8808d003a017c02a80911a823524150838d0dca1e3c04d838900ba1eac5e2405d80be00740068d530ad606f40cc81c30b3201746aa409b811a017c00e8d49001a0a841c687991aa612741c185130762151c6aa4091801a023402a805f003a127404882a1071a1b6c3b6809b07060ec414c871d1f3a09fc06f8125135e04660cc810281bf359c26f8bc681370234048805f001a0074150838d0dca0e2404d8d670ad606a408c8bc681370f3c0cc881c8123017c006801d1b4e357c2b581a9024a02040818da90daa1b642898f850ed20e2408d8599010f06f402ec5e506950156046801d001a127402f8121094e01541d883bb00ba021c6d38da51abe36a42b581a9038609b42d083891b3e14a40488daa810f017402a83bb076e0ee41d88121094e023400e800d093a126c02f809b01be07dc0438bd90ad606a42d081df17a20e24168852905ae2f7418f86c90219021e04682a302460a941c681990a19017602a83bb076e0ee41d88121094e023400e800d0936017c40a8d511a823524457891d038616846a581a305a2051c02e82d7178a021c6ab85cb07f2097415186311385068e6a88c5705d62f143d390470c65037e00e805f0136037c6d28bcf18ba36a4091814503861ca206fc08d003a003402f80df17b2068c6e740df80be007404681f7001a12742b581a903be037c4ec41f797ae372c0d1c1c30549037e1f3878101be2eac5e882eb028a102c0608bdc8137023400e800d00be359c6b28bc71abe15ac0d480de80ab0484253808d003a017c04d8bc5102a35446a482a30ad601541c68d4b021a18146ab409b893a0e0c1c4808d003a003402f809b1ace35942b58470813712741c3808d003a003402f81a3034a06740d48dc91b4e026c5ec84970546048c04541a3893a0e0c1c4808d003a003402f81df1b4e068c6d241df878e2f5c5ec81a38ad609b2090c08d003a003424e805f1b86353c6b18da3035204841c18389078e2f52090c05f003a368c04683b1077637140e182a517a9023600e800d00c6017c0468121095612e46e18d4f1b6e06a41d185131b8a2f546b18071824601c2090c01d01eb017c6b5408d80be018c00e808d0e1203d46b5805f003a12e41d18d490a2635545e282a702da350207acd9309723532046c05f00c60074046885b0ad606a407a8d93096236e207ac85b01ea363c08c8bcc81eb127425880f502060e8c36a8fc10706144c3b187930eb60ec46e58a490a7e1702046c0fd00be018c006801d0982127428384bb011a36ec7f983a30706144c6d383b11b9e15c404d84970e460a641538bd8813713dc27a870f1b610236260800d01fa141c25d805f00c6007424e856b0352023407a810301363f043ad84f709ea14c46d98dd308163fca07ac129024a2f1a06dc21900e5026e08186d50db23f043b187690eb6292428481f6811b3584092808d0205020609280718386050a02ec49d093626c419b4059855605b202ac49d070e0e0c1f383891165007e1c489b4803b007c038801d00b22ff200fc0db003a026c1dd83b100e2020402c8055001a0a8c00f8299071a1c743c787991f3a09fc1c489b503b2125c1ea805d0a0e121a02ec80303be07dc2e086071eba12cc70e401f80aa036c15180710102007402c801f071a1b6c08181291009007e02a80db0546007404d83bb076201c40408059001a))) (q (ReplayFast.packedGroup 6 0xc5400881f3124623e42a4893683e7079c09e88450b7e20e20f3c9450b7e24220e4c039095e190c27f8533134e07142bd83cf0b52078c052834b1106237411c847b059e04e418a41c589fe15ec27741b78072190c27f84af0a6615ec234838307e903864ea82330391008611a80208073190c25783cf0af616a40f180390bfe079c28d847901c225cc333823d0111062e42885bf10c503862bd83cf095e190c2d481e3014a13fc29980390a3617fc313843b01c2079c10b850f036d03861a5864309fe15ec31383cf014a12bc2d481e3082209ac09c814f0a1902ce05887588073190c27f84af0a660f3c05282170af616a40f185f7031602cc0c6865d0c4e0d2c0f884330072144c20a4039879e15ec25786430b52078c05284ff0a6617dc0c580b3203a085c0c6865d0c4e07c43ac834b086609bc11b867304e208842da85070b0a180c2208457002608340bc8189078207cc0778429038a038447689a314e200e433883470789038633586590f821f0c3a286d10eaa0ed4192834701c2239a0e2c9cb1496263432c82c3038906261e082290f5a1eec105824b0e8619640c4822b01da038423883b5038a0c944c7422b8cda20dc47482311191062633689cd10b208c44eb4179842e078c0c682210b0a05e411487ad0f76082c32c8a3f11b6266401c80e082f3265c530854b147904ae0c4812a809f08a409e87b510d621343e5883110c20e4401c817906a6013a106c21703c6063411081cb8456072c132865910ea264c52c8a55041a071437f80ef0b6109963df87c10f621bfc0e2884b01d62642115c9d312d6152c4e440138456093c32c87bf0f861ec4368822912122264009808f1251093e49d89451256250442283c10cda08c61a384e0845724cc47b854b1241062e17a82ff03d2101432d834a8167029412d857b095e190c2d485f709fe14cc059830b060a07a432d8627069610244f040b38af612bc32185a909fe02cc26f862681bb0f0423840b38af612bc27f84a501660374052818b029e15ec25786430b5217dc2da84ff0a66141c2c286030b92173c1a582b50a220ffc058826f012e0c541a0822b149a2844530850b079208c2115c18110d621dc2a4884c81670374052814f0af612bc32185a90bee13fc29985070c0603e42e485cf06960ad428883ff016602c4137831511ae230c41888db116e236446583410ce211440e9c3c909c103e62bd84af200103762bd84af0c8616a427f851109be02942bd84af0c8616a44da8097031e062c2fb84ff0b6a14cc28385850c060d2c1fa83ff081202c40f4826f04ca0d0406e85d10949037628f83c101ba03e4076844f08e2272c4b8854b13b503e607c882a81bb03740e9822b0c0211341e087bf0f821ec43a283b5045222f414988c68453109c31d41d391da060441b40dd878203b4227822908e203740f9820b0852074c127870a8a3f147c22785250452037436786d10dfe1f0c3008933038a264a292c8550302274228fc82f03022342238c66d084e11c2288c0a50a1f096c4f0450d8902122418a42b5856a0d7c5054509846e2782238c74d0f6218ea1e1c0f3078611c2277c4770866237211fc23f004104ae0e58117025510c627f86430af6064c135818d0c5a189c32f865d07fe10c424485590bfd10c6344855e87eb13fc321857b0c4e0d2c219845d016610521f2c43308ae07a215ac3e105690d861a588830cbe0fd20f9c86f1116152c42741b7831a09c411b808881f3229c45288ab08960d1433684e0814b0f3c0db8431079e06dc07c84ff095e190c29a83610af616a4277843303d217e41f285f7094a0294313850903e5142e214842710f11426058806e814b13fc052853a89df13fc25786430af616a41a588830472199c26fc5c9094910c607c84ff095e190c29a83610af616a41e781e308f2137c1a5865f0862156c0c644df81f213fc25786430a6a0d842bd85a90812116c31384a509a607ce2af825b03e5136e2248c1b024a2fc2265c3310e71042e4bd810a89930fec1cf838087bb140c20582d286b30bec25883dd0a5d060e17d84db03060d62102c61f0409131e2c0838686b30a44146835907d50a56150829480eb06e403a44bb854225e2014c0cb0051124e674848580c633c2238c3530e99118e42a88710b7e21d2218c65b086217fa22ac1290bad00060bc8001146911265f18dfd024e375a223c44b089a24aa0f3c3e503ce17fa20fc41f0456089c480444382460494600443184d2157a216c43d0a4a19321fecc6d18d631bc2d38c5887e31cbc7c7896487ab0bcc0f443cf8af612bc4b043c7824a050a1b8c5730eb50d2e2bd84ff0c490c26033808885db06e427689ab0c9216ba164c4ab09cd01b6065806c858f17ac19886c8858b017c5fb41cf85da244a078c58309cd001e0038b1280170ec41624007950e0dc45908007161e073c58d80f101e60a8c00586930e261a4438e882104fe0a641c483b10706158c35d42c587120e020e7c007161e073c5578371164203c40798a870546002c16286930d2e1a4418f87130e3a278c14c8b2b076217ac13f8563144d073e56081cf05920e240038b0f06122c6c1b88b2101e603b4206834b070e0ec419882c686970dc459080ef01e6128c14382dd003625b414042c9800e2c3c1848b1b06e22c840e7840d070a0e0425183b10f52) (q (ReplayFast.packedGroup 6 0x17ba0e4c57b0c8a16aa0e3c3b30ead07162b28288836f15b427e86c0835f0e2c28c419f82520a9c306890a83270e2482b418b89fa31da00ac581070e12f400a418987620f9c3ce41878ae21d6a0c2c3db07c90606175814502d61dd20bcc5e70aca207a0bbc89d05b20bfc0f441658ad215cc77b4159861a0a2a09ec2fd112904ee0b48254826b27c4675412b87f207a200ac5f5014a177c11e801481e706a407640a1854e049c3b180a081df0a8413d8a29053103b6094810281d713ec7d640e983ca04ea070c4fd0269013e27f804e806f00dc469402188f6008201cc4b900710376206819e816715a414140a58af2097a047c57107ed014625488fa809f15ec46e40458bea15e425485a9043623ea01cc0a9061e055401380c9032a404401bc3cb138e028c2d281950a7100ce0a28968804b13ac27240218912071c1df40138fe20402008c35f02720c5a002ce7b00c235a2000c57b0c8612bc27f85a9014a00040c98005094a134c1ad4005814a000425783cf042e15ec32185a903c6064c0c6843109fe1294269855f090611ec24485ff0cba173c1a5821703720e0c0ac89e3082900062bd8643079e13fc25785a90072269c29985f9000203cc31686270be6096c052821705de0112001c46111a900062bd80390c86269c27f800500020d2c23088dc800300142bd84af0c8616a41e781e3014a13fc29980390bf2269c0e280130042009425280e109aa037400184c10a0e161430183e508ae188c0598341077e0db44da8037002201440478429006601ec07483930e821cf40d787a1009e1ffc4ce8001104503a61e683c91031023e5068a5313a21fec0958990806703bc2c284290066061c076878705e20e4c1e48549130500ce4738a170ffe2674538822d006a0f2433583c48023141c21780eb0f5a1ecc3da820b0e761e84284804f00220e4c23683c90fde25fc01988ba802328e446789cf00221fe201bc0e90b0a00dc0478051110a1524427408f845221cc4348549109500de3d687b504161e8401b804f830e155a01bc86d10ae20d43e68011806a023a002c57b095e190c2d483cf03c6029427f85330072269c0e28021004a038426085070b0a180c01b8005068211ec17a88dd0c4602cc008804f08c608a43da87a1116a09ac0bb8557110e215c2df8876809f190c27f84af0a6615ec01c89a7038a0294012800505ea11ec46e80370a0e161402740118c8613fc25785330af616a401c85f9134e071400983cf03c6029401288dd01c2037400182dd0a0e16147208011009f060404b88b48023004468e8f2f02d20cb442440118022349c27d832902ca1f24436885302562122008c16906622122002c0a50c8613fc2578533036e02cc01c89a7038a15ec2d485f903d2101422d818508820f3c0f180130042009401b866d094a038426a80dd0006141c2c2860302720c5400882cf029e04f41108005180e118c1148427009e1ed43d8818b0f420d441e187cc800b161400281cb031205e2002c13d08c608a402787b503161e841a880050f9906de32184ff095e14cc2bd85a9007217e44d381c5079e078c05281e9094a13541b0814f036e405418a41b78696190c27f84af0a6615ec2d480390bf2269c0e2834c830b11a422e834a804b0d8c0124037879e15ec25786430b52078c052802109fe00e44d384a501c2135429985f9038a004c06e80030a0e00dc028ca09139626343fa812b148900de01c857b095e190c2d484ff094a135429985f9134e071400980dd000613040db8a170ffe296c529899d07920d140028185006e0ab41248050836f15ec32184ff095e16a401c89a7094a135429985f9038a004c06e80030982141c0db85490fc506de0c380ed0f0e1c0c1a385491322265c4c183c1000a0ab2079c62d08b6189a076c3470aad037627f84af0af6008e26b84a480270d5c13781fd0695000e2bd84af0c8616a401c85f9134e130427f8533079e029410b81e30a0e16143018013094a135407081c501ba189c1a5802101660f941a08363004601ec11b818d02ee000c0768931128a24644848843101a19ac1e481cd1252114419040ed84520c9c41f40038f661ed419787a10aae245440587d90006241a06ec4c10a0e180c234823f08c20da40f489b506820d8c3ac802381ba11ac011877f0f6218ec49484531131008e01184530fae209c4924023912e008c44640dd81ba20f448787d7124a2484494842f0792094a06ec0ed01ba074a076c0f311ed0376076822908e21eb41e4820b111e23cc01987d4802700e42bd84af0c8616a427f801309aa1292009c57b095e190c2d480390bf2269c27f8533038a004c17a81e9080a0b6a009c57b0c860f3c27f84af0b52078c29980a50a0e161430181b703e60d041b18013047e03b406e892311262444496893908a6083206ec0dd0896113c44840dd8392037449481d3927e152447f41c991ee2484079c549125d03b607680f30f9d004e0f98341039200e425781b70af6190c1e784ff0b52078c4d380e10a66029428385850c06189c01080b3083e08ac223801303ce19b411885bf1072240c0e989048463093c499422b924624ec2a28936841b0f2423841f3807212bc0db81390392190c27f8533134e07142bd83cf0b52078c07085f9014a141c2c2860303d2110422d84090c4e1d64010841f0026) (ReplayFast.packedGroup 6 0xa5e1d1838307923fca0cdc19b04a5092614e83b1001108de170822b06ea18420f3c56f0aee362a0e8c71f052e0e2439081b7870a1cc44ac417d9f1e195a0bdc32b0cad00766ac847d003903b618789c6803b00746b8400f824a0a9c076800f041613441e9817d02f5017636980f2803b0174298801c822f0ca42c689788143089405083ad008a10b44d3410b9aee15ac6b4405d88fa35ac6b7805d022e0e6c0db8db905c2368408584970d0618cc5e941b7822e017400e8d6f029216041cd89c51ae9045e6a181171ade04b66b981251ada0a841948297035a004a08bc01d00ba350c2538d711ade1f940a4875b1f821aec0968d691aee045c23a41499af615d46b4412d874a144a08bcf851ada25dc194811700b1042e6df85751b05017623e805c81ab0e241c580011aed017602e810b003a15fc6b78149068e35bc00e857f021604b40a480d502860cca06acd6f0afe052419d8d6f06b6049427d80d505420ca41c681ad14f503566d38d7f01aa0d5a0a4c4a509fe35ac6ba82e11ae606ac6b6412d9a8e353c0968d5105c206ac6a4412d8afe13fc17a84a4821735c4085812d1add050e17084f7045904b6246812d1ad60d4c1708d6d1aee35a42b5897c825b12346ba410b9ae20074056c4a913660e941a18621134d016636384e880a70ee41c0401d9ab201646b78345003a374c6aa84fd1b1615d4029809b1b89014e6c58053056902861d6902e80a7374c2ba8d6f09fa0d446e781a917b6048c056401d868a01646b78149003a0db402981430fca042c1de80a10ade1aec7c283ef0f2604b2085cd6f0fca0efc2b783bd07de1bf439b86bb1f0a048c517810b1afd050e6b783bd096a0eb411b8290826f0a7409c412d826e2f3c5ec839317aa0ecc09283c10b81042e2b783b30216255c1bc401d82920d1402c801d025a35bc3f280a1072a0d340e18bca81430e540a181b709fa070c35d8d85014235fa0dbc395028613f4192412d80b20d140a4801d1ade0da40968dbf1b6e360c27e8125064d04b61a28059029204b400ecd6f06d2079c0e883691ade06dc5ee84fd0d763e3c4dd829d003a2f3a0dbc12313760e8c14e8143036e1a647e5800f1382040a0a1c1231b1a37440e181a90285079e1b48d6f06a207466df8d8309fa0cbc5e9414983ce05220bcc3290eed05261a28d571ade13f402c81491a9e35140e181d11aa61f140bc41d19a9a04b61d081d1025a092415c41499a9a35bc1a28d5709fa01641d189bb205e0a7416e8d49029232da1a8c57d05910d166bc847d0796350c02c8d6f079a0d441e1834506a635cc04d8d68879b016419a8d708797016423e83c51ae101c60d4807087930f9c1d880ea878b12ac07843c3896240021e0c5bb0b7e24f43568934877f018c5e543bd80c6363202cc0591af10ed617089fc873713f427b8dcc872720745ea408b834a022a02cc059072635621cac5650ada37421c9cd6f07230e443f283690d763e144bb4391838635a21b4c57111890d9617189bc86a3160c02ec05d1b050d3635d8f85103a35ca199c00d1b0d0b7e2b88d8280b301646bc418786a236f202ccd6f00b235046ae81871abe35746b18d5b0ae20b7c6b280f91ace179c0d48333178d061e0c3834d1ac1061e2c1848d1aca13dc6ad85710a46061a02cc47d00b10d861d9856f12cd0d4e27b8d7480b335bc1a980591b2a351c6c9812506c2365c27b83691af90d862c184ff068e129202ccd6f06a601641b0836486d3070c2b886cc86cb35a46ba8d731ada15c416f436181f202021adc00d1b090d5e6d18da7098635fa040c0811aed01666a78d49054201646a882e10d61016607c8d531a8a01645e243539ad635bc1a98d6d1ad235d42b8861086a712346b840819ad202046b9435180c6362a1a6c0631ab50d1e0068d7c868b15c42b28d88868306a4018432f82460c9e0e186cc864b048c36643218972054c2db88d2862f06e427683ad07290306060863105ba253c2cd42b3897215e40dc83ad00a20bb2102c4bd02720eb411282b3056240bc4d38045087a10b40f48205077a029218ac3b3054e242c2c58a0e86230cc40b4842a861b1b4c01941af854606ba103c4ad040d0bfe3f88030810306a404042f5801a3512178c2a105550bae196822285b705a43b042d385ba0a7435842cf86520a12109c21301790b0e12d826303e9069e10781f482f719bc0d481a702f5046e7f0811a856b018c6de42ad8a8639f2027c34b08ca013a152c13f0795093e127828685271624143428386ca14ba12ec27b07460974145421f8a02087a13dc3a30c120a42137ccef02d238e2132ce3b02d233c212fc3f90c1508f61cd812b03d208f41c3425589360a32004c3a30011086e00c864d0436234a0f6ce7703da35b2129c3a30701093e25183848497063c3c64249896a15f44668435025905660f4824902b212ac15e415987360562124c39b111108fe11f839b07ba1784146423f85f20f5211ec45708be0b4a11bc2dd01c108d625c84e6846312c4078422d8a260eec1c48311098d08ae1f886be841b1604273412989b6112410681291ca105962bb816482571004095422985fe0bd40f4422180be39ea106c1230891082e09384ce83fb0a940c641f381ea39d20f3c0631a89001602e800483a7101c73a40699cfa2fdc0348e32839b018c73a41cb8086)))) (q (q (ReplayFast.packedGroup 6 0x237a0d0c47b0c55067e0098de8833313ec24f41378d06073a08dc4bd0915031e19480c681bf0ca408c408d81be023208cc6bb1f4a3e3c1b9829a81af1bc473c40418ade3a0a01fc0f11a55004e1158041007e04640198013025a018c67785c719e2035c50e856b0762259a06bccf103ae33da020c22b007e04640198013025a072c0cf8041001a046c0d08199001a0734092809b02061b5406b8f8f0eae0ec450e8bfe823700cc020832b039a049440e83c702361b940d483b10e46287410c81371d6507360788eae8083010475141cb845600fc08c8033002604b42558063039608dc1958267136613c410184ab039a08140a086ba84cf0f1475a41cb8956099c1e28169065615c40e1811d0eba3f8c14e827509563ac4146830f0395099e0788ea2846f00cc009812d1d56080c751405982d20cc402c86ba845700fc0198013025a067c0208e9683af0e844da41678c86153a01fc167007e33ac0198013025a067c0eb843719e1075e6768c4f19e20b8c50e83b10455067e031811882cf00fc0198cee8103018c690403f8066004c0968119007e059c065806301023a2a0b3c03f023200cc009812d02ce018c0cf832b03ae0694065874b07121c7c15182368007103c50e83bb0005075e06581d7046f02045ff41d785fe195a0e8c26b01c627aa0cfc0cb01023a5a0b3c033002604b401f811900c610dc751408182ce287201fc1190066004c096803f18ee018c63c8a1d07760ec4196816918ea2acc63f403f823200cc009812d00c6067c0198013025a02047458a1d0b4e0eec01f8e86810304640198013025a0b8c040832b03a228744da83b10712012c3ab41d185c6075a0d6c5711d6902060198013025a3a5c2d38e9d0ad602020cfc0631d4628741d883bb1d2a026604c8eaa823333a408c8033033e39e473f8169065a18f208ccce9068a04640198013025a06b40e8812509f605a47e685631cf60c0473b41d19dca287420783bb1de2000c77782671da506b61a2819f024a13ec0b48fcd154e06b4372419f9cfa04660cf8345006639dc33f8ce9023239ec2c1830102462fda08cc119097a05a427d8e7f046e39d425580590e5e1aec1bb8276835b0ddc3998276833f0d140198013025a33a425384ff1cee067c4d98e7b1d06103c50e800304ce3a020cfc119094e14f208cc4fb06c23a0a001c88300060d2a01fce8f04ce3a42009c0330232160c009803f035a0c9c2d181d100be33ec68183a309ce0e0c28984b50762342468385e7033d0c9e0d6803f002604642c1834d05920c9c0e8c58305460ca427d81d0835b004c0d6434d8066004c2d141ad80be2ed201fc59d00270464019803f002606b42c18123060106b6019814380be39e2053c4b109cd004e02f8583014e303c608801318160e8c7f984e709620e0c1f381ad1825029e02f80a70b060b2460581e7182a099c60b84bd091a050c609426789f6099c382403f806600fa053c05f181d00fe0538123069a05a4196803f14dd0d3602f8ed0814f017c606403f8dca1aa4399803f014e09da180ca6f06221b941d88733070e0f9c13b41ad87620c02009c12506560a840d6801304310d160198e78839b3ad425e81cc858b1c947f18a6e84eb13dc360426782d20cac7c78f850d8e1d5c1338f98845313dc1da4221897a1bba0ffc331039b05a402c411980c20882066c16909f6247a040c19d09f61a02019c147006603346f44033828e033416280331ae2225417e8e8b019a0b146b8889505ba1ba418f81d71d2d00ce0668119006602020b5c1a9144900ce20886e9112a09d416e8cf118f23a2c17d8eb117fe05140b5803281030b1408c80cd1ae2160c2058387070a35ac1db83bb07720e8411f8d790956020208cc0cd02320734374889508220c7c16e827503ad073616280cd028e35c208cc0cd02321044374889504ea3a5a08cc2c51ad9035630283dd076e0ee411440cd819a03541a2889505fa378c1a281cd019a225416e86e9063e018c08c41cd9bca033606a8345019a225417e88a3039a225416e86e9063e19d4388850317662fdc6018c010aee07fc1a3c3b3058d033606a8345112a0bf416e84111d0e2fec09180cb016e01dc03680cd08dd046633a8be081ab14dc0318c7100c6060428180d5068a1ba444a831f05f60d1c2bf87bd1cfe39f40a2811917ed0d1e73f8e83028a291c5fb87f112d10d1603182c51ad10cee351871c84e700cc603418180c639da06ac0631cea0b1406a86e9063e2fdc6748c710246010c2f440d5997a140c62d8bc90246010c537818102d21b946ba85270d060354139420b854e082a189c2a306250bd62b48ece83ff301c4d98225094e30140ff8c02858b0b1403082f500be39ec199c40b134904ee198813a864f017c67d42f580be39d20e5cbff0246072a162c2f500c20b1402f8e7b0c0a13141d883890a29072e0e58c7885eb017c73b42e5875a0002096c47f003b35bc00e8d43030e0b940968d5885cb128424c84e71ad50aee15382ba85bf05a440941e786860f2411741879ade00740c38d59097a0e446bc4187803a12f417281871ade007425e84fb05ea079c24b8723148235c20f3c1e705bd0bd623e8da085cb35bc00e84bd1ada13ec1728329092e3e9439189e685cb35a42b88d7885730e9400042b585ca1de2063c4b5075a04e4148829d018d) (q (ReplayFast.packedGroup 6 0x5340e28377008e121c09c886705ba0d7c1d68011057a0f8c2378056808f121c3ad8fc101fe011c0c081831cf22ff40798ea88307011c1f78fd505762eca0c0ce851d8a03cc604414d838a12ac243837703023a5c0a68ea28303121c35d8f8f0956060409c80a1053a060c4fa85b283072fec73b832f1d3d0606243875b1f8203fc0bac06302070f6c67440ff9d3a2fec1a08e7681c3048c36240d7818625a45fd405d9d6e3a5c7518eb307e633c2008c4430eb600dc7e0874f00ba0eb409c886700220a7418c84d1087a179436b80fe80bb01743ba8561020501765d68c7100ba31f202bc39d01c2191a023c0631cf900de6008eb9061a31ea00cc047006e060402380370032035c25c811302ca015c0a6ca0319e1015e25c811302ca018c5018ce8806f006425c82fb0a5e271c01b821f029a0c6a023c1830226011c01c817500ae05bc0f58cf11d462ffc63c832b008609943f041eb80c633a473c867f17ee05a40f54183860a0ac4239418184be018c4a940478972060a00cc039051a0eb427681391356219c0dc83170032011a090c063058102d617c80a30f160ac41f5406b816a02f40358065057e022202cc059092503064f982511682105c1d382bc81670eac16040699cf63a0c5fb8e81062a39da02cc50700b21a14059833f0d763e14060806900c63ad40908bfe8183060473e40b380b20ddc05982b302ca0c2c09d80c11d390c2e0608eba80d305a4034421b9d4a04ec74a418180c63aba089c1811d2d02ce1ca8eb680b30ddc02c8507043602cc18581131d6d0c2e283821b0616018c740430b8a0e086c05980c1072901661bb850704360594185805900c6044e75980c189721d9416d8769023e044c08881a5027e030202cc4f5097a12e402c8e76861713cc18543ab80c60bda185c5070436059418584bd0972016210dc3ad027226ac43381b909c6086c07f4361822204bc4f6430b9e72018c76d42cf89f60b3a144c57706c10076019801c838b0a2447041b18396237a059c0b3038904c609881b08183159c060404787c2011a0d0c47703410a36258830a815302a418780cb00560a34210430b86160eac14843f986563e9217cc2f305f20a9e1f5868b03d105b6153816c87ef159406c43f589f23a4a1f9c56714050f0e1ad83c301f50dce7508c751d3626541b943f189f631da1f2ce8d09ea3a4a156c2ad1ce90f7e2bb856b1e290a16195828487bb39ec0758e7887b7280c73c42b586563e2c35d87311f1e0ad21e9c4fb07a50f5627d8e78849f39ec1c58e80836f0a8c32b871f05a61c841c48563036d05f6127817d0f510f4e2798ede87273b842b38ee282cb05941c943cf8ad23a021bcc3b107ce0b2e27d879c85833a1427a8e7e8493132c124805483d70b0412f8e8518e20fbc02183790595046627d832b0231036619584dd130102761b7809d03d501162fa857d0b52011406c43cd92aa0f221e5ceb5044a3aba1e4c4d9077d0f1e0318ea304fb13ec501417d863e05f2127c2a3081a0f6413e838905ba093a0bec17d0e250626117818906850f1627884a307190f061518bfc877f0cc432b43bd8936128c27340bf988e0a8c78e40b9817e02e20f0c46f03c21d2a1ddc3a31fe61274148431d81960cd418e435d86ba116435c43b787c60af21dac4f909f630e21d9c00d01e10e863a583df00d906b617d8894835715dc0d641418aee05020c9c1930709058617181aa82b305840ac41cb839615c47634377823637921bac4fb09e63d3a075c37506ee03aa1cec0611af50e6e5fd86551d31097e12f8e78872f13e4742439580c63a120bcc1791d050a262bb85731d0907160e282890ace3dba1c9c7071dd6159c773438f89f235ea1a5c5530b6d0c761d1838f1f790b5620687a9050e227419e847703be037405b80cb063908de170867483cf0a8416f411b8aa20b542c182371bc637840a38de70696046c2b581e71bdd046e27d83290d1e18446f5811b1bd90d2e2a882d51bc2051c6f384fb1be215c4663834b1ba90e3615182df8d763e3c14c8a29104901364af804d04a90b566f98de10aea0e34663823706622f7c1698de2856f0a0414d82dd063e0b520c9c3b10325081620680cb0fba02dc0ef808505a20812012c2b700490b4e26c8656846f08dc6f04297894207fa11bc2df0aba379c14b83a3093a0a44169828e84570bec25885010b061314115847b046d04ae4dd8161056207940f4812b0772094a1c8c3a3138d0b7e6f0855d01ba017c6a1425586620b7a128c2fd01961c9c128848f048e0d9c12a4315824e0c521c6c4f91be503be24b87230d0603ba1bcc6a500790dce369877486db018c72743699bda004c76043618ad61c1c73580131c45062e0c58c8085db0bb4752435b89f6252a1abc5710aca3a021a9c06b064d01762b5805c86a31604252434d87620e021a5cfcf12bd0d162be83a5039d0c9e089839d022906c60d8902885ff13f474942ed89fa3af2149ca271f2d0a360a783d084eb13dc27e8f7884d73a042b38e8484cf13dc27e8ef2847f023c11f425f89fa3a1211fc23f0ace159477c423f9dea15b477b423d8ae215ac7394237872e08fa115c3970479072e30181ca843710f410d41778a0205da102c40d0525079617c825e838b16d40e241d789fa0fca009c0fd0025011e0f28046839f12dc17641cb8aea) (ReplayFast.packedGroup 6 0x140c4d983471d05015e01f8053801239d2024c0091d1500fe14f8049007e018c7578053024e2ffa029c05119e100b64f1802d0d36058a028c2c50dc100f63218001130e0ea40744025807a3a52010c9ab025e06e409884ad0af612f402885f5075207240c6865d014a176c010802480930024203403f807e0a7c256850313661214004804900c63ad4198816903861d741518bfe80930cc4024403f853e0024378803f090a0cac02484fb06560b4c0318bfe80933a2c7488135013d00fe25684bd09f61aec0ff8484807b33b474d82eb1d0d00e674483c1007100260048013007a03c425c8de100120ecc01ec03f007a39da01fc29f007b0024009837700ca00d4004801306ee001425c803d015204f401f867d020500fe002803d015200240098377027a014c0248081007e018c15d8bb880a712e4098836102960744166403d8012004c1bb806500ba33a4004801306ee019402e800500b200f40298056807b0024009837700ca017400280591cf20cac73d8c7117ee3a0c02181c70e421a9c0b4803c80b30024009837700ca01a40b8805880d30024009837709720f5408140658af601a4037405d80d60194004801306ee01740318eb51d6605b45ff406b890a01ac0b8807280d70024032800500b201ac6278cef19ea0b9c03c4059912a0bcc02c833d0dd101ae004801306ee12e403540658012004c1bb800500e2014c039848480a704c425c8411112a02d417d86e908be119c05e80b703e20c9c03283548093012402940738012004c1bb84b9078d01c6242800900260ddc25c84bd121a15fc25e83c300a501be1d681ce80d312e4034406b81f6280c10d8ea680d30eb409c89ab037228ca02ec4b900c6073201fc01306ee12e4031803e80b315fc23b84050cb6085202bc0691cf9014e37884b9140501260318374807333bc02a8ea6806b0504008c3cf1cf5003e0a981fc8013003c008884700120bf401c83a300920d7c16e833500b2017402b803500a501761d1805d08dd00d600780110972211c00482fd0072121c27385630746012414e82dd006a015a02cc00f00220e8c024884706be00240ac80390772094c20183e705fa12e424384e70ac60b747dc8057828635ba029cd6d00ae3a8201ac6bb1f723e3c1f3834d0531002600884b9001e0e8c024884706be002415e805d00e60f5c129848106d601bc05881b5015e01ac02984e706b606f41f3856305ba3ee41ad86bb1f0a09bc08e40098022003c1d1884700920d7c0298035063210fc004807f00dd00d609883a30092211c1af84b9041a0cd41de828d054e09b40b78059006a07ec1b5807d01ce090a02cc4b90642054c0ca811080af075c02f87331daa043476b40538746079406e836b0256017201bc26b0aea15ac7624009801209ec1af807a8023003c19a83a300220e440768305020e00dc02e82bd01b6021c03787dd07ae09840578088806f003c008839105f60a3418282a706ee0ee4053858106b6158c25084b1066a01c401b40358806014a008c377001e015c01a8059090611ec008831d060e10641dd4059806a003c02b8377074601740378011063a033c02c849d07063fcc1dc84188023003c1d18487066a144c11f801080f709ec43f8252806b003c19a805706ee0ef41d181e501ba07ec298823f01360bcc145827b04ba0a741b383b1048e05741b5807b014207b4061837311361f6c4a880350a41028614c8f8f0d760b0402f86e2813703740f283350746017406d807306d609a420d82fd142901761d183b700120a3c145849d030a3fca02bc377001e0e8c19a82c90ac612ac106812b00ba0284079809b00ad0286007812b090d025664b8567192901661d18291051e0d7c15e848108f21f7404a83d7063211bc45a404d83b20e4a01bc03709f21aec02c81ff19fe13e435d81ff009a0cbc693409b80be0c740c34071874640bc16e82c90ac6066a02ec37700ba026c0388ed5056a3412038c37700e209e4614832f1e8501c61bb8d371a6a01c45de409b89fa099c13a8c4b00e23dda02ecedf1eb230cc0388f5a809b2edc0268c3680b3308c689812305b500de7af8ee31a5230e40b4816a8033010c19d8218801f003c00c800f096200dc02c82fb06b214bc4e38867043e0a0c15e405980ba0d6c02c405d806e07141bb89531d5e026c73d4059838a003c25881750225015e0818e76806f003c0b880370142015c1ad8ea3018e3a5a02bc0631cee39e40bc8e84806f003c258835b00ba07141ad803700c60d6c06f8e78806f3a540b28f8b0e620ddc01b83ef008f09dc67640379812033467c400f801e03f402c851c801f147402b81c506ee011c06b80c10166001c3608fe30eb61d3c7e08691088600dc7e686cd0eea089c6388bad145e06fc00740c1808e015c06040d79d423a5c74c84f506e204947e0877518ea0bf443380fe80af07141bb804700ae035c07082f718f20c345ff40e1824204e4050829d028a13d41608c0901c23b1a0a2c75b0be23f041398c7e82430484079c75b1f8203cc0a2830d020a2fdc0d48c0481e731c463e83411759035e128800481830bf4060849b048e0b6416b835c80af0ddc0238ea11d2e13d41b88fc101ae09444b740478a3a053424381c50d823f8c3ad874f1f821a440038377008e3a5c7578e7b103a04945178aa7038206fc0078bfe808f))) (q (q (ReplayFast.packedGroup 6 0x661dc80e50111001e00380091cea004401f80070012006417f83e51d12008c07a40198012001c07a8009000e00646754023805a017200cc00900223a4c2ba803f0d823f8c00c895f1d210066743858103aa03642068e88800f0064003801117ee0e5c674803f1cee004401183a509da26ac1a180570afa0624084821d01a239e4016868c804739dc00880370791006601f806f0031007e1e283128033004401b800700b20064008805f071d006635d8f8f00be32ec1df8bc8800f007c003803f002200f4010840d00320f9c1a2803706b6125c012868300c205540114025807e0d1400886bb07f201cc3b18bb319e60554064820b078a0d2a00cce9519de2ff4752812700a1001e01f801f068a025c008805d0032097c0038e788033004401f805d003e025c004806b000e26241a783b50082062c00c82ec800f00dc003804d00c9007e01f801100de009c1b0801f004205541f3840d004a121c73c803700e639da012c011090e0024282807100720094039c3f91766185467a4039801200e474a4007800e00dc6768c75162e3a845fd82e300863ee42d686c1092e0fa41f683230d421a0c42f801b0cf2082415480c480cb00dc5d982851759013615181b7092e0cac3418679189d009e008803f00ba0d6c03780270cfe013473b803f036e2fda026c01106b6303c768804d00c9009e008835b007e01ac0398075011e009c04a4075892e1ccc676819d18e901ce194803f002206dc039856b0aea3132039c03f065206dc04e86bb052e2eca038c563040e023a037c3a503720ce4117406b80220d6c0ec8bfd1d2a0196169833119dd017620687dd00ca05dc02e4069899210fc04280b680cb10341dc81df0702084c05e80b704660c2202ec40d05aa128c029c387070a02141a980b680830d2415084fd017d00fe00881c5001200fc745803f17fe33c401f8e97007e00441e6403f807e018c0088e851356047c16d8ce8807f00240318e75049e002473a8011072e2fdc41282a31ced00f61318261036a0544087403585463002011c02108420f9c35b40218196281405d401f836a054408a4011801200fc00f84b7004200440118e770ad63a72011c4b7004618141d884c5071212b401a800d0a863bba01ac5650ad618141d884c50712150c20581d51de1008e747856b1ce9008601180211ced008e01e801f0966008401180351cfe0bc467440358042007c256803f096e3bbc2b28ef1007a008c2598eed05c200d4008403d804239e2011c02100a50046010801f096e004401f4021801a007e01f856300120084011801f081600f40208ed70aca075476c4041807a010430283b1098a0e2428189b3055900f60fb856b0ae23b0a00fc01f007a39da020c3571d0500f60048021007e007c73a8e7906522fdc73c8495036d00d624a822c803f008401f8563003e008e1d28023039d007e01f856b003e3a72013c49505c608b200fc021006a002401f856b1d1e007c013811f0ad6158c01e4035807e15ac74e8009007e15ac01a8e8e807b3aa41808cf6806b3aa475f8c05065208da00fc56b006a007c02f810a806b3aa463e832902e5008601f803d008200f473b8021006a26ac01e8503044a047c0048e751cfa01260288ce8807b00fc02e803f035600fc2bb8035009226ac08f84ed027e15c40108503007a00b475883cb0aaa0a842c78423049900f60108503006a089401f89ab037213b42b1803d031e140c252815f13d2092c0e485c90c4d00860108e77007e008402ec5771d2d008602e803509da0554010806900a639e44d5811f1cfe019473e4069804200d402e84ed02aa00fc2bb80491d4626ac08f8eb100ca3aba010c03500ba13b40aa803f001200840d5804080cb0a8408b405d807e0f7402e803f0aee01242bb8eaf1d46058463c405d801200fc01a805d00ca01060208e7a80cb002401a805d035600fa01ac035007d01760dc81670041011e1ef82f51d9900fe01f8147008d01660d18e76808f016402384b3007e002402e8ec91da2168476a40619d360b841cd405980b2011c25684b3007e160c030805d07a6036468180ef05c23412030c059008e12b4259803f0b0601741e981e71db9016601f8583013a016202ec00d008d01660238009001a3b2a00cc1270031015e1d2807480970dfc1ea4047807e160c02e84ff03f2012c73b8e9509f6125c3998057097e07541f3804680af13ec35d8f8513663a7c4af8cec809700fc2c1805d03f2012c25f805707aa080c0324057807e160c02e81f9009612fc004820300ad012e01f805d09fe00244d9806100b20f540328a1d076226d41c484370b8e0fc404c875705c6012a032c4fb06fd018627f89b31cea0184748805f1ad628741d88135156501861948e8880af015c16f82a1012239f202ec0fb007e160c00484970d061ccc02e8e951d3626dc743405d81f60166004803f0b06015c1c6809d17f9015e04e8e888047160c1d2834309da26ac0dc81090b5e1884011403f80ae00fc73d4057807e39dc02b803f023233a202bc057007e01646748e791cfa39dc150805d1356047c028405d849e1c7c030831f0dd235a202cc05900ae00fc25984ff1cee26cc7418bf7035e3a042bd89ab0372190c07c84d7130d016601f8059095a017202cc03f00b201766748e7f1cfa04ec73b4059807e33a473c8e7f1cee) (ReplayFast.packedGroup 6 0x319c01f8e3500762fb201fc0dd015e38e201dc2a30056007c71c400b80b23e3c3d48287081a0c7c16e829b0016022a01cc1250542145c25d871d026e1db2017c27103b900a619582e10452088c35a872d0ac60ec47ce8292803b011433d401b800e007200bc0071c71003e1d180ad0ac60e0c1bc8384800738d419a8e3e8003000c0318003008a006c253802909fe391400084110dd222544d982dd007e02cc0278e4a800300a40228e45004231a40018e3905c602c40008389008a008463480291c8a38e4171802f000603ac0454003808a006c25384ff005e000c00781470dd201344d98927063e01e45fa40038036129c0178045005213fc7238e45028e015c0018e391c9a38fc00b8565059e31a2017c0451c6d00b60038de0803700a400d8147008a38dc0078e450156392200dc02d1c6e001c00987a5003500b601c8029005a3914724802f1c7205840108c68805f00a421c8e44805b018c01c800f112a0b74374831f009a1c44733401b800e067a007c021005e38e466d800f01a638dc195802900360db417180950e5e3f7401d80630085003e71c8cdb005e00b40238e370036018c007401b9c6e28742d383b11c7e15ac052400f865612cc0148e4f05c60254388872d1cce3efc098801b001e02e2023ce3919b638dc19583e70f2e1cbc7c7840f0052018c727817b17e9006e00d804380862fd2017ce39005e38da016ce391c6e00b4017c603012e018c63583fd0b0615ac0508cda805b38e400680631c6e00bc01480471c9e00b414482ce808f38dc27f8a1d00ae000c1d8823d06dd00be014802f1c7e00b42d38e4e805f38dc014856b1c6a0b8c0478e670b06026a016c001071238dc17186df050100ae171805c805308c4014800900c200247194029801200a41728e3e805312c40d68e39046200a413e8cda805315a437a400f83de07c40074021805a00a40618047004201b44f582c300b500860158047005a030c2108029004210cc0f4845d13d6069c12d805a805700b401583a100e211bc1d4802f13d901c6038807713d501c6023802d0742069c12d89ec8043011c05d820f0041011e022801713f100b60168257008e02ec0f88020808f00ac09f8017008e10241bb8071034a071403a4071802e00ac023807105ba00b412b825b02b60c3c204874b0712071404581d280e3011c23d8070808f011c241843300e3032c2474047808e00ac016825704b6056c04181f109fe27ac12080a900e215ec359407184b2095c015801703760302023c02b005a095c12d815b06061c9c4f1402d80fe00b40bf806c805b00ac1bb813f002e032c04281a5005a09a404981b302b611bc0548389083a0ebc244848f05ba41740238074805b00ac04281a500fe04fc06581bb031a28ac05f80e505a2005c03881e9086600b4010407185ba00ac1bb84830106011471c8cdb00e203dc3fe4083802e020a042c07f00db01dc03640838826008203fc01713d608440fa802d808a27e2015c017000e27e200bc20500fe0e8c0158017000e38e466d8e351c7a2fb40168e36802f01fc1d180cb005606841d2802b07320e7c0f480c3086e020c036900703c6032c0ed8017010a09640d28377027e04147e58665010e177411f4017802e02da041c07713d6084445081f4805710dc1d28399073e0e8c1c480cb018a04fc0aa8157029e0ddc010864b08060df41bd82ef0056065c1e8842501060964071823b026627ac04482390bc608fc34382af010e01ac7e58683020a031c080827f08aa124409183d91cb1031e1bb81290201020e0aa8377029e055c09f81f5031a27ac049808300da06940f185df047e01d2062c437084227b4177825b0806039410940c380520d8c210407f88de032c03f8029084201dc1b180b708060fec2e9407f936a1d2c10b802107ce11bc03f8383045e158c0f080071c72055466d8e3d1faa38da060c74b11ca01b205fc0cb0056064421040b58ad615d471f85a71c8502c60588e3e81670e2c04540b1871615a404540af815a336a002c00507f1007e002801e815b001415a40a7800a0fda052c0051301028600280d8813f001416f409d800a07fa04dc00506c90236002808c813300141924095800a27f2048c0050889023e00286ea811700143a44087800a1b02040c0050eb501f60028f8a80f700142a64079800a0b4a03ac0050ef501ce002838c80e30cc41968e5480d7001424b405d800a413a02cc0050d75014600282948097011466d4041800a079a019c0411c6d001627d8033009600140198051071d0016035800501aa0c7c2628389006601ac115805d03e618fc02c4005800a00ce0198073008a01c2039c35b006701ac0b8807300ea00cc0a389fe80eb01cc1fa807500c6255203ac05d09e205f44c2407387aa0e5c0198e3280e313ec71c406b8d0a03ec01984f31c7900ce003803280cb017c722406180c6395a02ecbed008a257202bc4bd06a1014602f8396809b051c0d68e4e808b004c003811b0c06010201cc013007101060038de500263a8201fc56f0aee393201ec3a5095202b40224039800e046a01ac3b107120ada018c1230546022c018402d85460aaa013cbf70aea3022012c56303260e1a00fc01f092d008e1508034802300246754007800e12cc25b803f0022002401182c11cea39dc01b849d071a2fda011c00d000d)) (q (ReplayFast.packedGroup 5 0xe00080091c75000600c8021000a00b400980091cea002c73c8001006e0032000c003004200140048e75005a00040058e79002600f40d8800d803e2fda005c021000a000473f802919d1000e01080030236002c006856304690036001811b001612e410680150006046c005800d000e336a006c007000238f4720807d0ea202043a7833100aa0b1c2aa807b053a16e405184cd05ba047c15282448017002c0064003802a002c007800300120032007c0111c6a336c00b8e430666003c71c4017800238f42b382488023049400b856705b6004200bc04519f2007401183310c79002e0058015800a39f2005c00b0afa005400d811b000a00e4719400b802a002c00b80071c7d005e08d80251c7d002e00a801702360ba4012800b1c71009600981250a2e00dc0404017802a001c1508cdb0556005c005c1471c86159c005401580020052011c00700020da200ac0051cfd00060108005000200b47194001803200140008e85004e39f42538015006e016467486c7013a095425e8e82802b006400280271cfa00047428023053a33a40b4833104023a0c00a82210762047c18840238afa00140138e7d004639d4000809f0362009400a89a907ce0ec473c82cb19d1009e00c8005004639d409280488047002400c4021800a39da000c2310002006e0038019800a38ca006c0051ce9000600d8013001a00040328018803700346eb8005005900361bb8013001a051c71c400d8002006400682b90096004c71f858300be39dc0538e4c8033051c096400d800a004c73b81470a26075471c804b07120f9c0488bee801701442518040800b00640058007001a01bc013801719b638fc195856b003604c4010807d00d6028400287510e4612842c183e70432390c3ee829d0bfa13942a9807b0ca63902010c00b00de001c71f856b004e006400b8cdb0b02028200dc00b000e336c00c8017004e003c00580070036009c00c801700de38fc2b580211c6a319c011802a804f002c0038e368033006c005800d028e10343ee8027050e2274019833703d20e040ef80bd016e0b0c0178067003100ce2068068804f008420684a30a02014a00dc00b000e017c6ac400b80be002c6b6811b00be002c0068027041a16046ac8d6b003605240398bc8804f017c0058d791ab2070c2b880991791002e0058de5004231d40138e871c6e00cc2ba80351d3e070c04c8bfa806b144c0ea838907ce10340cc8e94804f002471b400b86ee00ec0468123001600245fc400b80760114013840d03aa072c035800b0e461a0c2518387006a0e12013c03b011a048c022802717fa023409182cf00422eb201dc0b50042) (ReplayFast.packedGroup 2 0x8005000637a40038e3a800b000c1bb800713ed000e002800b0005001600580011d16002400981c500022ffc0438fcb00d60024018800480170024009800b00020712005c00900c6021c7f18bf719d2048c5374009800227e2002c0010225))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26136 : (runProg 6 (evenMask 217) (s26136,get4 s26136 0) p26136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h66 h67 h74 h75 h85 h89 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26136 := ⟨⟨⟨⟨⟨⟨Z158,Z4900,Z158,Z158⟩,⟨(R u32 Z1523 32),Z5759,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,(R (R (R Z6823 u21 21) u68 68) u85 85),Z2332,Z2332⟩,⟨Z3104,Z7528,Z3104,Z3104⟩⟩,⟨⟨(R u75 Z548 75),Z5186,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z5958 u68 68) u71 71),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R (R Z6981 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3326,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5339,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1959,(R Z6428 u83 83),Z1959,Z1959⟩,⟨(R u113 Z2713 113),(R (R Z7121 u71 71) u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3579,(R Z7736 u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u32 Z1215 32),Z5548,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6628,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2933 113),(R Z7436 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3828⟩⟩,⟨⟨⟨Z287,Z5047,Z287,Z287⟩,⟨Z1572,Z5792,Z1572,Z1572⟩,⟨(R u48 Z2350 48),(R Z6846 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3139,Z7547,Z3139,Z3139⟩⟩,⟨⟨(R u9 Z625 9),Z5230,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1821,(R Z6018 u68 68),Z1821,Z1821⟩,⟨(R u113 Z2512 113),Z7014,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3380,(R (R (R Z7659 u21 21) u85 85) u99 99),Z3380,Z3380⟩⟩,⟨⟨Z991,Z5390,Z991,Z991⟩,⟨Z1978,(R (R Z6465 u21 21) u85 85),Z1978,Z1978⟩,⟨(R Z2759 u50 50),(R Z7145 u71 71),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3645,Z7766,Z3645,Z3645⟩⟩,⟨⟨(R u9 Z1270 9),Z5585,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2170,Z6706,Z2170,Z2170⟩,⟨Z2987,(R Z7454 u99 99),Z2987,Z2987⟩,Z3862⟩⟩,⟨⟨⟨Z353,Z5083,Z353,Z353⟩,⟨(R u96 Z1608 96),Z5831,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2401,(R Z6868 u68 68),Z2401,Z2401⟩,⟨Z3184,(R (R (R Z7576 u21 21) u83 83) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z679,Z5284,Z679,Z679⟩,⟨Z1871,(R (R (R Z6121 u21 21) u71 71) u85 85),Z1871,Z1871⟩,⟨Z2628,(R (R Z7073 u71 71) u99 99),Z2628,Z2628⟩,⟨Z3452,(R (R Z7681 u21 21) u85 85),Z3452,Z3452⟩⟩,⟨⟨Z1108,Z5414,Z1108,Z1108⟩,⟨Z2030,(R Z6508 u89 89),Z2030,Z2030⟩,⟨(R u55 Z2790 55),(R Z7398 u83 83),(R u55 Z2790 55),(R u55 Z2790 55)⟩,⟨Z3715,(R Z7788 u99 99),Z3715,Z3715⟩⟩,⟨⟨Z1371,Z5658,Z1371,Z1371⟩,⟨(R u48 Z2243 48),(R (R Z6746 u68 68) u71 71),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3020 u51 51),Z7474,(R Z3020 u51 51),(R Z3020 u51 51)⟩,Z3883⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z5151,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1648 96),Z5862,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2433 112),(R Z6950 u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R Z3258 u119 119),(R Z7609 u83 83),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z749 u11 11),Z5305,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1930,Z6312,Z1930,Z1930⟩,⟨Z2673,(R (R Z7100 u71 71) u83 83),Z2673,Z2673⟩,⟨Z3500,(R Z7709 u89 89),Z3500,Z3500⟩⟩,⟨⟨(R Z1146 u85 85),Z5486,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u112 Z2070 112),(R Z6573 u99 99),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2892,(R Z7416 u83 83),Z2892,Z2892⟩,⟨Z3771,Z7817,Z3771,Z3771⟩⟩,⟨⟨(R u96 Z1451 96),Z5720,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2285 112),(R (R Z6795 u68 68) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3050,(R (R (R Z7501 u21 21) u85 85) u89 89),Z3050,Z3050⟩,Z4818⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4942,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1533 32),Z5766,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2337,(R (R (R Z6828 u21 21) u68 68) u85 85),Z2337,Z2337⟩,⟨Z3108,(R Z7533 u99 99),Z3108,Z3108⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5191,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1755,(R (R (R Z5982 u21 21) u68 68) u85 85),Z1755,Z1755⟩,⟨(R u112 Z2481 112),Z6995,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3335,(R (R Z7644 u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z922,Z5361,Z922,Z922⟩,⟨Z1966,(R (R (R Z6449 u21 21) u85 85) u89 89),Z1966,Z1966⟩,⟨Z2736,(R (R Z7126 u71 71) u89 89),Z2736,Z2736⟩,⟨Z3617,Z7742,Z3617,Z3617⟩⟩,⟨⟨(R u32 Z1221 32),Z5562,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2136,Z6643,Z2136,Z2136⟩,⟨Z2950,(R Z7441 u89 89),Z2950,Z2950⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5058,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1578 32),Z5801,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),(R (R Z6851 u68 68) u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3154,Z7554,Z3154,Z3154⟩⟩,⟨⟨Z634,Z5253,Z634,Z634⟩,⟨Z1833,(R Z6026 u68 68),Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z7019,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3388,(R (R Z7664 u21 21) u85 85),Z3388,Z3388⟩⟩,⟨⟨Z1005,Z5395,Z1005,Z1005⟩,⟨(R u55 Z1989 55),(R (R Z6472 u21 21) u85 85),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2774,(R Z7151 u71 71),Z2774,Z2774⟩,⟨Z3658,(R Z7770 u99 99),Z3658,Z3658⟩⟩,⟨⟨Z1316,Z5616,Z1316,Z1316⟩,⟨(R u74 Z2178 74),(R (R Z6713 u68 68) u71 71),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2993,(R Z7459 u99 99),Z2993,Z2993⟩,Z3869⟩⟩,⟨⟨⟨Z359,Z5107,Z359,Z359⟩,⟨(R u32 Z1629 32),Z5836,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),(R Z6875 u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3206,(R (R Z7582 u83 83) u89 89),Z3206,Z3206⟩⟩,⟨⟨(R Z697 u10 10),Z5291,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6134 u71 71) u99 99),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2648,(R Z7085 u71 71),Z2648,Z2648⟩,⟨Z3458,(R (R Z7688 u89 89) u99 99),Z3458,Z3458⟩⟩,⟨⟨Z1121,Z5427,Z1121,Z1121⟩,⟨(R u48 Z2039 48),(R Z6534 u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u55 Z2797 55),(R Z7402 u99 99),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3741,(R Z7795 u99 99),Z3741,Z3741⟩⟩,⟨⟨(R (R Z1408 u83 83) u89 89),Z5680,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2253 48),(R (R (R Z6781 u21 21) u68 68) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3030,Z7480,Z3030,Z3030⟩,Z4760⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5165,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1652 96),Z5866,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),(R (R Z6960 u83 83) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3264,(R Z7613 u83 83),Z3264,Z3264⟩⟩,⟨⟨(R Z774 u71 71),Z5309,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1941,Z6338,Z1941,Z1941⟩,⟨Z2677,(R (R (R (R Z7107 u21 21) u71 71) u85 85) u89 89),Z2677,Z2677⟩,⟨Z3510,(R Z7716 u89 89),Z3510,Z3510⟩⟩,⟨⟨(R u55 Z1167 55),Z5524,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u112 Z2076 112),(R Z6580 u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u49 Z2901 49),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3794,Z7826,Z3794,Z3794⟩⟩,⟨⟨Z1466,Z5733,Z1466,Z1466⟩,⟨Z2303,(R Z6800 u68 68),Z2303,Z2303⟩,⟨Z3067,(R (R Z7505 u21 21) u85 85),Z3067,Z3067⟩,Z4854⟩⟩⟩,⟨⟨⟨⟨Z247,Z4971,Z247,Z247⟩,⟨(R u96 Z1547 96),Z5777,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2341,(R (R Z6833 u68 68) u89 89),Z2341,Z2341⟩,⟨Z3115,(R Z7538 u99 99),Z3115,Z3115⟩⟩,⟨⟨(R Z591 u10 10),Z5200,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z5994 u68 68) u99 99),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2485 112),(R Z7003 u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3351,(R (R Z7650 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5376,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1970,(R (R Z6456 u21 21) u85 85),Z1970,Z1970⟩,⟨Z2744,(R Z7136 u71 71),Z2744,Z2744⟩,⟨Z3632,Z7747,Z3632,Z3632⟩⟩,⟨⟨(R u96 Z1241 96),Z5570,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2158 u10 10),Z6664,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2962,Z7445,Z2962,Z2962⟩,Z3849⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5067,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1582 32),Z5811,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),(R Z6857 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3163,Z7564,Z3163,Z3163⟩⟩,⟨⟨Z654,Z5266,Z654,Z654⟩,⟨Z1856,(R (R Z6054 u21 21) u85 85),Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z7029,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3397,(R (R Z7668 u21 21) u85 85),Z3397,Z3397⟩⟩,⟨⟨Z1030,Z5401,Z1030,Z1030⟩,⟨(R u55 Z1996 55),(R (R Z6484 u21 21) u85 85),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2780,(R Z7161 u71 71),Z2780,Z2780⟩,⟨Z3665,(R Z7775 u99 99),Z3665,Z3665⟩⟩,⟨⟨(R u74 Z1347 74),Z5637,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2189,(R Z6724 u68 68),Z2189,Z2189⟩,⟨Z2997,Z7465,Z2997,Z2997⟩,Z3875⟩⟩,⟨⟨⟨Z378,Z5128,Z378,Z378⟩,⟨(R u32 Z1636 32),Z5846,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2409 48),(R Z6891 u71 71),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3211,(R Z7591 u83 83),Z3211,Z3211⟩⟩,⟨⟨Z721,Z5296,Z721,Z721⟩,⟨Z1911,(R Z6146 u71 71),Z1911,Z1911⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7089 u71 71),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3465,(R (R Z7697 u89 89) u99 99),Z3465,Z3465⟩⟩,⟨⟨Z1138,Z5456,Z1138,Z1138⟩,⟨(R u48 Z2047 48),Z6546,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u55 (R Z2813 u51 51) 55),Z7406,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,⟨Z3760,Z7800,Z3760,Z3760⟩⟩,⟨⟨(R u32 Z1425 32),Z5691,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2260 48),(R Z6785 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3034,Z7487,Z3034,Z3034⟩,Z4774⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z5172,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1656 96),Z5871,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7624 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5328,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1950,(R (R Z6354 u21 21) u85 85),Z1950,Z1950⟩,⟨Z2681,(R (R (R Z7111 u21 21) u71 71) u85 85),Z2681,Z2681⟩,⟨Z3559,(R Z7721 u89 89),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u119 119),Z5530,(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,⟨(R u9 Z2093 9),(R Z6596 u99 99),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R u49 Z2908 49),(R (R Z7427 u21 21) u85 85),(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z3810,Z7834,Z3810,Z3810⟩⟩,⟨⟨Z1508,Z5744,Z1508,Z1508⟩,⟨Z2314,(R (R Z6808 u68 68) u83 83),Z2314,Z2314⟩,⟨Z3077,(R (R Z7510 u21 21) u85 85),Z3077,Z3077⟩,Z4867⟩⟩⟩,⟨⟨⟨⟨Z267,Z5019,Z267,Z267⟩,⟨(R u96 Z1557 96),Z5785,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2345,(R Z6841 u68 68),Z2345,Z2345⟩,⟨Z3130,Z7543,Z3130,Z3130⟩⟩,⟨⟨(R u9 Z619 9),Z5206,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6006 u68 68),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2506 113),Z7009,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,(R (R (R Z7654 u21 21) u85 85) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5380,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1974,(R (R (R Z6460 u21 21) u85 85) u99 99),Z1974,Z1974⟩,⟨Z2754,(R (R Z7140 u71 71) u99 99),Z2754,Z2754⟩,⟨Z3639,Z7754,Z3639,Z3639⟩⟩,⟨⟨(R u9 Z1257 9),Z5576,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u74 Z2166 74),Z6684,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z2970 u50 50),Z7450,(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z3856⟩⟩,⟨⟨⟨Z320,Z5076,Z320,Z320⟩,⟨(R u96 Z1602 96),Z5819,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),(R Z6862 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3176,(R (R (R Z7570 u21 21) u83 83) u85 85),Z3176,Z3176⟩⟩,⟨⟨(R Z667 u73 73),Z5272,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1867 u68 68) u99 99),(R Z6110 u71 71),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u113 Z2558 113),(R (R Z7069 u71 71) u83 83),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3434,(R (R Z7673 u21 21) u85 85),Z3434,Z3434⟩⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z5406,(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨(R (R (R Z2026 u71 71) u99 99) u119 119),(R (R Z6492 u21 21) u85 85),(R (R (R Z2026 u71 71) u99 99) u119 119),(R (R (R Z2026 u71 71) u99 99) u119 119)⟩,⟨Z2784,(R Z7166 u71 71),Z2784,Z2784⟩,⟨Z3708,(R Z7781 u99 99),Z3708,Z3708⟩⟩,⟨⟨(R u74 Z1353 74),Z5648,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u75 Z2228 75),(R (R Z6741 u68 68) u71 71),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3005,Z7469,Z3005,Z3005⟩,Z3879⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5137,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1644 96),Z5852,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),(R Z6933 u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3234,(R (R Z7599 u83 83) u99 99),Z3234,Z3234⟩⟩,⟨⟨Z740,Z5301,Z740,Z740⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6302 u21 21) u85 85),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2664,(R Z7094 u71 71),Z2664,Z2664⟩,⟨Z3493,(R (R Z7703 u89 89) u99 99),Z3493,Z3493⟩⟩,⟨⟨(R Z1142 u85 85),Z5473,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2061 112),Z6564,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2878,(R (R (R Z7411 u21 21) u83 83) u85 85),Z2878,Z2878⟩,⟨Z3764,Z7809,Z3764,Z3764⟩⟩,⟨⟨(R u32 Z1432 32),Z5706,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2274 112),(R Z6790 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3046,(R (R Z7492 u83 83) u99 99),Z3046,Z3046⟩,Z4795⟩⟩,⟨⟨⟨(R u75 Z544 75),Z5181,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1723,Z5922,Z1723,Z1723⟩,⟨(R u112 Z2473 112),(R (R Z6975 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5334,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1955,(R (R (R Z6404 u21 21) u83 83) u85 85),Z1955,Z1955⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R (R Z7117 u21 21) u71 71) u85 85),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3566,(R Z7732 u89 89),Z3566,Z3566⟩⟩,⟨⟨(R u32 Z1206 32),Z5538,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2104 u33 33),Z6608,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u113 Z2921 113),(R (R Z7432 u21 21) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3823,Z7848,Z3823,Z3823⟩⟩,⟨⟨(R Z1516 u85 85),Z5748,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2326,(R (R (R Z6819 u21 21) u68 68) u85 85),Z2326,Z2326⟩,⟨Z3092,Z7523,Z3092,Z3092⟩,Z4885⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4902,Z159,Z159⟩,⟨(R u32 Z1530 32),Z5760,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2334,(R (R (R Z6824 u21 21) u68 68) u85 85),Z2334,Z2334⟩,⟨Z3105,Z7530,Z3105,Z3105⟩⟩,⟨⟨(R u75 (R u67 Z555 67) 75),Z5187,(R u75 (R u67 Z555 67) 75),(R u75 (R u67 Z555 67) 75)⟩,⟨Z1749,(R (R Z5960 u68 68) u71 71),Z1749,Z1749⟩,⟨(R u112 Z2478 112),(R Z6992 u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3328,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5353,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1960,(R Z6432 u83 83),Z1960,Z1960⟩,⟨(R u113 Z2724 113),(R (R Z7122 u71 71) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3613,(R Z7738 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u32 Z1216 32),Z5549,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6632,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2936 113),(R Z7437 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3829⟩⟩,⟨⟨⟨Z288,Z5052,Z288,Z288⟩,⟨(R u32 Z1574 32),Z5793,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),(R (R Z6848 u68 68) u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3147,Z7549,Z3147,Z3147⟩⟩,⟨⟨Z628,Z5242,Z628,Z628⟩,⟨Z1822,(R Z6020 u68 68),Z1822,Z1822⟩,⟨(R u113 Z2515 113),Z7015,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3382,(R (R Z7660 u21 21) u85 85),Z3382,Z3382⟩⟩,⟨⟨Z992,Z5391,Z992,Z992⟩,⟨Z1981,(R (R Z6466 u21 21) u85 85),Z1981,Z1981⟩,⟨Z2764,(R Z7146 u71 71),Z2764,Z2764⟩,⟨Z3649,Z7767,Z3649,Z3649⟩⟩,⟨⟨(R Z1276 u17 17),Z5586,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u74 Z2171 74),Z6708,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2988,(R Z7455 u99 99),Z2988,Z2988⟩,Z3863⟩⟩,⟨⟨⟨Z354,Z5086,Z354,Z354⟩,⟨Z1624,Z5832,Z1624,Z1624⟩,⟨(R u48 Z2402 48),(R Z6869 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3189,(R (R (R Z7577 u21 21) u83 83) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z680,Z5286,Z680,Z680⟩,⟨Z1873,(R (R (R Z6122 u21 21) u71 71) u85 85),Z1873,Z1873⟩,⟨Z2645,(R Z7074 u71 71),Z2645,Z2645⟩,⟨Z3454,(R (R Z7685 u21 21) u85 85),Z3454,Z3454⟩⟩,⟨⟨Z1113,Z5416,Z1113,Z1113⟩,⟨(R u48 Z2032 48),(R Z6512 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u55 Z2791 55),(R (R Z7399 u21 21) u85 85),(R u55 Z2791 55),(R u55 Z2791 55)⟩,⟨Z3716,(R Z7789 u99 99),Z3716,Z3716⟩⟩,⟨⟨Z1375,Z5670,Z1375,Z1375⟩,⟨(R u48 Z2247 48),(R (R Z6747 u68 68) u71 71),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3021 u51 51),Z7476,(R Z3021 u51 51),(R Z3021 u51 51)⟩,Z3885⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z5156,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1649 96),Z5863,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),Z6951,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3260,(R Z7610 u83 83),Z3260,Z3260⟩⟩,⟨⟨(R u75 Z762 75),Z5306,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1931,(R Z6314 u99 99),Z1931,Z1931⟩,⟨Z2674,(R (R Z7102 u71 71) u83 83),Z2674,Z2674⟩,⟨Z3501,(R Z7711 u89 89),Z3501,Z3501⟩⟩,⟨⟨Z1147,Z5487,Z1147,Z1147⟩,⟨(R u112 Z2071 112),(R Z6574 u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2893,(R Z7417 u83 83),Z2893,Z2893⟩,⟨Z3773,Z7818,Z3773,Z3773⟩⟩,⟨⟨(R u96 Z1452 96),Z5724,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),(R Z6796 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3051,(R (R Z7502 u21 21) u85 85),Z3051,Z3051⟩,Z4824⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4948,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1534 32),Z5767,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2338,(R (R Z6829 u68 68) u89 89),Z2338,Z2338⟩,⟨Z3109,(R Z7534 u99 99),Z3109,Z3109⟩⟩,⟨⟨Z565,Z5192,Z565,Z565⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z5984 u21 21) u68 68) u85 85),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2482 112),Z6998,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3337,(R (R Z7645 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z924,Z5362,Z924,Z924⟩,⟨Z1967,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1967,Z1967⟩,⟨Z2737,(R Z7130 u71 71),Z2737,Z2737⟩,⟨Z3618,Z7743,Z3618,Z3618⟩⟩,⟨⟨(R u96 Z1229 96),Z5563,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2144,Z6644,Z2144,Z2144⟩,⟨Z2953,(R Z7442 u89 89),Z2953,Z2953⟩,Z3842⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5061,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1579 32),Z5803,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),(R (R Z6853 u68 68) u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3155,Z7556,Z3155,Z3155⟩⟩,⟨⟨(R u9 Z637 9),Z5256,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1834,(R Z6028 u68 68),Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z7021,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3393,(R (R Z7665 u21 21) u85 85),Z3393,Z3393⟩⟩,⟨⟨Z1014,Z5396,Z1014,Z1014⟩,⟨Z1990,(R (R Z6473 u21 21) u85 85),Z1990,Z1990⟩,⟨Z2775,(R Z7152 u71 71),Z2775,Z2775⟩,⟨Z3660,(R Z7771 u99 99),Z3660,Z3660⟩⟩,⟨⟨Z1329,Z5624,Z1329,Z1329⟩,⟨(R u74 Z2180 74),(R Z6716 u68 68),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2994,(R Z7460 u99 99),Z2994,Z2994⟩,Z3870⟩⟩,⟨⟨⟨Z360,Z5108,Z360,Z360⟩,⟨(R u32 Z1632 32),Z5837,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2406 48),(R Z6877 u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3207,(R (R Z7585 u83 83) u89 89),Z3207,Z3207⟩⟩,⟨⟨(R u74 Z702 74),Z5292,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6136 u71 71) u99 99),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7086 u71 71) u99 99),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3460,(R Z7689 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z1133,Z5430,Z1133,Z1133⟩,⟨(R u48 Z2041 48),(R Z6536 u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u55 Z2807 55),Z7403,(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3756,(R Z7796 u99 99),Z3756,Z3756⟩⟩,⟨⟨(R u32 Z1418 32),Z5685,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2254 48),(R (R Z6782 u68 68) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3031,Z7481,Z3031,Z3031⟩,Z4762⟩⟩,⟨⟨⟨(R u74 Z504 74),Z5166,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1653 96),Z5867,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),(R Z6964 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7615 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z777,Z5311,Z777,Z777⟩,⟨Z1943,Z6340,Z1943,Z1943⟩,⟨Z2678,(R (R (R Z7108 u21 21) u71 71) u85 85),Z2678,Z2678⟩,⟨Z3515,(R Z7717 u89 89),Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z5525,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨Z2079,(R Z6582 u99 99),Z2079,Z2079⟩,⟨(R u49 Z2902 49),(R (R Z7424 u21 21) u85 85),(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨Z3795,Z7830,Z3795,Z3795⟩⟩,⟨⟨Z1482,Z5734,Z1482,Z1482⟩,⟨Z2307,(R Z6801 u68 68),Z2307,Z2307⟩,⟨Z3068,(R (R Z7506 u21 21) u85 85),Z3068,Z3068⟩,Z4860⟩⟩⟩,⟨⟨⟨⟨Z261,Z5001,Z261,Z261⟩,⟨(R u96 Z1548 96),Z5778,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2342,(R (R Z6834 u68 68) u89 89),Z2342,Z2342⟩,⟨Z3117,Z7539,Z3117,Z3117⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5202,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨Z1770,(R (R Z5996 u68 68) u99 99),Z1770,Z1770⟩,⟨(R u112 Z2487 112),(R Z7004 u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3352,(R (R Z7651 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5377,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1971,(R (R (R Z6457 u21 21) u85 85) u99 99),Z1971,Z1971⟩,⟨Z2748,(R (R Z7137 u71 71) u99 99),Z2748,Z2748⟩,⟨Z3633,Z7749,Z3633,Z3633⟩⟩,⟨⟨(R u96 Z1242 96),Z5571,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2159 u10 10),Z6668,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2965,Z7446,Z2965,Z2965⟩,Z3852⟩⟩,⟨⟨⟨Z308,Z5068,Z308,Z308⟩,⟨(R u96 Z1599 96),Z5813,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),(R Z6858 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3166,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z3166,Z3166⟩⟩,⟨⟨Z660,Z5267,Z660,Z660⟩,⟨Z1858,Z6084,Z1858,Z1858⟩,⟨(R u113 Z2555 113),Z7030,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3399,(R (R Z7670 u21 21) u85 85),Z3399,Z3399⟩⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5402,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R u55 Z1997 55),(R (R Z6485 u21 21) u85 85),(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z2781,(R Z7162 u71 71),Z2781,Z2781⟩,⟨Z3668,(R Z7776 u99 99),Z3668,Z3668⟩⟩,⟨⟨(R u74 Z1349 74),Z5643,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2203,(R (R (R (R Z6736 u21 21) u68 68) u71 71) u85 85),Z2203,Z2203⟩,⟨Z2998,Z7466,Z2998,Z2998⟩,Z3876⟩⟩,⟨⟨⟨Z379,Z5130,Z379,Z379⟩,⟨(R u32 Z1639 32),Z5848,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2410 48),(R Z6894 u71 71),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u55 Z3222 55),(R Z7594 u83 83),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z724,Z5297,Z724,Z724⟩,⟨(R Z1918 u97 97),(R Z6150 u71 71),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2659,(R Z7090 u71 71),Z2659,Z2659⟩,⟨Z3488,(R (R Z7699 u89 89) u99 99),Z3488,Z3488⟩⟩,⟨⟨Z1139,Z5459,Z1139,Z1139⟩,⟨(R u48 Z2048 48),Z6548,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2840,Z7408,Z2840,Z2840⟩,⟨Z3761,Z7803,Z3761,Z3761⟩⟩,⟨⟨(R u32 Z1426 32),Z5692,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2261 48),(R Z6786 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3035,Z7488,Z3035,Z3035⟩,Z4779⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5174,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1657 96),Z5872,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2465 48),(R (R Z6972 u21 21) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7630 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5330,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1951,Z6370,Z1951,Z1951⟩,⟨(R u55 (R u49 Z2682 49) 55),(R (R (R Z7112 u21 21) u71 71) u85 85),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,⟨Z3560,(R Z7726 u89 89),Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),Z5531,(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,⟨(R u9 Z2096 9),(R Z6600 u99 99),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u49 Z2910 49),(R (R Z7428 u21 21) u85 85),(R u49 Z2910 49),(R u49 Z2910 49)⟩,⟨Z3813,Z7836,Z3813,Z3813⟩⟩,⟨⟨(R (R Z1513 u85 85) u89 89),Z5745,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2315,(R (R (R Z6809 u68 68) u83 83) u99 99),Z2315,Z2315⟩,⟨Z3078,(R (R Z7511 u21 21) u85 85),Z3078,Z3078⟩,Z4875⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5020,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1558 96),Z5786,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2346,(R Z6842 u68 68),Z2346,Z2346⟩,⟨Z3131,Z7544,Z3131,Z3131⟩⟩,⟨⟨Z621,Z5211,Z621,Z621⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6008 u68 68),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2507 113),Z7010,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3372,(R (R (R Z7655 u21 21) u85 85) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5381,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1975,(R (R Z6461 u21 21) u85 85),Z1975,Z1975⟩,⟨(R Z2755 u50 50),(R (R Z7142 u71 71) u99 99),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3641,Z7757,Z3641,Z3641⟩⟩,⟨⟨(R u9 Z1260 9),Z5581,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2167,Z6688,Z2167,Z2167⟩,⟨(R Z2971 u50 50),Z7451,(R Z2971 u50 50),(R Z2971 u50 50)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5078,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1604 96),Z5824,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),(R Z6863 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3179,(R (R (R Z7571 u21 21) u83 83) u85 85),Z3179,Z3179⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5273,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1868 u68 68) u99 99),(R (R Z6117 u71 71) u83 83),(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨Z2574,(R (R (R Z7070 u21 21) u71 71) u85 85),Z2574,Z2574⟩,⟨Z3437,(R (R Z7675 u21 21) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5407,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R (R Z2027 u71 71) u119 119),(R Z6494 u89 89),(R (R Z2027 u71 71) u119 119),(R (R Z2027 u71 71) u119 119)⟩,⟨Z2785,(R Z7170 u71 71),Z2785,Z2785⟩,⟨Z3710,(R Z7782 u99 99),Z3710,Z3710⟩⟩,⟨⟨(R Z1355 u89 89),Z5649,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u75 Z2231 75),(R (R Z6742 u68 68) u71 71),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3006,Z7471,Z3006,Z3006⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5143,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u96 Z1645 96),Z5858,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),(R (R Z6934 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3249,(R (R Z7600 u83 83) u99 99),Z3249,Z3249⟩⟩,⟨⟨(R Z746 u11 11),Z5302,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6304 u21 21) u85 85),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2670,(R (R (R (R Z7095 u21 21) u71 71) u83 83) u85 85),Z2670,Z2670⟩,⟨Z3495,(R (R Z7704 u89 89) u99 99),Z3495,Z3495⟩⟩,⟨⟨(R Z1143 u85 85),Z5478,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u112 Z2064 112),Z6568,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2879,(R (R Z7412 u83 83) u89 89),Z2879,Z2879⟩,⟨Z3765,Z7810,Z3765,Z3765⟩⟩,⟨⟨(R u96 Z1440 96),Z5707,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2275 112),(R Z6791 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3047,(R Z7493 u83 83),Z3047,Z3047⟩,Z4802⟩⟩,⟨⟨⟨(R u75 Z545 75),Z5183,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5942,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R (R Z6976 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3318,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5336,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1956,(R (R Z6416 u83 83) u99 99),Z1956,Z1956⟩,⟨(R u55 (R u49 Z2693 49) 55),(R (R Z7118 u71 71) u89 89),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,⟨Z3569,(R Z7733 u99 99),Z3569,Z3569⟩⟩,⟨⟨(R u32 Z1209 32),Z5541,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2110,Z6612,Z2110,Z2110⟩,⟨(R u113 Z2924 113),(R (R Z7433 u21 21) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3824,Z7852,Z3824,Z3824⟩⟩,⟨⟨(R (R Z1517 u85 85) u89 89),Z5749,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2328,(R (R (R (R Z6820 u21 21) u68 68) u85 85) u99 99),Z2328,Z2328⟩,⟨Z3099,Z7524,Z3099,Z3099⟩,Z4887⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z4916,Z160,Z160⟩,⟨(R u32 Z1531 32),Z5764,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2335,(R (R (R Z6826 u21 21) u68 68) u85 85),Z2335,Z2335⟩,⟨Z3106,(R Z7531 u99 99),Z3106,Z3106⟩⟩,⟨⟨(R u75 (R u67 Z556 67) 75),Z5188,(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,⟨Z1750,(R Z5970 u68 68),Z1750,Z1750⟩,⟨(R u112 Z2479 112),Z6993,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3331,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5356,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1962,(R Z6438 u83 83),Z1962,Z1962⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R Z7123 u71 71) u89 89),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3615,(R Z7739 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u32 Z1218 32),Z5550,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6636,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2946,(R Z7438 u89 89),Z2946,Z2946⟩,Z3830⟩⟩,⟨⟨⟨Z289,Z5053,Z289,Z289⟩,⟨(R u32 Z1575 32),Z5794,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2359 48),(R (R Z6849 u68 68) u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3152,Z7551,Z3152,Z3152⟩⟩,⟨⟨(R u9 Z630 9),Z5248,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1824,(R Z6022 u68 68),Z1824,Z1824⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7016,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3384,(R (R Z7661 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨Z993,Z5393,Z993,Z993⟩,⟨Z1984,(R (R Z6468 u21 21) u85 85),Z1984,Z1984⟩,⟨Z2768,(R Z7147 u71 71),Z2768,Z2768⟩,⟨Z3651,Z7768,Z3651,Z3651⟩⟩,⟨⟨Z1307,Z5597,Z1307,Z1307⟩,⟨(R u74 Z2172 74),Z6710,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2991,(R Z7456 u99 99),Z2991,Z2991⟩,Z3866⟩⟩,⟨⟨⟨Z356,Z5087,Z356,Z356⟩,⟨(R u32 Z1627 32),Z5833,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2403 48),(R Z6871 u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3191,(R (R Z7578 u83 83) u89 89),Z3191,Z3191⟩⟩,⟨⟨(R Z694 u10 10),Z5287,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1874,(R (R (R Z6123 u21 21) u71 71) u85 85),Z1874,Z1874⟩,⟨Z2646,(R Z7079 u71 71),Z2646,Z2646⟩,⟨Z3455,(R (R Z7686 u21 21) u85 85),Z3455,Z3455⟩⟩,⟨⟨Z1114,Z5417,Z1114,Z1114⟩,⟨(R u48 Z2035 48),(R Z6516 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u55 Z2795 55),(R Z7400 u89 89),(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3719,(R Z7790 u99 99),Z3719,Z3719⟩⟩,⟨⟨(R Z1385 u11 11),Z5671,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2248 48),(R Z6779 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3023 u51 51),Z7477,(R Z3023 u51 51),(R Z3023 u51 51)⟩,Z3886⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5160,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1650 96),Z5864,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2435 112),Z6952,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R Z3261 u119 119),(R Z7611 u83 83),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u75 Z763 75),Z5307,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1932,Z6320,Z1932,Z1932⟩,⟨Z2675,(R (R Z7104 u71 71) u83 83),Z2675,Z2675⟩,⟨Z3505,(R Z7712 u89 89),Z3505,Z3505⟩⟩,⟨⟨Z1148,Z5505,Z1148,Z1148⟩,⟨(R u112 Z2073 112),(R Z6575 u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u49 Z2895 49),(R Z7418 u83 83),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3774,Z7820,Z3774,Z3774⟩⟩,⟨⟨(R u96 Z1457 96),Z5728,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),(R Z6798 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3052,(R (R (R Z7503 u21 21) u85 85) u99 99),Z3052,Z3052⟩,Z4837⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4950,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1535 32),Z5772,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2339,(R (R (R Z6830 u68 68) u89 89) u99 99),Z2339,Z2339⟩,⟨Z3111,(R Z7536 u99 99),Z3111,Z3111⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5194,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z5990 u68 68),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2483 112),(R Z7001 u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3339,(R (R Z7647 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z927,Z5368,Z927,Z927⟩,⟨Z1968,(R (R (R Z6452 u21 21) u85 85) u89 89),Z1968,Z1968⟩,⟨Z2742,(R Z7131 u71 71),Z2742,Z2742⟩,⟨Z3619,Z7745,Z3619,Z3619⟩⟩,⟨⟨(R u96 Z1232 96),Z5564,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2150,Z6656,Z2150,Z2150⟩,⟨Z2958,(R Z7443 u89 89),Z2958,Z2958⟩,Z3847⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5062,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1580 32),Z5807,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),(R (R Z6854 u68 68) u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3156,Z7558,Z3156,Z3156⟩⟩,⟨⟨Z647,Z5257,Z647,Z647⟩,⟨Z1843,(R Z6030 u71 71),Z1843,Z1843⟩,⟨(R u113 Z2552 113),Z7022,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3394,(R (R Z7666 u21 21) u85 85),Z3394,Z3394⟩⟩,⟨⟨Z1015,Z5397,Z1015,Z1015⟩,⟨(R u55 Z1993 55),(R (R Z6476 u21 21) u85 85),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2776,(R Z7153 u71 71),Z2776,Z2776⟩,⟨Z3661,(R Z7773 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R Z1330 u10 10),Z5628,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2182 74),(R (R (R Z6719 u21 21) u68 68) u85 85),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2995,Z7461,Z2995,Z2995⟩,Z3873⟩⟩,⟨⟨⟨Z372,Z5109,Z372,Z372⟩,⟨(R u32 Z1634 32),Z5841,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2407 48),(R Z6882 u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3208,(R (R Z7586 u83 83) u89 89),Z3208,Z3208⟩⟩,⟨⟨Z706,Z5293,Z706,Z706⟩,⟨Z1899,(R Z6140 u71 71),Z1899,Z1899⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7087 u71 71),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3462,(R Z7690 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z1134,Z5445,Z1134,Z1134⟩,⟨(R u48 Z2044 48),Z6540,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u55 (R Z2808 u51 51) 55),Z7404,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,⟨Z3758,Z7797,Z3758,Z3758⟩⟩,⟨⟨(R u32 Z1419 32),Z5686,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2255 48),(R Z6783 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3032,Z7482,Z3032,Z3032⟩,Z4764⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5168,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1654 96),Z5869,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),(R Z6968 u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7616 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5312,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1945,Z6342,Z1945,Z1945⟩,⟨Z2679,(R (R (R (R Z7109 u21 21) u71 71) u85 85) u99 99),Z2679,Z2679⟩,⟨Z3528,(R Z7718 u89 89),Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5526,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z2083,(R Z6584 u99 99),Z2083,Z2083⟩,⟨(R u49 Z2904 49),(R (R (R Z7425 u21 21) u85 85) u99 99),(R u49 Z2904 49),(R u49 Z2904 49)⟩,⟨Z3799,Z7831,Z3799,Z3799⟩⟩,⟨⟨Z1485,Z5739,Z1485,Z1485⟩,⟨Z2309,(R (R (R (R Z6806 u21 21) u68 68) u83 83) u85 85),Z2309,Z2309⟩,⟨Z3074,(R (R Z7507 u21 21) u85 85),Z3074,Z3074⟩,Z4863⟩⟩⟩,⟨⟨⟨⟨Z262,Z5007,Z262,Z262⟩,⟨(R u96 Z1549 96),Z5782,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2343,(R (R Z6836 u68 68) u89 89),Z2343,Z2343⟩,⟨Z3121,Z7540,Z3121,Z3121⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5203,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z5998 u68 68),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u49 Z2499 49),(R Z7006 u99 99),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3353,(R (R (R Z7652 u21 21) u85 85) u99 99),Z3353,Z3353⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5378,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1972,(R (R (R Z6458 u21 21) u85 85) u99 99),Z1972,Z1972⟩,⟨Z2749,(R (R Z7138 u71 71) u99 99),Z2749,Z2749⟩,⟨Z3635,Z7751,Z3635,Z3635⟩⟩,⟨⟨(R u96 Z1245 96),Z5574,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2162 u10 10),Z6672,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2967 u50 50),Z7447,(R Z2967 u50 50),(R Z2967 u50 50)⟩,Z3854⟩⟩,⟨⟨⟨Z309,Z5069,Z309,Z309⟩,⟨(R u96 Z1600 96),Z5815,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),(R Z6860 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3167,(R (R (R Z7568 u21 21) u83 83) u85 85),Z3167,Z3167⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5269,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R Z1865 u99 99),Z6092,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u113 Z2556 113),Z7034,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3432,(R (R Z7671 u21 21) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R Z1037 u83 83),Z5403,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R (R Z2024 u99 99) u119 119),(R (R Z6486 u21 21) u85 85),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z2782,(R Z7164 u71 71),Z2782,Z2782⟩,⟨Z3672,(R Z7777 u99 99),Z3672,Z3672⟩⟩,⟨⟨(R u74 Z1350 74),Z5646,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2214 u11 11),(R (R (R Z6737 u68 68) u71 71) u89 89),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z2999,Z7467,Z2999,Z2999⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z5131,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R u32 Z1642 32),Z5849,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),(R Z6895 u71 71),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3224,(R (R Z7597 u83 83) u99 99),Z3224,Z3224⟩⟩,⟨⟨Z738,Z5298,Z738,Z738⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6160 u71 71),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2662,(R Z7092 u71 71),Z2662,Z2662⟩,⟨Z3489,(R (R Z7700 u89 89) u99 99),Z3489,Z3489⟩⟩,⟨⟨Z1140,Z5464,Z1140,Z1140⟩,⟨(R u48 Z2050 48),Z6552,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u55 Z2841 55),Z7409,(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3762,Z7805,Z3762,Z3762⟩⟩,⟨⟨(R u32 Z1430 32),Z5701,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2269 112),(R Z6787 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3041,(R (R (R Z7489 u21 21) u83 83) u85 85),Z3041,Z3041⟩,Z4789⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5177,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1658 96),Z5879,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),(R (R (R Z6973 u21 21) u85 85) u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5332,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1953,Z6380,Z1953,Z1953⟩,⟨(R u49 Z2686 49),(R (R (R Z7113 u21 21) u71 71) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3561,(R Z7730 u89 89),Z3561,Z3561⟩⟩,⟨⟨(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119),Z5534,(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119),(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119)⟩,⟨(R u9 Z2099 9),Z6604,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R u49 Z2911 49),(R (R Z7429 u21 21) u85 85),(R u49 Z2911 49),(R u49 Z2911 49)⟩,⟨Z3820,Z7842,Z3820,Z3820⟩⟩,⟨⟨(R (R Z1514 u85 85) u89 89),Z5746,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2317,(R (R Z6811 u68 68) u83 83),Z2317,Z2317⟩,⟨Z3080,(R (R Z7513 u89 89) u99 99),Z3080,Z3080⟩,Z4881⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5028,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1559 96),Z5787,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2347,(R Z6843 u68 68),Z2347,Z2347⟩,⟨Z3132,Z7545,Z3132,Z3132⟩⟩,⟨⟨Z622,Z5217,Z622,Z622⟩,⟨Z1818,(R Z6010 u68 68),Z1818,Z1818⟩,⟨(R u113 Z2508 113),Z7011,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,(R (R (R Z7657 u21 21) u85 85) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5386,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1976,(R (R Z6462 u21 21) u85 85),Z1976,Z1976⟩,⟨(R Z2756 u50 50),(R (R Z7143 u71 71) u99 99),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3642,Z7758,Z3642,Z3642⟩⟩,⟨⟨(R u9 Z1264 9),Z5582,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨Z2168,Z6702,Z2168,Z2168⟩,⟨Z2984,Z7452,Z2984,Z2984⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5080,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1605 96),Z5826,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),(R Z6864 u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3181,(R (R (R Z7573 u21 21) u83 83) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5275,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1869 u68 68) u99 99),(R (R Z6118 u71 71) u83 83),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u113 Z2603 113),(R (R Z7071 u71 71) u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3439,(R (R Z7677 u21 21) u85 85),Z3439,Z3439⟩⟩,⟨⟨(R Z1041 u68 68),Z5409,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R (R Z2028 u71 71) u99 99) u119 119),(R Z6496 u89 89),(R (R (R Z2028 u71 71) u99 99) u119 119),(R (R (R Z2028 u71 71) u99 99) u119 119)⟩,⟨Z2786,(R Z7171 u71 71),Z2786,Z2786⟩,⟨Z3712,(R Z7784 u99 99),Z3712,Z3712⟩⟩,⟨⟨Z1360,Z5651,Z1360,Z1360⟩,⟨(R u75 Z2234 75),(R (R Z6743 u68 68) u71 71),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3009,Z7472,Z3009,Z3009⟩,Z3881⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5146,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1646 96),Z5859,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),(R Z6937 u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3250,(R (R Z7602 u83 83) u99 99),Z3250,Z3250⟩⟩,⟨⟨(R Z747 u11 11),Z5303,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1924,(R Z6308 u89 89),Z1924,Z1924⟩,⟨Z2671,(R (R (R Z7096 u71 71) u83 83) u89 89),Z2671,Z2671⟩,⟨Z3496,(R Z7706 u89 89),Z3496,Z3496⟩⟩,⟨⟨(R Z1144 u85 85),Z5480,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u112 Z2065 112),(R Z6570 u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2890 u119 119),(R Z7413 u83 83),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3767,Z7811,Z3767,Z3767⟩⟩,⟨⟨(R u96 Z1444 96),Z5712,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2279 112),(R Z6792 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3048,(R Z7494 u83 83),Z3048,Z3048⟩,Z4803⟩⟩,⟨⟨⟨(R u75 (R u67 Z546 67) 75),Z5184,(R u75 (R u67 Z546 67) 75),(R u75 (R u67 Z546 67) 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5946,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R (R Z6979 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3320,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3320,Z3320⟩⟩,⟨⟨Z883,Z5337,Z883,Z883⟩,⟨Z1957,(R Z6418 u83 83),Z1957,Z1957⟩,⟨(R u49 Z2698 49),(R (R (R Z7119 u71 71) u89 89) u99 99),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3572,(R Z7734 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u32 Z1210 32),Z5543,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2115,Z6620,Z2115,Z2115⟩,⟨(R u113 Z2927 113),(R Z7434 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3826⟩,⟨⟨(R (R Z1518 u85 85) u89 89),Z5751,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2330,(R (R (R Z6821 u21 21) u68 68) u85 85),Z2330,Z2330⟩,⟨Z3101,Z7525,Z3101,Z3101⟩,Z4888⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z4932,Z161,Z161⟩,⟨(R u32 Z1532 32),Z5765,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2336,(R (R (R Z6827 u21 21) u68 68) u85 85),Z2336,Z2336⟩,⟨Z3107,(R Z7532 u99 99),Z3107,Z3107⟩⟩,⟨⟨(R u75 (R u67 Z558 67) 75),Z5189,(R u75 (R u67 Z558 67) 75),(R u75 (R u67 Z558 67) 75)⟩,⟨Z1752,(R (R (R Z5981 u21 21) u68 68) u85 85),Z1752,Z1752⟩,⟨(R u112 Z2480 112),Z6994,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3333,(R (R (R Z7643 u21 21) u85 85) u99 99),Z3333,Z3333⟩⟩,⟨⟨Z920,Z5359,Z920,Z920⟩,⟨Z1963,(R Z6440 u83 83),Z1963,Z1963⟩,⟨Z2734,(R (R Z7125 u71 71) u89 89),Z2734,Z2734⟩,⟨Z3616,(R Z7740 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u32 Z1219 32),Z5558,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6641,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2947,(R Z7439 u89 89),Z2947,Z2947⟩,Z3831⟩⟩,⟨⟨⟨Z293,Z5055,Z293,Z293⟩,⟨(R u32 Z1577 32),Z5795,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),(R (R Z6850 u68 68) u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3153,Z7552,Z3153,Z3153⟩⟩,⟨⟨(R u9 Z631 9),Z5250,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1828,(R Z6024 u68 68),Z1828,Z1828⟩,⟨(R u113 Z2549 113),Z7017,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3385,(R (R Z7662 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z999,Z5394,Z999,Z999⟩,⟨Z1988,(R (R Z6469 u21 21) u85 85),Z1988,Z1988⟩,⟨Z2770,(R Z7150 u71 71),Z2770,Z2770⟩,⟨Z3656,(R Z7769 u99 99),Z3656,Z3656⟩⟩,⟨⟨Z1312,Z5603,Z1312,Z1312⟩,⟨(R u74 Z2177 74),Z6712,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2992,(R Z7458 u99 99),Z2992,Z2992⟩,Z3868⟩⟩,⟨⟨⟨Z357,Z5092,Z357,Z357⟩,⟨(R u32 Z1628 32),Z5834,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),(R Z6873 u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3205,(R (R Z7581 u83 83) u89 89),Z3205,Z3205⟩⟩,⟨⟨Z695,Z5290,Z695,Z695⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z6124 u21 21) u71 71) u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2647,(R (R (R Z7083 u21 21) u71 71) u85 85),Z2647,Z2647⟩,⟨Z3456,(R (R Z7687 u21 21) u85 85),Z3456,Z3456⟩⟩,⟨⟨(R Z1119 u21 21),Z5423,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u48 Z2038 48),(R Z6524 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u55 Z2796 55),Z7401,(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3733,(R Z7794 u99 99),Z3733,Z3733⟩⟩,⟨⟨(R u75 Z1405 75),Z5679,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2249 48),(R (R Z6780 u68 68) u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3025 u51 51),Z7478,(R Z3025 u51 51),(R Z3025 u51 51)⟩,Z4758⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5164,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1651 96),Z5865,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z6959 u21 21) u83 83) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R Z3262 u119 119),(R Z7612 u83 83),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u75 Z769 75),Z5308,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1934,Z6324,Z1934,Z1934⟩,⟨Z2676,(R (R Z7106 u71 71) u83 83),Z2676,Z2676⟩,⟨Z3506,(R Z7715 u89 89),Z3506,Z3506⟩⟩,⟨⟨(R u55 Z1155 55),Z5507,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u112 Z2074 112),(R Z6578 u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u49 Z2898 49),(R Z7420 u83 83),(R u49 Z2898 49),(R u49 Z2898 49)⟩,⟨Z3793,Z7824,Z3793,Z3793⟩⟩,⟨⟨(R u96 Z1458 96),Z5731,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2295,(R Z6799 u68 68),Z2295,Z2295⟩,⟨Z3054,(R (R Z7504 u21 21) u85 85),Z3054,Z3054⟩,Z4848⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4957,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1546 96),Z5773,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2340,(R (R Z6831 u68 68) u89 89),Z2340,Z2340⟩,⟨Z3114,(R Z7537 u99 99),Z3114,Z3114⟩⟩,⟨⟨(R Z590 u11 11),Z5198,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z5992 u68 68),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2484 112),(R Z7002 u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3341,(R (R Z7649 u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5374,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1969,(R (R Z6453 u21 21) u85 85),Z1969,Z1969⟩,⟨Z2743,(R Z7134 u71 71),Z2743,Z2743⟩,⟨Z3620,Z7746,Z3620,Z3620⟩⟩,⟨⟨(R u96 Z1238 96),Z5565,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2153,Z6662,Z2153,Z2153⟩,⟨Z2959,(R Z7444 u99 99),Z2959,Z2959⟩,Z3848⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5066,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1581 32),Z5810,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),(R Z6856 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3157,Z7560,Z3157,Z3157⟩⟩,⟨⟨Z648,Z5263,Z648,Z648⟩,⟨Z1844,(R (R Z6053 u21 21) u85 85),Z1844,Z1844⟩,⟨(R u113 Z2553 113),Z7025,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3395,(R (R Z7667 u21 21) u85 85),Z3395,Z3395⟩⟩,⟨⟨Z1028,Z5399,Z1028,Z1028⟩,⟨(R u55 Z1994 55),(R (R Z6481 u21 21) u85 85),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2779,(R Z7155 u71 71),Z2779,Z2779⟩,⟨Z3663,(R Z7774 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R Z1333 u10 10),Z5631,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2183,(R (R Z6722 u68 68) u99 99),Z2183,Z2183⟩,⟨Z2996,Z7462,Z2996,Z2996⟩,Z3874⟩⟩,⟨⟨⟨Z377,Z5113,Z377,Z377⟩,⟨(R u32 Z1635 32),Z5842,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2408 48),(R (R (R Z6889 u21 21) u71 71) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3210,(R Z7590 u83 83),Z3210,Z3210⟩⟩,⟨⟨(R u74 Z715 74),Z5294,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1905,(R Z6142 u71 71),Z1905,Z1905⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7088 u71 71),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3463,(R Z7694 u89 89),Z3463,Z3463⟩⟩,⟨⟨Z1137,Z5453,Z1137,Z1137⟩,⟨(R u48 Z2045 48),Z6542,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z7405,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,⟨Z3759,Z7798,Z3759,Z3759⟩⟩,⟨⟨(R u32 Z1420 32),Z5689,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),(R (R Z6784 u68 68) u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3033,Z7486,Z3033,Z3033⟩,Z4768⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5170,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1655 96),Z5870,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),(R Z6970 u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7617 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5317,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1946,(R (R Z6353 u21 21) u85 85),Z1946,Z1946⟩,⟨Z2680,(R (R (R Z7110 u21 21) u71 71) u85 85),Z2680,Z2680⟩,⟨Z3531,(R Z7720 u89 89),Z3531,Z3531⟩⟩,⟨⟨(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119),Z5529,(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119),(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119)⟩,⟨Z2084,(R Z6592 u99 99),Z2084,Z2084⟩,⟨(R u49 Z2907 49),(R (R Z7426 u21 21) u85 85),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3800,Z7832,Z3800,Z3800⟩⟩,⟨⟨Z1502,Z5743,Z1502,Z1502⟩,⟨Z2312,(R (R (R Z6807 u68 68) u83 83) u89 89),Z2312,Z2312⟩,⟨Z3075,(R (R Z7509 u21 21) u85 85),Z3075,Z3075⟩,Z4864⟩⟩⟩,⟨⟨⟨⟨Z263,Z5013,Z263,Z263⟩,⟨(R u96 Z1556 96),Z5784,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2344,(R (R Z6837 u68 68) u89 89),Z2344,Z2344⟩,⟨Z3126,Z7541,Z3126,Z3126⟩⟩,⟨⟨Z618,Z5204,Z618,Z618⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6002 u68 68),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7008 u99 99),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3357,(R (R (R Z7653 u21 21) u85 85) u99 99),Z3357,Z3357⟩⟩,⟨⟨Z941,Z5379,Z941,Z941⟩,⟨Z1973,(R (R (R Z6459 u21 21) u85 85) u99 99),Z1973,Z1973⟩,⟨Z2750,(R (R Z7139 u71 71) u99 99),Z2750,Z2750⟩,⟨Z3637,Z7753,Z3637,Z3637⟩⟩,⟨⟨(R u96 Z1247 96),Z5575,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2164,Z6680,Z2164,Z2164⟩,⟨(R Z2968 u50 50),Z7448,(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z3855⟩⟩,⟨⟨⟨Z310,Z5072,Z310,Z310⟩,⟨(R u96 Z1601 96),Z5816,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),(R Z6861 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3175,(R (R (R (R Z7569 u21 21) u83 83) u85 85) u99 99),Z3175,Z3175⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5271,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R Z1866 u68 68) u99 99),Z6100,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u113 Z2557 113),(R Z7068 u71 71),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3433,(R (R Z7672 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z5404,(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨(R (R Z2025 u71 71) u99 99),(R (R Z6488 u21 21) u85 85),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨Z2783,(R Z7165 u71 71),Z2783,Z2783⟩,⟨Z3703,(R Z7779 u99 99),Z3703,Z3703⟩⟩,⟨⟨(R u74 Z1352 74),Z5647,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u75 Z2219 75),(R (R Z6740 u68 68) u71 71),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3000,Z7468,Z3000,Z3000⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z5134,(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R u96 Z1643 96),Z5851,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),Z6932,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u55 Z3228 55),(R (R Z7598 u83 83) u99 99),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z739,Z5299,Z739,Z739⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6301 u21 21) u85 85),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2663,(R Z7093 u71 71),Z2663,Z2663⟩,⟨Z3491,(R (R Z7702 u89 89) u99 99),Z3491,Z3491⟩⟩,⟨⟨Z1141,Z5472,Z1141,Z1141⟩,⟨(R u112 Z2058 112),Z6560,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2866,Z7410,Z2866,Z2866⟩,⟨Z3763,Z7807,Z3763,Z3763⟩⟩,⟨⟨(R u32 Z1431 32),Z5704,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2273 112),(R Z6788 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3043,(R Z7491 u83 83),Z3043,Z3043⟩,Z4791⟩⟩,⟨⟨⟨(R u75 (R u67 Z543 67) 75),Z5179,(R u75 (R u67 Z543 67) 75),(R u75 (R u67 Z543 67) 75)⟩,⟨Z1712,Z5914,Z1712,Z1712⟩,⟨(R u112 Z2472 112),(R (R Z6974 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R (R Z7634 u21 21) u85 85) u89 89) u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5333,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1954,(R (R (R Z6402 u21 21) u83 83) u85 85),Z1954,Z1954⟩,⟨(R u49 Z2687 49),(R (R (R Z7115 u21 21) u71 71) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3564,(R Z7731 u89 89),Z3564,Z3564⟩⟩,⟨⟨Z1201,Z5537,Z1201,Z1201⟩,⟨(R u9 Z2102 9),Z6606,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R u49 Z2913 49),(R (R Z7431 u21 21) u85 85),(R u49 Z2913 49),(R u49 Z2913 49)⟩,⟨Z3821,Z7847,Z3821,Z3821⟩⟩,⟨⟨(R Z1515 u89 89),Z5747,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2318,(R (R (R (R Z6818 u21 21) u68 68) u85 85) u89 89),Z2318,Z2318⟩,⟨Z3081,(R Z7522 u99 99),Z3081,Z3081⟩,Z4882⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5041,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1560 96),Z5788,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2349 48),(R Z6845 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3133,Z7546,Z3133,Z3133⟩⟩,⟨⟨(R u9 Z624 9),Z5225,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1819,(R Z6012 u68 68),Z1819,Z1819⟩,⟨(R u113 Z2511 113),Z7013,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3378,(R (R (R Z7658 u21 21) u85 85) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z989,Z5389,Z989,Z989⟩,⟨Z1977,(R (R Z6464 u21 21) u85 85),Z1977,Z1977⟩,⟨(R Z2757 u50 50),(R (R Z7144 u71 71) u99 99),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3644,Z7762,Z3644,Z3644⟩⟩,⟨⟨(R u9 Z1266 9),Z5583,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u74 Z2169 74),Z6704,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2985,(R Z7453 u99 99),Z2985,Z2985⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5081,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1607 96),Z5827,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),(R Z6866 u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3182,(R (R (R Z7575 u21 21) u83 83) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z671,Z5280,Z671,Z671⟩,⟨(R Z1870 u68 68),(R (R Z6119 u71 71) u83 83),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R (R Z2626 u83 83) u99 99) u119 119),(R Z7072 u71 71),(R (R (R Z2626 u83 83) u99 99) u119 119),(R (R (R Z2626 u83 83) u99 99) u119 119)⟩,⟨Z3451,(R (R Z7679 u21 21) u85 85),Z3451,Z3451⟩⟩,⟨⟨Z1095,Z5413,Z1095,Z1095⟩,⟨(R (R (R Z2029 u71 71) u99 99) u119 119),(R (R Z6500 u89 89) u99 99),(R (R (R Z2029 u71 71) u99 99) u119 119),(R (R (R Z2029 u71 71) u99 99) u119 119)⟩,⟨(R u55 Z2789 55),(R Z7172 u71 71),(R u55 Z2789 55),(R u55 Z2789 55)⟩,⟨Z3713,(R Z7785 u99 99),Z3713,Z3713⟩⟩,⟨⟨Z1362,Z5653,Z1362,Z1362⟩,⟨(R Z2236 u99 99),(R (R Z6745 u68 68) u71 71),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3018,Z7473,Z3018,Z3018⟩,Z3882⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z5147,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1647 96),Z5861,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2432 112),(R (R Z6947 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3253,(R Z7605 u83 83),Z3253,Z3253⟩⟩,⟨⟨Z748,Z5304,Z748,Z748⟩,⟨Z1927,Z6310,Z1927,Z1927⟩,⟨Z2672,(R (R (R Z7098 u71 71) u83 83) u99 99),Z2672,Z2672⟩,⟨Z3498,(R Z7707 u89 89),Z3498,Z3498⟩⟩,⟨⟨(R Z1145 u85 85),Z5484,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u112 Z2067 112),(R Z6572 u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2891 u119 119),(R (R Z7414 u83 83) u99 99),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3769,Z7816,Z3769,Z3769⟩⟩,⟨⟨(R u96 Z1446 96),Z5715,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2281 112),(R (R (R Z6794 u21 21) u68 68) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3049,(R Z7498 u83 83),Z3049,Z3049⟩,Z4816⟩⟩,⟨⟨⟨(R u75 (R u67 Z547 67) 75),Z5185,(R u75 (R u67 Z547 67) 75),(R u75 (R u67 Z547 67) 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z5956 u68 68),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3322,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3322,Z3322⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5338,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1958,(R Z6422 u83 83),Z1958,Z1958⟩,⟨(R u113 Z2712 113),(R (R Z7120 u71 71) u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3575,(R Z7735 u99 99),Z3575,Z3575⟩⟩,⟨⟨(R u32 Z1212 32),Z5547,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2121,Z6624,Z2121,Z2121⟩,⟨(R u113 Z2930 113),(R (R Z7435 u89 89) u99 99),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3827⟩,⟨⟨(R u32 Z1522 32),Z5757,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2331,(R (R (R Z6822 u21 21) u68 68) u85 85),Z2331,Z2331⟩,⟨Z3103,Z7526,Z3103,Z3103⟩,Z4899⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26136 ok26136)
