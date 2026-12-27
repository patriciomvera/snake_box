import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s13692 : Store4 := (node (node (node (node (node (lf 122889) (lf 13490512009) (lf 69826975227999) (lf 8043708269816829296716)) (node (lf 50029859676187) (lf 135254830153943) (lf 3227987) (lf 10805198870)) (node (lf 846773498580074636) (lf 2105565) (lf 9371864807339775852568) (lf 1157560360539963508)) (node (lf 4094124085) (lf 8121131093) (lf 9150422816960100646942) (lf 1098968476816801818))) (node (node (lf 109961364504713) (lf 14832738507) (lf 2105585) (lf 9298276037806919712880)) (node (lf 34636696838159) (lf 67626341195803) (lf 3441009) (lf 17247862810)) (node (lf 7583703057) (lf 1892519) (lf 9297870667660967264284) (lf 738668406630465550)) (node (lf 4228341791) (lf 69827109511223) (lf 8043618178033072422952) (lf 1098989367538040858))) (node (node (lf 43433863553039) (lf 131405532684431) (lf 3473689) (lf 141296640294924)) (node (lf 99517413531813) (lf 6241820701) (lf 3391869) (lf 1125991177113255974)) (node (lf 16443154597) (lf 136355549610152) (lf 8043618171436002656284) (lf 90162369609750)) (node (lf 499761) (lf 66528440393817) (lf 9298276001523035996206) (lf 91266713272358))) (node (node (lf 1482909) (lf 14027432081) (lf 3424565) (lf 1098966829294845966)) (node (lf 11342766245) (lf 8523603999) (lf 8043492064049366286352) (lf 1157562556476244038)) (node (lf 8120639541) (lf 140203773452495) (lf 6862963501421172195358) (lf 91266713174038)) (node (lf 1671368) (lf 1144052860663513274) (lf 9150566945342316298294) (lf 1671368)))) (node (node (node (lf 188431) (lf 1486237360290627659) (lf 140204578889967) (lf 9372062994310682837068)) (node (lf 33537051025421) (lf 5973385241) (lf 3359067) (lf 130852689133590)) (node (lf 12819226791) (lf 1777825) (lf 6420178592157042720796) (lf 738665108095549448)) (node (lf 8389107765) (lf 68727329169461) (lf 9371864810638310735902) (lf 91266713174042))) (node (node (lf 24740957921293) (lf 61028197556295) (lf 3449251) (lf 88520216551438)) (node (lf 999903581619609742) (lf 67626072629275) (lf 3539313) (lf 1157533966891794468)) (node (lf 11879686313) (lf 16577781927) (lf 8043555121041219354652) (lf 78072573542414)) (node (lf 8523341871) (lf 140204444672243) (lf 9371864818334892130348) (lf 137447141638170))) (node (node (lf 95668115996815) (lf 8781650092566125265038) (lf 3391773) (lf 141296773808142)) (node (lf 1368103) (lf 14832853197) (lf 3506557) (lf 141303216980018)) (node (lf 65424633258007) (lf 62129722466349) (lf 9371783744745506291740) (lf 891802890870751254)) (node (lf 1564833) (lf 13872528070710125068344) (lf 9298086853637220974644) (lf 9076689888258703278118))) (node (node (lf 14295670937) (lf 1744981) (lf 3440961) (lf 1125988427059118094)) (node (lf 12416524453) (lf 14967038159) (lf 9371864802941729341456) (lf 17247862866)) (node (lf 12416639157) (lf 1144046262788341934) (lf 6862999530218191224862) (lf 1125991174495322134)) (node (lf 1468220762757857351) (lf 2072701) (lf 9372062982216054931510) (lf 1468220762757857351)))) (node (node (node (lf 581655) (lf 120410416455883) (lf 2105473) (lf 9298122896727891165262)) (node (lf 10478164998020239958028) (lf 14564384981) (lf 3440993) (lf 135250735710230)) (node (lf 16040452239) (lf 1990887) (lf 7379409283991684235292) (lf 891787497707880456)) (node (lf 12685107381) (lf 139104933028021) (lf 8043744273325080887326) (lf 135247849472026))) (node (node (lf 112711552868493) (lf 114912858300615) (lf 3383707) (lf 88519813021704)) (node (lf 270365) (lf 1126021967399051466) (lf 3408249) (lf 891803996489564198)) (node (lf 168229171789875) (lf 16712081609) (lf 6863008536317934354460) (lf 1125977980355690510)) (node (lf 12819325087) (lf 140204310421719) (lf 9372080991117006307372) (lf 747687705345048612))) (node (node (lf 113261375897743) (lf 7583965257) (lf 3424553) (lf 141296774037518)) (node (lf 126455515512999) (lf 6376087639) (lf 3441023) (lf 1157536168196784198)) (node (lf 135802102669479) (lf 69826572574767) (lf 8043744272225569259548) (lf 1071946878649925654)) (node (lf 1515697) (lf 69827377979483) (lf 9371846809433940754486) (lf 1071947978162143270))) (node (node (lf 47830836387863) (lf 2007253) (lf 3547567) (lf 91270269943830)) (node (lf 1425580) (lf 1056857) (lf 9298275985030361579536) (lf 141303216980076)) (node (lf 16711622837) (lf 1153054011731607728) (lf 9371765731446508404766) (lf 134148204101654)) (node (lf 126457663258823) (lf 68727329366109) (lf 8043708259921224646714) (lf 126457663258823)))) (node (node (node (lf 22541666230281) (lf 1679437) (lf 1056881) (lf 9372026969911710318676)) (node (lf 52228882915351) (lf 16711885001) (lf 3539297) (lf 90170758299674)) (node (lf 3288719377) (lf 958501) (lf 7895918118056491204636) (lf 747672312182259720)) (node (lf 12684992669) (lf 1117027414004367540) (lf 9371927861033094037534) (lf 108858899480602))) (node (node (lf 918828892453732493) (lf 113813078204559) (lf 3490065) (lf 1157555955245629448)) (node (lf 1319069) (lf 6241869909) (lf 3506553) (lf 141298385125414)) (node (lf 11363716799950966136882) (lf 136355549855944) (lf 7379535384781250838556) (lf 747675610717143054)) (node (lf 12819226783) (lf 140204310192311) (lf 9297996778346138517550) (lf 891802893421166628))) (node (node (lf 7674638256168252833928) (lf 14027448521) (lf 3195187) (lf 141296774299662)) (node (lf 10920724719606218129416) (lf 8523604055) (lf 5829873768000938803216) (lf 1157555959406379078)) (node (lf 135252682408119) (lf 140203907735783) (lf 9371927859933582409756) (lf 91262820859926)) (node (lf 2105521) (lf 1702428837122097210) (lf 9371873831031705026614) (lf 909835983628353606))) (node (node (lf 84628054252200188107210760) (lf 65426781003799) (lf 3244363) (lf 108862456250390)) (node (lf 59926403915789) (lf 1827033) (lf 6862900447727854010392) (lf 137449758998636)) (node (lf 67624193450011) (lf 2007157) (lf 7822257243650597011486) (lf 909817289648668698)) (node (lf 14027399367) (lf 114852675792886373586534460) (lf 9150566947541339553850) (lf 14027399367))))) (node (node (node (node (lf 188425) (lf 1777865) (lf 115457138711704186634747966) (lf 9371900864724097204300)) (node (lf 50031738724379) (lf 1108007568621101254) (lf 3293523) (lf 17247649814)) (node (lf 1433647) (lf 1810593) (lf 9372026936926361485336) (lf 1126035157578367094)) (node (lf 4094124061) (lf 8121131061) (lf 9297996769550045495326) (lf 1107975676205760538))) (node (node (lf 109962438312073) (lf 13758980237) (lf 3219847) (lf 9372063014101892137072)) (node (lf 52231030431767) (lf 67626072694859) (lf 3457393) (lf 134151224066074)) (node (lf 11879702701) (lf 16577847527) (lf 9371657643955939688476) (lf 78068681228302)) (node (lf 8523341883) (lf 66528440148023) (lf 9372026945722454507560) (lf 7248429082))) (node (node (lf 43433863667727) (lf 8781650092566125297862) (lf 3490073) (lf 1157559254048997388)) (node (lf 11544101029) (lf 8389369933) (lf 3416479) (lf 1157562554328760358)) (node (lf 1098981675520925860) (lf 8389533805) (lf 8855274910680699322396) (lf 91262015455254)) (node (lf 466993) (lf 66528440393785) (lf 9371765743541136310324) (lf 891803991187963942))) (node (node (lf 1745053) (lf 185823237144659) (lf 3359031) (lf 1157559254183215118)) (node (lf 12416524455) (lf 14967070935) (lf 8043564121643404345360) (lf 141300801044554)) (node (lf 3825541145) (lf 140203773452463) (lf 8043555122140730982430) (lf 1071947978161569814)) (node (lf 1736904) (lf 1144052860663316666) (lf 9371927874227233570870) (lf 1736904)))) (node (node (node (lf 319503) (lf 181424653697099) (lf 9445881521099733975230) (lf 9372081008709192351820)) (node (lf 51129237069837) (lf 8120901705) (lf 3318163) (lf 141303216979990)) (node (lf 11745419407) (lf 2105553) (lf 6641539521041959993372) (lf 747672307484508168)) (node (lf 4094009373) (lf 139104664576213) (lf 8043708244528061857822) (lf 108856349179930))) (node (node (lf 42333143965709) (lf 43435743043599) (lf 3482023) (lf 141303619682337)) (node (lf 999903581619609742) (lf 104576584825608357357895706) (lf 3211639) (lf 141298250907684)) (node (lf 11879686289) (lf 15503777959) (lf 6715398554930970476572) (lf 1071934784021938190)) (node (lf 8523341855) (lf 140204444672215) (lf 9298140892434703007788) (lf 747687701452734500))) (node (node (lf 113260302041231) (lf 5436465169) (lf 3440925) (lf 88520215707662)) (node (lf 100617059377319) (lf 14832804045) (lf 3539325) (lf 141303619682354)) (node (lf 65424633159703) (lf 68726792233005) (lf 8043681221830785957916) (lf 909817289648668694)) (node (lf 2105535) (lf 16712130805) (lf 9298239976024551850036) (lf 909818391442309158))) (node (node (lf 14295670941) (lf 1531287651155116117) (lf 3473729) (lf 1157562552718147598)) (node (lf 11342749833) (lf 778329) (lf 8043708236831480463376) (lf 141303216980050)) (node (lf 12416639145) (lf 1974385) (lf 8043591150937750011934) (lf 108857154650134)) (node (lf 118211393167559) (lf 68727732084845) (lf 9372080996614564446262) (lf 118211393167559)))) (node (node (node (lf 581671) (lf 13826097355) (lf 1056895) (lf 9371909873022863589454)) (node (lf 990895282853224588) (lf 14564384969) (lf 3473761) (lf 141303753916438)) (node (lf 105015105872015) (lf 1982694) (lf 7526983236581629083676) (lf 909801896485797896)) (node (lf 12685107373) (lf 136905641074869) (lf 8855419026968287068190) (lf 137447141163034))) (node (node (lf 112711552966797) (lf 114912858300559) (lf 3408145) (lf 88519813054472)) (node (lf 270361) (lf 122060556427466) (lf 3424633) (lf 1157533967026012198)) (node (lf 168229171806259) (lf 16712081577) (lf 8043600157037493141532) (lf 6125057700878335901710)) (node (lf 17114325179) (lf 135805995245751) (lf 9150404811357684154414) (lf 9002758795676143108132))) (node (node (lf 82209907429036952849072140) (lf 5436416017) (lf 3457321) (lf 891801246435426318)) (node (lf 126456052383911) (lf 6376087631) (lf 3473791) (lf 141300532396102)) (node (lf 135802505322663) (lf 62129856700463) (lf 8855419025868775440412) (lf 1098968476816801814)) (node (lf 1515681) (lf 69827377979451) (lf 9371864823832450269238) (lf 1098969576329019430))) (node (node (lf 47832447049751) (lf 1761367) (lf 3211591) (lf 141298384551958)) (node (lf 1523884) (lf 729121) (lf 5829873772398985314328) (lf 134151224066156)) (node (lf 16711622825) (lf 16577896691) (lf 7379535385880762466334) (lf 747687700647411738)) (node (lf 126458200129735) (lf 68727329366077) (lf 8043735281518988918842) (lf 126458200129735)))) (node (node (node (lf 40133852274697) (lf 12249052440094493458444) (lf 2105599) (lf 9372026971011221946454)) (node (lf 34636696870927) (lf 14564270233) (lf 3211631) (lf 91270269943834)) (node (lf 3288702993) (lf 1958119) (lf 8043492070646436053020) (lf 891787500258377736)) (node (lf 16980091053) (lf 1135043461982617780) (lf 9372026940224896368670) (lf 1098987168514752538))) (node (node (lf 1171471) (lf 131406606491851) (lf 3522833) (lf 1157559253780561928)) (node (lf 1319065) (lf 8389369947) (lf 3539321) (lf 1157555957258895398)) (node (lf 11363716799950966136868) (lf 136355549855912) (lf 7600896313666168111132) (lf 9002758783581515202574)) (node (lf 17114325167) (lf 9372063017957968363734) (lf 9371783754641110941742) (lf 9002902910864219226148))) (node (node (lf 1286297) (lf 16174948559) (lf 3277107) (lf 88520216379406)) (node (lf 97318121824421) (lf 6376054815) (lf 6862891436130552741904) (lf 1157559257941311558)) (node (lf 3825655833) (lf 140203907735759) (lf 9372026939125384740892) (lf 891803990382395414)) (node (lf 2105505) (lf 1702429936633724986) (lf 9371900852629469298742) (lf 1098987168515063878))) (node (node (lf 10330573028833030774792) (lf 65426780905495) (lf 3260747) (lf 141300532297750)) (node (lf 11879686309) (lf 1827025) (lf 8043492068447412797464) (lf 1157559260625666158)) (node (lf 67623924949019) (lf 8389599349) (lf 7896044219945569435678) (lf 90165456699418)) (node (lf 14564270279) (lf 1153060609606779068) (lf 9298140900131284402234) (lf 14564270279))))) (node (node (node (node (lf 319497) (lf 1646729) (lf 115457138711704186634616894) (lf 9372026965513663807564)) (node (lf 50031738740763) (lf 5973401625) (lf 3391829) (lf 10805411862)) (node (lf 11142328850567662002190) (lf 1777873) (lf 6198817663272125448220) (lf 1157562559697469558)) (node (lf 8389107771) (lf 8389566549) (lf 9371783745845017919518) (lf 1125990074983677978))) (node (node (lf 900812294652559497) (lf 990906280989769868) (lf 3318163) (lf 9372081028500401651824)) (node (lf 86441664369572614550765582) (lf 50033349713947) (lf 3482023) (lf 141303619682330)) (node (lf 11879702697) (lf 16040911015) (lf 6862945485923151052828) (lf 891790796242763790)) (node (lf 4228309023) (lf 69826975031351) (lf 9371765739143089799212) (lf 134148204101658))) (node (node (lf 113811198713999) (lf 8191291231262545068174) (lf 3522841) (lf 1157562552583929868)) (node (lf 12080971941) (lf 8389369885) (lf 3441021) (lf 141300532297778)) (node (lf 30239992635415) (lf 68727060930637) (lf 9150422815860589019164) (lf 108856348983318)) (node (lf 96718788214909369626001440) (lf 113643749955258445950812216) (lf 8043618184630142189620) (lf 891803992932794406))) (node (node (lf 1745077) (lf 185823505580115) (lf 3375425) (lf 1107974028549603342)) (node (lf 11342766217) (lf 14967070927) (lf 9371765723749927010320) (lf 1157555959674814538)) (node (lf 8120639529) (lf 140203773255855) (lf 6862972508620426952734) (lf 1098969576328445974)) (node (lf 1736908) (lf 1135045111048782010) (lf 9150666024534118629430) (lf 1736908)))) (node (node (node (lf 581647) (lf 181425459003467) (lf 9445881521099197104318) (lf 8043744299713359953998)) (node (lf 10478164998020239958042) (lf 5973286937) (lf 3375457) (lf 134151224066070)) (node (lf 16040452263) (lf 1712289) (lf 6715326497336932417564) (lf 891787497707847688)) (node (lf 8389107757) (lf 139104664576181) (lf 9371873817837565493278) (lf 5503336474))) (node (node (lf 42334217707533) (lf 61028197556239) (lf 3514795) (lf 137449759055994)) (node (lf 1318945) (lf 138003542139083) (lf 3252619) (lf 1157555957124677668)) (node (lf 16174686381) (lf 16175128777) (lf 6862972507520915324956) (lf 1098956382188814350)) (node (lf 12819325111) (lf 140204444672183) (lf 9372026947921477763116) (lf 7305658340891777351716))) (node (node (lf 113261375783055) (lf 7583965261) (lf 3490077) (lf 1157515273717448718)) (node (lf 100067236446375) (lf 16980353229) (lf 3359103) (lf 141303753916466)) (node (lf 93696104730989123407855638) (lf 1957999) (lf 9371864809538799108124) (lf 90165456699414)) (node (lf 1548449) (lf 9445854497302812229816) (lf 9372026952319524274228) (lf 9002920926362240368678))) (node (node (lf 116560313417880) (lf 1777877) (lf 3506497) (lf 10804740118)) (node (lf 6789194545579406164104) (lf 778321) (lf 9371873810140984098832) (lf 141303619682386)) (node (lf 16711622839) (lf 13577380161132323012656) (lf 8043600158137004769310) (lf 108858899480598)) (node (lf 1035945575865450695) (lf 68727732084829) (lf 8043681238323460374586) (lf 1035945575865450695)))) (node (node (node (lf 1122313) (lf 14631403723) (lf 1056893) (lf 9298276019115222040654)) (node (lf 17044242358287) (lf 14564368585) (lf 3490145) (lf 137449758998550)) (node (lf 131403384938639) (lf 958573) (lf 7600770212876601507868) (lf 6125057697579801018376)) (node (lf 12685058221) (lf 1135043461982863572) (lf 9150566932148176764958) (lf 909835981346619418))) (node (node (lf 94568470151309) (lf 122609439695047) (lf 3440913) (lf 747686057956655112)) (node (lf 270353) (lf 137453853442267) (lf 3449251) (lf 141298384912422)) (node (lf 1482805) (lf 16174882985) (lf 9150404801462079504412) (lf 7305649321597894688782)) (node (lf 12819292335) (lf 140204310323415) (lf 9371765740242601426990) (lf 9076545771971115532324))) (node (node (lf 82209907429036952849072136) (lf 7583965201) (lf 3506473) (lf 1157533965415399438)) (node (lf 126456052433063) (lf 8523604059) (lf 3506559) (lf 108862456561734)) (node (lf 104465954168998) (lf 69826438094895) (lf 9150566931048665137180) (lf 1107975676205760534)) (node (lf 2105529) (lf 68727731871803) (lf 7896134305132256542774) (lf 1125991174495895590))) (node (node (lf 31337759301641) (lf 65426781003847) (lf 3457353) (lf 10804936726)) (node (lf 1523886) (lf 106390194915959185433296928) (lf 6862891440528599253016) (lf 141303619682412)) (node (lf 1531963) (lf 16846332147) (lf 7527109338470707314718) (lf 90163309215770)) (node (lf 1646665) (lf 114852675792889672658288700) (lf 8043744288718243676218) (lf 1646665)))) (node (node (node (lf 110512261243017) (lf 12249124504285802504204) (lf 2105597) (lf 9372081014206750490710)) (node (lf 52228882915343) (lf 1794139) (lf 3285391) (lf 108862456250394)) (node (lf 7583703085) (lf 2023655) (lf 8855148809891132719132) (lf 747675606019391502)) (node (lf 4228341815) (lf 2023543) (lf 9372080983420424912926) (lf 1107994367903711258))) (node (node (lf 25840603766799) (lf 122609439694991) (lf 3408153) (lf 1125988426656464904)) (node (lf 1319057) (lf 6241869853) (lf 3219847) (lf 1157559255793827878)) (node (lf 12416622757) (lf 131956832010408) (lf 7822257242551085383708) (lf 891790798793261070)) (node (lf 516153) (lf 9372063017957968232630) (lf 8043708253324154880046) (lf 909817291930681380))) (node (node (lf 1482905) (lf 14027432137) (lf 3309875) (lf 141296774512654)) (node (lf 101716168335525) (lf 8523604047) (lf 8043483056850111528976) (lf 1157560357452955718)) (node (lf 8120639543) (lf 140203907735727) (lf 6862945487022662680606) (lf 909818389160312854)) (node (lf 9445588753034933305504) (lf 138005018534075) (lf 8855401025763917086774) (lf 9445588753034933305504))) (node (node (lf 972878685320454280) (lf 1108007568621101254) (lf 3391821) (lf 111061479538710)) (node (lf 12684992677) (lf 2105567) (lf 9371765728147973521432) (lf 1157560360137310318)) (node (lf 16845889723) (lf 68727597867093) (lf 8043618172535514284062) (lf 90167201529882)) (node (lf 1646791) (lf 1153060609204125884) (lf 9371927876426256826426) (lf 1646791))))) (node (node (node (node (lf 581641) (lf 1663051) (lf 115457138711704186097745982) (lf 9298276018015710412876)) (node (lf 1286173) (lf 8120901717) (lf 3424597) (lf 17247862806)) (node (lf 11879702671) (lf 2105561) (lf 6346391615862070296604) (lf 6051171642093026263048)) (node (lf 4094074909) (lf 8389566517) (lf 8043681222930297585694) (lf 909818389160312858))) (node (node (lf 1155085) (lf 1695823) (lf 3416479) (lf 9372081032898448162936)) (node (lf 122058542678175) (lf 67626072694811) (lf 3506545) (lf 141303753916442)) (node (lf 11879702673) (lf 16577781959) (lf 8043537106642709839900) (lf 78070828711950)) (node (lf 4228243487) (lf 1684412239320891446) (lf 8043618180232095678508) (lf 135247849947162))) (node (node (lf 113811198828687) (lf 8781650092566125297806) (lf 3375389) (lf 88520215674894)) (node (lf 12081004709) (lf 14832853205) (lf 3473789) (lf 17247862834)) (node (lf 65424633258023) (lf 68727060930605) (lf 9297996768450533867548) (lf 747687700647411734)) (node (lf 1564849) (lf 13872528070710259286072) (lf 9371864822732938641460) (lf 9002902911963730853926))) (node (node (lf 14295474329) (lf 185823505596499) (lf 3408193) (lf 1157560353694859278)) (node (lf 11879653541) (lf 14967070879) (lf 8043618164838932889616) (lf 1157560357721391178)) (node (lf 8120639513) (lf 1144046262788341966) (lf 8043564129339985739806) (lf 1107976775717404694)) (node (lf 1630279) (lf 1144052310303523002) (lf 9372026953419035902006) (lf 1630279)))) (node (node (node (lf 319511) (lf 181425459019851) (lf 9445881518900173848766) (lf 9150548944137946316878)) (node (lf 85837127663781805736280076) (lf 8120901657) (lf 3408225) (lf 141303619682326)) (node (lf 12819226767) (lf 9445732885817342951584) (lf 6862900449926877265948) (lf 747672307484540936)) (node (lf 8389107741) (lf 139104933028053) (lf 8043735266125826129950) (lf 130849266090010))) (node (node (lf 95118293082253) (lf 61028197523471) (lf 3547567) (lf 1157502079175065608)) (node (lf 270367) (lf 138003676356811) (lf 3375481) (lf 141298384650278)) (node (lf 16174686377) (lf 15503794345) (lf 8043564128240474112028) (lf 1107963581577773070)) (node (lf 12819325103) (lf 136905775308983) (lf 9298276000423524368428) (lf 7453232293481722200100))) (node (node (lf 927837191354318991) (lf 5436448785) (lf 3359007) (lf 1157516373229092878)) (node (lf 1035927981531660455) (lf 14832738461) (lf 3383707) (lf 141304022384690)) (node (lf 93696104730989123407757334) (lf 69826572574799) (lf 8043708243428550230044) (lf 90167201529878)) (node (lf 2105533) (lf 2056315) (lf 8043618185729653817398) (lf 1107976775717765158))) (node (node (lf 30238650343447) (lf 1810645) (lf 3522881) (lf 141298250317846)) (node (lf 12550791341) (lf 761945) (lf 9372026932528314974224) (lf 141303753916498)) (node (lf 12416622761) (lf 13577380161132188794928) (lf 9150404802561591132190) (lf 1098987168514752534)) (node (lf 117661570236615) (lf 68727732019293) (lf 7896134307331279798330) (lf 117661570236615)))) (node (node (node (lf 1677860873) (lf 14631420107) (lf 1056889) (lf 9372062995410194464846)) (node (lf 34636696870935) (lf 16711885013) (lf 3514795) (lf 141304022384662)) (node (lf 8781505959783715618958) (lf 892965) (lf 7822131141761518780444) (lf 7305658325498614562824)) (node (lf 16980091061) (lf 1135043461982863540) (lf 9298140884738121613342) (lf 108857154650138))) (node (node (lf 112161730035853) (lf 131405532717255) (lf 3457297) (lf 141296371859464)) (node (lf 1319071) (lf 1126021967399051466) (lf 3473785) (lf 91270270517286)) (node (lf 64324987412517) (lf 16711753897) (lf 9371765730346996776988) (lf 9076536752677232869390)) (node (lf 12819292319) (lf 140204310323383) (lf 8043618181331607306286) (lf 9224119724561060380708))) (node (node (lf 82209907429036952849055752) (lf 14027448525) (lf 3359023) (lf 1157536164438687758)) (node (lf 10920724719606218145800) (lf 6376087583) (lf 3539327) (lf 141300532609094)) (node (lf 1107989974287311014) (lf 1648386740299874350) (lf 9298140883638609985564) (lf 1125990074983677974)) (node (lf 1450145) (lf 69827243499579) (lf 9150512902146787754038) (lf 9224471006431507546150))) (node (node (lf 10330573028833030774806) (lf 47834326425623) (lf 3195211) (lf 17247387670)) (node (lf 1417261) (lf 1827037) (lf 8043483061248158040088) (lf 141303753916524)) (node (lf 67624059232283) (lf 16846348531) (lf 7600896314765679738910) (lf 891802890870751258)) (node (lf 1477229061658451976) (lf 114852675792889672121417788) (lf 8855419042361449857082) (lf 1477229061658451976)))) (node (node (node (lf 92369178460297) (lf 14027432139) (lf 2105593) (lf 9372026973210245202010)) (node (lf 52231030431771) (lf 67626206978075) (lf 3408241) (lf 10805411866)) (node (lf 3288670225) (lf 1892551) (lf 9150296715071022415900) (lf 78072573509646)) (node (lf 4228341807) (lf 69827109511255) (lf 9371765736944066543656) (lf 111057922768922))) (node (node (lf 43432789811215) (lf 131405532717199) (lf 3424537) (lf 1157516373094875148)) (node (lf 1351717) (lf 8389369941) (lf 3244411) (lf 1157560355305472038)) (node (lf 12685058213) (lf 136354878521512) (lf 7896044218846057807900) (lf 9002902898769591320590)) (node (lf 516145) (lf 9372063017957162926262) (lf 9371909855430677545006) (lf 9002920925262728740900))) (node (node (lf 1745049) (lf 16174948557) (lf 3391797) (lf 1157555955648282638)) (node (lf 92919941079177) (lf 6375989279) (lf 6862900443329807499280) (lf 1126008769299300422)) (node (lf 3825639449) (lf 132507191861423) (lf 8043537107742221467678) (lf 91264968343574)) (node (lf 14295867593) (lf 1144052860663513306) (lf 9298122883533751631926) (lf 14295867593))) (node (node (lf 32437673631771) (lf 122060287959238) (lf 3457357) (lf 141300800765974)) (node (lf 11611185293) (lf 1826977) (lf 8043618169236979400728) (lf 1157562559160598638)) (node (lf 137451705696443) (lf 68727597867061) (lf 8855274911780210950174) (lf 1071946878649925658)) (node (lf 13490512009) (lf 69827243729007) (lf 9372026955618059157562) (lf 13490512009))))))
set_option maxRecDepth 524288 in
private def p13692 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe43204031883610842f381c10ba2094420f85e9083a17ac0c685a5068e104408e836f094610ac249846b094210a421f809d0dea0dfc2e1803109fa059c059821d051601ac03b80a30a6d063620d821d083e17a420e85eb0ae2106c20f85e9006213f40b3809d0842179c0e085d10516094420e85eb08221bd41e48345096e174c215847503ee106c01884fd0382174400a801b0c0e1392018c21d0836107c2f481c10ba20a2c20e85eb082207640e7824d031a01a403385c30a6e06240b083c9006212c40808427017e17720c6c21d0836107c2f4841d031a17aa126c09d043a106c21085e7083e17a420e85eb0b4a0d1c37a818d86fe01a42e1409d843a106c21085e7083e07042e88251083a17ac208837906720c441cb809d0b4a04741a3818d06de127c21384c107f20b140358536813b107c20e842103820ce4188839706420d041bc821d083607640ea81cf01da030400a81010c2a009c20d84210bce107c2f481c10ba20a2c128841102ce0f242598429006202cc21a8537005e139409080568063009c20d84210bce107c2f481c10ba20a2c20e85eb0822198c04e834509ca00c42e9421d83c6070621181e5083610842f384230ba6093420e85eb068a0b0c20f85e908221274013821d08fa11fc213842b093e131c1b781c107f215c61bf80650b85127620d84230ba6167c00a830b03b6076402c849d09c9027620e841b0bd6063c16284210bce095409080b5083e17a420881db079212c425984270852112421a8491011e014c17a809d007602a42b84423883610742f58423083e17a420881df0bb60df414382bf079212c4213848504d5127620d84210bce10742f583450c8200ac04985368147107420d85eb08220bf40ed81cb058a063c17a81c5014612722cfc4230d561792211c41b083e17a418381d502ce167c21184fc8bcb106c20f85e90bb60a1c20e85eb06fa10842f38637068a174c1a385a5082207640e783c9096610a421a82050c0e18ec272812107360e5435083110bca0402350c0270062139405a86a08b3f05940b3859f003a13f2355c41b0842179c20e85eb03be174c1a28637840a18da350c25500ad1a2e090825506dd198e0c782c507920fe425886218986130230ac06909f9181e18581db03b200c402c432f865e0c4a222c42f08891796060833a8bc70b1404840938602076c0e7809281db04a406080ec8153072c17e80a88b5f0bd42d784908bc30bd420284cd0919177622f813a8bb30c7418945c188ce07122b7c56f03890ef61de8311077d16d621784988b67032c0aa45af878e0b3e21484b2806702e4167803301251256216849505e915be23284cd899e133229ac28704d513c61388142897f02ec211830703b912b6048813b089612d423044ab86ee0c4a241c375062511ce060819502850a6e190831280fb02ec14d807c884702ec03e413182621202193c3270625082e239842308ee082a23cc4c30891117620c836d038a128c252846a88b31204212c4ad097d0e9e0fe81ec870703fc01a43678282031a016c02d0842106c1b3802d0842107420d838307be0c441ba83690222002c33183150cb90e0e0168383047e08dc32a438386020bf4159438186ea0c6c189436786360d9a098c4ad08f100b620e841b005a0f8c1ef831106ea0ddc37481750262120c212845d07020c5437b82730d8d0e06365870104e7051c0994131826209cc36581470e0109ce1c181470fd504c60ba8131039603240ea81570fda09cc13183a707020e0a1d3c5dd0de90e060998459084612ac1c083a684e7073c064830103b609cc10a82170446024c29a84f10fc61a9229ac41f083617841cf85e289e3108420f81d9039613c41cf85e50a6a0d4404085b30ade011c08b44f188360bf40ed81cb0a6e020424ec0a70ae109ce210841d083609cc3f8839f0bc6179c2ec85eb06a616d407785a5068e1b8c15286a084e709cc18582fd070a090a098c0c9039607540ab86c90dd61bec37e81470266116422e8423084a12ac241813104f21a2a1c2c1fd03e504c637586fd0842107c20e830705fa0e9c131837d0bbe0ce40fe827c805b00b4098831306ea0e121c3c22303c904c60168131070b1b2c1c1c3150d8d04c620e8311083e09c41ca402d853a107420d87e506220f840ba802d0fe60c4420f841d0262099c1328269072a0c743808275063e1b6a098c311083e1074241842508ba04cc0988147026a0e5c18e8700805b05d414e87f3005a0c7418f86fd0db201160a382750fd100b618082fd05661fcc14e802d08ba1094241826504d2108420f841d08360e041c286210c4e0d3c30a821103c900b60e5817506020bf415980c90842107c20e841b03b204c424e8387070618843138351069e170430a80ef022e011410885af09e2181c01683490c821f9c35547f3863e004c36947e586260dd43f247f18842107c20d85e90bca0d3c2eb47ef83fa0ce22eec7010842107c20e830705fa0ce40fe827d0db609d42ee83430bbd1f96210841f067207f43f247ed8e021fae18a86f68fd3099c099848b8906122c22e47e580261f9232ac00b002619520a2c1450d251f9e07f80c700c200da24ec1370261116e24e845a8c2f0e8c30b47e58fc21b6a3f1c3150d411f8618a86d68dd31bb418a86e88fbf003c009867a8fbb108420d810d06d1) (ReplayFast.packedGroup 6 0x7640e7836f00d21734046844b089a10a42168461099202441fc80bf020204e2038c0610836108418082fd03b6072c03880a70b360204159861e80e3106c20f84210c460a1c20e862506fa063c16280b1011a02ac225406b8162059c03d809d0119018610384210836018430f841b0842072c17e81db014e166c16b8081083a18940c782c50162073c04684470862122415583cf07aa10d2030c41d08361084312818f058a02c403280610a060dbc04686a5089a10b4264806a80c3106c21081cb05fa01840ed80a70b360c1c038806f0c3600c4047828080cb106c21081cb05fa01840ed80a70b3601fc2ff841d0c4a063c162841f0c46104418381cf02fe0f3c07c861900ca017c2e6850306fe0584147807107ea186c2608281084e0e7425883c481f3107420d84210c4a063c162841f0c4610441be828707ea1314055c429090e09aa047c31d07660c4a035c18f058a104418082fd06f20d2a030c061084e112404786870836108402d81cf03b201ac08085ad01f219ba035c06b040a02aa09cc225023a00ba055c06b01d60632048c37f02c204ea035c061084e112420e841b0842189416280b100b6107c311830b03b6076402c84ef01560dfc2e68341005216b4060818d083610840308427012201ac30c40ab8842106c0308427012218642608449083a18940c782c508220fd41e7841b08421074312818f058a02c418082fd011a09c415a86ed054e187a048c41b0842121420e8625058a107c311837d0a69023e20d8421083a18940c78063858a018a035c1350836108418581d903b6016c02c84ef00c2109c23e8449083a18940c782c501620c0417e81df005e00ac127808f0c7e086c01682070c8a0adc1cb406381620242030c41b084202c420f8623087a0184281828f02ce01da030c41b084201842e684b1083e188c20e81d503960dbc034868f0c320a1c031815d006205641b9839480c707541b781cb0836107c210862308220f141ce815903ee00c2030c43d0836108420f862300c2140c031828700be1862031c41b0842107c3118161083a18941bf80aa80c30584058828f00ed016e20e841b0842189420f8623004e016c28180b3051e059c031844300c6107420d84210c4a107c311806b0b9a0dfc030868e80c7107420d84210c4a107c311806b0b9a0dfc21b859b00b6140c0b3828f004e10440ea81cb00de00c40ac839d078a12c421384490272018c2ad413981660b141a040638836107c210862300b6140c0b3828f08221074312806b0b9a0dfc21b859b00de00c40ea81cb02b20e741e284b1084e130422f8189039e04e403080630d4a186415f83f5079e05ec21a442f894a114a035c1d500d610bc0e78135028501ae0a0841b084210dc2cd805b0a06107c20e81d5039601ac1ca837302b200c403781f78836107c2108623060e0bf4349828103ed10fe25a843e8887156c1628341013a01da21dc469038910de17e81db0396029a21ac17f0bfd10be20d842100b6140c217842108360bf40ed81d50396029c0aa859b00de00c2217c42f0867108420f831f0fdd10be3ef8672885702cc03d8057084710fc25a8434872f0aa430f436f883a106c2108625083e188c1be837f0c3201a42e6405d899e118a02dc02703b6107420d84210c4a107c311841106020bf40e5805f00ba016c05386190b9a0e6c2ad859b057e0df40c4862b06821a942268081085a187c264834b856a0f3c1fa4349892e110a1a0c18f01210b0e126848c851710fc25a849084a310ac21b424d899e113a10ec30705fa09fa0e0c14900610476210841d083604740e0862483ef0e8c30d41c1869216c208ec421083604720a2c6cd028a1afa0c6c421083e0d0208ec345069616b2030c41f083a018c030839a81ef09c40f240a983aa072c0ac40a182fe03d2017c4210836181420e860b06860794017841f0836182420e860b00d6171c1bf82710de901ae0ea81cf09e1019e10281e08073042c0684037885e10ea017c11d0072106c20f8609083a182c017837f06fa171c30180c100d600da017c039004e02fc20f841b0c121074305806709d200bc2a68037058a063c06085c702c202c4256402f8072106c20e860b0842181401785a9068e0d9c37a40678836107430584210c0a019c06085a9068e050437a40678842106c3028255024202d401c8027017e107c304841d0c1610442e3818902c20284280813b08be118421384290866119c2258053038a019c2f1854c80cf00ec20f841d0836076c03380a90736162404d86a48157104425883c88143107c20d8609051e058420e860b031210843028255024202d401c8027017e104417e81db039604ec22f8427086610f4233805300ee071401d80a10156162201cc41f0836182420e860b0842181407b85c7031a047406080390b5215341a386f500d60df4301411d8836107c304841d0c160dec210841f0676063408e86ca831b106c07b81410b8d00e620d80f70b8e107430584210c0a0c2c0ed81d9018203ac2d48059007213a209ac421083e0c84070833a81ef107c20d8609083a182c21081d5039604d41bf818d0dea0e5c363831106e60cec37b80e101ee1ae20c6c41b083a182c21083430c0904760ea81cb06420c7435e870101ef055c051c1470061027622484c30879021e21584a28073021c07b83470052)) (q (ReplayFast.packedGroup 6 0x4b40aa433b86420cea1a0c3f30576028a19dc0e101a10c462b7825c861708640f24307840a078a0b6c16d028909960fe81e082e705cc0a2413182620992180c3150f7502ce15280b285fb07fc0f142fb863e07f40f842f5863e0e12161c0070e1507a611481e8857f09c40f142b7862a1eca155c1e303c20a44165830e853b05ac0ac413f827e031a107c4b10c420872059c20f026202ca145c49509a9099e0ff802081670a9413340938166024a0c4c289031104ee20a813a816302c41a04287882e0f22141c417078d09f6209840484bb104c20342498826100a117c4170789015e05a805680a702d4029407b816601ea03bc0b300ed01e60598078843b10541fa41db89320bd20ecc49305e9075624882f4839f123c17a41cb891a0bd20e2c46d038902be23581c480ab02d402a40a5815e029204ec0b50139070620c868a81db05bc076419982de11ca02cc0bd00b1029e05b80a682ab10841b8414b883a0ff20a3c41b081d051620f83cc8287106c20641378836102a09ac41d07f500ce0cc803281af035c0e28469015312d422840a3838a0bd42da846e811f11940e2406b838a11c4237403184ea0a8c107813104cd00be2678456805b00bc016837705f500b6017802d01461f8424186da805b00b409a806b011e00c4117864d062e1972018c031005e0bf418582bf011e092410b802d014602a41a980a30842107c07a80cb067502a604782fd06160afc124830704fa0a2c141408f806200bc01680a3021604740788353026a07640e7821504460402035c02d057e0b0c051810b01a20394003863880630afc01680a900620aac18582fd04860d2a018c311005b00bc018802d0d6500c6017802d002219ca017c2bf0842107418582fd03aa073c01886d90dc200bc3628145026a1aa4035824901221b6c0a186d7026e0fac04785cb069e1722035c06b028b0554017c031057e1b8436c86dd07fe00bc04783430dad00c6018835500d7073c0e5817f023900c60aa82bf06160bf40ea81cb00d60924018814502b2051c37f86cf0e0a19ac117821c828f0afc09a82fd061609240a3830704fa07540e581590296097414e822f0ca2199c0e08648828f1ab418b86f0828b0bf418582bf04920c1c13e81d50396051415581470e0a05641454147857e051418082fd05620c1c13e814b03b5051618082fd05620c1c13e86fd056e197a035c0a900630a1c15f830705fa09f40a381cb03aa055c18382fd04fa10740a2814b0062177c1ff83d307a201aa1aac011001a19221a9c3dd06250d2e17e830105660c1c13e81d5039605640a5828b0c1a1bbc37382a50d4d0c4615f80a90587003432f428b8586107c20d828a85570aac1148656853b107420d86110bde0f4c309425d860e0bf413e82bf061605d40548249042e0a7412e83ff05070034333425d8836184c117826b0cb102a605180a904fd076e18582bf05fa090c14182ab03b608a432b86e702160ffc12e427f821603520aac0a3083e106c18382fd03aa072c0aa827f077d0afe051841b08420da408887dd06220afc32743118146106c21083690222195217dc0a306250bde15382668593163401e84ec8587107c20d82c30c2e00c2161c39f074a175a145c28b0c250afe00686b285570afc15586d8857f08b411786d0856f0bf4185803b04921bfc36c86e5056e08ac14142b78db209d437542ab84561b92051c321063e028c18e841b062210741f0802d0d5e1acc1ef829d02ea1afc35a8275028a1fa2141c41d0836184430983d10c19028e18e830705fa07540e581570636028c13e8147028a00c414183ff050f004c36142838146004c35f4147839607540ab841d0dfe1aec37e86c90dd6051c13a80310bbe0f4c1e887e88147072c0ea81570db21b8436e86b301461b120a5c14b050e1b720a5c14b05050a2e2ea83a10c1d0a1e36982790cf5052e13a827b0d0505160a58673028a052435742838dde09dc349426b87b6116413340a387fe028a0a5c145028e052c33b425d8dce1b4420d830705fa19fc141827b0b7d093e1ff8356843b1b8418382fd05061a5c13d81490ba907061ff81c0843712f424d41f78b4e0f4c2d541db86aa0d4c0174043831a138402184e2831b00fc0208566831302c40b1807a82e30e2c189416584ba0b24187416188320db20aec41d02e20e441e6413b831e0fda09cc2f705f60892050c2f505860292049c167051e0bd41458076811f10cc20e841b0842107c0ed82fd03aa073c0e5821d014e1674047831d01260ef419d83770b66028208ec10b01e903e60b280d88157125c21c409d824209540294093883e106c18e83ba81230dcc2ec408f883a106c20f8627060e0bf40ea81cb0502056430e8031074601cc349408d83fe0782038c497089901ae36687e90ddd01961b9831280c301842ac8549010a148a030c0610b0a02042fe4061810601fc2cc405b83fa078a017c4210836016c01780930ab500be02d841d08361084312841f0c460c2c0ed81d903aa073c0e5806500b212fc277850300c200bc015862f0032168c07b864306fe1734035811d0c8101ae0ec81cf01820402030c30b00b60184180822480cb106c210801500e218640468503083a1894162818f00ca107c311828f00d502360328061083a106c2108625031e0b14058805b083e188c208830b0602) (q (ReplayFast.packedGroup 6 0x164c1998594820b0e441c7806c811f006408f83bf00f500be05c802f0aae0c0c0e6813502960dd41f3805d85fe072404881fe805f02dc05c851b034202f426e80d7061a0fa40c2805d0aaa059c147813707c600bc08d8119024214a4297855306ba04b2017c3e907c60a3c0b38415017202f426e80b70a360bfc05681c900d6023c25d84a9005e0a0c1ce8147069a07ac22e855306b60d742a7852f007e041209bc0b9016e015417f81c90df2082c09b8061016e02e428d82e1082a02f426e80ad0492154c090825500d6028c25d83f1050d092605b80b90a360b8420a80bd09ba02b418681d702aa0d3412e84d109aa135c167806b050e04641f8852f092a0d7c125854e8417105405c80bd09ba015405b80ad061a0e7414184af09761334035811b02320484294852f0aa604b41ae834d0492018202ec3e901ae01741f18055017202f426e81790c7a006c00c854b066e149a0bcc205017a02ec010414d804a006431e405d87d20c2417f81d30392017409b814506ea0f9202ec3e9016e02e428d80d700aa0ea41d6853300de0f9434a405585fe07241e78055026e050c191805d07520c4a02ec055060607341e78135016e02e402e814d010a020c1ea8520829b0f3c17f81c9026e0e740a180bd017207d40a681790102136c12a824b0a860d6c29d414d829a05da0fbc0bd016e137c090857e83eb02dc05c8581010215120ecc0b7017207d20bcc0bd016e137c12a824b0afe0d6c2bb4177816e02e405d84f5010213e20a6c2a1053e01d605680b480bb0f3c17f81c900aa04dc1ce81430606073409a80b7017201d40bd817702f2076402e855500fe165202ec0d7073a02f405680b9082e059c1478283095e12dc25d805d010e01ac0fb80b5041601fc16f82db013213742a78551029a04641b283b90a55082e1a680bd016e13841dd81190b260d742b341f7869a02f405b81eb00fe13841dd824b0b260d6c2c541eb869a02f405c84dd0776092c2a9835b0a9d076618181cd079e04d405b80b9029e155c1f683ef01221bca0a7c07f058a165a06bc0b7017202ec27d807f09ed02d620b8167051e16ba03ac34d017a02dc05680b9017615f427385fb0a8213fc2fc8415058a059c1478283096e12e404383bb0bee0d6c2f882df0496125202ac303039a0f3c09a80bd016e02e418680bb00c2104c1cf820b0afa139c2fd854109fe0b84162805500ea046c090811f023207dc2fb85a1072e04b4199833506be17e42f685f1051e006c129803f016901d605c8541060607341e781350bf60b140c780b70afa0b840d580bb09fe02f42738413015a01d403584bb01ae17dc0a785f9066217b4129828d0145053e18181cd079e04d42fd80bb09fe0a3c1bd828681af02b403584a9017a0eec2734075816e15f417080bb09fe02f42738413015a058c0b385a10bf20ccc2fb8255066e05842f684a7051a125202ac303039a0f3c09a80b7017201841cf820b0a8217ec162818f0afa0b840d580bb09fe02f4273841305fe02b418681d7069a05542fb8351024209541a783970be2035c12182470076053c0ec81cb01460944126805500ea02920a7c285051a17d40f585ec815f015412880ae81af0c0c0e683cf026a0e7c105830d03ae0d340aa85f7017a139c09083ff016e15f405c85410bf6063c0d580bb09fe104c05681c90742045c06480d70b42032c2e7806f02b6023c02e814e81af048400c816301ad0e861a6830d03ae05542fb83c502160d0c36a80130d6d0e7e05b80b907ae0f4c1d0420b816e02e41e881f5873e160a0f4c22903c607940fa8219041607a20ddc1bb06c6045c194814683ff04dc1c0814683e7044407a410f83fe07ca083c10f020e07721e4c31f03fa0cf21d3c31f074d0f1e18a8684878b02f405b823900950efe21f843a8403063c10e41f1840207c21ddc12104aa058203cc167051e01e42118054845f00f40d380a48447059c11741b5844607820d7c239042505a619484aa805b034c0da81690059042608481dc81e703fc0794123863a12aa079c0f101e6048c0d7429985320a5c0f1435587c60f9c1ba814a83ab084c0f2821503c20a5417282c704b20c3a0b2c2e302c906be07f835507760efc063419183aa08720b7c0f301e2030c063816f032206ba1dfc191077d06be0d783bf824a07720b7c0c702de030a1ddc0ff06aa05bc0634115864a045406a432b86560352149c10b064a0eec08e40b384ea02ca0c9c0f5032603c20b2c29302c907ee11081fb061d0ef619580f50777034407881ad02d604a21d9c0f501e204a6094819303b9037e05e80bb01be007a1d2c0bd016e0bce085804885cf06c417380a682930bbc17882f307a6068c0a4412b81ea03c40c9812b0201066e0cd8134865b04d419683a38906052a1c6c38d0625048e07881af01e500b60168122855700b41554165805a0592187c02d061d077601681dc87430dbc2cb439f8102151a1cbc5b90b760f442db41c3838605821c5c239042d0e1617081ab0bc10dc6283856301061582016c43300590dbe2fd807f0aad09ae1ff826a86db088c109435787e6028a1aac0ff0185075631081ce8387021c26940b5816a07640ea8251087e01540e1807a824f049c02c4353800a003c3864149843a18842e04133829204ca1a5c0a700a106560a080c48247065409181dc825b) (ReplayFast.packedGroup 6 0x149201dc1c304b900be05b80b9005201842098017017a005404084db05ae05dc02a830d03ae02ec0aa834d00ba09740ec83e309a2135426b82bb0df20b3c01781f506660cc40a68524805f02f405c84db015a059c1478287092a0fcc125806b0a7604641af852c8053005c05e80b9002a020426d82d700aa0c240e980b7015a0c340eb80290a8605540d0835906b60174296853b009e01e40ec8119007a092c32d8669082a10241c08665028a19840fa83c107860d5a014c0b9002a02040bb805506120bfc0e981c9005e00a40fa81370a6201bc34a8409011d00a61a680bd0172020426d82550242106416b8177015a0a3c01480b9057601742a3402f802a020405c802f0a5a005c05e84db05ae05dc17f81cd060607240a3803f073a07d414780750576151c0a5837900f2088c1da83b7095e14fc298824d00e608ba017c017002a0b5c040817705fe02e40e6830303ae07240178147073a00fc0fa828f00ea0aec2a3814b06f201e411183b503760edc257853f007614c41268073014901d600a8177017a02e404084db04aa0b5c03a403f85fe07240a380bd0172020426d82550242106416b8177015a07341818137015e14c429f806f02b61a1414283cb02961a341a081d8805f02f405c808109b6095420c82d702ee02b41a6836306ca14ec01f8079005e07d409b80af0a6214fc0378285014100be147802e80f302e40e6830305760ae42a3853d00af05c40a5402f817a02e426d8255024210640568029892a129c0b04017817a02e400a808109b605dc05b81bf0356026c04b81a7034a01842968531034204dc2a181f504aa005c03c4015816e02e4014857d002a17dc01781ab034e01840d085b6805f02e40148541016e15f418681d7002a17dc0aa805d06de063c162834d017613fc01785f9051e059c02b80bd09ce0154056807f00c20b8412e84d509ae1254035824b023217c41af85b680ff0c340eb8155017a139c05b857d015a06841ad85b70be2046416f824b014501de107828680bb073418181350702052a00ac0bb005213fc01785f9051e059c02b80b90a8202f427380b70afa02b40e683030242095403f836f026a052c1ba805d00ee061c0c580890b8a169c21580150032168414d80ec80bb02dc2be80b9035601740304077810e095409080a3038a022c0558349013a025403b40878242021a03fc121051e059c0c7807f010f027c04c81c5069201da03fc18f058a0954090828f02ce028c04b8092805f015c01480bb09fe02e42a080bd09ce02dc2be80550612074c05681cd0606035c017816302b6057c2d085cf0b8a0ccc09b85f700c20954170807f0296051419b836f073a17b4162828d070901fe05d84ff0172150405b857d015a0de41c983910be60dbc16082890321015e01480b70afa015405c81cd061a0c0c0eb84190826105431685f700c20dbc0aa8359074500be01480f901ae00bc05d84ff0172150405e84e7016e15f402a80ad039a0c0c0eb81c50b8210ec0558349010e188405485ed0196168400c81890be601fc0a5836f06620b1409d80d90bee02fc12a834700ae169c0138100819700a407c80d7005e032a07cc0b70afa02e40d581a500c204dc2e740d7817200a42a080b70afa07341818187031e17140ab836e819702ec27f80bd09ce02b40e28087066e17b2043c349051a04b203fc379071e0dbc162821c805f02f4273811f0242168419985f68053015405e80b7015a02e406b802f00fe060c270802905d60bc41778289050a0a34147858f0b22161c2ca8087015e018406580f900d6047c090855f066a164a07cc0b702c60cdc2af40cb8612074c05b84d7099609f41ce814506f20e3c0cc40af86120bfc0e981c90756023e0ff8144810f02dc05c819d034615b409b8060805302dc017807f017a13840c180d7015a02e4043855f0032047c0b180cb00c202bc2c9841904aa023c0ce856d026e16542158163023e006405b80b9039a075c013802906e201ec0808441017e10bc07c408f82c6023a057c0bd016e1384056830d03ae05541ad81a10b16013c2b3824b031a067c31480ae8197035c0b180bd016e01fc2708183015a104c0d1808e810f02dc017807f017a138406b8055015a02e40e683030236032c0de815b02ce057c2b685950ad60ccc2c98255026e0184043839d075e164416c827d09aa12540a781578722052a043c0b7017201fc09b8061017a138412a8183061202b40ae816d029e165c1f183790e06087426384c9010e125420083ba826f0c2417f81c9075a07fc0b640cb805e01fc05b8055017204dc0cf819d0346159c2b68061019606842c982490b2e07ac12881d30392055a128c40906861be20f5c2ff039207aa124c1cd0606082e02e814a83d7051c0a1837707c9068618681d706ba055209bc02f00fe046c05e80b709c2015405680b9039a0c3418181d7026e046409085670b26055419a834d06be0d742c3858b00c20d5412982dd026a09740a7828a826f00bc03f811b017a02dc270818301ae02b421d843f025a161c09b83370b29066610e8596826f00bc03f80b701ae02f427080ad0236060c21d843f025a161c19a859300d6132c25d81cd060604dc0a58379050d04de017818300fe015405b80b9029e165c09d821d06fe0d1c1bc856b03320dc2096c01b00f5046e05b8419082e)))) (q (q (ReplayFast.packedGroup 6 0x85a030c15101a901460f9811105ce014202ec1b9014d015e08680d4806b02e405e803480ab0fac1ec40538916098a027c2a5041901060728022807f0b1c1658214807b0ad400a403b82ca085a01bc1f903f5007e12b801e805f0ef4195402b85260452014c31f03e1009e166819a804b034c06a80dd01b6042200fc25903c1006e10f81e104b2084a00cc0bd016e162c275803d0b79005e1918064802b005434f8017062a03dc35140178172005434f8017017a0c3418180190449005e00a801b0d3e03d400f869b0216192c00b80df000218ca00fc1d701ea07240648117078a004c34e401b81ea085c00a8237021a1a74009869a80330e0c00bc3170d31005605e80b70172015400a8017010a020c26c80190a3a048412a801b003e0d340128061034600ea012c01f069a006c05c8015002e021405e80b70106136400c851d04aa106405681cd0606009418d83bb094e125415d82b90a42015c28b401f85fe0724013801f0122051a00fc01f00aa0734181835506420c7c36080130dbd009e00f801b0172005400b8085017a02dc04184d90032147412a8121083202ec27980550612074c0e683030296009c2908061057606140d18029051e0c740a2851e803f006c05c8015002e021405e80b70106136400c851d04aa048420c80bb09e601540e68303003e052c29082bb030a009c03083e303461be41a2851300520a24146851703be1442014c0b7017602e42798309015a072c05184cd02b6059c13e850d0a3e0e740b64027860607340a581ea804b02e405b80bb09e60a141478519015e147a00fc01b0172005400b8085017a02dc04184d90032147412a8121083202ec2798055015a0de400f85210576061410e84c9092a0a24142828f0a2e146428f8393015e142c030815f0291007e18181cd090604d200dc015002e021405c80b701060bfc0e482d105aa1464030802f0172005400b8083010a02dc169851505aa01840e6830306c2006c0c281810a42142c1c6814a8037005c00a8085010602dc05c82d500c20b4c28a83650a12067c1a680bb09e60b4428c80af0a3e059c05e84d90032147412a8121015a117200cc015002e020c04280b701720c340eb815500320b54169806106b6145200cc015002e02140418027003e02dc05c830d03ae055402e8521030a0aec20a80bd09b202ec27980550612074c056849503b61324222821d06f20064288801b0052147c1998145004a18f420483e2805302dc05d80b909e6059c03d4019804e02dc05c80bd09b202ec2798331066a147c2828167003201ea013c0b7017602e4279828d051e1444198851e803f005c05b8015010a020c05c830d03ae055402e8521030a10541a680bd09b202ec2798055015a0bb412582530a2a1444014835f06620184284851f034604640b38310802f005402a80bd016e02b405c81cd061a0c0c0eb8177002e143c26f803f003e07d40b3802705da095412582530afe15dc2b9815500520d7c196834d00c215940ec81a90232063c1884027802a05dc00f81f5051e059c01f80b70172005c28782bd017a137c056802700c20b540ed8445005604b4027857300320cd42ae402b802a05dc00f81f5051e02b405b80b9002e143c15e803f004e018416a8495094e12e40b380bd09be15fc14383150381009e00a8177003e07d405b80b9002e143c15e82ff015a0724013802b028e0e7405a402b807e00540bb801f03ea0a3c05b80b9002e143c15e80ad004e076c2228037092a12e40b380bd09be01ac2bb8063034201742b2828703b20464020837d025a014c2bc802b0ae5018e05b8017069a00fc00a8177003e07d414780b90a1e0af40568027092a129c031406b869a00fc00a8177003e07d414780b70172005c28782bd015a009c24a84a70052018e2bf81f702c1013e222807a805f051c1da83b10625009e00b80b7002a0b4c2bb802905a215ec17f81cd06060724013814702860ec4048814b07c9009e00b80b70afe00540bb801f03ea0a3c0b380b90a1e0af405e84df00aa0d3418d805d07760764253849f031e01c4310807702760df41bf8345068e15e42b48575004e0dc2014c30d03ae0d6c0aa401f807e02dc00b8015017200bc00f802905a20b542bd80af00c100fe05b8017017207341818413082a01841058582803f02dc00b801502ee0154142828d0af615cc05b80af017a137c0e6830301760cdc2ae801906aa007c31e402b816e02f426f80b90a1e00ac0ef8574805f02dc05e84df04aa094c2bf83310ae500a600a80b70172005c28782bd017a137c0bb80ad092a073c0ed84c908aa11e422280290afe0ccc198855d0ae6058c0964029802a02dc05c80170a1e0af405e84df02ee015418481d3039a0c0c1b5812100520de40a5814503b20c7409d8345068e15d41b8802f0af2009c2b4815f025a077c2b94027816e02e4287818f007e009c031403f839a075c08080c103be0cf2017c0b7017a137c05c850f039a075c1c480b10ad2009c08080bf0182157400c816301b100a605b80b90a1e073418180bb0402160c082814a802f00a418181cd002e0d5409a4017817a02e400a808109b600bc2a18255024202dc01480610826005c16b817700aa02b40ec83e305761be401f81f502ce0a3c051849507e612e4143403f817a02e426d81790c7a006c00c8539066e) (ReplayFast.packedGroup 6 0x1c383404b8096085a035c3150f61018e18b87ca80bb1eac18b87c080b304f40624053863e023a013c2cd004d007600e8194809f02fc009804f001e01a43b5404f8026007c015804f00d201041a9404f803e004c03483170fb1010e03180828083019c0278306803f004c00f403780da120a00fc01f00a600dc056401f8026014c002800b0e0e007c39a402f805e010c02040538026014c017804100a6010e18280b50085010604380a28077016c02e8040806f0e2c1578239035e00ec01b81ee80a70c5c007876c808b0c5c39e402f846a0abc10b402b80560c8418f802f00f600ac190831f005e0c7c03f402f8ee6004c3bb402b805e00ac034804500e201f2022c0890eed00ae015802f008a016401e806900ea01ac03b808d021a064c07a817502fe06b40d980cf06d20cd40f1826901621d140298796811b023418b80a1013101de03b879c81630c5c39480a18f5202c43d140998e621cac0188726811b1c44000872480eb00e4022402b805e01a402c802b0f261e443c5872301621e32035c7850f061ddc39080b10ef500ae022802f00d2016401587930f221e2c3c780310f1900be0178075008a120c04083190f360034396402f808a05a4241804500d6023c17a82fb04b60ba4017824680ef0034397404581320114032807c80e303dc1388071011a01da04cc04501220262044c0110e810116022807b0ee5011602280890f050116022807d014201fe18b80130f31011603f877b0f0a016415180990eea02843bb80b1008a00c4390817503e61dfa050c1fd057d026604c8780811f0f243f7808f02e500c6114803081330c543be4089862e1e9a03fc075090601f618c80a080eb1df418a807480f70c5c3c4407589061e0202cc07500b100ce0a08367057e01f4019407580ea01fc044401d82820d9c15f801d006501d603a87870026007c3ca403384e200cc0f240758e2600143c340598f420c543cf404b84660262013c027026a065c06340438532016201dc075071608e401d804305c60db417e804a80b30c7c0fe807a8097012c02c8127038e0d2a043c221010d028e10980a3042902d60fe81e3046e0102058c22b006100fe1b68233007d02be00880130e8d01b6034806d0022004c190874680db01b4056c00f0e9100fe1c381b506da00fc14a8099847a022a036c3210f59009604c8024806700cc036407b80f60ce2053c1b7014d010e11c8042812f05ac04b407187960dcc1ca819700e102ae07380c281530c5c39c409d813a02a43e482770f9d02a613c827b0f85029618b876081470b941568231011502660a981510105023e18f81fd06720a5c02d405d846a08c400a80a3006e0792025c04b00ba0132046c2cd0269021e10f808a80ff05040434029824a07440e38098803f01fc183808d00520a4416582e9003e022a027c2690432013a01ec205007a0c1a034c2f505f607f40474023818a008c03481e2814707840f182570029028618b87a4812f06b404b409f8406078a023c04701ea064c0bf409d8eb61d9c13a875e811f0ba40f08257011d02263cf83170ef1005600a8088805b0054016402f802a00ba012c0150049026e00a8106813300541d94097802a04a204ac01502dd00de00a8036812700540ea408f802a0aaa045c015061d020e00a81dc8083005403a8041074d01d60fc821f03c1010e00a81ef0083020c10b403d80be010200bc7d5062a1f5a00ac03d002e024c0088017002a00243294015839a07240218015012e05fa021c2ff06060acc18f82ff0612022c14081fd03c208440f64017878e1a34138830b002d00d610282be803304340784017802e02643234017817a02dc17980170cfa0f1404a8670802f005c00a820705fe0c0c15940178086191c00b86790456081c17f830d048a0c0c33680750566006430080ef006a089203ac2a50d01005e00b809b0d2a0f1c03a868c802f010c1e3868d041a11dc23d821b08b6005c03ac31f0905005e34a8647040e0f1c34682ff061a072400b8689048e050c047822d00ea1a42047c373064d01d605e80b707fe0b241274017878e1a3417f81d30606072400b86910cea05641588057002a01d43384043878e1a3405e80b701261a5404d808f0086012c0248689044e040c10484770436093c0488690811f081c047409b855219b204cc0bd01760004006863104ce19e204ac0130129024e0bc8093012f0c2417f82f502460a02049c093000e02f405b82f30d6202560078678811f0bfc05e80b7061a012c0478048812718c405e80b705e6003c31a408f8222090a045c31d095600f617f803c808702f405b82410095006605e80b700860062044c26d04de0c3a043c0e10189021606d80fb0185020e163829105c60c3a02bc32500ad01fe18f810e80570e940154061821a0c94068403984fe00e408e8061035a0a72030c32902160e94030807e81030c84040407f8072042c03f83b281030e94085811d007203c40be80e3025101fe0a9811301a901ee19f812f02a901e613a826a805b0c84016407786e60f2c1ca407582ea09ca027c2a50262013a01ec1c9060607340bf803c80e703f409f405384f2014c099402f821a00ba038c37307960e6201dc3c5047200ec0d7402d86760384062802d018501be07980ff006901ae1d2810b005d014611f805080c705f407a405180a2)) (q (ReplayFast.packedGroup 5 0x1400681e70e8601040054009800a004c004875e802700140068013003e00b43af400d800a012c01b4001801a0004002804e801b0004002800c8003012c0008015000a00ba00ac317000a1d1a006c02d0ec10006025800d004a0004002875f0ec61da401b876700ee1d0a006c04b000a1d62000c005009a00040498221003600b401b800d002a00ac00c4025800a0144000831d004a00b402340258ec2021404a80fd0049011e0328046805f00b4017400180021d1a028c0050099013e0008760809b02fc00080a4809700b4000400b801600441614049862a003c0224047862a01163b2806900221f1a021c31900d500fe01f87cd062a1f2a01fc00f00c61eba013c01f0f59005600a80a9007e003e0078026802b005439c403b855e08ec10b403780d21d6a017c0b50eb60144006871c8027004c05f8000802b0c5439d40138026048c00a4029862e1f1200ac01306320c5c03887d2802701a418b80bf00021f1418b80bf00021f4418b8013017e00043e58319017e000400a80110ec9005604e827103d1004e01d80bf00020c6418b87c50fa609c418380070e31002e0098352800b002c0098005009e01a4056400b800a003c01b800b00de00bc00a400b800a003c00980290016011439e403782460012015c2f9006d00a603980390056026c021400f86ea0afc1978194800b00a405f800f004601a40098004805703ec0554029805200ac0098046805700a418b831900d200ac00887da808f0c5c138830700b60016002871a805301a4007874f00221ee2007c029004e01a4007402381d60814011400f80260c54007876e808b0c5439f4029808a09c41838028808b011418a80110ea501160348300804f09c415f819501ee050419b8027073500e60748058800300e4000403f807e000403a401584ca016c029813904be005201ac0350e29006600a809f0115000600080190012007a01ec27705ed0066000800d00020c5c008871e800300fc0348045007a0002004c10d00c2015c00c809701e90006034800100121c3201fc0690e6a00243a44037855e012a018c42500a900ae18c83170ee100a6002800f0e11007e00f80110ea1007e00f8029006200ac01b82290166003400981230e6e02043da40378f7a0c543df84830642004c3d7403180221d3c03c8030805300443a6401f808e007c036803f0051007e00f87b1006e0ada014c10b01e204ac0c98049009a040411e8029014e0332023c0af008e01b601e806c808f00fc057810b023a04ac024804d0362011a03cc31501221d4a01cc321007101de153817b00f100c63a687550eae00c43a54075801a004c399406d801a) (q (ReplayFast.packedGroup 3 0x1c5a003c205057e012c002804506320c1c13680670596081402f802104c2022c011800700d20014025800b004e1dcc01d8041007d001e03480050096004c00780070f5a008c38b40078096001400380450012008c0214009801e012c0028007008a0024006800b00021c3c38c803d02f60a9c0188480801f000c0004007802a003c0098069000a012c00387ac802b004c002804b001e00d2004c04b000a004c3db80390012005a009c013002300440004013809601a40028028801b0034025800500b90036025800500921f02005c00500d2012c00080110f85002600e803280030004002800900961d72004c04b0012) (ReplayFast.packedGroup 0 0x38069000a012c00080110006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13692 : (runProg 5 (evenMask 217) (s13692,get4 s13692 0) p13692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  intro h3 h50 h69 h74 h75 h85 h98 h116 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u67 := (R u3 Z88 3)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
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
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have good : Claims4 f s13692 := ⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R u116 Z1854 116),Z3228,Z5791⟩,⟨Z622,(R (R Z2238 u75 75) u105 105),Z3701,(R (R Z6266 u75 75) u105 105)⟩,⟨(R Z1147 u118 118),(R u112 Z2479 112),Z5028,Z6704⟩,⟨(R u32 Z1520 32),(R u50 Z2960 50),Z5265,(R Z7408 u77 77)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u98 Z1955 98),(R u112 (R u96 Z3310 96) 112),Z5869⟩,⟨Z741,Z2311,Z3828,(R (R Z6332 u77 77) u118 118)⟩,⟨(R u32 Z1221 32),(R u116 (R u113 Z2605 113) 116),Z5071,(R Z7068 u77 77)⟩,⟨(R u32 Z1575 32),Z3006,Z5368,(R Z7465 u77 77)⟩⟩,⟨⟨Z310,Z2022,Z3436,(R Z6084 u118 118)⟩,⟨Z920,(R u48 Z2361 48),Z3874,Z6446⟩,⟨(R u74 Z1353 74),(R u116 (R Z2680 u114 114) 116),Z5143,(R (R Z7293 u75 75) u77 77)⟩,⟨(R u32 Z1633 32),Z3055,Z5584,(R (R Z7583 u89 89) u118 118)⟩⟩,⟨⟨(R u74 (R u73 Z491 73) 74),(R u112 Z2071 112),Z3566,Z6158⟩,⟨(R u116 Z1019 116),(R u48 Z2411 48),Z4779,Z6600⟩,⟨(R u32 Z1426 32),Z2830,Z5211,(R (R Z7327 u75 75) u118 118)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z3153 u117 117),Z5699,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R (R Z1892 u33 33) u53 53),Z3248,Z5815⟩,⟨Z679,(R u48 Z2255 48),Z3733,(R Z6278 u75 75)⟩,⟨(R u85 Z1185 85),(R u112 Z2483 112),Z5059,(R Z6765 u75 75)⟩,⟨(R u32 Z1532 32),Z2965,Z5284,(R (R Z7418 u77 77) u118 118)⟩⟩,⟨⟨Z261,Z1989,Z3333,Z5883⟩,⟨(R Z774 u77 77),Z2315,Z3832,Z6368⟩,⟨(R u96 Z1238 96),(R u113 Z2616 113),Z5097,(R (R Z7077 u77 77) u118 118)⟩,⟨(R u32 Z1581 32),Z3026,Z5480,(R (R Z7482 u77 77) u118 118)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z2028,Z3452,(R Z6108 u75 75)⟩,⟨Z936,(R u112 Z2376 112),Z3878,(R Z6520 u89 89)⟩,⟨Z1376,Z2750,Z5147,(R Z7311 u75 75)⟩,⟨(R u96 Z1646 96),(R Z3078 u52 52),Z5630,Z7603⟩⟩,⟨⟨(R u74 Z501 74),Z2136,Z3616,Z6166⟩,⟨(R u116 Z1030 116),(R u112 Z2432 112),Z4875,(R (R Z6636 u105 105) u118 118)⟩,⟨(R u96 Z1440 96),(R Z2835 u117 117),Z5236,(R Z7331 u75 75)⟩,⟨(R (R Z1786 u33 33) u51 51),Z3158,Z5706,(R (R Z1786 u33 33) u51 51)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z1899,Z3264,Z5826⟩,⟨(R Z697 u10 10),(R u112 Z2269 112),Z3760,(R Z6286 u75 75)⟩,⟨(R u85 Z1190 85),(R u113 Z2512 113),Z5063,(R Z6784 u77 77)⟩,⟨(R u96 Z1546 96),Z2985,Z5298,(R (R Z7442 u77 77) u89 89)⟩⟩,⟨⟨Z289,Z2004,Z3341,(R Z5966 u75 75)⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z2342 u105 105),Z3859,Z6414⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u116 Z2671 116),Z5127,(R Z7081 u77 77)⟩,⟨(R u96 Z1601 96),Z3037,Z5508,(R Z7496 u118 118)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u48 Z2047 48),Z3510,(R Z6128 u89 89)⟩,⟨(R (R Z985 u67 67) u81 81),(R u48 Z2402 48),Z3883,Z6572⟩,⟨Z1395,Z2796,Z5178,(R Z7316 u75 75)⟩,⟨(R u96 Z1652 96),Z3108,Z5671,(R Z7623 u118 118)⟩⟩,⟨⟨Z519,(R u98 (R u74 Z2182 74) 98),Z3620,(R Z6242 u75 75)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u48 Z2466 48),Z4901,(R Z6676 u118 118)⟩,⟨(R u96 Z1452 96),(R Z2890 u118 118),Z5257,(R (R Z7389 u75 75) u118 118)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3175,Z5727,(R (R Z1814 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨Z158,Z1924,(R u48 (R u32 Z3284 32) 48),Z5849⟩,⟨Z737,(R u112 Z2285 112),Z3764,(R Z6294 u77 77)⟩,⟨(R u32 Z1209 32),(R u50 (R u49 Z2531 49) 50),Z5067,(R Z6813 u118 118)⟩,⟨(R u96 Z1559 96),(R Z2996 u114 114),Z5306,(R (R Z7456 u77 77) u118 118)⟩⟩,⟨⟨(R Z299 u66 66),Z2016,Z3397,Z6016⟩,⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2349 48),Z3863,(R Z6432 u118 118)⟩,⟨(R Z1330 u10 10),(R u116 (R Z2675 u114 114) 116),Z5138,(R Z7102 u118 118)⟩,⟨(R u96 Z1606 96),Z3044,Z5540,(R Z7534 u118 118)⟩⟩,⟨⟨Z405,(R u112 Z2061 112),Z3555,(R Z6144 u105 105)⟩,⟨(R Z1015 u52 52),(R u48 Z2407 48),Z4751,Z6588⟩,⟨(R (R Z1409 u75 75) u89 89),Z2818,Z5186,(R (R Z7321 u75 75) u89 89)⟩,⟨(R u96 Z1656 96),(R (R Z3130 u53 53) u57 57),Z5686,(R Z7771 u118 118)⟩⟩,⟨⟨Z590,Z2205,Z3665,(R Z6258 u75 75)⟩,⟨Z1114,(R u112 Z2473 112),Z4926,(R Z6686 u118 118)⟩,⟨Z1482,Z2946,Z5261,(R Z7403 u77 77)⟩,⟨(R u98 Z1845 98),Z3184,Z5744,(R u98 Z1845 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R u116 (R u98 Z1858 98) 116),Z3233,Z5801⟩,⟨Z628,(R Z2240 u75 75),Z3704,(R (R Z6268 u75 75) u105 105)⟩,⟨Z1148,(R u112 Z2480 112),Z5053,Z6710⟩,⟨(R u32 Z1522 32),(R u50 Z2961 50),Z5266,(R Z7409 u77 77)⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R u98 Z1957 98),Z3320,Z5870⟩,⟨Z743,Z2312,Z3829,(R Z6338 u77 77)⟩,⟨(R u96 Z1229 96),(R u113 Z2612 113),Z5072,(R (R Z7071 u77 77) u89 89)⟩,⟨(R u32 Z1576 32),Z3009,Z5414,(R (R (R Z7469 u77 77) u105 105) u118 118)⟩⟩,⟨⟨Z320,Z2024,Z3437,Z6092⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u48 Z2362 48),Z3875,Z6448⟩,⟨(R Z1355 u89 89),(R u50 Z2745 50),Z5144,(R (R Z7294 u75 75) u77 77)⟩,⟨(R u32 Z1636 32),Z3056,Z5597,(R Z7598 u105 105)⟩⟩,⟨⟨(R u74 (R u73 Z492 73) 74),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3572,Z6160⟩,⟨(R u116 Z1024 116),(R u112 Z2428 112),Z4821,(R Z6612 u118 118)⟩,⟨(R u32 Z1430 32),Z2831,Z5217,(R Z7328 u75 75)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z3155 u117 117),Z5701,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R (R (R Z1894 u5 5) u33 33) u53 53),Z3260,Z5816⟩,⟨Z680,(R u48 Z2259 48),Z3756,(R Z6280 u75 75)⟩,⟨(R u85 Z1186 85),(R u112 Z2484 112),Z5060,(R Z6766 u75 75)⟩,⟨(R u32 Z1533 32),Z2978,Z5287,(R (R Z7435 u77 77) u89 89)⟩⟩,⟨⟨Z262,Z1990,Z3335,Z5942⟩,⟨(R Z775 u75 75),Z2319,Z3852,(R Z6384 u118 118)⟩,⟨(R u96 Z1241 96),(R u113 Z2617 113),Z5103,(R Z7078 u77 77)⟩,⟨(R u32 Z1582 32),Z3031,Z5501,(R Z7490 u89 89)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u48 Z2039 48),Z3454,(R Z6110 u77 77)⟩,⟨Z967,(R u112 Z2385 112),Z3879,(R Z6524 u89 89)⟩,⟨Z1380,Z2754,Z5152,(R Z7312 u75 75)⟩,⟨(R u96 Z1647 96),(R u116 Z3080 116),Z5648,(R Z7607 u118 118)⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z2162 u10 10) u34 34),Z3617,Z6168⟩,⟨(R u116 Z1031 116),(R u48 Z2457 48),Z4878,(R Z6640 u105 105)⟩,⟨(R u96 Z1444 96),Z2840,Z5242,(R (R Z7363 u75 75) u105 105)⟩,⟨Z1796,Z3163,Z5707,Z1796⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R (R (R Z1920 u69 69) u97 97) u117 117),(R u48 (R u32 Z3274 32) 48),Z5827⟩,⟨(R Z721 u77 77),(R u112 Z2273 112),Z3761,(R Z6288 u75 75)⟩,⟨Z1191,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z5064,(R Z6785 u77 77)⟩,⟨(R u96 Z1547 96),Z2988,Z5303,(R (R Z7443 u77 77) u89 89)⟩⟩,⟨⟨Z293,Z2007,Z3393,(R Z5970 u77 77)⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z2343 u77 77) u105 105),Z3860,Z6416⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u116 Z2672 116),Z5133,Z7082⟩,⟨(R u96 Z1602 96),Z3041,Z5529,Z7498⟩⟩,⟨⟨Z377,(R u48 Z2048 48),Z3512,Z6134⟩,⟨(R (R Z986 u67 67) u81 81),(R u48 Z2403 48),Z3884,(R Z6576 u105 105)⟩,⟨Z1404,Z2797,Z5183,(R Z7317 u75 75)⟩,⟨(R u96 Z1653 96),Z3109,Z5679,(R Z7624 u118 118)⟩⟩,⟨⟨Z531,Z2189,Z3644,(R Z6244 u75 75)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u48 Z2467 48),Z4904,(R Z6678 u118 118)⟩,⟨(R u96 Z1457 96),(R u113 Z2921 113),Z5258,(R Z7398 u77 77)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3176,Z5733,(R (R Z1815 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨Z159,(R Z1946 u34 34),(R u112 (R u96 Z3300 96) 112),Z5859⟩,⟨Z738,(R u112 Z2286 112),Z3820,(R Z6298 u77 77)⟩,⟨(R u32 Z1215 32),(R u116 (R u113 Z2602 113) 116),Z5068,(R Z6851 u118 118)⟩,⟨(R u96 Z1560 96),(R Z2998 u114 114),Z5309,(R Z7458 u77 77)⟩⟩,⟨⟨Z300,Z2017,Z3399,Z6020⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2351 48),Z3864,Z6436⟩,⟨(R Z1333 u10 10),(R u116 (R Z2676 u114 114) 116),Z5140,Z7104⟩,⟨(R u96 Z1607 96),Z3046,Z5541,Z7536⟩⟩,⟨⟨(R u74 (R u73 Z486 73) 74),(R u112 Z2064 112),Z3559,(R Z6150 u118 118)⟩,⟨Z1016,(R u48 Z2408 48),Z4757,Z6592⟩,⟨(R u32 Z1419 32),Z2821,Z5189,(R Z7323 u75 75)⟩,⟨(R u96 Z1657 96),(R (R Z3131 u53 53) u57 57),Z5692,(R Z7788 u118 118)⟩⟩,⟨⟨(R Z591 u10 10),Z2209,Z3666,(R Z6260 u75 75)⟩,⟨(R u85 Z1122 85),(R u112 Z2474 112),Z4932,Z6692⟩,⟨Z1485,(R u50 Z2957 50),Z5262,(R (R Z7404 u77 77) u105 105)⟩,⟨(R u98 Z1846 98),(R Z3208 u118 118),Z5745,(R u98 Z1846 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R u116 (R u98 Z1860 98) 116),Z3234,Z5813⟩,⟨Z634,(R u48 Z2249 48),Z3708,(R (R Z6274 u75 75) u118 118)⟩,⟨(R Z1172 u21 21),(R u112 Z2481 112),Z5057,Z6712⟩,⟨(R u32 Z1523 32),(R u50 Z2963 50),Z5267,(R Z7410 u77 77)⟩⟩,⟨⟨(R Z193 u66 66),(R Z1974 u118 118),Z3326,Z5871⟩,⟨Z749,Z2313,Z3830,(R Z6340 u77 77)⟩,⟨(R u96 Z1232 96),(R u113 Z2614 113),Z5077,(R Z7073 u77 77)⟩,⟨(R u32 Z1578 32),Z3018,Z5453,(R (R Z7480 u77 77) u118 118)⟩⟩,⟨⟨Z336,Z2025,Z3439,Z6100⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u48 Z2364 48),Z3876,(R Z6500 u89 89)⟩,⟨Z1374,Z2748,Z5145,(R (R Z7298 u75 75) u77 77)⟩,⟨(R u32 Z1642 32),Z3075,Z5603,(R Z7600 u118 118)⟩⟩,⟨⟨(R u74 (R u73 Z495 73) 74),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3614,Z6162⟩,⟨(R u116 Z1025 116),(R u112 Z2429 112),Z4848,Z6616⟩,⟨(R u32 Z1431 32),Z2833,Z5224,(R Z7329 u75 75)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z3156 u117 117),Z5702,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R (R (R Z1896 u5 5) u33 33) u53 53),Z3261,Z5823⟩,⟨(R Z694 u10 10),(R u48 Z2260 48),Z3758,(R Z6282 u75 75)⟩,⟨(R u85 Z1187 85),(R u112 Z2485 112),Z5061,(R Z6770 u75 75)⟩,⟨(R u32 Z1534 32),Z2979,Z5291,(R (R (R Z7437 u77 77) u89 89) u105 105)⟩⟩,⟨⟨Z263,Z1993,Z3337,Z5951⟩,⟨Z777,Z2329,Z3854,Z6388⟩,⟨(R u96 Z1242 96),(R u116 Z2660 116),Z5104,(R Z7079 u77 77)⟩,⟨(R u96 Z1599 96),Z3032,Z5505,Z7492⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u48 Z2044 48),Z3456,Z6116⟩,⟨(R (R Z983 u67 67) u81 81),(R u112 Z2388 112),Z3880,(R Z6528 u89 89)⟩,⟨Z1383,Z2787,Z5164,(R (R Z7313 u75 75) u105 105)⟩,⟨(R u96 Z1650 96),Z3101,Z5649,Z7609⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R u98 (R u74 Z2177 74) 98),Z3618,(R (R Z6234 u75 75) u77 77)⟩,⟨Z1036,(R u48 Z2458 48),Z4882,(R Z6644 u105 105)⟩,⟨(R u96 Z1446 96),(R Z2865 u52 52),Z5253,(R (R Z7365 u75 75) u118 118)⟩,⟨(R Z1812 u97 97),Z3164,Z5712,(R Z1812 u97 97)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z1922 u69 69) u97 97) u117 117),(R u48 (R u32 Z3280 32) 48),Z5835⟩,⟨Z735,(R u112 Z2279 112),Z3762,(R Z6290 u75 75)⟩,⟨Z1193,(R u50 (R u49 Z2527 49) 50),Z5065,Z6793⟩,⟨(R u96 Z1556 96),(R Z2993 u114 114),Z5304,(R Z7453 u77 77)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z2014,Z3394,Z5978⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R Z2344 u77 77) u105 105),Z3861,(R Z6424 u105 105)⟩,⟨Z1307,(R u116 Z2673 116),Z5135,Z7086⟩,⟨(R u96 Z1603 96),Z3042,Z5531,Z7499⟩⟩,⟨⟨Z378,(R u48 Z2050 48),Z3514,Z6136⟩,⟨(R (R Z988 u67 67) u81 81),(R u48 Z2404 48),Z3885,(R Z6582 u118 118)⟩,⟨(R (R Z1407 u75 75) u89 89),Z2807,Z5184,(R Z7318 u75 75)⟩,⟨(R u96 Z1654 96),Z3115,Z5681,(R Z7626 u118 118)⟩⟩,⟨⟨Z573,Z2203,Z3656,(R (R Z6250 u75 75) u89 89)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u48 Z2471 48),Z4910,(R Z6680 u118 118)⟩,⟨Z1466,(R u113 Z2924 113),Z5259,(R (R Z7400 u77 77) u89 89)⟩,⟨Z1818,Z3181,Z5738,Z1818⟩⟩⟩,⟨⟨⟨Z187,(R Z1950 u34 34),(R u112 (R u96 Z3306 96) 112),Z5862⟩,⟨Z739,Z2295,Z3823,(R Z6314 u77 77)⟩,⟨(R u32 Z1216 32),(R u116 (R u113 Z2603 113) 116),Z5069,(R Z7055 u75 75)⟩,⟨(R u32 Z1573 32),Z2999,Z5312,(R Z7459 u77 77)⟩⟩,⟨⟨Z308,Z2018,Z3433,Z6026⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2352 48),Z3868,Z6440⟩,⟨(R u74 Z1347 74),(R u116 (R Z2677 u114 114) 116),Z5141,(R Z7140 u118 118)⟩,⟨(R u32 Z1628 32),Z3048,Z5561,(R Z7541 u118 118)⟩⟩,⟨⟨(R u74 (R u73 Z488 73) 74),(R u112 Z2067 112),Z3560,(R Z6152 u118 118)⟩,⟨Z1017,(R u48 Z2409 48),Z4763,Z6596⟩,⟨(R u32 Z1420 32),Z2822,Z5197,(R Z7324 u75 75)⟩,⟨(R u96 Z1658 96),Z3150,Z5694,(R u96 Z1658 96)⟩⟩,⟨⟨(R Z616 u75 75),(R Z2236 u105 105),Z3672,(R Z6262 u75 75)⟩,⟨(R u85 Z1126 85),(R u112 Z2475 112),Z5001,Z6696⟩,⟨(R u85 Z1507 85),Z2958,Z5263,(R (R Z7406 u77 77) u118 118)⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z3210 u118 118),Z5746,(R u116 (R u98 Z1847 98) 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z1871,Z3235,Z5814⟩,⟨Z671,(R u48 Z2254 48),Z3710,(R (R Z6276 u75 75) u118 118)⟩,⟨(R u85 Z1177 85),(R u112 Z2482 112),Z5058,Z6734⟩,⟨(R u32 Z1531 32),(R u50 Z2964 50),Z5272,(R Z7415 u77 77)⟩⟩,⟨⟨Z247,Z1977,Z3331,Z5872⟩,⟨(R (R Z773 u75 75) u77 77),Z2314,Z3831,(R Z6344 u77 77)⟩,⟨(R u96 Z1235 96),(R u113 Z2615 113),Z5083,(R (R Z7075 u77 77) u105 105)⟩,⟨(R u32 Z1580 32),(R (R Z3023 u51 51) u57 57),Z5459,(R (R Z7481 u77 77) u118 118)⟩⟩,⟨⟨Z346,Z2027,Z3451,(R Z6106 u75 75)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u112 Z2375 112),Z3877,(R (R Z6516 u89 89) u118 118)⟩,⟨Z1375,Z2749,Z5146,(R Z7307 u75 75)⟩,⟨(R u96 Z1645 96),(R Z3077 u52 52),Z5624,Z7602⟩⟩,⟨⟨(R u74 Z498 74),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3615,Z6164⟩,⟨(R u116 Z1028 116),(R u112 Z2431 112),Z4854,Z6624⟩,⟨(R u32 Z1432 32),(R Z2834 u117 117),Z5230,(R Z7330 u75 75)⟩,⟨Z1765,(R Z3157 u117 117),Z5704,Z1765⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R (R (R Z1897 u5 5) u33 33) u53 53),Z3262,Z5825⟩,⟨Z695,(R u48 Z2261 48),Z3759,(R Z6284 u75 75)⟩,⟨(R u85 Z1188 85),(R u112 Z2487 112),Z5062,(R Z6780 u77 77)⟩,⟨(R u32 Z1535 32),Z2984,Z5293,(R (R Z7440 u77 77) u89 89)⟩⟩,⟨⟨Z287,Z1996,Z3339,Z5956⟩,⟨(R u48 (R u32 Z787 32) 48),Z2335,Z3858,(R Z6408 u89 89)⟩,⟨(R u96 Z1245 96),(R u116 Z2664 116),Z5110,(R Z7080 u77 77)⟩,⟨(R u96 Z1600 96),Z3035,Z5506,Z7493⟩⟩,⟨⟨(R Z350 u69 69),(R u48 Z2045 48),Z3460,Z6120⟩,⟨(R Z984 u81 81),(R u112 Z2389 112),Z3881,(R Z6532 u89 89)⟩,⟨Z1385,Z2795,Z5167,(R (R Z7315 u75 75) u118 118)⟩,⟨(R u96 Z1651 96),Z3105,Z5658,(R Z7616 u105 105)⟩⟩,⟨⟨Z518,(R u98 (R u74 Z2180 74) 98),Z3619,(R Z6240 u75 75)⟩,⟨(R u85 Z1070 85),(R u48 Z2461 48),Z4900,(R Z6648 u105 105)⟩,⟨(R u96 Z1450 96),(R Z2866 u52 52),Z5255,(R Z7367 u75 75)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3166,Z5726,(R (R Z1813 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),(R (R (R Z1923 u69 69) u97 97) u117 117),(R u48 (R u32 Z3283 32) 48),Z5836⟩,⟨Z736,(R u112 Z2280 112),Z3763,(R Z6292 u75 75)⟩,⟨Z1199,(R u50 (R u49 Z2529 49) 50),Z5066,Z6809⟩,⟨(R u96 Z1558 96),(R Z2994 u114 114),Z5305,(R (R Z7454 u77 77) u105 105)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z2015,Z3395,(R Z6012 u118 118)⟩,⟨(R u112 (R u96 Z813 96) 112),(R Z2345 u77 77),Z3862,(R Z6430 u118 118)⟩,⟨Z1316,(R u116 Z2674 116),Z5137,Z7093⟩,⟨(R u96 Z1604 96),Z3043,Z5537,Z7500⟩⟩,⟨⟨Z379,(R u112 Z2058 112),Z3536,Z6140⟩,⟨(R Z1014 u52 52),(R u48 Z2405 48),Z3886,(R Z6584 u118 118)⟩,⟨(R Z1408 u89 89),(R (R Z2813 u51 51) u53 53),Z5185,(R Z7319 u75 75)⟩,⟨(R u96 Z1655 96),Z3121,Z5684,Z7631⟩⟩,⟨⟨(R Z588 u10 10),Z2204,Z3663,(R (R Z6252 u75 75) u89 89)⟩,⟨Z1095,(R u112 Z2472 112),Z4916,(R Z6684 u118 118)⟩,⟨Z1476,(R u113 Z2930 113),Z5260,(R Z7402 u77 77)⟩,⟨(R (R Z1844 u34 34) u52 52),Z3182,Z5743,(R (R Z1844 u34 34) u52 52)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u98 Z1951 98),(R u112 (R u96 Z3309 96) 112),Z5865⟩,⟨Z740,Z2305,Z3827,(R (R Z6330 u77 77) u118 118)⟩,⟨(R u32 Z1218 32),(R u116 (R u113 Z2604 113) 116),Z5070,(R (R Z7063 u75 75) u118 118)⟩,⟨(R u32 Z1574 32),Z3005,Z5362,(R (R Z7463 u77 77) u118 118)⟩⟩,⟨⟨Z309,Z2019,Z3434,Z6052⟩,⟨Z883,(R u48 Z2360 48),Z3869,Z6444⟩,⟨(R u74 Z1350 74),(R u116 (R Z2678 u114 114) 116),Z5142,Z7142⟩,⟨(R u32 Z1629 32),Z3050,Z5576,Z7543⟩⟩,⟨⟨(R u74 (R u73 Z489 73) 74),(R u112 Z2070 112),Z3564,Z6156⟩,⟨Z1018,(R u48 Z2410 48),Z4773,Z6598⟩,⟨(R u32 Z1425 32),Z2823,Z5203,(R (R Z7325 u75 75) u105 105)⟩,⟨(R u98 Z1749 98),(R Z3152 u117 117),Z5696,(R u98 Z1749 98)⟩⟩,⟨⟨Z621,(R (R Z2237 u75 75) u105 105),Z3675,(R Z6264 u75 75)⟩,⟨(R u85 Z1127 85),(R u112 Z2476 112),Z5007,Z6700⟩,⟨(R (R Z1515 u77 77) u89 89),Z2959,Z5264,(R Z7407 u77 77)⟩,⟨(R u98 Z1848 98),Z3222,Z5749,(R u98 Z1848 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13692 ok13692)
