import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s36530 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3260709) (lf 9224263839749136498724) (lf 1106053)) (node (lf 810742502202318980) (lf 7896107267041817853976) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127008023060679) (lf 141302814277665) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827033) (lf 7453160220494521352200) (lf 1827033) (lf 1827033))) (node (node (lf 1155085) (lf 3490145) (lf 1044950569250865194) (lf 1155085)) (node (lf 130304812884109) (lf 7527109338470707314718) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 738678859104550926) (lf 112713566560397) (lf 112713566560397)) (node (lf 1126030764565946570) (lf 9224047653772882788364) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 97316511015053) (lf 918841536971112478) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685058213) (lf 9371846803936382615596) (lf 12685058213) (lf 12685058213)) (node (lf 14027432081) (lf 1157532867380150308) (lf 14027432081) (lf 14027432081)) (node (lf 138555109966004) (lf 8707601871202370748430) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 101715094462601) (lf 9371864802941729341456) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325179) (lf 9372026953419035902006) (lf 17114325179) (lf 17114325179)) (node (lf 16711885001) (lf 1157552660737228868) (lf 16711885001) (lf 16711885001)) (node (lf 17114816735) (lf 9224263830953043476500) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 10134560903) (lf 3506477) (lf 1044926379994726438) (lf 10134560903)) (node (lf 100617059360903) (lf 7895918118056491204636) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527527676485877768) (lf 1157533965012746248) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876163) (lf 8707610875103090622472) (lf 1876163) (lf 1876163))) (node (node (lf 112711552868493) (lf 3482023) (lf 8560235113882099269700) (lf 112711552868493)) (node (lf 97318524477583) (lf 7822203205952626606120) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 1062927584633036814) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 9224119711366920847372) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46732801187861) (lf 7526956208386795044880) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282290327) (lf 9372080991117006307372) (lf 12282290327) (lf 12282290327)) (node (lf 46734814781461) (lf 91262283989025) (lf 46734814781461) (lf 46734814781461)) (node (lf 139653413519542) (lf 1071934784022069262) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 14631256220) (lf 9371648634557661675544) (lf 14631256220) (lf 14631256220)) (node (lf 401441) (lf 9371909869724328706120) (lf 401441) (lf 401441)) (node (lf 14698569931) (lf 1071965570347876385) (lf 14698569931) (lf 14698569931)) (node (lf 3350935) (lf 882787994900447254) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989885655154697) (lf 3260741) (lf 9224263840848648126502) (lf 1188989885655154697)) (node (lf 128104984289447) (lf 7896107269240841109532) (lf 128104984289447) (lf 128104984289447)) (node (lf 7969930299079227113608) (lf 725162012774154252) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908967) (lf 9224263824355973709832) (lf 1908967) (lf 1908967))) (node (node (lf 3154370575) (lf 3441021) (lf 8707809069770579001418) (lf 3154370575)) (node (lf 7583703081) (lf 9150422822457658785832) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967695) (lf 882794047583322132) (lf 131405666967695) (lf 131405666967695)) (node (lf 8855513644349823500462) (lf 7748542315054057996300) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954862087519273109) (lf 6346391609265000529936) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1414197357364871227) (lf 8855364992568851546158) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14295802005) (lf 107756703268897) (lf 14295802005) (lf 14295802005)) (node (lf 69827377979451) (lf 8560199055398266290190) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1302559) (lf 7822176175558769311768) (lf 1302559) (lf 1302559)) (node (lf 9445588753034933305504) (lf 9150566957436944203852) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832804045) (lf 1157555960211685458) (lf 14832804045) (lf 14832804045)) (node (lf 3375377) (lf 9224281846451064619030) (lf 3375377) (lf 3375377)))) (node (node (node (lf 92919001391241) (lf 3457357) (lf 945863679390810154) (lf 92919001391241)) (node (lf 3154485291) (lf 7895981169550786134046) (lf 3154485291) (lf 3154485291)) (node (lf 1053962173263995074) (lf 945844441829752844) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 128108608430249) (lf 7231763265011608305676) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927828394321764486) (lf 878288798956634136) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1491124) (lf 9150566937645734903848) (lf 1491124) (lf 1491124)) (node (lf 8781650092016033906830) (lf 882787994900373526) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507191877809) (lf 9224038647673139658766) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615582834823) (lf 7527046280379342618640) (lf 100615582834823) (lf 100615582834823)) (node (lf 12685107381) (lf 9372080992216517935150) (lf 12685107381) (lf 12685107381)) (node (lf 14967038151) (lf 141303082745898) (lf 14967038151) (lf 14967038151)) (node (lf 1144052860663316666) (lf 7453223277486374420500) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 270353) (lf 7600842268271616311320) (lf 270353) (lf 270353)) (node (lf 125908377247941) (lf 9372026969911710318676) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038159) (lf 5460875831733246869512) (lf 14967038159) (lf 14967038159)) (node (lf 3326231) (lf 1044925280483098660) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 9463472261) (lf 3211559) (lf 8781559996377811468324) (lf 9463472261)) (node (lf 1026919682631049348) (lf 9371864807339775852568) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7896134315035445444742) (lf 1157503178686709768) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1810649) (lf 7231862342004387381256) (lf 1810649) (lf 1810649))) (node (node (lf 5167620109) (lf 3309929) (lf 1071984262045827114) (lf 5167620109)) (node (lf 1062952877965025420) (lf 9371864810638310735902) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306155323589) (lf 88520215838734) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 7453223273088327909388) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114910844559503) (lf 927848737299611694) (lf 114910844559503) (lf 114910844559503)) (node (lf 34638307581975) (lf 9150503889449974857772) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855378520966094717072) (lf 1157536165915082788) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1135043460841767092) (lf 7231871352502177021966) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 6789122479188201341064) (lf 9372062961325334003728) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819226783) (lf 9371873833230728282170) (lf 12819226783) (lf 12819226783)) (node (lf 12765570287955625001034) (lf 1126007667169984545) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105473) (lf 8560235087493820203028) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 7305793449980110340134) (lf 11208351879)) (node (lf 1035927981128999046) (lf 7379454319987958022172) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128106595147973) (lf 1157540562082611208) (lf 128106595147973) (lf 128106595147973)) (node (lf 128658297356482) (lf 909801896485928968) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 112711552966797) (lf 3375481) (lf 9224434994127162933316) (lf 112711552966797)) (node (lf 131404458745999) (lf 9150368779262130241576) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232104534087) (lf 1125988427059118094) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826572574767) (lf 945832893065019404) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1243039680132513813) (lf 9371630615761105649680) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8120639529) (lf 8855274920576303972398) (lf 8120639529) (lf 8120639529)) (node (lf 12544200349672429617172) (lf 1157532867514368038) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1693423836756377656) (lf 7748515294555805351950) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 10478020867438799912972) (lf 6641539518842936737816) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1564833) (lf 9298239987019668127816) (lf 1564833) (lf 1564833)) (node (lf 6241869901) (lf 1157562556476244038) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 1044917583901704214) (lf 3514795) (lf 3514795)))) (node (node (node (lf 84122371432583) (lf 3211591) (lf 8781559997477323096102) (lf 84122371432583)) (node (lf 128104984289445) (lf 9371900838335818137628) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443753096) (lf 1157515273583230988) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 8781559980984648679432) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961593105864873607183) (lf 3359103) (lf 9224444004624952574026) (lf 9961593105864873607183)) (node (lf 11879702673) (lf 7896107275837910876200) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491851) (lf 1157552657516003348) (lf 131406606491851) (lf 131406606491851)) (node (lf 1974385) (lf 8707809035685718540300) (lf 1974385) (lf 1974385))) (node (node (lf 30238650343447) (lf 7379409277394614468624) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564859) (lf 8855401021365870575662) (lf 1564859) (lf 1564859)) (node (lf 52232641470487) (lf 108862456250410) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523833435) (lf 8560235084195285319694) (lf 8523833435) (lf 8523833435))) (node (node (lf 10551960982613844549654) (lf 6862963498122637312024) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1728707) (lf 9372026965513663807564) (lf 1728707) (lf 1728707)) (node (lf 16980353181) (lf 1126027460996972648) (lf 16980353181) (lf 16980353181)) (node (lf 3490065) (lf 7231871364596804927524) (lf 3490065) (lf 3490065)))) (node (node (node (lf 6198790635083801870468) (lf 3277139) (lf 1126007667169984554) (lf 6198790635083801870468)) (node (lf 24741897609229) (lf 9371720695450234617886) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 1157552656979132428) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063176) (lf 8559928838321111941132) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1187857) (lf 878288799225069596) (lf 1187857) (lf 1187857)) (node (lf 1387141674337476628) (lf 9298275998224501112872) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 5436448841) (lf 1044923634303172630) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464107210014928) (lf 7305586271203111387150) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118209782210711) (lf 9371729694952907980816) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 9371864822732938641460) (lf 12685058221) (lf 12685058221)) (node (lf 8120901719) (lf 137449758998570) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025499227422780) (lf 9224119715764967358484) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319057) (lf 8855220865286147522584) (lf 1319057) (lf 1319057)) (node (lf 7822338331541218279556) (lf 9372026971011221946454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14966972575) (lf 639585916695986184) (lf 14966972575) (lf 14966972575)) (node (lf 3375389) (lf 7305793448880598712356) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 10000375941) (lf 3326247) (lf 8781596025174830497828) (lf 10000375941)) (node (lf 1324087980348211239) (lf 9298275989428408090648) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1646665) (lf 738678858701897736) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 8560027915313891016712) (lf 1777873) (lf 1777873))) (node (node (lf 42334217707533) (lf 3244399) (lf 7453376426261984362564) (lf 42334217707533)) (node (lf 61026184060971) (lf 9372080983420424912926) (lf 61026184060971) (lf 61026184060971)) (node (lf 121509793800333) (lf 891790796242821134) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639378441399271468) (lf 9224110704167666089996) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 114910844559497) (lf 1144046259834699888) (lf 114910844559497) (lf 114910844559497)) (node (lf 1515703) (lf 9298086849239174463532) (lf 1515703) (lf 1515703)) (node (lf 1522266157846528083) (lf 1157552658589745188) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16711868599) (lf 8560036925811680657422) (lf 16711868599) (lf 16711868599))) (node (node (lf 7969822190145161560200) (lf 6346382606463792283672) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 516153) (lf 8855355999663247949896) (lf 516153) (lf 516153)) (node (lf 14832853203) (lf 909835987185123398) (lf 14832853203) (lf 14832853203)) (node (lf 1056881) (lf 9224443974938138624020) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 8707745999584586399782) (lf 13356032135)) (node (lf 22542605918217) (lf 9371720694350722990108) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125705) (lf 1157555955245629448) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241445) (lf 1071931485487185928) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453732493) (lf 3473785) (lf 8781560015069509140550) (lf 918828892453732493)) (node (lf 1071961176731410574) (lf 9371756729744811786280) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 61029271330887) (lf 738671705165406228) (lf 61029271330887) (lf 61029271330887)) (node (lf 1648379043718479918) (lf 7453367388276404027404) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 117108257235077) (lf 6420169578360718196752) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639129) (lf 8855337970971087274030) (lf 12416639129) (lf 12416639129)) (node (lf 14832804051) (lf 1157536166049300518) (lf 14832804051) (lf 14832804051)) (node (lf 2040025) (lf 9224254820455253835790) (lf 2040025) (lf 2040025))) (node (node (lf 85837127663781805736230924) (lf 7600770210677578252312) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548449) (lf 9372081006510169096264) (lf 1548449) (lf 1548449)) (node (lf 6241820701) (lf 1157554860163170378) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 7453367393773962166294) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110511187370119) (lf 3342663) (lf 8781596026274342125606) (lf 110511187370119)) (node (lf 128104984289417) (lf 6715371534432717832222) (lf 128104984289417) (lf 128104984289417)) (node (lf 6107537483) (lf 141296639754252) (lf 6107537483) (lf 6107537483)) (node (lf 15503777959) (lf 8781596009781667708936) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938927759) (lf 3539327) (lf 9224444023316650246252) (lf 96217938927759)) (node (lf 16174686381) (lf 8855355982071061905448) (lf 16174686381) (lf 16174686381)) (node (lf 122609439662223) (lf 1125988427461771284) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279995991999184944) (lf 9224443970540092112908) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1252030385236410391) (lf 8043492064049366286352) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094124085) (lf 8855419035764380090414) (lf 4094124085) (lf 4094124085)) (node (lf 119311441748119) (lf 141300800765994) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067163867) (lf 8707908115977032499214) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 14966579351) (lf 7822194189957278826520) (lf 14966579351) (lf 14966579351)) (node (lf 1459212463857270853) (lf 8855419053356566134862) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054815) (lf 1157562559026380908) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 8560036937906308562980) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7379454317793767399558) (lf 3424599) (lf 1062958370958917674) (lf 7379454317793767399558)) (node (lf 90673421238059478307651596) (lf 7895990176750040891422) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 1157555955514064908) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579047833768) (lf 666609713483513868) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 26939175854089) (lf 981891931620196380) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515701) (lf 7600842279266732589100) (lf 1515701) (lf 1515701)) (node (lf 5436416017) (lf 1157562553255018518) (lf 5436416017) (lf 5436416017)) (node (lf 1007699) (lf 9224047654872394416142) (lf 1007699) (lf 1007699))) (node (node (lf 963870386017198214) (lf 7379535378184181071888) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16980091053) (lf 8855337975369133785142) (lf 16980091053) (lf 16980091053)) (node (lf 8120901705) (lf 891820489163980868) (lf 8120901705) (lf 8120901705)) (node (lf 16980484317) (lf 945837291111530516) (lf 16980484317) (lf 16980484317))) (node (node (lf 160531650773029) (lf 7379517368183718068248) (lf 160531650773029) (lf 160531650773029)) (node (lf 1630279) (lf 9372026973210245202010) (lf 1630279) (lf 1630279)) (node (lf 778273) (lf 7748272096877392019464) (lf 778273) (lf 778273)) (node (lf 3490077) (lf 8707745998485074772004) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 13221666949) (lf 3195179) (lf 882796790993469478) (lf 13221666949)) (node (lf 100617059377319) (lf 6346391615862070296604) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 141296371318792) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712289) (lf 7231871349203642138632) (lf 1712289) (lf 1712289))) (node (node (lf 95117487743109) (lf 3375473) (lf 8560199085085080240196) (lf 95117487743109)) (node (lf 61027123585067) (lf 9150359772062875484200) (lf 61027123585067) (lf 61027123585067)) (node (lf 8117504253868195217548) (lf 1157536164438687758) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167116) (lf 7453232280287582666764) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220629) (lf 6346364587667236257808) (lf 1220629) (lf 1220629)) (node (lf 12282290327) (lf 9298140892434703007788) (lf 12282290327) (lf 12282290327)) (node (lf 119860996235458) (lf 1071946882073083940) (lf 119860996235458) (lf 119860996235458)) (node (lf 139654621610198) (lf 909805195020812302) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 14698373279) (lf 7895909108658213191704) (lf 14698373279) (lf 14698373279)) (node (lf 499761) (lf 8855365006862502707272) (lf 499761) (lf 499761)) (node (lf 14967070931) (lf 1044943972181000225) (lf 14967070931) (lf 14967070931)) (node (lf 2105585) (lf 9224110709665224228886) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 7748524314949199642662) (lf 40133852274697)) (node (lf 89464347826477860678582280) (lf 7379517370382741323804) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595131529) (lf 639588115115261964) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876165) (lf 8560172030501967134728) (lf 1876165) (lf 1876165))) (node (node (lf 3154255887) (lf 3219847) (lf 8781596043866528170054) (lf 3154255887)) (node (lf 7583703087) (lf 9150404808059149271080) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967755) (lf 1157516373631746068) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507191861423) (lf 7748524300655548481548) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117110136348821) (lf 8855139796094808195088) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622825) (lf 9298077843139431333934) (lf 16711622825) (lf 16711622825)) (node (lf 14564368581) (lf 1062940778772611105) (lf 14564368581) (lf 14564368581)) (node (lf 16712016089) (lf 8707754993589701623822) (lf 16712016089) (lf 16712016089))) (node (node (lf 12684861581) (lf 6420223625954293252120) (lf 12684861581) (lf 12684861581)) (node (lf 2105529) (lf 8855392030659290234956) (lf 2105529) (lf 2105529)) (node (lf 14832853205) (lf 1044950573076250706) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 7748524306153106620438) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110510650499205) (lf 3539273) (lf 9224434977634488516646) (lf 110510650499205)) (node (lf 8560118005452542083208) (lf 6420241643651337650206) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 129207314784459) (lf 891789696731193356) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129453998121) (lf 9224443968341068857352) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124955783) (lf 878296495001272336) (lf 113810124955783) (lf 113810124955783)) (node (lf 8855234388183685070992) (lf 9150512894450206359592) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8191291231262545068174) (lf 1157516373765963798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107241) (lf 7305577264003856629774) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1252047979033116695) (lf 6420223621556246741008) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107765) (lf 9298239972726016966702) (lf 8389107765) (lf 8389107765)) (node (lf 14967038163) (lf 141301337702442) (lf 14967038163) (lf 14967038163)) (node (lf 140204578791611) (lf 9224443971639603740686) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1318945) (lf 9297933715856727310360) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 9298276019115222040654) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 7453115184498247565320) (lf 14967070935) (lf 14967070935)) (node (lf 3211543) (lf 882795691481841700) (lf 3211543) (lf 3211543)))) (node (node (node (lf 614413) (lf 3318163) (lf 1044946171204288554) (lf 614413)) (node (lf 130304007577741) (lf 7379508364282998194206) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 1157506477624295438) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 9224038646573628030988) (lf 15906726091) (lf 15906726091))) (node (node (lf 82209907429036952849072140) (lf 878296495940796446) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12148056213) (lf 9371765739143089799212) (lf 12148056213) (lf 12148056213)) (node (lf 16174948559) (lf 90170758348836) (lf 16174948559) (lf 16174948559)) (node (lf 16980418773) (lf 7305649321597894688782) (lf 16980418773) (lf 16980418773))) (node (node (lf 84628054252200188107210772) (lf 7896107262643771342864) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341855) (lf 9371873831031705026614) (lf 8523341855) (lf 8523341855)) (node (lf 16711885015) (lf 945863679390810145) (lf 16711885015) (lf 16711885015)) (node (lf 14093889002893577273406) (lf 7748515297854340235284) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 95119098552453) (lf 7896044216647034552344) (lf 95119098552453) (lf 95119098552453)) (node (lf 179226167279687) (lf 9372081028500401651824) (lf 179226167279687) (lf 179226167279687)) (node (lf 729121) (lf 7453151213295266594824) (lf 729121) (lf 729121)) (node (lf 3490079) (lf 7748524313849688014884) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1597573) (lf 3309861) (lf 7748542328248197529636) (lf 1597573)) (node (lf 1026919682631073957) (lf 9298059816646293913624) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 118210990497927) (lf 725156514947497992) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827025) (lf 9224047651573859532808) (lf 1827025) (lf 1827025))) (node (node (lf 1946296333) (lf 3514795) (lf 1062964968028782634) (lf 1946296333)) (node (lf 846773498580074636) (lf 7822257243650597011486) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130306960629963) (lf 747686058359308302) (lf 130306960629963) (lf 130306960629963)) (node (lf 1941613) (lf 738667307521572876) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 954870333990141982) (lf 114908697059469) (lf 114908697059469)) (node (lf 12148056213) (lf 7600977387255553949740) (lf 12148056213) (lf 12148056213)) (node (lf 16174948553) (lf 891802890870751265) (lf 16174948553) (lf 16174948553)) (node (lf 138555109834932) (lf 8781388847497343172622) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 101715094446217) (lf 9371873810140984098832) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819292335) (lf 9372062982216054931510) (lf 12819292335) (lf 12819292335)) (node (lf 14564270233) (lf 1157554859760517188) (lf 14564270233) (lf 14564270233)) (node (lf 17114718431) (lf 7748542319452104507412) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 11208302727) (lf 3522863) (lf 1062940778772643878) (lf 11208302727)) (node (lf 127005875364007) (lf 8855148809891132719132) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485861384) (lf 909815644542287880) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925351) (lf 9224119709167897591816) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049477) (lf 3506545) (lf 8707809066472044118084) (lf 95118293049477)) (node (lf 131403519221927) (lf 7895990182247599030312) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 1157554856136638478) (lf 1695823) (lf 1695823)) (node (lf 9298240007367613317292) (lf 882782497342308364) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1243022086335823893) (lf 7600743184681767469072) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 3825655833) (lf 7379508373079091216430) (lf 3825655833) (lf 3825655833)) (node (lf 48933972254741) (lf 91270269976614) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 1125977980355821582) (lf 2039929) (lf 2039929))) (node (node (lf 14631256222) (lf 6198817661073102192664) (lf 14631256222) (lf 14631256222)) (node (lf 96718788214909369626001440) (lf 8855419050058031251528) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16846119123) (lf 1157555959406379078) (lf 16846119123) (lf 16846119123)) (node (lf 3416479) (lf 891795194289405974) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188989886728896521) (lf 3293509) (lf 7748542329347709157414) (lf 1188989886728896521)) (node (lf 128105521160359) (lf 9371846795140289593372) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560226109437932765320) (lf 1157507577001721868) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 7748542312855034740744) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301854223) (lf 3473789) (lf 8781596046065551425610) (lf 5301854223)) (node (lf 7583703057) (lf 7527172394363048755240) (lf 7583703057) (lf 7583703057)) (node (lf 122609439695047) (lf 1157532866306408468) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762365821102) (lf 8560199054298754662412) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 954862087250813060) (lf 6420178585559972954128) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1548475) (lf 9150512897748741242926) (lf 1548475) (lf 1548475)) (node (lf 8117540287063797563540) (lf 107762944606250) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389615707) (lf 8707773007988211138574) (lf 8389615707) (lf 8389615707))) (node (node (lf 34636696838159) (lf 7895963151853741735960) (lf 34636696838159) (lf 34636696838159)) (node (lf 1614019) (lf 9298140910026889052236) (lf 1614019) (lf 1614019)) (node (lf 16980353237) (lf 1157562557281550418) (lf 16980353237) (lf 16980353237)) (node (lf 3408145) (lf 8707809041183276679190) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110511187435657) (lf 3490125) (lf 1044942872669356074) (lf 110511187435657)) (node (lf 3959791659) (lf 8043555122140730982430) (lf 3959791659) (lf 3959791659)) (node (lf 1053962173398212802) (lf 1157540562351046668) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 128108474212521) (lf 7305550241306580729868) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927837190414786694) (lf 878296495538143256) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1523892) (lf 9150666016837537234984) (lf 1523892) (lf 1523892)) (node (lf 5436465229) (lf 882794047717539862) (lf 5436465229) (lf 5436465229)) (node (lf 132507057856721) (lf 6051207674188580175886) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118207768879239) (lf 9371720687753653223440) (lf 118207768879239) (lf 118207768879239)) (node (lf 12685107373) (lf 9371765743541136310324) (lf 12685107373) (lf 12685107373)) (node (lf 122609976533143) (lf 130849266024481) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135045110511911098) (lf 9224110708565712601108) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1319071) (lf 7822203197156533583896) (lf 1319071) (lf 1319071)) (node (lf 117111747289221) (lf 9298276022413756923988) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587351) (lf 5534662808028219293704) (lf 17114587351) (lf 17114587351)) (node (lf 3408153) (lf 1062939679261016100) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 10000343173) (lf 3227943) (lf 9224281854147646013476) (lf 10000343173)) (node (lf 1368103) (lf 9371873814539030609944) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 725160912994074632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1810641) (lf 7305649318299359805448) (lf 1810641) (lf 1810641))) (node (node (lf 5167751181) (lf 3342697) (lf 1126027458379579434) (lf 5167751181)) (node (lf 1062952877763625100) (lf 8855419026968287068190) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724033677) (lf 141296773971982) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 7748371178268217606156) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97316510998665) (lf 1144021519950659638) (lf 97316510998665) (lf 97316510998665)) (node (lf 11437260579666835849238) (lf 9298077842039919706156) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1728595) (lf 945846087204503585) (lf 1728595) (lf 1728595)) (node (lf 17114800311) (lf 7305658328797149446158) (lf 17114800311) (lf 17114800311))) (node (node (lf 7969714099905612644488) (lf 9372080975723843518480) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114325167) (lf 9298239979323086733370) (lf 17114325167) (lf 17114325167)) (node (lf 12765696389844770185298) (lf 1126007667640188996) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1056895) (lf 8707809040083765051412) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 7453367402570055188518) (lf 13355835527)) (node (lf 1035927981531652230) (lf 7600815248872875294748) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 110514274869385) (lf 1157552656710696968) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906709733) (lf 945830694041763848) (lf 15906709733) (lf 15906709733))) (node (node (lf 774704907479523460) (lf 3408249) (lf 9224444001326417690692) (lf 774704907479523460)) (node (lf 855780697969049742) (lf 9297942731852075089960) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197556295) (lf 1125977980826238990) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856700463) (lf 1044912086343565324) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516339658901) (lf 5829873768000938803216) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639513) (lf 9371783754641110941742) (lf 8120639513) (lf 8120639513)) (node (lf 119311307530437) (lf 891803990382395425) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872528070709319761976) (lf 8560172033800502018062) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10478164982626875768844) (lf 6862900447727854010392) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 2105535) (lf 9372026963314640552008) (lf 2105535) (lf 2105535)) (node (lf 6241869853) (lf 945866983227408458) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 1062931982679621654) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92918464454791) (lf 3227975) (lf 9224281855247157641254) (lf 92918464454791)) (node (lf 101716168319113) (lf 9372026939125384740892) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 747686058225090572) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 9224281838754483224584) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365063) (lf 3383707) (lf 8707908153360427843666) (lf 87420906365063)) (node (lf 16174686383) (lf 8043681228427855724584) (lf 16174686383) (lf 16174686383)) (node (lf 122609439694991) (lf 1157554856539291668) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856946281) (lf 8781596011980690964492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47830836387863) (lf 7526983229984559317008) (lf 47830836387863) (lf 47830836387863)) (node (lf 16845889723) (lf 9150548926545760272430) (lf 16845889723) (lf 16845889723)) (node (lf 47834326425623) (lf 141300532297770) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523833403) (lf 8707809036785230168078) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960982613844549646) (lf 7379472332187444281368) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1613893) (lf 9298276018015710412876) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 1157562558757945448) (lf 6376087631) (lf 6376087631)) (node (lf 3522833) (lf 7305658340891777351716) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7379382255801213173892) (lf 3293523) (lf 909835981346619434) (lf 7379382255801213173892)) (node (lf 59926403964965) (lf 7379481342685233922078) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710733) (lf 1062926485121409036) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052579048063144) (lf 8707502790911056789516) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9346855575561) (lf 900827138327379996) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363464596172608667668) (lf 9372062974519473537064) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 7583965261) (lf 1157552657650221078) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464107209818288) (lf 7453160223793056235534) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 819742003801809030) (lf 7379508356586416799760) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12685058205) (lf 9298239976024551850036) (lf 12685058205) (lf 12685058205)) (node (lf 5973401625) (lf 137447611514922) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025498287898684) (lf 882786895388819476) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1351717) (lf 9371729699350954491928) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 9372081014206750490710) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587295) (lf 7231763262812585050120) (lf 17114587295) (lf 17114587295)) (node (lf 3391773) (lf 7453367401470543560740) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 11074117765) (lf 3424553) (lf 9224416962136467374116) (lf 11074117765)) (node (lf 161631296618535) (lf 9372062965723380514840) (lf 161631296618535) (lf 161631296618535)) (node (lf 44535120453701) (lf 1157516372826439688) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105561) (lf 8781388844198808289288) (lf 2105561) (lf 2105561))) (node (node (lf 42334217805837) (lf 3285391) (lf 7748524331441874059332) (lf 42334217805837)) (node (lf 34637770743847) (lf 6420241649148895789096) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886822541) (lf 891801246435426318) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091627) (lf 747674506776330252) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7674638256168252850316) (lf 1144052856904466556) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639143) (lf 9371873825534146887724) (lf 12416639143) (lf 12416639143)) (node (lf 120410953392339) (lf 1062939679260966945) (lf 120410953392339) (lf 120410953392339)) (node (lf 17114652855) (lf 9224119712466432475150) (lf 17114652855) (lf 17114652855))) (node (node (lf 12550660253) (lf 6420169582758764707864) (lf 12550660253) (lf 12550660253)) (node (lf 516145) (lf 9150503904843137646664) (lf 516145) (lf 516145)) (node (lf 14832853195) (lf 1157536168196784198) (lf 14832853195) (lf 14832853195)) (node (lf 2105599) (lf 738672805079711766) (lf 2105599) (lf 2105599)))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 8781532975879558823974) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 7379481341585722294300) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 1125974681820864520) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941733) (lf 1125974681820938248) (lf 1941733) (lf 1941733))) (node (node (lf 918828892453707908) (lf 3506553) (lf 9224281872839343685702) (lf 918828892453707908)) (node (lf 8781505959783715618958) (lf 7379517376979811090472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197523471) (lf 738678859507204116) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740299874350) (lf 7748515293456293724172) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 117110136316053) (lf 7379400270195359711248) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622761) (lf 9150485876150976970798) (lf 12416622761) (lf 12416622761)) (node (lf 14295916741) (lf 1157540564095877158) (lf 14295916741) (lf 14295916741)) (node (lf 16712016089) (lf 7453376396575170412558) (lf 16712016089) (lf 16712016089))) (node (node (lf 10537312397) (lf 7822131139562495524888) (lf 10537312397) (lf 10537312397)) (node (lf 2105533) (lf 8855365009061525962828) (lf 2105533) (lf 2105533)) (node (lf 8389369933) (lf 1157555959674814538) (lf 8389369933) (lf 8389369933)) (node (lf 3227913) (lf 7748515298953851863062) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110512261111943) (lf 3424585) (lf 9224317884044176670758) (lf 110512261111943)) (node (lf 6789194545579406164104) (lf 7379454321087469649950) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486237360290627659) (lf 882782497342234636) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1908841) (lf 8707908112678497615880) (lf 1908841) (lf 1908841))) (node (node (lf 113810124972175) (lf 878285499884830736) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879653521) (lf 9298077839840896450600) (lf 11879653521) (lf 11879653521)) (node (lf 131405532684431) (lf 1157562553120800788) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991998988336) (lf 6051198666989325418510) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1252047977422454807) (lf 8855148803294062952464) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8389107771) (lf 9298140893534214635566) (lf 8389107771) (lf 8389107771)) (node (lf 14564384967) (lf 115454224187425) (lf 14564384967) (lf 14564384967)) (node (lf 139105067163835) (lf 8781695092272004923406) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 12819095695) (lf 7895981166252251250712) (lf 12819095695) (lf 12819095695)) (node (lf 178125984563269) (lf 9150666037728258162766) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523604047) (lf 1157562559160598638) (lf 8523604047) (lf 8523604047)) (node (lf 3293461) (lf 8707610890496253411364) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7379454317793767399556) (lf 3359067) (lf 1071965570347876394) (lf 7379454317793767399556)) (node (lf 90673421238059478307602444) (lf 8855220868584682405918) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 1125988426924900364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052578913616040) (lf 7453151215494289850380) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 44531361898505) (lf 1080971123422527516) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685058213) (lf 8855220876281263800364) (lf 12685058213) (lf 12685058213)) (node (lf 7583965201) (lf 747687700647411745) (lf 7583965201) (lf 7583965201)) (node (lf 16711983317) (lf 6125057700878335901710) (lf 16711983317) (lf 16711983317))) (node (node (lf 963870386419851398) (lf 7527172381168909221904) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980091037) (lf 9150485880549023481910) (lf 16980091037) (lf 16980091037)) (node (lf 8120901657) (lf 1157533969039278148) (lf 8120901657) (lf 8120901657)) (node (lf 16980484285) (lf 1044916484390076436) (lf 16980484285) (lf 16980484285))) (node (node (lf 160532187643941) (lf 9371765728147973521432) (lf 160532187643941) (lf 160532187643941)) (node (lf 47834058006599) (lf 9298276025712291807322) (lf 47834058006599) (lf 47834058006599)) (node (lf 761937) (lf 8559928836122088685576) (lf 761937) (lf 761937)) (node (lf 3359007) (lf 8781532974780047196196) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 13221798021) (lf 3244331) (lf 891803990382428198) (lf 13221798021)) (node (lf 96218610196615) (lf 6420178592157042720796) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 882794046778015752) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445732885817342951584) (lf 7453232278088559411208) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112709673787525) (lf 3408241) (lf 8707773037675025088580) (lf 112709673787525)) (node (lf 61026049810447) (lf 9371720700947792756776) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707800064226900869260) (lf 945844441963970574) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368016167084) (lf 7748380185467472363532) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 29139004497941) (lf 6420151563962208682000) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499303) (lf 9150666019036560490540) (lf 1499303) (lf 1499303)) (node (lf 119861130453186) (lf 1157555957124677668) (lf 119861130453186) (lf 119861130453186)) (node (lf 139654621610166) (lf 945833992576647182) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 12483543196) (lf 8043483061248158040088) (lf 12483543196) (lf 12483543196)) (node (lf 499745) (lf 9150512912042392404040) (lf 499745) (lf 499745)) (node (lf 14967070923) (lf 1044943976006484038) (lf 14967070923) (lf 14967070923)) (node (lf 3187075) (lf 747680004334469142) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926016521) (lf 3178821) (lf 8560181054193896308774) (lf 40134926016521)) (node (lf 89464347826477860678565896) (lf 9371765730346996776988) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107132035209) (lf 725157614727577612) (lf 128107132035209) (lf 128107132035209)) (node (lf 1876133) (lf 9224254817156718952456) (lf 1876133) (lf 1876133))) (node (node (lf 25840603766799) (lf 3375485) (lf 9224416980828165046342) (lf 25840603766799)) (node (lf 3288702993) (lf 9371765736944066543656) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300559) (lf 81366679298068) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773485263) (lf 8707754992490189996044) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117110136283269) (lf 9150287701274697891856) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622809) (lf 9371864819434403758126) (lf 16711622809) (lf 16711622809)) (node (lf 14564368533) (lf 1157554857747251238) (lf 14564368533) (lf 14564368533)) (node (lf 2056315) (lf 8781541969884674048014) (lf 2056315) (lf 2056315))) (node (node (lf 14832345229) (lf 6715371531134182948888) (lf 14832345229) (lf 14832345229)) (node (lf 1450145) (lf 9371900864724097204300) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 1157552661676752978) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 9224263832052555104278) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92919001325701) (lf 3162443) (lf 9224443984833743274022) (lf 92919001325701)) (node (lf 8560118009301034123400) (lf 7379472335485979164702) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 129207314800843) (lf 891801246301208588) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500509225) (lf 6051171644292049518604) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113811198697607) (lf 878297594512916496) (lf 113811198697607) (lf 113811198697607)) (node (lf 12550856885) (lf 9371873823335123632168) (lf 12550856885) (lf 12550856885)) (node (lf 8781587041621250719886) (lf 82466190925846) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192107185) (lf 7453151216593801478158) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87421443301511) (lf 7379454313390888255504) (lf 87421443301511) (lf 87421443301511)) (node (lf 4094009373) (lf 9372026949020989390894) (lf 4094009373) (lf 4094009373)) (node (lf 14430134471) (lf 127550328487969) (lf 14430134471) (lf 14430134471)) (node (lf 140204578660539) (lf 675621310784782356) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270367) (lf 9371720692151699734552) (lf 270367) (lf 270367)) (node (lf 125907840344261) (lf 9372062995410194464846) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070927) (lf 7748263089678137262088) (lf 14967070927) (lf 14967070927)) (node (lf 3227927) (lf 891802890870800420) (lf 3227927) (lf 3227927)))) (node (node (node (lf 352271) (lf 3408225) (lf 1062960569982205994) (lf 352271)) (node (lf 103915460010125) (lf 7379517371482252951582) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 725162012908371982) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846282987) (lf 675616912738271244) (lf 16846282987) (lf 16846282987))) (node (node (lf 82209907429036952849072136) (lf 878297595452440606) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1482917) (lf 8043618180232095678508) (lf 1482917) (lf 1482917)) (node (lf 14027448465) (lf 141298250367012) (lf 14027448465) (lf 14027448465)) (node (lf 16980287669) (lf 7453223274187839537166) (lf 16980287669) (lf 16980287669))) (node (node (lf 84628054252200188107210760) (lf 9371846788543219826704) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325111) (lf 9371900852629469298742) (lf 12819325111) (lf 12819325111)) (node (lf 14564384921) (lf 945863684692525124) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186097745982) (lf 9224254823753788719124) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 125905692598437) (lf 8855274908481676066840) (lf 125905692598437) (lf 125905692598437)) (node (lf 179226167328839) (lf 9372081032898448162936) (lf 179226167328839) (lf 179226167328839)) (node (lf 663585) (lf 7748299118475156291592) (lf 663585) (lf 663585)) (node (lf 3178789) (lf 8560181053094384680996) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 1597575) (lf 3326245) (lf 8560199067492894195748) (lf 1597575)) (node (lf 1026915284316102788) (lf 8855355973274968883224) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 118211393151111) (lf 1157502079175065608) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105567) (lf 6125057697579801018376) (lf 2105567) (lf 2105567))) (node (node (lf 3020038157) (lf 3178857) (lf 1071972167417741354) (lf 3020038157)) (node (lf 1062952877965025444) (lf 7896107270340352737310) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 121509793849485) (lf 1157516373229092878) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930637) (lf 7231862344203410636812) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 97316511015049) (lf 900827139132686376) (lf 97316511015049) (lf 97316511015049)) (node (lf 1499191) (lf 8043699245025388494892) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 1157533966891794468) (lf 14027399313) (lf 14027399313)) (node (lf 136354744402100) (lf 9224110705267177717774) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 119307280490633) (lf 9372026932528314974224) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292319) (lf 9372080996614564446262) (lf 12819292319) (lf 12819292319)) (node (lf 16711884953) (lf 1071964474259128388) (lf 16711884953) (lf 16711884953)) (node (lf 17114718399) (lf 8707773011286746021908) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13355786375) (lf 3391797) (lf 1071947978161602598) (lf 13355786375)) (node (lf 1035927981531660455) (lf 9371657643955939688476) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912455614661) (lf 1157536164036034568) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892547) (lf 882780298319052808) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093893) (lf 3539313) (lf 8781596042767016542276) (lf 112710479093893)) (node (lf 131403519221903) (lf 8043564134837543878696) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523139655) (lf 1157555955648282638) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 891789696731267084) (lf 1957999) (lf 1957999))) (node (node (lf 1243039678521868309) (lf 8043465042451602014224) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8120639543) (lf 9371765740242601426990) (lf 8120639543) (lf 8120639543)) (node (lf 51132995510293) (lf 141298384584742) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693423836756508760) (lf 7305793436785970806798) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 1286173) (lf 6346391613663047041048) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 9298140907827865796680) (lf 1564857) (lf 1564857)) (node (lf 16846119115) (lf 1126008766681628705) (lf 16846119115) (lf 16846119115)) (node (lf 3449251) (lf 909809593067323414) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989886728962057) (lf 3342661) (lf 8560199068592405823526) (lf 1188989886728962057)) (node (lf 128104447402121) (lf 9371864809538799108124) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 738667307118895116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 8560199052099731406856) (lf 15638257831) (lf 15638257831))) (node (node (lf 5301985295) (lf 3506557) (lf 9224416983027188301898) (lf 5301985295)) (node (lf 11879702701) (lf 7600959370658021179432) (lf 11879702701) (lf 11879702701)) (node (lf 131405532717255) (lf 909815645347594260) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372026984762097385646) (lf 9224281840953506480140) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 954862087519248516) (lf 6641539514444890226704) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16845873339) (lf 9298086850338686091310) (lf 16845873339) (lf 16845873339)) (node (lf 1761367) (lf 141300398063658) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 8781559984283183562766) (lf 8389615675) (lf 8389615675))) (node (node (lf 52228882882575) (lf 8855193843688383250456) (lf 52228882882575) (lf 52228882882575)) (node (lf 1630403) (lf 9150666036628746534988) (lf 1630403) (lf 1630403)) (node (lf 14832803997) (lf 1157554862176436328) (lf 14832803997) (lf 14832803997)) (node (lf 3440913) (lf 8781596017478249103382) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110512261177481) (lf 3539279) (lf 1062957271447273514) (lf 110512261177481)) (node (lf 1342104577880981547) (lf 8855211861385427648542) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1679437) (lf 1044912086343491596) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 7453124193896525578252) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927837191354318991) (lf 878297595049787416) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1523894) (lf 9298239969427482083368) (lf 1523894) (lf 1523894)) (node (lf 7583965263) (lf 945838393777602582) (lf 7583965263) (lf 7583965263)) (node (lf 132507057856689) (lf 6124994650483552600078) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118209782161559) (lf 7822203192758487072784) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107357) (lf 7822320306140008218676) (lf 12685107357) (lf 12685107357)) (node (lf 14430036119) (lf 141303216980010) (lf 14430036119) (lf 14430036119)) (node (lf 1144052309766652090) (lf 747678904822841364) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1319069) (lf 7895990173451506008088) (lf 1319069) (lf 1319069)) (node (lf 125907840311429) (lf 9372081013107238862932) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967038111) (lf 6051171642093026263048) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 1071946878649974820) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 11074084997) (lf 3260711) (lf 8560235096289913225252) (lf 11074084997)) (node (lf 30239724216359) (lf 9150666008041444212760) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 1157506477221642248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105565) (lf 7453223270889304653832) (lf 2105565) (lf 2105565))) (node (node (lf 24740957921293) (lf 3195245) (lf 1126029657402867754) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 9298239963929923944478) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 882794047180668942) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639378441600868396) (lf 8560027917512914272268) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 114908697043081) (lf 1144026468625399884) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639143) (lf 9371864818334892130348) (lf 12416639143) (lf 12416639143)) (node (lf 50033618231379) (lf 945846092506480676) (lf 50033618231379) (lf 50033618231379)) (node (lf 16711999703) (lf 7453232281387094294542) (lf 16711999703) (lf 16711999703))) (node (node (lf 7969822190145161576596) (lf 5829873772398985314328) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325151) (lf 9372026955618059157562) (lf 17114325151) (lf 17114325151)) (node (lf 12765696389844770185290) (lf 1157562556342026308) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1056893) (lf 8781596016378737475604) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 7748515307749944885286) (lf 11208417415)) (node (lf 1384489) (lf 7822176177757792567324) (lf 1384489) (lf 1384489)) (node (lf 128107132035271) (lf 1157554855733985288) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908965) (lf 1044909887320309768) (lf 1908965) (lf 1908965))) (node (node (lf 918820095555379332) (lf 3424633) (lf 7748542346939895201862) (lf 918820095555379332)) (node (lf 1071961176731410598) (lf 9371729708147047514152) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 43435743043599) (lf 1157562552718147598) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438094895) (lf 1071933684510441484) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117108525703317) (lf 6198808649475800924176) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639157) (lf 7600959373956556062766) (lf 12416639157) (lf 12416639157)) (node (lf 14564368595) (lf 1157533967026012198) (lf 14564368595) (lf 14564368595)) (node (lf 13872528070709319761976) (lf 8707745986390446866446) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10478164998020239958036) (lf 7379409281792660979736) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1548473) (lf 9298276015816687157320) (lf 1548473) (lf 1548473)) (node (lf 6241820749) (lf 1157540566511796298) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 1071939182068580374) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110510650499207) (lf 3260743) (lf 8560235097389424853030) (lf 110510650499207)) (node (lf 128105521160357) (lf 9372080982320913285148) (lf 128105521160357) (lf 128105521160357)) (node (lf 50033081294923) (lf 76968632786956) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892551) (lf 8560235080896750436360) (lf 1892551) (lf 1892551))) (node (node (lf 96216999387271) (lf 3408255) (lf 8781713144053909782610) (lf 96216999387271)) (node (lf 11879686313) (lf 8855337967672552390696) (lf 11879686313) (lf 11879686313)) (node (lf 131405532717199) (lf 1071945231933227028) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946257) (lf 9224416948942327840780) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47832447000599) (lf 7822131135164449013776) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845889723) (lf 9298122879135705120814) (lf 16845889723) (lf 16845889723)) (node (lf 12617996333166656897046) (lf 111055640805409) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 69827243499579) (lf 8781596013080202592270) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664369572614550765582) (lf 7527046284777389129752) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 46734412161093) (lf 9372062994310682837068) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087583) (lf 1071986461069115425) (lf 6376087583) (lf 6376087583)) (node (lf 3178773) (lf 7453232293481722200100) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7379454313395251101828) (lf 3391829) (lf 945864778902454314) (lf 7379454313395251101828)) (node (lf 59926403964941) (lf 7527055295275178770462) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 1157554856002420748) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855486620552901755048) (lf 8781289767206029213708) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 26939175854093) (lf 927848736091652124) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622757) (lf 9372080988917983051816) (lf 12416622757) (lf 12416622757)) (node (lf 5436448785) (lf 1157554856673509398) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464106941382832) (lf 7748308128972945932302) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 963857191877664902) (lf 7379517363785671557136) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16980091061) (lf 9372026952319524274228) (lf 16980091061) (lf 16980091061)) (node (lf 8120901717) (lf 141304022384682) (lf 8120901717) (lf 8120901717)) (node (lf 16980599021) (lf 891794094777778196) (lf 16980599021) (lf 16980599021))) (node (node (lf 29140078370853) (lf 6862999526919656341528) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 9150666044325327929434) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 778329) (lf 7305550239107557474312) (lf 778329) (lf 778329)) (node (lf 3440925) (lf 7748515306650433257508) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 13221601413) (lf 3457321) (lf 9224434976534976888868) (lf 13221601413)) (node (lf 161631833489447) (lf 9372080980121890029592) (lf 161631833489447) (lf 161631833489447)) (node (lf 48933166964805) (lf 74769609531400) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777825) (lf 9224110701968642834440) (lf 1777825) (lf 1777825))) (node (node (lf 9887797121271134814221) (lf 3309935) (lf 9224263857341322543172) (lf 9887797121271134814221)) (node (lf 25841409253391) (lf 7527046293573482151976) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629901) (lf 1157533965415399438) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057627309) (lf 7231871351402665394188) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7674638256168252850312) (lf 5756068777307456864272) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292311) (lf 9371900847131911159852) (lf 12819292311) (lf 12819292311)) (node (lf 981902380739748034) (lf 1157554857613033508) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 17114521783) (lf 882783596853936142) (lf 17114521783) (lf 17114521783))) (node (node (lf 14698143901) (lf 7379400274593406222360) (lf 14698143901) (lf 14698143901)) (node (lf 516129) (lf 9298077857433082495048) (lf 516129) (lf 516129)) (node (lf 16846135515) (lf 945864784204152902) (lf 16846135515) (lf 16846135515)) (node (lf 2105597) (lf 7453223278585886048278) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1122313) (lf 3473729) (lf 9224254833649393369126) (lf 1122313)) (node (lf 57727112241161) (lf 9371729701549977747484) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 1125974682291355656) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 7453367386077380771848) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3539321) (lf 8560235114981610897478) (lf 1171471)) (node (lf 1071961176664227982) (lf 7896026211044618059816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644900102929465358) (lf 1157515274120101908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735787) (lf 9224254819355742208012) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516339626117) (lf 7600761199080276983824) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622745) (lf 9371846805035894243374) (lf 12416622745) (lf 12416622745)) (node (lf 117112149942421) (lf 1044926383820439590) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712016057) (lf 7748524301755060109326) (lf 16712016057) (lf 16712016057))) (node (node (lf 12684861589) (lf 7895918115857467949080) (lf 12684861589) (lf 12684861589)) (node (lf 1515697) (lf 9298086866831360507980) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 1157562556744679498) (lf 6241755165) (lf 6241755165)) (node (lf 3260681) (lf 9224254824853300346902) (lf 3260681) (lf 3260681)))) (node (node (node (lf 84122371432581) (lf 3457353) (lf 8707908129171172032550) (lf 84122371432581)) (node (lf 8560118009301034123428) (lf 7822176178857304195102) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 120410416455883) (lf 882794047046451212) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 9224416946743304585224) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198713999) (lf 878287698908119056) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686377) (lf 9371864816135868874792) (lf 16174686377) (lf 16174686377)) (node (lf 131406606491791) (lf 738678859641421846) (lf 131406606491791) (lf 131406606491791)) (node (lf 111225898279995991730552880) (lf 6124985643284297842702) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10256777044239291973655) (lf 9150296708473952649232) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 4094074925) (lf 9371927869829187059758) (lf 4094074925) (lf 4094074925)) (node (lf 119311441649815) (lf 115459526115370) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067032763) (lf 9224416950041839468558) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14966579343) (lf 8043555118842196099096) (lf 14966579343) (lf 14966579343)) (node (lf 178126521434181) (lf 9298239990318203011150) (lf 178126521434181) (lf 178126521434181)) (node (lf 6375989279) (lf 6124949611188743929864) (lf 6375989279) (lf 6375989279)) (node (lf 3326229) (lf 8781397866791225835556) (lf 3326229) (lf 3326229)))) (node (node (node (lf 122893) (lf 3391835) (lf 1126008766681628714) (lf 122893)) (node (lf 97318390243469) (lf 9297942726354516951070) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 1157562552583929868) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 7748299120674179547148) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 1135014318951071772) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685058197) (lf 9150368781461153497132) (lf 12685058197) (lf 12685058197)) (node (lf 14027448525) (lf 1157516374705487908) (lf 14027448525) (lf 14027448525)) (node (lf 16711983285) (lf 738668407033200654) (lf 16711983285) (lf 16711983285))) (node (node (lf 1253401) (lf 7600959357463881646096) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 9371846809433940754486) (lf 4228309023) (lf 4228309023)) (node (lf 14564384981) (lf 909834887673495620) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513899808129212) (lf 1125981278890704916) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 160532187676709) (lf 7379535382582227583000) (lf 160532187676709) (lf 160532187676709)) (node (lf 1468220762757857351) (lf 9298276037806919712880) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761889) (lf 9224011622776840503304) (lf 761889) (lf 761889)) (node (lf 3408159) (lf 9224254832549881741348) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 7231862348606289805445) (lf 3309867) (lf 909818389160345638) (lf 7231862348606289805445)) (node (lf 100616656707719) (lf 7379409283991684235292) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 1157532865501102088) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 7748380183268449107976) (lf 1892581) (lf 1892581))) (node (node (lf 95118293082253) (lf 3441009) (lf 8781560013969997512772) (lf 95118293082253)) (node (lf 61026049777679) (lf 7379481348182792060968) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 1157540562485264398) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 8560036924712169029644) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46731190542357) (lf 6862873421732043227152) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499287) (lf 9372026947921477763116) (lf 1499287) (lf 1499287)) (node (lf 1744981) (lf 1125990077601628196) (lf 1744981) (lf 1744981)) (node (lf 139654621479094) (lf 1044913185855193102) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 14631026844) (lf 8855139800492854706200) (lf 14631026844) (lf 14631026844)) (node (lf 466993) (lf 9371873840927309676616) (lf 466993) (lf 466993)) (node (lf 16846151899) (lf 1157552660871446598) (lf 16846151899) (lf 16846151899)) (node (lf 3219847) (lf 7453232285785140805654) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926082057) (lf 3195205) (lf 8707755006783841157158) (lf 40134926082057)) (node (lf 92919941079177) (lf 7527172387765978988572) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906121) (lf 725160913262510092) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 7453376393276635529224) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789811215) (lf 3391869) (lf 9224434995226674561094) (lf 43432789811215)) (node (lf 7583703085) (lf 7379535391378320605224) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967751) (lf 88520618491924) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762366017742) (lf 8781541968785162420236) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 810733705035423876) (lf 9371648630159615164432) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1531963) (lf 7896134300734210031662) (lf 1531963) (lf 1531963)) (node (lf 14832804037) (lf 1157555957258895398) (lf 14832804037) (lf 14832804037)) (node (lf 8523849851) (lf 9224263827654508593166) (lf 8523849851) (lf 8523849851))) (node (node (lf 14832607389) (lf 6862945483724127797272) (lf 14832607389) (lf 14832607389)) (node (lf 2105521) (lf 9371909871923351961676) (lf 2105521) (lf 2105521)) (node (lf 16980353243) (lf 1062964968028782625) (lf 16980353243) (lf 16980353243)) (node (lf 3211535) (lf 7748542320551616135190) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110511187370117) (lf 3293515) (lf 891820483057057834) (lf 110511187370117)) (node (lf 8560118009301034107016) (lf 7527046288075924013086) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 981897982156300482) (lf 909815644810723340) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1621357445551554600) (lf 6124958620587021942796) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113811198828687) (lf 878304191582781456) (lf 113811198828687) (lf 113811198828687)) (node (lf 12483739828) (lf 8855401018067335692328) (lf 12483739828) (lf 12483739828)) (node (lf 8781650092566125297806) (lf 88520752709654) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192074449) (lf 7748299121773691174926) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 100615985504407) (lf 7822176171160722800656) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107757) (lf 9298276001523035996206) (lf 8389107757) (lf 8389107757)) (node (lf 118211661586583) (lf 141302814277674) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144052860663447770) (lf 7453160227091591118868) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 270365) (lf 7379481339386699038744) (lf 270365) (lf 270365)) (node (lf 112713432342661) (lf 9372081009808703979598) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587355) (lf 8559919828922833928200) (lf 17114587355) (lf 17114587355)) (node (lf 3277079) (lf 909817289648717860) (lf 3277079) (lf 3277079)))) (node (node (node (lf 614415) (lf 3440993) (lf 1071967769371164714) (lf 614415)) (node (lf 130304812884133) (lf 9371765731446508404766) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793849541) (lf 1157507577135939598) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943819) (lf 7453160222693544607756) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429036952849055752) (lf 878304192522305566) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1482901) (lf 7527172396562072010796) (lf 1482901) (lf 1482901)) (node (lf 14027432137) (lf 882795691481792545) (lf 14027432137) (lf 14027432137)) (node (lf 15369674933) (lf 7748371179367729233934) (lf 15369674933) (lf 15369674933))) (node (node (lf 84628054252200188107194376) (lf 8855355968876922372112) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325103) (lf 9371909859828724056118) (lf 12819325103) (lf 12819325103)) (node (lf 14564368585) (lf 1157540566109143108) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002892771967038) (lf 7453376399873705295892) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 99517145063557) (lf 7527172385566955733016) (lf 99517145063557) (lf 99517145063557)) (node (lf 118211393167559) (lf 141296371245064) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 9224038644374604775432) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195173) (lf 8707755005684329529380) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 13020217476) (lf 3162407) (lf 8707773020082839044132) (lf 13020217476)) (node (lf 1026919682362613892) (lf 9298077831044803428376) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486466157489772093634) (lf 725157614459142152) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1826977) (lf 738665108498317320) (lf 1826977) (lf 1826977))) (node (node (lf 5167521805) (lf 3211625) (lf 1062977062656868394) (lf 5167521805)) (node (lf 1062946280693858444) (lf 8043681222930297585694) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871693) (lf 78068144414734) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930605) (lf 7305649320498383061004) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697059465) (lf 981891932425502760) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772698647) (lf 8855355984270085161004) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948497) (lf 909817295487451172) (lf 16174948497) (lf 16174948497)) (node (lf 138553767657652) (lf 747675606287958030) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 119309428007049) (lf 9298275985030361579536) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114325175) (lf 8855364999165921312826) (lf 17114325175) (lf 17114325175)) (node (lf 1794139) (lf 1157555959272161348) (lf 1794139) (lf 1794139)) (node (lf 9445881521099197104318) (lf 9224281845351552991252) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10134610055) (lf 3424565) (lf 1125991174495354918) (lf 10134610055)) (node (lf 1035923583082487942) (lf 6420223628153316507676) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 119310502125765) (lf 945844441561317384) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925315) (lf 891787497708011528) (lf 1925315) (lf 1925315))) (node (node (lf 112711552835717) (lf 3252619) (lf 9224416979728653418564) (lf 112711552835717)) (node (lf 131403384938639) (lf 8855220874082240544808) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806791) (lf 1125977980355747854) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574799) (lf 909804095509184524) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1243039680132481045) (lf 9297843639466133225488) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8120639541) (lf 7600896323561772761134) (lf 8120639541) (lf 8120639541)) (node (lf 12544200349672429731860) (lf 882796797234806822) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1693423836756508728) (lf 7453367389375915655182) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 51129237020685) (lf 6420178589958019465240) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564849) (lf 9371927884122838220872) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029675210) (lf 1126008769299300422) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3482023) (lf 945838390623158294) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205152083657228297) (lf 3162439) (lf 8707773021182350671910) (lf 9740205152083657228297)) (node (lf 97318121808009) (lf 9371873816738053865500) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 738678858970333196) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1958119) (lf 8707773004689676255240) (lf 1958119) (lf 1958119))) (node (node (lf 43433863667727) (lf 3539325) (lf 9224434997425697816650) (lf 43433863667727)) (node (lf 11879702697) (lf 7822320299542938452008) (lf 11879702697) (lf 11879702697)) (node (lf 113813078204559) (lf 945844442366623764) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372022478413690945710) (lf 8560235083095773691916) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1237015) (lf 6862900443329807499280) (lf 1237015) (lf 1237015)) (node (lf 16845873339) (lf 9371873826633658515502) (lf 16845873339) (lf 16845873339)) (node (lf 48934106587159) (lf 108856349114401) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727731871803) (lf 9224281842053018107918) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10551816850933027094542) (lf 6420241640352802766872) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1663171) (lf 9298239989218691383372) (lf 1663171) (lf 1663171)) (node (lf 14832738461) (lf 1157555961688080488) (lf 14832738461) (lf 14832738461)) (node (lf 3457297) (lf 747687700915863588) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110512261243017) (lf 3195219) (lf 1071964470836232234) (lf 110512261243017)) (node (lf 1417261) (lf 9297933719155262193694) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 1044923633632083980) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835670185) (lf 7748272099076415275020) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927837191354310790) (lf 878304192119652376) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1482805) (lf 9372026945722454507560) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 1044917583901630486) (lf 5436465169) (lf 5436465169)) (node (lf 132506789224625) (lf 675618012249899022) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 100615985488007) (lf 7895990169053459496976) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091067) (lf 8855355988668131672116) (lf 16980091067) (lf 16980091067)) (node (lf 8191327264458147414166) (lf 137447141097505) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 7453232284685629177876) (lf 2072701) (lf 2072701))) (node (node (lf 1319065) (lf 8043564126041450856472) (lf 1319065) (lf 1319065)) (node (lf 8412670172896167502018) (lf 9150666042126304673878) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587343) (lf 6124958618387998687240) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 1125990074983727140) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 13221568645) (lf 3309863) (lf 8707809048879858073636) (lf 13221568645)) (node (lf 1324087980348211239) (lf 9372026936926361485336) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8486466157489704943750) (lf 725162012505718792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1810593) (lf 7748371176069194350600) (lf 1810593) (lf 1810593))) (node (node (lf 42333143965709) (lf 3244397) (lf 1126030756914511914) (lf 42333143965709)) (node (lf 1433647) (lf 9372026940224896368670) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 1157532865903755278) (lf 130306960629957) (lf 130306960629957)) (node (lf 1639371844329504812) (lf 8781388846397831544844) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 114910844559501) (lf 1135039060579942512) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416639127) (lf 8855364991469339918380) (lf 12416639127) (lf 12416639127)) (node (lf 5839167571) (lf 1157540563961659428) (lf 5839167571) (lf 5839167571)) (node (lf 16711999671) (lf 7748380186566983991310) (lf 16711999671) (lf 16711999671))) (node (node (lf 7969822190145161576584) (lf 6198808653873847435288) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516157) (lf 9298276008120105762874) (lf 516157) (lf 516157)) (node (lf 121510733439179) (lf 909835981346619425) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056889) (lf 9224434967738883866644) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 8560172046994641551398) (lf 13355901063)) (node (lf 26940786663461) (lf 7895963154052764991516) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906183) (lf 1071945231127920648) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241477) (lf 1062924286098227208) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891648401540) (lf 3449251) (lf 8560199086184591867974) (lf 918828891648401540)) (node (lf 1071953480082833550) (lf 7379508369780556333096) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 61028197556239) (lf 725162013311025172) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648386740367253550) (lf 1125976880844193804) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 99516071190661) (lf 6346382602065745772560) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639145) (lf 7896107279136445759534) (lf 12416639145) (lf 12416639145)) (node (lf 121510330785989) (lf 909818394999078950) (lf 121510330785989) (lf 121510330785989)) (node (lf 2040041) (lf 8781532962685419290638) (lf 2040041) (lf 2040041))) (node (node (lf 10478164998020239958028) (lf 7526983234382605828120) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548465) (lf 9372062992111659581512) (lf 1548465) (lf 1548465)) (node (lf 8389369941) (lf 1157552661139882058) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 1125982378402332694) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92919001325703) (lf 3293511) (lf 8707809049979369701414) (lf 92919001325703)) (node (lf 128104447385737) (lf 6420223629252828135454) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302231115) (lf 88520081621004) (lf 5302231115) (lf 5302231115)) (node (lf 1892519) (lf 8707809033486695284744) (lf 1892519) (lf 1892519))) (node (node (lf 113809185431687) (lf 3473791) (lf 9224435013918372233320) (lf 113809185431687)) (node (lf 11879686289) (lf 9371846801737359360040) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491847) (lf 1157555956050935828) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279995991999184976) (lf 9224434963340837355532) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 47832447049751) (lf 7895918111459421437968) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056379) (lf 9371909855430677545006) (lf 2056379) (lf 2056379)) (node (lf 14564384979) (lf 111061479538730) (lf 14564384979) (lf 14564384979)) (node (lf 140204713140459) (lf 9224317870850037137422) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 10671546511) (lf 7600833261072361553944) (lf 10671546511) (lf 10671546511)) (node (lf 1459212463857270853) (lf 9372081008709192351820) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054863) (lf 1157555961956515948) (lf 6376054863) (lf 6376054863)) (node (lf 3195157) (lf 7748380198661611896868) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7379454317793297612932) (lf 3424597) (lf 1044943972181000234) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 7822203200455068467230) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625468997) (lf 1071933684510367756) (lf 59929625468997) (lf 59929625468997)) (node (lf 9150634525732254580904) (lf 9224011624975863758860) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 44531361898509) (lf 963877533110681628) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416622741) (lf 7527055302971760164908) (lf 12416622741) (lf 12416622741)) (node (lf 7583965257) (lf 1157555956185153558) (lf 7583965257) (lf 7583965257)) (node (lf 9445818463007429755056) (lf 8559964868217642598414) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 963870386419859607) (lf 9371765723749927010320) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12684992669) (lf 9372080995515052818484) (lf 12684992669) (lf 12684992669)) (node (lf 5973385241) (lf 891820483057057825) (lf 5973385241) (lf 5973385241)) (node (lf 16980598973) (lf 909808493555695636) (lf 16980598973) (lf 16980598973))) (node (node (lf 1315079681447624741) (lf 7379508360984463310872) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8412670172895966150788) (lf 9298239996915272777818) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 778321) (lf 7453124191697502322696) (lf 778321) (lf 778321)) (node (lf 3473693) (lf 8560172045895129923620) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 11074183301) (lf 3522857) (lf 9224443983734231646244) (lf 11074183301)) (node (lf 161631833538599) (lf 6198817663272125448220) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259987013) (lf 88519813185544) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105553) (lf 747672307753074696) (lf 2105553) (lf 2105553))) (node (node (lf 86321394720901) (lf 3342703) (lf 7748542345840383574084) (lf 86321394720901)) (node (lf 61026049810471) (lf 8855211866882985787432) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132676) (lf 909815644944941070) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 7305658327697637818380) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674638256168252833928) (lf 5829855753602429288464) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564855) (lf 8855419034664868462636) (lf 1564855) (lf 1564855)) (node (lf 117661972979906) (lf 1071946878649925665) (lf 117661972979906) (lf 117661972979906)) (node (lf 15503909047) (lf 891790796242894862) (lf 15503909047) (lf 15503909047))) (node (node (lf 14698373277) (lf 7600761203478323494936) (lf 14698373277) (lf 14698373277)) (node (lf 499769) (lf 9371864833728054919240) (lf 499769) (lf 499769)) (node (lf 122610245066955) (lf 1157540566243360838) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105593) (lf 8707601875600417259542) (lf 2105593) (lf 2105593)))) (node (node (node (lf 22541666230281) (lf 3506497) (lf 7453376409769309945894) (lf 22541666230281)) (node (lf 57727112224777) (lf 7379508363183486566428) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 1157562552315494408) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 7748515291257270468616) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080514063) (lf 3187075) (lf 8707809067571555745862) (lf 2080514063)) (node (lf 3288719377) (lf 8855256902879259574312) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 747686058761961492) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192090799) (lf 7453376395475658784780) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108525670533) (lf 7895909104260166680592) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416524441) (lf 8855355985369596788782) (lf 12416524441) (lf 12416524441)) (node (lf 14295916693) (lf 1157552658723962918) (lf 14295916693) (lf 14295916693)) (node (lf 16711884985) (lf 8560181040999756775438) (lf 16711884985) (lf 16711884985))) (node (node (lf 14832345237) (lf 8855148807692109463576) (lf 14832345237) (lf 14832345237)) (node (lf 1515681) (lf 9371873843126332932172) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 1044950569250865185) (lf 8389369885) (lf 8389369885)) (node (lf 3293449) (lf 7453376400973216923670) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92918464454789) (lf 3490121) (lf 9224416963235979001894) (lf 92918464454789)) (node (lf 8560081976655523119240) (lf 7895963155152276619294) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 129206509478091) (lf 1157532865769537548) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642281) (lf 9224434961141814099976) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938911367) (lf 878288798419763216) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174686353) (lf 8855364989270316662824) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297862) (lf 747686058896179222) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279994892218925104) (lf 666610812995141646) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1252047979033067543) (lf 9297870661063897497616) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094074909) (lf 9150666020136072118318) (lf 4094074909) (lf 4094074909)) (node (lf 14564384919) (lf 115457378631722) (lf 14564384919) (lf 14564384919)) (node (lf 140204578791643) (lf 9224434964440348983310) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 8191210140627843072142) (lf 8855211858086892765208) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 178126521466949) (lf 9372026966613175435342) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523603999) (lf 630578717441228808) (lf 8523603999) (lf 8523603999)) (node (lf 3162391) (lf 9224119724561060380708) (lf 3162391) (lf 3162391)))) (node (node (node (lf 352269) (lf 3490139) (lf 945866977925742634) (lf 352269)) (node (lf 130304007577765) (lf 9371729702649489375262) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 725160913396727822) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846266603) (lf 8559955859918876213260) (lf 16846266603) (lf 16846266603))) (node (node (lf 82208726765350394861289480) (lf 1144021518205829148) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1548469) (lf 9371729710346070769708) (lf 1548469) (lf 1548469)) (node (lf 14027448521) (lf 90162772344865) (lf 14027448521) (lf 14027448521)) (node (lf 16711852213) (lf 7231862345302922264590) (lf 16711852213) (lf 16711852213))) (node (node (lf 13745439023113) (lf 7822320286348798918672) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243487) (lf 9371864823832450269238) (lf 4228243487) (lf 4228243487)) (node (lf 14564384969) (lf 1157536168062566468) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 7453367392674450538516) (lf 2089087) (lf 2089087))) (node (node (lf 99517413531813) (lf 7600896311467144855576) (lf 99517413531813) (lf 99517413531813)) (node (lf 179225630408775) (lf 9372063014101892137072) (lf 179225630408775) (lf 179225630408775)) (node (lf 729169) (lf 666607514460258312) (lf 729169) (lf 729169)) (node (lf 3440927) (lf 7453376408669798318116) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 9597689991) (lf 3457325) (lf 945847186716180518) (lf 9597689991)) (node (lf 127004935774343) (lf 7600770212876601507868) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485877828) (lf 891801246032773128) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925349) (lf 8560036922513145774088) (lf 1925349) (lf 1925349))) (node (node (lf 112710479126669) (lf 3457393) (lf 9224281871739832057924) (lf 112710479126669)) (node (lf 91277957943850287122169870) (lf 7600842277067709333544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 1157552657113350158) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368015970476) (lf 8707610877302113878028) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 46732801155093) (lf 7379382255796850196496) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292327) (lf 9298276000423524368428) (lf 12819292327) (lf 12819292327)) (node (lf 51132995624981) (lf 1157562554194542628) (lf 51132995624981) (lf 51132995624981)) (node (lf 136354878636214) (lf 1062927584633110542) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 119859250970780) (lf 9297861658262689251352) (lf 119859250970780) (lf 119859250970780)) (node (lf 466977) (lf 8855401035659521736776) (lf 466977) (lf 466977)) (node (lf 138003407855819) (lf 1157554859894734918) (lf 138003407855819) (lf 138003407855819)) (node (lf 3285391) (lf 9224119716864478986262) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188972293469110281) (lf 3227973) (lf 8781541983078813581350) (lf 1188972293469110281)) (node (lf 128104447402149) (lf 7822320292945868685340) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769540) (lf 1157506477490077708) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 7748524298456525225992) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863553039) (lf 3416479) (lf 8560235117180634153034) (lf 43433863553039)) (node (lf 3288670225) (lf 8855274917277769089064) (lf 3288670225) (lf 3288670225)) (node (lf 114912858267791) (lf 141297176625172) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372026984762366017710) (lf 9224263826554996965388) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954848893111279748) (lf 6198817656675055681552) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 67624193450027) (lf 8043708253324154880046) (lf 67624193450027) (lf 67624193450027)) (node (lf 14832803989) (lf 1157562554328760358) (lf 14832803989) (lf 14832803989)) (node (lf 69827377979483) (lf 7748542316153569624078) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8117414157133615890572) (lf 7379454317788934766616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2105505) (lf 8855419052257054507084) (lf 2105505) (lf 2105505)) (node (lf 14832853149) (lf 1157554860700041298) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 8560199059796312801302) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261111941) (lf 3391821) (lf 909834881834975274) (lf 110512261111941)) (node (lf 32438747504683) (lf 7822194193255813709854) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053955576194228418) (lf 1157536164304470028) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1621361843598065704) (lf 639588115719241740) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 783713206245908614) (lf 878287699444989976) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12483739828) (lf 8855419032465845207080) (lf 12483739828) (lf 12483739828)) (node (lf 8781650092566125265038) (lf 141297310842902) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192074417) (lf 8559955861018387841038) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118208171548823) (lf 7379472327789397770256) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107741) (lf 9372062977818008420398) (lf 8389107741) (lf 8389107741)) (node (lf 14430134423) (lf 129749620178977) (lf 14430134423) (lf 14430134423)) (node (lf 1144052860663447738) (lf 738671705568083988) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 270361) (lf 7527055291976643887128) (lf 270361) (lf 270361)) (node (lf 117111478853765) (lf 9298239993616737894484) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070879) (lf 9224002615577585745928) (lf 14967070879) (lf 14967070879)) (node (lf 3293463) (lf 945846087204552740) (lf 3293463) (lf 3293463)))) (node (node (node (lf 614443) (lf 3473761) (lf 1126010965704917034) (lf 614443)) (node (lf 130303739076749) (lf 7379535385880762466334) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 738668406630522894) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250187) (lf 7748308127873434304524) (lf 16846250187) (lf 16846250187))) (node (node (lf 79724190736521) (lf 900827138461597726) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622757) (lf 8855337969871575646252) (lf 12416622757) (lf 12416622757)) (node (lf 16174948557) (lf 882795697723179044) (lf 16174948557) (lf 16174948557)) (node (lf 138555109966036) (lf 8560027918612425900046) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 84122774184073) (lf 9298077826646756917264) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325087) (lf 9150666024534118629430) (lf 12819325087) (lf 12819325087)) (node (lf 14564368537) (lf 1044942876494856260) (lf 14564368537) (lf 14564368537)) (node (lf 17114816751) (lf 7748524305053594992660) (lf 17114816751) (lf 17114816751))) (node (node (lf 99517413499013) (lf 7822320290746845429784) (lf 99517413499013) (lf 99517413499013)) (node (lf 113812943986823) (lf 141300800765985) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827037) (lf 675614713715015688) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 8781541981979301953572) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p36530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d8a8eac7990f2a474434c869b0f2618341df83b323aa476e51d80a9037d47568e986830f261e5c5c1879917021e545c287890c260efc1dc85b706be1dac44088bd073a0ca419587a3157627cc44d81910dae019c2778b7491030d7c2db872d0ed6100645588bf11790f3e3cc879523a21a6434d91d30d061e4c3cb8b8317022e143c4860d077e0ecc8ed8abb06520b041e7811908021cb445588ad0f461e9445e889d0dae17cc279876b12de0d7c05091d488030f3c08c87930f2e2e0c4858613077e0ee42b8857316ea27cc0c891c500ba001a1e7c7930f2e2e0c8ed8abb0652142c3ca91d3170a1e2444083cf23ca100439651e38c2e0efc1de91e288031e243ca8793170a1e5c5c191d30a16476c55d832911020f3c5bd879917020b048e886990d06242c30b86130bee15a42b886d716fa2dd444e83d90f4a18a44098401047600d422051e58f261e645c082c10f2e2e0c194879523a21a6434d91d30d061e2430b83bf077a22b445887a50f4e227440a86d7047613cc01a896f23c7028408b48818ada16bc39685278a4e220445543cfa3b61e643ca91d10d321a6c13391d30f262dec1e78537199147868ee83d6879f1e4c5bd879708ca1e543cc867308220f641e791df85ce1c021e7c3cf2216330a1e7c3cf23bb211488d81f4a3b71e643ca91d10d32119434d826723a61e4c4858797045a1bfc38086290a3a14cc17381f70c8207ba3d0d12b042907be6888d810f4207ba8ecc803100b21e442147a1900a1e841eb51d3a3a21e4c3cb8b830f322e0448587950c2e184c32986570caa2aec5ba86330d361a6437f91d307b210fa8ebc827115e23028eac1bf1475474e3cb8795077a0ee431487010ca207dc12a51d18f2e188c8e7c7930e35473630f87970f2a472e1818700a393150437f51c787b21bfa362cd6118da09a468a46c38d8a188c36151c58c260efc1dc818d004206428e1c34f05c947066b08dcf052e34ea8dfc63b220d2f063cc879717821a145f651bd8f321e5433a8698a377191c35e51b9869e066a8dbc649081d46d60e7819ca367185c3098015001211228d8c043235f201c3d7c8b70f5d4496408912507f146b61de83ab006200ac15550f9879243e28d5c55d081d46a63788dc0a34f0b340fb825290670e8c39591851065103e1e2840ea34313f48d05173a2e6096a8c4c6050f2646228cec1e5233946961e48566a33b16fc8ce5173859a45cc12c51a383ca0d941bd83c0a3430f64220519f86fa460a8cec5db0c3546361e184f70bb646548c6861b08aa15f41f746ef8f32140c377519b8436094a62bcc5518ae0f028ccc6050c0e0f028cbc7990ddd46562dc85bb07dd32d665a8cb30781464e36586b0a31b13dc8c6861aa3230f0c1f6518f83ee09728c6c42709b1462e1e283ff000d462626c84df0cfa1afa8c3c72b230b1e94456518384360aaa8c0c67d0c51220645f886c90c71ea444085fc9043180426c42738b661a2c13984751042220c43148c9919623223ecc8b90fb145fe12d8031088d45f63d188ab0e5134066808cff078145ee31783eca2f319dc35051778a8204fa8bac64f0c5145ce31d8208988f312462383c0a2e30b341b481f70505347668e8d1f078145be0f391590c260f028b6c8af104d45ae3228628a2d318ac314516786d20b341e051658c6e18f424b418983ce062265cc6770c5132de65b8cb90781348e6918d2507811f760a9879f8fba1e7c42683f8a2ab19ec8aa5163879214cc28c51618afe456265fccbd197e0f028afc6390c51457617d82e0a2b7079c2c1818ea2b3079c0c751578cf6454a8aac6490c5145261af9148a2a7191c31447bf9016152645387be8a8f15242a385fca2a314dc28c514f8efe191c390514d8cf618a2203c3c5080d1df63c585d30ef9452e3c5877ca2931e342db83a3036220c48a3c8bf0fd5451631d8628a2870cf417251418606082289fc80d227b224c3ee513b8f321e543c98bdd0d522f5289cc297053a322a89bc3bd075619f41564ac18c2e18340108007001e00242504abf877a0ecc00d801505192af63cc879715822af432a8abea26b44841fb513390f2213a898c01f01c144be109912d83e644ae3fd880697cf1e643cb8be68f431e8442251298f422042893c81107f644963d088508f7b22e43de51238f321e5c334866b082208b41fb82132243213c43c880ea23f003c003511d802e001a5bfc7990f2e196432d8b7e97cf196432d8be690cf212445c8866a2371e844025119878e005424083eea22f22dc3e6486b90f221aa434c89310d1445614e8216a227105c1fb5111802a001a887c61d0f321e5c30b86130c861104339510d8a661bfa3fdc8b70ff5442e3cb87950a6e1bfa884c0ff003e038a883c7970f2a0bec380485d90f22172882cd09046636ba881c02b000d44063cc87970f262bac57186a9155143fe6d9807f1ac943f645b883aa1f71e5c3c9855b0e3143e629983eea1ef009c00350f58012189c879c01f000d43c61358d1aa1df119c1eb50ed8f2e1e5438050eb85b61c02874c8b91091206e453881aa1cf0c742b350e58aba146a871c6890d162fba404c8b91011438625583faa1bf35741198cfaa1bb357414b8dc6a1b71e5c3ca87930e3a1c6416d861d0e01436618d864f0e35435e6e082971a65435627782c10cb21b52869c3fd087d) (ReplayFast.packedGroup 6 0x2aec5b181f703dd20563c9879917021e545c2839d0f2e2e0c1e78b750caa37143428b770d0e2be436885711216184c1df83b90a82205404080a1015225bc51d870906562df240ac7930f322e043cb8b83079e2dd432a8cc90f2a2e141ce8dc50d0a2ddc3438af91216184c30683bf077a0ee41d9828d037e28ec40a8b7d93e62dee8fa8190902b07ac3c9879917021e5c5c183cf16ea19542b887890656046c3968b63116207dc3d38abb102a0b0401e823a8da31e4c3cc8b810f2e2e0c1e78b750caa0e743ca8b8512161b445bc8abf15f21e6c3438dc496f318e41f646d18f262dec3cd860d0c2e0e743c98795170a1e645c083cf16ea1b445bb84a101021e5c5c1865512160ef41dc8dc50d0e2be405080a7015225bc51d91db06520cac1938abb13e62d8c0fb825d164b013c00346d18d0a0f346c143cf8f2e1e5430b8613079e00d43688a7d23ce112253ec7970f2a18e437f46d18f261e645c086d116ee13ac3ca8b850d0a16cc1e780350f12185c309860d077e0ecc5be83cb14fa111c3298ca3164a25bc16186d711361e8c42f84750102023c51d8541037d2c963c9879917021e545c286d116ee1a141e78035073a185c1df83bd022a03340678b2516f21b0c3558dce99472df41ef91d294fb2df41ef8a7d23a52df63c9879917021e545c286d116ee1a141e78035073a185c30983bf077a110453e8ca316fa045c636896f011e474c09b8a3a96fb2df4651c3cf006a184c30b844114fa1e4c3cc8b810f2a2e143688b770d0a0e7430683bf0772332c0c8854313e605dc676855d02e12df61e780350c26185c22091eb14fb1e4c3cc8b810f2a2e143688b770d0a0f3c01a839d0c0a0efc1de83b907660eac015802f0806075c8b78ced16fa29f40a589f28da30f3c01a87990f2e185c30986d119460f64224910f235718b43354ca38f261e645c0879717061b4455d865706520f3c01a839d0f2a2e1448587890c2e184c30683bf07722dec2b685af0e5a22ac3d1886d19461a1c57c91e312de00dc4f9819122b2046429483cb0942110405391d499471e4c3cb8b830f322e043688abb0cae0e746e2879b8c5a1e72368c3cf006a1e4c48586170c260ef41dc86d10ca61124223825b07ba00c400346d18da20e7430b860d1b8a198c3ce83d90f3612823cec7970f2a1bfa3cdc39d0da237143318661045a11941e7803508221e4c48586170c2618341df83b90a3a0f648d08d83092e0f4441d883d0f361e7440387b1194647ac66581910a8627cc0bb862919da115c8d551eb8f26242c8f2c011000d328e1e78411073a1e4c015803107fe010c6518d3b16f202fc10746d1879e00d41ce87930f322e043ca8b850c2e184c306868723d62be48f1896f0da2128422484410102029c054865314761c243c987971706242c2b48b7d0806001a384c7950f262e141af85b703c21e5c5c187890e11476e3ca8793170a0d7c2db81e10f2e2e0c3c4856d0e131cb48fb88aa8da31e4c3cc8b810f2a2e143438af923d60f3c01a879717061e24309860d077e0ee41d983cb07b22dec2b685af0da2194c39688ab0f4621b42948119032227cc08e91da8da31e543c98b8507b21e5c1ed879917020f3c01a868715f20ef41dc91e504b90f3e1ce87930f2e2e0c3cc8b810f2a2e1430b8613077a0ee41e786530cae2aec3688c2d0892097434386850c7a2be45bb81f707b21c22368c7930f322e043cb8b83079e195c55d805f00a61b428f2c1f70e11474e3c986d19216001a1e7c39d0f261e645c08795170a185c30686d10d0e1a1457c8b7723d647948e984a101020284054896f1476078416185b706be0f3c3e191f78f461fac0d751f5958206328f5c7930f322e043ca8b850d0e2be43cb8b831216184c1df83b906520cac19391eb157627cc5b191a70322456409791f3805a001a8f2c7970f2a479461591e78c5a1bfa8f2c7930f2e2e0c5bd856d0f2a2e143c4872d11621e9c40a88ad0f4a1f143cc8b810da21a145bb868715f20e7430b860d077a0ecc8f283cf09420a341ed81eb04761c240fb8aba879f0204050896f03c20f3a368c39d0f261e5c5c1879917021e246168dc5086610e48f286d1113a1e9445691eb23ce2dec2b6872ca3cf1e4c3cb8b83073a30b48f58dc5086610e46c18d9f082214748f3856923e30fe48f7c3d523db43f442351eb86520cac55d806713e5479e1ce8c2d1b8a10cc21c87930f322e048f286d1113a1e94456879717061e2439646d1873a1e4c3cc8b810f12185c30686050dae1b4427584e509e61a945bb8b7912de128407f84dea3cb0b041618abb00ca25ba8eac02f000d474e1ce87930f322e043ca8b8507b22ddc3428c2d087237121e7c4f301f90e7631991d10f261e5c5c187990f2a184c3068699079e0e742b685710ae62dec5ba89f307b2150c0998700873b475408c91d30d061e4c3cb8b830f322e043ca8b850f12185c1df83bd23ca28ec0ee85b706be22043b5839d06520cac45e88c5157627cc3d187a911361fc436b81b109de13cc0408b7512de019c08b51e5a3aa04643cc879523a21a6434d91d30d061e4c3cb8b8317021e248f2872d115622b445987a30f4a1ea445e889d0fce479c4f981df02fa00d48f1896f23d30b0c27986d6a3cf1e543c98b850f1204b40958b7b16c616bc1ac876aa3cb0cac19389f30256)) (q (ReplayFast.packedGroup 6 0x31c460ecb610d562f725fec001060618ec09e804f040d2dee44087ab0f2e1e545bd8bcd86062f2631d870096f700040518ba1015a290c5bd4ba18f2a1e4c3cb8bfb0f322fe430b8613077e0ef40ff811515da00ac06680cf0cae11045b086c317ba19c43558dc696f71e543c9879917f2185c1df83bd0766045c146898b164202443448c6c9103000444082fd0289290e3cc8795077a0ecc141869e91031eac00080a30f2e1e4c30986050a6e0bf409e8881004a00842b390ed0c3a1c624c4c7990f262dea440cbc900021e5c3ca8617077e0ef41dc83b3075645bc017802702c6058408a81ef1302184c30b84410f2e1e4c1dc917311022ebc57589890076242a440c6130c2e11043cc8793064a22044858bbd15ce00ec4c248818f321e4c3c48bab159e290c5d086850cae15a44404bc9877a0ee41d983ab004600b48b74bbd8caa242c6c08bbb88323672509c7990f2e184c30b84410ce21e4c5d78a1315d600f44854bb78f321e5c338879317ee283c5738bab0cb62e5e01e8c2a96f71a143458b1c95ab07fc056879b8c5a1e5c3ca879b02721c02544c7990f2e185c30983bd0772094c22086450cd11eae2a08a7c814746fc05187930f322f243ca8bcf0f561a1c5c08b0c83ff185c1df83bd0772012c0ff8252948b1cb441288bf1155282640a83d2930318b4380490d88720faa40ad1d903e51f2e3cc87970c8a091433547ab8f961eac3c9890d000d1f2e40a87cb005a00a44c047cb814630b48df8d150f260ef41dc87ca93032dec32987990f262f2430b83bd077e04544c082c30f1213cc36b889d0f4a22b43cb8bcd07720ecc1d5916f141215cc195872c902b1eac5bd80a30f2624343cb87950c2618141df83ab004a008400f8ced03ae2a2431687010dfe0bf440a8a090292052c0f78bbd05b6159c45ac51303451f2e1298d3b04622b523d5cb7b237e028c3c98795179e1e645e487970c1a0efc1de83b3172e1eac1468b0d0d0e31b4616800b037e2914046898100ae016433847ab972e2dec32980a30f2e1e4c5e68795179e1e645e487890c260efc1dc8081001200446168bfd03221a1c5048b0d0ae60cac04c872d130222d416184f301fa1eac3e54b9796f6194c3cb8793179a1e545e7879917921e2430983bf077200d45c18011032228242b9832b172e260404c8097161a29143438880972f1e5c3c98bcd077e0ee401a8613170600440c88a09065615cc5bd86530f2a2f3c3cc8bc9058613cc5cb8b0d0766028c1de91bf05092e5e3c486870dae461c44e4b83877a46fc3c980a30f2a2f3c3cc8bc907660a3458686870d892dee8df80a316f62e061d983bd05092df601b8c2a96d32da43e24b7ba37e028c3c9890d0f2e2f343ca8bcf0f322f241de83b9161a1a1c6e286550cae2e5c56a8b3b04ba017c0034b778c76081a5bac02702292da63d28b63915a1ca259dc6170c260ef41dc805322fd2be6018825a957718c43cc87970c8a08fc3354a3b8ad21cb2051c7990f2a0ef41d9869f014627ce8df828292df0f4c461d1d903e117de3cb87950c661c02051c0810f2a1e6434f80a3006a1a0c3c98bc90f12185c30283bd075618cc34c91bd0cf217dc522809d1302078416184f301fa43d43e482b109ba1ea459d8bb711461aac369489f8fd622fc3f140a38f2a1e6434f827f0f2e1e4c1de83b9113e097456a863301461c0244fc7950f321a7c04086830f262f243c486170c0a0ef41d586530c561a648de86790bee291404e898103c20b0c27986d711461ea43e480f9016a0ac426e8b3b017e2eda2fbc7930f2a2f3c3c481dd0b6e0d7c3b588c50f521fc40d740a38f2a1e6434f86830f2e1e4c5e68bcf17921e2419482c10cae028c04e8a450b6e0d7c440876b0bee230c36b86a38f4e227a051c7970f262f343cc8bc90cae0b0419480a30d061e2430983bf0772260405684f30dae22743d288ad0e5a15b42b98bbb141204e40c841ff80520452051c7950f321a7c34187970f262f345e787890c260efc1dc81ff0146004452286a300120644504857306562202351c7970f262f343cc8bc90ca619548d98b968d3f1a8c30f869e83ff1a0c3cb8793179a1e545e7879917921e24309860d077e0ee41d9896f001a07fc0fc801716d22b540c881bf064e195c5048a450ae622024b7c3bd07660a0a339c3bd0766001c0ff8009051919c6339861d0ce1242e6108c1d082e30aa44dc72d084622c442ac8a110a9214e42988af1139205e00d8709801e0972368c3bd0772095412d83cf801a43ca1cec7ab102d07be36887930f322e043cb8b83079e2dd432a857109de0e743ca8b8512161e2430983bf077207bc31687010e122be415e868706ba1b5c44d889d0f461e9445e88ad0ed61cb42db85b3065628ec5bb89f302722dea384c1ef0c5a1e5c3ca8799079e19a438086450ce61b441ce879312160ef41dc83b3234e07dc01a828d00121c244f9813310291c2604087930f322e043cb8b83079e2dd432a857109de1e24195872d115a1e9438481df0f8a28ec04e896f058603f2384c0810f261e645c0879717060f3c5ba86550ae21e545c2878911021c24342896f01422dda40ad1c5000d07be368851d0f261e645c0879717060f3c5ba86550ae20e743ca8b850c2e18346e286870d0a2be45bb88150942020405080a912de28ec3848329064e) (ReplayFast.packedGroup 6 0x2fa48c5814b17ae02f463e43538f261e644c280010386283c0ef808115ce00dc15f8353176e482c3d287c501fa03dc27380b517ae462c906520b806e1e4c3cb879917ee0cac2b981df0f12185c30987e5115a05ec0a38b692216111a5b4c0010f321e4c30283bf0756462c0158bd71812075c05e8a8e86a71e4c3cc898515ce0afc0e18a0f006e00043cb8bf7065615cc0ef80810f12007c012807306a60d665b480fc86a71e4c3cc87970c2e184c30284ed09ce028c5eb84d909be120421f863f235507fe3c98799130a07fc000879717ee070c507832b0ae6077c3c486170c2618141a9835909da139c27880a317ae2eac8c5920b15ce00dc0be8c0d0fce007c3d484d911661204885843ea41700048c587950f2e184c0298b3b2342198c37f435383fe1e4c3cc81c3141e0ef41d582b7057e0aec5ad8ae7163a086c1a98c0d003e0aaa885c6530e550d663c98799130a07fc3cb8bf70386283c195857301020ef41dc910b006a00dc5738359148b46fc1294353806a0ee41de87930f3200dc573835904a607ac01c8bab1676194c3cb8bf7065615cc3c48353234e2db452282ea86b31e643c98605077e0eac014802d043631e40eb8b5b01762a3a1a9c7950f261e645fc83b906be0d641a98a4b16da2e348d381930052086c5478c7901762d6a0ffc7930f321e545fc81ff06be482a0ffc7930f321e545fc81ff0b6e482a885c1df02fa03f43f288af0f8907fe3c987970f322fdc0e18a0f065615cc3c481ff0056007c01485270ca61cb408c87930f32070c50781df01021e545fc92111155149e30b8613077a0ee412d8447176d07fe90a87930f32070c50786130c0a0efc1d581d7151e07fc293814b17d2485c2b386170c1a17dc8858633240f18e424b452782321e4c3cb879917ee070c507832b0ae6077c040879524262fe20ffc7930f32181490a83ab077e075c54781190f2e2fdc0e18a0f065615cc0ef879517f207fc240852717d2052c0bc87e30f46481c90545278f261e6430283ab077e075c54781190f2e2fdc0e18a0f065615cc3c48613242e159c28585370e52149c5f052178f321e4c30b83bf077a1014012840317ae04545d58985007202f4604521582321e4c3cb879917ee070c507832b0ae6077c040879517f2051c909c1790fc648463d187eb1776482a907c6310cd148363c987990c2e0ef41df8115130a184c30284e709e213b45eb8bab01461364240844083871e4c3cb81c3241a05840b1871ca41b30043cc87931222001a8a4c29b1a79300630983bf07720044004819083870ef41dc83b3075645bc00480810f321e4c3ca8bf912221e5c5fb8613077e0ee40c68119000e013c028815b0092007c57386710f562a3c4c28329180233ac64f82bf03864524905c1b314954826341876aa40f1e2430b860d0fd622f45dd876b01021a0c25052058a962fa2901c32b0e5205f4900c8b311061f9a86ecd2923fe105c86e8d36a3ff34b46a582971b4547f614b8c189a5335146c382971a51461632c9184a3f71e643c9864b054e1afa8fccd9d1b5e12ac6e351f7966a2d1c1f98b4ea3eb05948ac4d7386421c6a5ddc35f0361242e5dd890b1ae6106c6c051db8c662dea8e9c79723b51eae3cc879323a619543d551d38f321e4c8e98baaa31f0ef41dc918e96fb195c5be51eb8f321e548f3c6330d35478e3d387c682b7184c30283bf07720eac0ad9159003e075a8edc7950c661bfa8ecc7f3039545ce46587f29a2b1e5c3c991728bef17dc558c2fd15370c6c17045f78232028c3cb87950f261e241de83b9237e0bf45bd85f7170218b44c482551b8a34ec68a823315d62bb45588a9b0b660d54193876b23af475c17451cd8f2e1e4c326871a979b1e5c3ca8bcca3970ecc14251738aca1c625dec17f02e12eee485841d17752b56309861708821e643cb87950c5a19c48e58a8893131e643ca879313122b545fc4b978e021bfc09d800696f71e5c3ca82fd0e012b3e8ef81f2942747641ea4881822e26123d5c65b15cd1e6e5768655172d07fe05187930c2e184c1de83b90f5607fc5bd91730f3611248de8881142600c412d8bb70d0a37146c18c2d1a7608d420e8ace942707fc44091bd0f361eac5bd917301460ef41dc8bbd14260c0c12e48818c6622025dec0050f562dec3cd81ff237a45cc05183bd077217dc509825d04b6087c8e691449427185c30984490f262edc5098685177a37148e9c657159d46f63cb8795025a04ac3815185807630aa3cdc79b03fd45ce3ca87930c2e184c1df83bd077245cc015802f022a45644c58a150f3645fe3ca87930f2e2fec3cc8bf90c2e184c2248bb10caa00e461551738f2a1e4c3cb8bfb0f322fe430b861308821e6c5de8bb096f700940108b7b221f18743cb87950f26184c30282fd0e0614dc5fec5670e312dee0ff88818f2e1e5438081390dfd07fe3d580a30f321e5c3ca879311022fe45fd8a4d09d607742da8b7b004a008400f81ff15da0ca432b8bfd19471e543c9860507560efc0eb8a910f2e2fec3c486170c2610fc64f8d811b3a33ac5d881c5082a17f4396918510f92ff60ff8b7b0f3200043cb867100a20bf409e4ad58d122c820ffcb7b17fa007c01280230f2a1e4c4408a4d0f322fe400080a30f2e185c30283bd07720eac12a81ff00a618b43348ad5131618fc04782b309be))) (q (q (ReplayFast.packedGroup 6 0x112c3ca87930f322fe41af85b70f12163443987ad11761da207ac7930f2e1e645fb832b0ae61e545fc835f0b6e077405f87890c2e0efc1de81ad0fd61e8c3f1887b02fa17f401a80f511010c9e8be88bc82c7144c2a140ef8f321e4c00c800f07ba0f8c5d58be101de058a139c3b3077a0a0c3cc879501461a7c4c486c48263190431440ed8f2a1e4c3cc8bf906be16dc3c480ed0f4622f4904827301da1e8c3f580bf0f321e4c48886170c1a12841938c431582057c0988be107b22eaa193c3270f261e6405f83b3077a46fc1468b1d04da09bc67d43278f261e6407687a3117a1e545fc835f0b6e1e243b54273a37e02fc3cc8793077a0ecc0518273051a2c744c4809318d909ce8df80bf148507be31e83ec839b12744c480a282ff0c9c17541638f261e6430b83bd077e02fc08b89850c260ee40c88c0d0072283a0afc7930f32185c1de83bf017e045c4c288bd10da1fac3ca8bf906be16dc0ee879717ee1e24306856d0ed61a0c0778bbb0a52023c1e584a1170503be3cc87930c260efc1dc8119023a03ba098c7930f32185c1de83bf017e045c4c2879517f20d7c2db81dd0c260ee40d88c05023200e4077c191141d03b63ca87930f322fe41af81dd017e1e5c5fb87890c2e184c1df83bd0fc622ac0768b6d01de283c2b9832b02f605e401a811d022e2f844c2803700722b9c5d5813103d607dc58e808d02be442c224415f85760f2c1ec80a309da09ca098c789077a0ee4885825c81df1e4c3cc80ed16da22ac488879717ee184c1df83bd07720ecc1d580ef031a45bc005813317c215b40988329164a2b9a098c7930f2e1e6464a8bf681df22ac05f87930f2e1e645fb87890c2e0efc1de813117d215a40778985022e22a40308ae701e70ca439540ef8f261e5c3cc8bf702622fa42b4887b0fea1e545fc85b703ba02fc3c4816307220ca41928ae703de057c0ae817f151e17442fe81cd01e603bc60241638f261e640988be911561e4c3cb879917ee15a464a415f877e0ee43098191238a1e4c3cc891101e104c63c9879901da2db445588310f2a2fe41af81dd017e1e5c5fb87890c2e0efc1de815f02ca058c54781ef064a0dd41d1813102fe04cc08b8be1130a15b415f82bb0e5a2b9c58e8653231d04c63c987990fea077405f86170c260efc1de83b9032204c44c28113016a071a098c7990f26244415f8ae701e3016c00340ed90621fd43f187950f261e645fc835f03ba02fc3cb8bf70f12185c1df83bd064e21fc507910d0bda15a42b6857117d22f845d5813102be059454781ef06ea0e8c0e680b50226261407680f082631e643c989110c260efc1de83b907660eac0c6916f0262460e028800681db1e643c9861307720e4c15f80ed15ce07340338a8f02be4562078c7930f321e5c5fb910d0ae22eac2b48be90bda1f8c43f8a0f064e20c43fa879517f20d7c0ee80bf0f12310c0af8165151e07bc1ba83a3039a0afc0788ae700ce3012886c7930f321e5c5fb8327115632563c487289153018403187aa90ff0c9c0ee8573023605e205fc0bf0fcb1e5c3c990d88f4f1e543c9879917f216dc2d78a4b02722f82278c797239d0dde3cb879522190d4e45787e4843f185c1df83bd01aa04520e1c5430e0502fe3c98799017e2444003879903861e5c30b8613077a0ee40098009002a094c5db91b30882190c8d540f78c5e19a2065c4d30d8502fe3c98799017e070c50780f701962a3c0678bd70baa03345ad83770056007c01485270ca602d43cb8bf7065615cc0ef8789115103de3c987970f322fdc30b83bf077a0eac08a8023009a012c3d58671193e34dc1558d5d052a2d6a05fc7930f321e5c1de83ab130a0d4c07b8035003e008c0298bab09e202fc329821f16b60acc31f862d0cd1087e3c987990f2e2fdc0e18a0f065615cc0ef80810f120adc43f80fc817f1e4c3cc898501ee181400f83ab077e00840eb8a8f00460ef41558b5b017602fc64291390c8e329205fc7990f2603dc01183bd0756007c4c2835300a62eac27882ab16b6009430b9189043602fc86e421b8f321e4c30b91890d8503de1a987930f3226140e18a0f0c2e0ef41dc920b01ee2eac01c84f10f4e32548c1825b1216086c10f9189017d460e3cc87970f260ef41dc863f0cd2187c318919b0d7d32566048c210f321e4c30b860509be30c42598bd68f4f1e643c989110f2e0ef41dc80290da2094c31881ff8c8219a207bc3530f261e644c2879717ee070c507832b0ae6077c3c48b3b0ca61e9c05a80f717ae139c64a8b5b01ae2a3c2ea81ff072622a639688a90f5a47620ffc7930f32070c50781df010207fa64ac7930f32070c50781df01020adc0ffcc9501f103de3d380b506a62cec32987930f32070c507898503fe1e5c5fb832b0ae6077c040878901b2036c5478b5b06ee0adc64a80f901ee17bc0bb81cd0fe61eb4454872c992b1e4c3cb879917ee0cac2b9878910ff461c3e247a78f261e640e18a0f130a0d4c90586130c2e110459d8661077a0eac90680bf2306462205fc3530f261e644c2879717ee070c507857303be02043ca8bf90f122f5c9088b5b0d8602fc15b8ca5192a03e425884ab0f8e32643d3848110fe028c2d985fca4230ef41d59182a41700043cc87930f2e18141df83bd07720eac017802b0062075c12d8253151e190c31892170cd2) (ReplayFast.packedGroup 6 0x9ac68840f58c764502076cd0f04d63562048c7970f2a0c9c04885f70a4e18e48e44091864e0f143cc87950f26185c30683bf077a0ecc0df80910b12028c34f80f301da044c08b81cf000e1e4c076800f00aa14a42ae816c81e71e643ca80f5014502461d9860d077e06fc19383c501e602442c4c5270c721e5c3ca86ff07c6001a048c3bf0772184c0c683b30c1a06fc3cc87950f26185c1de80a30d3e26246658ced18da024429486390ad2045c6168177125115a61e2800f08560faa294c9891b7e332c3c986130c1a150c6c185211492024c58a40f3864e1e643ca8605077e0eac1bb852701461a7c4c48c6d1b0611a46d885a1033a03cc0eb45278c2e183424c84a10cf247aa1bbc63906ed0c9e1d983bd13e50ba60ef832b0ae605e4900872c856f220c3f842738f321e5c321866a839b10ac03741ad87c612820bfc6170c1a47ac31486390941057e1de83b30c7618cc14640f3878a1e5c3ca86170c1a131c22e84630c3e188c33c840b0dfe0f6425040ef878a4392076c091127a024c4b14091811e024451840bf8f261e5c3cc8bf7076602fc30683bf01da292c0df8119237a283c0ef80ef006a1e242b9920281df03bc05f87930f3203b452583b30c1a0efc0df87950f2e185c07987030a82476c25040f38f261e640768a4b076602fc30683bf037e03cc8de891102be001c3c98799141e185c1de83bf017e045c4c2920b005e2b9c5db803716d1057e3cc8793076602fc30683bf01da292c0df813917c21e9c079879717ee46f4507832b0ae603bc08c89110f12185c30991db09420f2c31c852907da21b422387a30ca622ac39640f38f2e1e5409a81370e0503be3c98799077e02fc30683b301da292c2fb81be81db02fc3c987990c2e0efc1de83b907660eac076814701e6045c8b78985141e03bc051808f180a05dc2fb8c3e81eb1a7c4c48c6c81df185c05f80ef0c1a127434187930f2e1e645fb83bd07560ecc1dc80ed028e03cc8b78a0f065615cc3ca8bf906be16dc3c4817e81e703bc3ca87930f322fe41af85b7017e1e5c5fb87890c2e183401a80f317c203d450785730656057c5c181ad0939057e0ee87950f261e645fc85b706be057c0d780bf077a0ecc0498b1d05121e4c3cc879517f216dc1af803501e62f8407a8a0f0f2e2fdc2b9832b0f1206b6341817f864e1daa0afc7eb0f4622ac3c98799006a03cc5f080f5141e1e5c5fb85730656325207ac0ef01da051c3ca87930f322fe41af85b703ba02fc3cb8bf70f12185c309860d077e0ef41dc83b3031a04cc08c8b6d035a1fb43f887a50f52209c462817f0ed607ac341828d039903ce3c987970f322fdc2b6879517f203bc076814706be16dc0ee80bf0c2e184c30683bf0772057c507818d023206b43f687a510de14a41e584990bed03be07681470f2a1e4c3cc8bf906be16dc3cb8bf70c260efc1dc80f5006a03bc5f0815f141e03cc0c6415f8ada0774195811d02fa227c0d640f38f261e5c3cc8bf701de2f842b6879517f203d41af85b703ba069448887890232002c0d68007027e1fac02780510f462b9c3d588ab01e503be07a87990f2603bc5f885a101da1e545fc835f0b6e077405f87890c2e184c306815f0a8604642fb81ad09421fc434187a9118a1daa0afc1470f321e4c48886130c0a0efc1dc83ab001e001c00f802503ae159c5478be90296283c2a0818c81eb1e643c9815f01ea2f820afc7930f2e1e645fb83bd07560ecc1dc80ed028e45bc507832b0ae6185c1df80bf022e26143ca8bf906be16dc0ee87890c2604740af81ad0f461fb43f188ab0f4a05f4396886f0072194c2948bab0796112207ac7930f320ef41d583b3077203b40a3916f141e185c1df80bf022e26140778bf10b422444309860501ea001c13982b7006e2b9c59d920b0cc2159c4188be902962a3a15bc7930f32185c1de83bf017e045c4c280ed028e184c6028b69011e46845c142738f261e641de83ab07660ee40a3916f141e185c1df80bf022e2614309860517562edc01c920b1852159c9028c2081eb1e4c3cc83bd07560ecc1dc80ed028e45bc5078617077e02fc08b898501de2fc42d085a501ea2eac01c8c370de230a207ac7970f2a185c309860d07be11242a1813b130103be07681470f2a1e4c3cc8bf906be0694488879717ee1e2430283bf077a0ee41d983ab0b0e03bc2f685ef0b9617345eb8a8f03ae02d406980dd01b2131c4c28b5b056e068400387e501ea45bc50785270656194c320872b0e3622ac16d87a316da209408d82e881eb03b40a381dd0f261e5c3cc8bf70f12184c1df83b9006a002c07d818d0f8a283c3d2832b16c503be3ca87930f322fe40778b8d0e8e15a2077c58701da051c05f87990f261e5430983bf077a0ee41d98273031a03d4507811b023a2db45f082db23a203bc37e91bf05061a6a139c587034a067422580ed0f2a1e4c3cc8bf906be16dc0ee80bf1222185c30683bd076604640d687e90fe21eb43d48873118a162428585d105122c7407786231062001c00b8019094209ca418c605028e0eac1df81d70f2e1e4c309802b17f903be30280ed028e0eac1df81a5033a075c05f87990f26244430b860d08c2118c25080d901de001a2e8c7950f261e645fc835f0b6e1e2490440f581da051c05f87990f26184c1df83b9031a30fc07a8a0e8ad3)) (q (ReplayFast.packedGroup 6 0x1e5c01e80930f3207fa01ec15b0f2a1e4c3cb8bfb122602fc1df86130c1a0ee41d9803d037e03cc0af8191142a0d645d88655185600e44c58097000d0d663ca8793077e056c07983b30c1a00f40df891302ff46cc003415f81e60ecc0ad860d077e00f42ea81be81e7056c1df80930f2a1e4c3cb8bfb017e1e2430283ab238a28540ef832b01e600d40128021003e075c5488359176213bc32a815f199233ac1e5814b029243b4651817f17d62e142928be505b622d21acc0f3004200943ca87930f2e2fec05f86170c26181421f805306ee2bb42b386570b6d03ce3c9879502b6471450a879717f602fc1df86170c260ef41ac8bb11676111c576802b16fa04544c5403d82b61e543c9879717f602fc1df8617077a00f48e28a1508260d640798bb1022e2cec4c58b7d15d9104e3ca87930f2e2fec0ad803d238a28541958a4d017e1e241df8605075600d40128021003e075c5488413176219540af8cc919d60f2c08e814b02fe2f945f585130339104e30b86130a4e10fa079c7930f2a056c01e91c5142a00041df86170c260ef407983591762111c294802b022a02b21acc7930f2a056c8e28a1501e60f2c3cb8bfb065602fc3c483bf0c2e0ef432a815f199200e40bb898b16ea33aa079c7950f260efc30b8613077a11248bf8bb11316242c0158114807b1e4c3ca80f316de056c3cb8bfb122602fc1df86170c260ef41dc854706b206442248a1517621954615803d15da09740fe800686b3151c3c98795149a07743cb8bfb017e1e2430b8613006a173419585730826195432b8bb115da10fc03280911316020416184f306b1104e3ca8793122617442f687950f261e5c5fd85cd0ae60cac01a8a4d03ba1e2439688b311061f9c0bd814702b6151c6c08cc91226185c309809118d210fc6ce81a71762104c65190d90da117b63ca87930f2e2fec2e6832b0ae61e2439688ad115e22742a38d81017e185c309860d15da0b042ea809118d210fc6ce8bb108261b5c341847109422f3a2eac7950f26244c2e8c009000d173601a85470f2a1e4c52681dd02b61e5c5fd80bf0f120efc30b8613077228540c685cd087e018c033809113162bb404082c309e6195c19480fd02fe1f242ae888317d622cc51d45cd877e0ee40ad86130f261e5450a818d01e62dbc3cb8bfb122602fc3c48bb109de19542b885cd15da0b04194872d115a22bc44e86d70d0619cc4c48ac1179d17363c98795142a244c078417f8f2a1e4c309860d0a8605fc5f245478f261e540ad879717f602fc3c483cb0a8e2ec427786550ae2173401a842310ae220c45987248b9b02fc3ca87930f2e2fec32a8913077e185c30983bd077206446158a150072262c88881168a8f1e4c3ca8a4d1226185c3098527088e4444048452981261e5c3ca91c68a4f1e543c9879717f6149c194832b15da019c50a4527806a1e543c9879717f602fc3c48527142a15cc294865715da01944c58729017e13cc16187950f261e5c5fd857303ba22b445988af11061f143f380fd02fa023c08e8bcf07b22f92294c7950f261e5c5fd8527142a15cc215803506ee07740ad80bf0f12184c3028cc91b761cb408e88ad11662f94457888307b221f43f38bcf02f613ac2da81470a8e159c5f54527806a077404987950f261e5c5fd80bf0f12018c033898b15da0b0c27986570e4e22b437f88af07b21f145e7808f01f9057e27786550ae2226a079c0930f2e1e548ef40938f2a1e4c31d863301262e0459040938f261e540af86fd16de18ec31680930b9a18e43cb8bfb1226185c30983bd0772149c0038025004610fc12a80f28a4f1e543c9879717f6185c30983bd0772097422480f395da1eac079415f8c7618b404985cd0f2a1e4c5f285290b1103ce0f68d10812718e40ad87950f260efc30683b302be149c0df8b21179e03cc0498a4c8b9b1e543c9879717f602fc1de83b9236630040048bb1142a09743cd45298c5a18ec31c87950f26173401285291742262a2e6c7950f261e5c5fd815b238a285419581df0c5a18e405f86170c2610fc5d8890b09de1954010801f199236042928ca28b131e543c983039226001a0bfccc91b0214846dd415b8f2a1e4c48985f702b61624181861d0c3e47940bf45b79b3a36ec675854b17d50c0e3ca879312260c0c2c4c15b0f2a1e4c1df8617077a0ee400080f50b1200c4015802504a604544c585290c5a09ca2c4c589221e2dea2c4c15b0f2a1e4c00080f50f2e0efc30b83bd004e008401781151316162431691c915a9056e0ad815f16f50c0e3cb8b9682b717dc1de83b302b6121c5e6828485d318b4098415b817e1e4c3ca85f70142262c27982c301522934008808102321e5c5fd89130f120efc30283ab060647942db86530c5a17442ea8bdd0b9a2a440ad81d7142a051c17445d58f321e5c30b860509ba136431f83ff0cd117461df86130772007c0158027031e45dc56a45cd83c202f42ea80f90f821f1c46588a10fe61fbc0e5838f035116de3ca87930f2e2fec05f83bf0c2e18141de83b9075614a42c480230042007c12a84d903ae2bb45ee8a910cae02f464f43038f2e1e5430b860d04fe0c0c24b85410e05162605f87950f26185c30983bd077209742238aed230a2ec2294c7950f261e5c5fd80bf077e184c1de83b9006200bc0128255031e2bb45be8a14864f) (q (ReplayFast.packedGroup 6 0x1a9c3a0874a909336a467888810a96370a413c82710631bc486b418f8c821fac31286d1077a0eac15686230f321e5c3c986130c0a1c7417282e1025e151419e85670b42118c2308519094622040c787cd0e96206445e8b569033195c32c8b328e97188c30e87990f2a36741fd88491172206413282670d361d2a3e6c7950f262ab4555873f1549063e28e84a305ce18941de83b907660eac0e291ff031e0a5c1fd8847116e1f3441d8831000e03640ce81a5027204a465b483188ca0f8c4548d28831f47fc25187eb0c4a1b441df8613077234f4677883107f6211c45b883b121a001c06c801f033a063c61881390836333c488c177137d243623283e31b0e22a686e83d291031e643cb8dd3104e36a46e588811152232e5ab8aa7117b196c59848bb8c4a188c30b8605195a137c23185a10de2327245ac6250b42146a097c1cf004e04bc20948ad839e05ca455c1cf034522a6311861d0f321e5435386cb07f63744423869908fe22dc2328d8d10761ea2440cdcb0c4618743cc87970f2a1e4c30b8613017e2d7c36586551ba2220459a489b96962a8c32b8b4891031a6423f843e90ff1e943cc8793170e1aa45c448738f321e5c4398b7f16e2195c5b948738f321e5c55b8ab90caa2aca3f9c00d05850f3e1e78c8b0c8e193c6b28d510c4a1e643cb86170c0a0ef41d582ad0c8219346ae8d4b09ae12ac36887eb0fe62092097c625000e0efc30983b905c205ac097805503210f3e03f8c990c9e191c6d986250f321e5c1de83ab055a34c414b86410c9a36bc36887eb079e2a74553865515511fce3f986a915ae2f4c32d8b9890df2b5c56c8655158921b63cb87930f562baa418c3bf0c260ee411982351a3630c417c801f001a063403748279ba60a5c69f48258f321e5c5a18b410caa2cb23f9c7970f261eac5ed40e7804e073c07347f1a24e085a1e7cdaf0c4a441411a83cf18491fb65fa8ae50cb62ea23f5c6250c2e184c21f84470fcf007c88f47e38e9a1d1c01e474b84ce18746e2826d04d631a4688801304091d163a5874500791f26312861d002a0faa3e3c793007a2d543a38b2a8f832bcc3538af08f5b0ddc6d647a9882e0f4a3d3cc7508d637423d2c6ad0d5602fa3d1c6f11ab11e6e5e18bbf0d0e2c12396c0a30f321e545d986a716061a1c5da40738c46185c30280730c921362393cb2d173a1aa45cc40738f321e4c1de83ab0d861af432582aa80e301cc00080708df31be431442c18f220b0432c86d6837f1854304836b037d1c961678112888b013c0c744438886184422246d586e61dd21ccc1cb0fe6232c3e087e901f20e640d746d389fa16ec30d46618f221b522fbc2b90da517b60f281be8bab0b3c14445cd87820bb414145b782e605bc010833503210c0e007862f121905960b283310605162631a83ea8a8f18d41f745298bfe180c24e45278aee178427b861a8827009c06f43ff8016183c2ff837f21e6075a1f6c3b10c1e0efc3aa877487bf0f248a843038af60632161c021000d07166e382971a6d069e892821482f70fa41f68635093903de3cc87970c8610a407b415b91860f5207ec28309321a7a079c7990f2e190c90740cd8c9a43ea049c63f0cd5023624080ac80b7220c3e4403d8f2a1e4c3cb8bfb017e1e240ad803d0ca6016c8e28a1503be0cac2b9872d115a22bc3e2889d011a020404980cd13160b0c27986d501fa1a9401c803717622bb40798bdd24220712079c6170c0a0ffc26f40cd8f321e5c1df8617077a0454026804b0ce1024e04680810f2a1e4c3cb8bfb02b6016c8e28a15065600f432987890ae61cb445688af113a1f140ef80bf016a023c4c580cd019e2d845ee82b909ca1aac36a408f858613cc07c408d8f2a1e4c3cb8bfb02b6016c8e28a15065600f432987890ae61cb445688af0f8a077c05f83bf0c2618341dc83b3037e2934049898b058613cc079817b016a00ac01480f901f602340478039006e2c845e78bb115da469c8d0870282f702fc3c9879500b6024c4c582c30f121e5c5fd815b238a2854195803d0ca615cc39688ad115e227427986d50d4a185c30283bd075605ec0d3802f005a137c1598c1c838b1aac5b041a7834e03ac63c817718f9069e61f8177188505ee3c9879500b6024c4c580f3017e13cc1d9815b0c1a0efc0df8a4d0f2e2fec8e28a15065600f432987890ae61cb445988830fce22b4457887d03be18141d58c09180a30340bd81a7028e17f40eb81c5152103ce05f82c30f121e543c9879717f6056c02d91c5142a0cac01e86530ae61cb445688af113a13cc36a86a50f8a077c1df86170c0a0ef41d58035004a008c010801f01f6075c26f82b315222f740638b6081270efc30b83bd022e007c089405b8f2a1e4c18180f3006a00f4329809302b61e543c9879717f6244c05f87990f120efc30683b3001243b40df8a4d03ba0f7c5d8867109de15c402d8057142a262c19582c30e5a22b445787c5113a03f48f4808d0d0619cc59043df8f2a1e4c1d9815b0c1a0efc00481bf149a07740068035007a194c3cb8bfb017e1e241de805d00b228544c5832b0ae60b0c279872d115a22bc3e2889d01fa47a40468683051a2c82079c0f30c2e184c2c4841308820f7c53e44138b120ee401e8093077a0244139801306b31f9412941ff8f261e5c38c415f8f2e1e4c320871881e7) (ReplayFast.packedGroup 6 0x1c1256ec41907f12b6e17e88a095b3119c29083d695af08dc0f84ad5860a470a153c2a7044d1b0614786c90d81292e41f88850d2122fe1e1915e91730be417048b78c7a0fba457c2fb1141229e31e801b07dd22861a782e29127006c104488f83660682443c3c523a9220e25683fa873307741cc45cd86d217320bdc3c302f521e63528a4a90ef0f0c5bc483980e646223c8c073224517de3c885f6888b0cdc22241cd801e07323c6c33322cd1e2e166919e8e571e3c39541af83ba06ba0d4c1dd035106ae0ee81aa836307740d847798f161de23bdc78b0ef51ca63c7872881f3078407c46cf8f221b3a36bc7910dad05f60ef817c82f3077c0bc47698f1a1da23b5c78d0ed520b641c882c904720e44114857910621da417c88310ad1fe644187f88fc320bc3f047d5905e1f523dcc82f0f711f7e43c87de8fa721e43e947b790f21eda430c8a110c1207e450881e90e322bc4384875917e21d242fc8bf10bd1f4644987d0910b229c44747bb914e1eea43ec8b9110d1ec645c87b090f722dc44245fd90fa17f241bc87b0bf90e8e41b83a2906b20d41d14acb878644420e4c1db0391072e0ed81ca838f076c0e340fb83c203ea160c4ef05811b563ca86d48e4b07a4392408d802a02320f7c01b03dd16261e185888a8f0f0c2a340f5802e03d2047c1e1011d086e039821a958301cc68a4ab98786465255bc57d23412ace1e1917a955b1e9489d411783d2045a08ac1e902290fae1e183ea822707a4089445f878e117a0ebc1e303ad1bb63cc86ec8dd71e6437546e98f321ba21f4c3c307d10fbe1e183ee8a2f0f2428b451587921452555c79121a90f9e1e183e6881b0f142064409878a1022205c3c5081514661e485188a370f2428d4463878e118a0c8c1e70321062e0f3818a831b079c0c6445d878e1172230c3c708c11e1e3c987868eeb1e543ba430387860c0a0b2c1e702c913c603984f0955300845de4813915e204a552c1cf01c12a8e015840e89c303fc05744db853a0a6c80d42b589c2180c26d42af855e0e9c15a4a9f88ce0f4a544c0a7000d1f2e55d80730f321e5c33587cb15112a4687487fc951f35cc30280730f2e1e4c3098bfc94fb0f1c1744a718032001a0ffc07303fd29363cb8793017e2f6c32a8b9c9497244c2558c9894931e5c3c980730e321c6c309860521cd20ee42388b710760f5a521c417147747bc1fb4a318de236b250ac0730c51283e3ca87930e8127ce3168628930b01cc3cb87930e361c644c0c3050a8a1fc24b1c00b0585210e43c884307ad22d68df82548e9743c46b243bf83ee1c02039c64f00e504be6a58d5d082e3512039c3bd00e618741dc8641220e0952039c64f0c9a26141df812f016a189431186170c0a01cc26f896713e501ce1df8985077a0eac09780b505561e643c9863f0d8601cc6ae8963094622d42a289810e960c148a149858c9a0ef41d5812f016a0aac323898910da194c4c2486f8f3221bc507865b0cae2e62507c7990f2e2f4c32c8b9a93e71904097807d1b5d262e11a8214930b0efc30b861306ee10fa4b3c5a108c524f63ca87930b3e1d721dfc64d077d22b63cc8797153e2d0c32b8b40913702fc5ed865715b50efe32783be912f24346e5486d8f2e21b2437c7990f2e21ba3a0c5a50eb91c5e3cb898a877f184c30286470c820efc2a287170ace0b944c2833d0e820d3c44b812f09663704427c6f11ba51d060978989016a0eac1de82b30c0a185c26f87990f2e2d045a18a9f0cae1d2c6ae43bf825e191c4c480b507560ef415986050c2e137c32086230f2e1e543c983bf0e3a0c1418e81d71136213c86d875f0e8222b444b47418f321e5c3ca879316822d1c5a18b45164e1d046d48dcb0caa22ea456c4b31159213e4278d2c913702d43cc87970f260efc30b83bd167a2d245a78b4b14e21a9c05e8dc712ce226c32a811500ca2cba489c93d1226368a436c86d10322aa432a8a9c931721cc5708655159526264c48295053a35924c4d1491a49261631283bd077209543f9825a930304bc6ce8d370fe2258e6ae82951a6d24f625784b31b25244e2568db2921b1bc46dd48cb87f61ac4425c891109522f639f87ec912f225c6d447278f321e4c39348bba26a085a456cdc10a9633ba448c8a7112106b630b860d035922a6404883c91031a1405148738f321e5c5d18bed0cb62b7a436c7990f2e232a424c0271159209e45388910d6520465ed8b430d522f4a097c12f0f26188c3f5c795079f0d3c3af418f80fe36ba097c3cf0c8e063c645864d1ada35943cb8793077a0ee41d983ab1a9619043278d5d055a348c097871d060a0c7466f88b51ab2152c31287990fd61b4440887ab0d52209a3f6c7990f2e1e543f6412f8c9e190431286230f2e184c30285450e2e04bc2b387eb0da216843d5887308c6128c1fd884b114e224442487cd10321ac2424c7990f2a08343548ae50e7e2b7a0c7c64f031d209e56e8be7173d1eae3cb8793017e1eac4368659175d063e32683bd0756191c15683cf0c4a190445d86d10fd6063c182831d0e2e22d441388492352220440888978de2365a408c89b0f321e4c427881109460fcc8fb86a71661213e66c854b1a65204610b880f102221e4417884f112e0fdc35886550cb2440244dc7990f2e226a440c7990f2a1e4c6ce8ceb1b76152c5a78b49169a))))) (q (q (q (ReplayFast.packedGroup 6 0x452a02dc3f90a8a057a029cbeb00a6304c87f405380b618ac3cc80730f2e19a46098795077a0ecc07d817d0872014c55d82830d3e2adc8e9405381f6014c0338299052e01e462840678746016c315805300ce0ef41dc83b307561e4410e43a398c6014a0e2c29b052e32120bec7970f3201cc315866b0cd2185c3098441049e03f207dc7970f3201cc02d862b0cd608b43348c130c2e2fac30284d701f607141279109074644e4109817d100e34143fd8ace874703ec0298299877a0ee41d983ab043b01fc69141c58f321e5430b8613077a0ee42208253092609fc34f40fb8f2e1e64039805b0c5619ac3e580730f2e1e4c565821d0e35014e3cb879900e6016c315866b045a19a4208861717d6181460984d7077a0ecc6c98d5101f6014c14181c50f4a0a6c14b8c991a62442401480e3184a03a4021829387ee0a463dc8850838b0ecc609805b01f60ef402982831aa2364c315861717d6181426b817d1a621f2c0e2807b193107160148aca82fb1e5c3cc80730cd60ef41dc820b0f22094c884887880a7304c02d80fb1a1235443cb879900e618ac33586690c2e2fac30284d70f2a184c34f869b0c4e04bc1348c5f092611040048053000d04be3cc879315ed03ee6a887970f3201cc315866b0cd21e5430b8613049e110407d869f092604ba07dc27f025d016e609805b1aa203ec097c07718bd03ee5f58c13025e016c6d98d511b2636bc31a83c30c2e181426b8613002a124c1f584472212326443c829b194503ae190822a80b72fac02d8dc71b46359409783c30c2e181460984d70d061e6430980fb01d6007c6068029088e30c44368d3d17ee21bc3d5841b05262b34252877d0bee1a8c46740eb80022fac6e3812f0c2e181460984d7194a244c07580231312209459d88ac81d732946e38da30c2e184c1de8447186204542c4841b092625d40758c7081f72fac02d8dc7025e0f0c30b86051826135c30983bd077203ec6528913000e003c00d844704ba21ba07dcbeb025e18d430b86051826135c30980fb22120054249844707d503ee30b8beb0c0a304c26b80e307860ef488f811680b7016c033c4ab18c5016e0978635078601cc65c805a80cb08f460e405b996e04bc30b861317d6181460984d7149a1c9c223800f078601cc02d8065183a26248798c8a80cb327c393405b996e0a5c30b8beb0c0a304c26b8aad0c2629343938447025e01cc3cb879300b630740e28d3f0e7a226a02dc29b05220a6430b8beb0c0a304c26b8aad006a0f2c341879300ca019c589873d017e260c02d84f30102124c07d80a30f8616cc42f847480b71e5c3c987890c1a0ecc05f8bdb1306282c0f084f301f60cac2b987c500b60d4c1d1817d06be04642f68a4696270a5c14d80350f260ef41d98c8f195a34fc3549109047a31d41418d1f04d22c4a65bc12f0c2e184c5f586051826135c5268727088e003c1e18c8d194722b464fcb3b000d325603f8d6c917f19dc45f4a4d9826185c5f5860509ae104463184ab149a2094646c07f1ab929365f58a4d1aba1f940e24a4d8c2e2fac3028c1309ae2ab463184ab082204bc59a841b149a1aa4646873d191f1e641de83b31ada30dc14d8297195a34fc884823d18ea0a0c68f8269161d323631a83c300e632e2631c07f1a952d7e3d287990f2e1e4c5ab86a716bd04be30b8beb0c0a304c26b8613087e318c393812f18f336bc6c984171aed31a66d48d8d082e372a097c6130c2e10fc5f586051826135c631872700fe04ba631cc1317d643fa621c7430e9200f2567c7970f2a2b3a61fc073187d03f63cc87950c2e18341de83b301f930fe1198237045a34f460e8c3095ef30b43e08af6985b1e943cc8793161e1aa45894c29882e25ba610c679090e117a60ec023044d2cd643687a510dd1c9e3cc87930e4e1e9459886a71669304e31983c70cf22852606c0290da1301620b8bfd87a647b41fb4bfb8c6e18a25fcc86d046a47f25fbcc311b8e08d469e4be980e6089c5f88be917d92fc667a8d111a3633ec14b886c97db2fb4615823318252fb611882371a6d2fae03987990f2619d435f4be9801201b25f3c67908bd2f96315827297c30be41714bdd80360faa5ebc36f05112f4e16586ea979f00c41154bcd8afa15d42034bbd802a46425ddcc8d191e186a5dbc5a30a312ece2f384d690af33ac67483c09057147428b458b8682162c42b882a976318fc3144baf8b46146a5d5c3c9000d2e8e1b482c507812e86324840a973f318c63083c0973b13fc8cb4b9b8afe06325ccc2d10dd52e263228b88972f106c1fb4b8d89f2102a5c4c23f044d0bfe17f8b76970f15142064b858c86102a5c1c03100563c3a599c43916652e0618282e096ff446c0f84b7b815a0dbc1424b798c5e10a41f54b758c7243e25b9c10101c52dc600a83ea96df18e41f54b6d8ff62cf25b4c5330a2d2d8e08080aa96c306e40cd4b5b869e223a5aac4f90dd52d3e365865c969b00c45964b4b801e10ac8c84b49884a102a5a0c6430852102a59ec23103e12cce0078ab2965b190c5964b2f8fb20562596c42908192c86317801515660fac2ba85c10c352c761e1862f0c512c5613581f49607106c1fc434d839e104a1a3c34706992bce31e8892869b0d341e04af18b0a050a576c5c906e617b2575c49107dd2b9e1c281d695c309ac56b4adf85ce) (ReplayFast.packedGroup 6 0x44140d3417b8b661e543c9817b0b460d3c3b0417b82f629221e7c7950f260f3a2d9c7e302f710440bd85b31032195451880730f321e4c205885f235a1b0c6e94a3180a637446da87990f2e185c306807d195a01e401584d318ea374c3658acb092e2f1245ac30509e120666da80531ba211943d58b710f4d19ce018840c8b671b4433985b30caa359432980530f2e0ef41dc83b307561f948df82ad050a346c12a826b187e2a62339c4110caa16cc3f286170c0a19cc26e86cb0ca61e643cb83bd07720eac1568b571462206445a8ae29463014c3cc8797077a0ee41d983ab1a4646fc1428cf504d62c6a40cc22d051e00ac1e286530c260ee414b90df17f24474006806f15820632368c073078a453210dc653043621ba2d9c7e50caa104402983c50ca61e5c1de83ab13060ab46e791c11462206488086d10b65260e03987990f2619ec4c186bc9463014c3cc8797077a0eac15691c116ad282e01785650819262623285690f55260e03987990f260ef41d584d30cf60aac35f491380a60ef41dc83b30756374468e826b1ad91b16362891319f609b4624491384d609bc628490f80a6233e4ba8db08fc7194c0bd837718d1195632a865302f61f8c64a80730f261e5c38d86550f2a29242d190eb0ec1232600688c88fc731e41bbc3771491195632a865b02f6104403987970f2a1e4c1e28629119e36d433d871b1aa21c043f287e2919f0f143cb87950c26183403f807900fa03346288c8b0056479437f8acb0a85217e32980730436102c8d68b348fc7194c0298799077a0ee41d983ab055a46fc16d828504aa2af454b825f154d086e03983bd0772086a3d5cdb508ce363210dc40b004a2be20bdc17b017e1cf410d478b8056102a10dc17b0e761e643ca860d0c0a086c2d387aa843705ec32984110fda1e543cc890f0e76014c03986290d02086c3a28b8a84371e5c03987930e36033402983bd07720ecc3f282db04aa096c006820905122eac87a878b04351eae6218bee82f7104432983bd077205ec39e87ab237e1f9412a47ad80a61bc40668dbe8ce701cc467870882f71954208865300a61e5c3ca86170c1a244c3d682670ce61a245e5849702f6185c30680530f2a1e5c5e58497102e1cec03987970f2a1e4c1de83b90e321c6c42f8bf30fc62e3c16d87e504120952339c67300a625d603f8d608f5b1e543cb8b1f00a60ef41d9870103ee0a12339c6550e761044329805300e61e5c3ca86170c1a1eb463c8d77092e0f1420e8c25004a10343398bcb079a2f8c42f8c4317e519ce0298db10e761e5c3ca86870d0a2c24051873f1782217c3398702902f0ef41dc881682f70f0c5de817a8f5b1bc43d649698466084a489c4110f2e1e543f686590caa2ba2467c7270815232611e8204917b25bc67d415f89461fc2029c053077a0eac0af86750fca0ab242fc60d0c0a144c2d3415f82be1f9442f8a48915b44a4445415f8792057a44dc305112f0b9c17048798cea18a242fc05300e61e643c983bd07560ab4155867509a61af2418c0250ba1209623283e690231cf45d247cd9b8e105c6d147c780e61e643c983bd07560ab415584cd0d791f168ee83d28f87131c61047a380e61e643c984c50d791c9e1de83ab005600c415940538c66014a38bc7e51a650246119821480a7024433c8053078a285223ac29d042509ce01281c38016001a0bec67701f90246048867700a60f140afc07301fb18cc314409987fa1c62048c091192a36d2048c09117d6014c06691a881231cec0298beb0f321e5430b860d0c0a024404c802b006213740be80fd0e761e543068605168a033439f85a7167d03f63538b590e7e03cc5a8409980a601cc30b8beb0c0a026426e840b08ea0f14003815f239a0c6c13940f3819a169a04cc47500a60f1403987970f26001c04c80e3019a473438c831b07fa03cc306873b0c0a169c23a80990122014c5f583bd0772004c004825317ca225c5f4886d0e2e1aa445e40f3a37e03f204cc617077a026407e800d022d02663cc87950131024602980cd0121026e012800681231cec1d5809b00a62fac03987970f26185c3098605077a0ee427882db012200ac0178025006213740eb9159022a05f438c8b4714ee27ac4b48403017a1c9c01c8c088123183423a8053078a01cc3cb87950c26024400380f3081a057c8f281c282bf1e643ca86170c26183424c80fd02be1a7a079c053078a001c1de83b906361e8c1fe80f3002600241298be50f8503ce23a80530f321e5430b860d093203f434f80f303f21f0e3d588968f47014c1e2800700e6185c1de840b01c609cc3bec059022d02460298beb00e6185c30284dd08160c6c0488273878a0ef41dc80072366004c004862b04a609ca04dc0730f2e1e4c3be871a8133026404d869e8efb1df45f5873b00a6183430280cd0636169c41887c68efb014c06687a288eb01cc3cb879308ea1c6a384cb5f0f321e5c3c988108b672d7c3cb86170c0a13740be8b4288eb014c1e2863500e618a433b8beb019a0c6c07b88970c1a18142d3847509e728c46da4475992a03dc37883bd077234cc6ac91bf21ae343c12a82330f990e8e3538b5882f7185c30683bd077207bc384817a843b2c9c07dc7990f2603ec595417d877a0ee41d983ab22720714691415f83f200345f2844881f71a9c59440679192)) (q (ReplayFast.packedGroup 6 0x185c02984970f320e8c39f8d8d0f56347c5e28ad106ba196c1e943a38f320e8c5e8446d864e03b406683cf09e510063788db487470ff4439417f8c72088407680530f321e5430b860d092e05fc05184010d4e2f1a0bfc62d0c2e183411083a3095e128c19387170c42184c30283bd07720ecc1d5846708d62eec6c08c57005605fc41d440184421c5c30b80ed0c1a014c24b87cd0c760e8c3d284a3064e01cc3cc8ad1166e1c9c2058411080201fc67d44018c2e03b43068053092e1e643cb8bc5017e0ef41d9835d07a60a146a2826b160d0d76194883f110a1a3c39e835d03da2d9c37e8bb90b5e15b43b484010e510e8e11087a509460c9c38b863b01da01cc3cc879517fe34243d1803d07461a9c2e9872715ca102c208884f1aee1e643ca861701da18340298497178e11b4237879717ea0ca43c4851d0dfa0f545b5883f03da221434647898f2a1e5c3cc8bf50f122f7c2b6886311661ca2427c0ed0c5e10ac6d7823718491e8e31c87a2907701cc205872716691e8e38b822101da014c30b860d092e1e8c3e6c6a711011f1e0668dac8f470884076863b1a12185c3068053092e1e9425183270e2e1e643168daf0f461a2c1378ad1166e317c11b8727184a00243ce47a38c76014c1de83b3050a03b43168d770c2e18340298497064e1c5c11080730f322c1c09784710e4e317c20591b30f3b188400343278e2e18ec02980ed04421e6430b8613077a0ecc14283270f461f1c135879d01da01fc3e3cd510956352a3d1cd0909563412193c63b07660ef4029828501da185c30284d70e2e08843cc87950c1a1e8c5888bd50d961a245da84970c5e0c9a3d1c63b07660ef4029828501da185c30284d70e2e088430687a30d161cb424b83db0c5e21bc193c3271ab91e8e31d83b3077a014c14280ed0c2e181426b871704421e643068b0f0d961a1439684970c5e063e0c78d5c8f3b18e4316843f23f231e43658afe8e2f014c07688ce89e300c411443cf8c3e0f3a1f0c1b30165088631681ad80a6373c0768db30c2e183431c863b1b0e125c23381ad0c3e13c437883cf1ba506b66c380531b9e185c30983bd076610fc3e682850fc62bf2076c1ad0c3e01cc3cc879301da1e8c38b86be81db088407683e1109d1d062a281fe8e2f1f1c03987970f262a3a193c053064e3712110c0ed035a187c03987990f26370435e84cd1ab201ec64e40ed835a1e7438b82210c7603b21d1c03d0f321e541d18b448e2f1d0411081ad0e2e02fc36586f10c5a36ea38bc1ad04421d043ce87171075223600881b3028920ee39e868d0c5a20ea38bc79700e61e4c38d8305035a223440487170c5a18ec6dd80911a1d20ee3658dba90332214347479d8de21d061f081ad14921d04656807b1ad91d06310861f00a601cc30b860d098e00ac3ce845e87c3187c507422180a606b46df861f0f2a1e4c37887411ba106b602981ad1032128c30f85a110be088428d851908ca131c2a2851d07c2367c6c1883990760fea32ac01f175506b641c88190c3e014c03987970f26185c30681ad0382195436585a110be0674110851b0a32131c2a283e10fca1c6c2508305014a2eac00f862d0c76242c6158d111b3a34dc49ec231034d19560d681c110721a9440c861f00a61e6430b86130c1a0ef41dc85a110be06741108519098e0f843f284a10f8e027c06f801f0c5a18ec220825312162fc45f68acc835b20e435288190caa187c02987990c2e184c30283bd07720eac5188a47127a075c06980dd098e03642d0885f175614641f281ad0012004c220862d04ba242c5f48acc927b20e430f893d0f321e5454685a115161cfc3f28d6d1a7e0a5c4b34a47946220e435486cb148e187c02987950c2e18342d0885f033a14641f087e509421f1c0548a750d0e2962523c8390d4a206432a861f00a6185c3098605077a0ee41d581d701a6037426380d90b42217c5d5851907ca06b40538009002611043168d5d1a2209741358be9152528c640c865500a61e4c30b86130c0a0eac05f803d0d0a1a1c05184551462075c26380d9175614641f281ad014e0024220862d12162c02518c0bf007a1a14051868700a61e4c1de83b314d20a24054819c92cf1e644b38a728443187c110885e9073187c41c885e92cf1f943e3487f8046001a42fc5a108c120e640c865500e61e5c3c9846508aa146c28c85450a3a0f8411080b5098e133442f8d870e360c1441c81c107ae2cbc41e48398f2e01cc3c9871b060a368c30b860d00a60f842508621033a029400387e5003e18b45fb8d3d1216069a110c6170c1a014c40c84550a320f84250851b0caa188430f80730f321e5c3c986050756075c0ce80a5000e101441c871b04421f1a42fccef099a31f240cc61f0c42259a3cec00708160f94250862d2365087643f821c8caf120422f46558abe07fa1ecc3d907b61e72278c0cd1b810efe278805312ea13c40bd865300a61e643cb87950c2e184c30683bd0766195440c8377092e351421f846717222e4c57e8657050a0efc56148198ca6185c309881906ee10fa40cc65509e205ec1bb80530c2e183424b8d4508ce1f8e3cc879517221a1c5ca465580fe13c20e2c05300e60ef41d9828f185a0a141448065221207122d9c54507f113c60bd86531b2613c43f28d3089e301cc3cb879309e21c648df83050a8a) (q (ReplayFast.packedGroup 6 0x1fc62840cd82f6032c066803b0f2e1e54309860d0dfe1c0409d8542843f03dc40b41fb8b4606720c7c0ff00d505ee06583c5018e001a079d1e30fdd03b63cc879501da2c1458c8685162d03b613387990f2a438c0fd40a38f2e1e64039803b014619ac1de8669019610cc1dc91bf06b1036e00d82048147310c39d80cb0c1a181407980530f2a185c30680ed092e036c051873d1785036e076805b0196036c3d684670de235f2076c0cb01da03340c740ed818e014c1de83b3043e03b40fd8acb051103b6076822107b200ec0bd87951021088601d80ed02f61e5c3ca87930146471c5d3418f831e087e3d680ca831f016c06383bd07720ecc1d5846b0de22b2c5cf40ed921a036e06680cb80760efc0c780db149200ec1df805b191a032c10580c7007601cc3cc8797077a0ee4335866904a6017c5d540db818e00ec03987990f2e185c309866b0cd2093c22083c30036001a065c03b077e016c64680cb0532016a065c03b06ee1f2a063c05b077a0ee41d983ab0196031c691802900fa322a063c03b00e61e643cb80c70cd203b401d879900e61e5c0638669082219ac11680cb01b6352a10dc54503ff0c140d340c7819600ec06383bf1ab9031e06380ed880607fa063c0cb1aba082c0ff8405077a00ac01d87990f260eac0bd80c705561b0a063c21b077a0ee4012825b005618141d5802f03ae1c9c41d886d17ee32940638a5281b71d0445a81a6819701fc02dc7e500b5026640283d480b702641de83ab055a016c4c180ec80b702641478d31007601cc3cc879700b50266698803b00e61e643cb87930132032c6c983bf1aa236bc14b866b0cd236cc11684110d86128c1fb88512252087c10a40cb9a62036c06580991b660a5c6a840cb8f321e4c06540999a6200ec03987990f2e026402dcd93077e36bc3358669045a1044109880f2266016a04cc09901b601cc1e2802b0816088407180070c2e0ef48d9877c8443026403980db0056102c01d87990f2e0ef41dc866b0866291204cc2211b6600ec03987990f2e1e4c30b860509ae0c9c6d780990cd10c9e0298db1007601cc3cc87970f2605ec36580991661088606d8d3100761e643c986c309a6128c6c983bf0f2236ba076c4010f8d036e1938c98807703b406d861f0f321e4c039803b0d7e0a3c35e84a30442326426991fb1b262614698432780f63542110c0b50c3e1e643c9807300761afc1de83ab0fca0aaa10fc3050e35036e03f80da838b00f45e240db8c76071431c8d450c2e03b43068053092e08846b0861f0f321e4c039803b0d7e1af430980db0012300410f8c19064e0d743438a0512fa00e401b87e306522b421aec7930c3e01cc3cc803b0d7a1afc10f861701da183402984970f2a184c503897f007200dc3f18ad30653198c224432798320ecc1de8053050a25844e68039006e22f206dc79d0c3e1e643c9807300761afc35e80ed0c2e18148d680db09b108860298d6108ce18e46a241c58c3e1e4c3f581c483f71e643ca879a838b07ec31c81c483f7014c31d80ed0c2e183424e822103f63252110c05307660ef414687950d8a2c2a0fdc0ed00a6185c306849d0e7a028a0e2c3bd07720ecc1d581c508d6315c23381c580a6360c2348c6c817f0c640b5403b807602fc0fd8326817f18ec07680bf1aa2014c6d88db30c2e1834684826b0652481c02980ed017e36c46d9803b077a0ee43168daf04ba1b2c0d68221038a317a194c6170c0a0ef41d584dd056204ba0e2c05301da36c423886391aed06b600484e0817f18b402980bf12e905fe57786a9160d02fe31d8639017e346c0bf8d86817f06b436580be835b18ec31c8d1102fe360205fc03b077a0ee431d861701da18340298639092e0c9c12e87990c0a0ecc1d580bf0442119c2358d011a8a315c135800909c2137415881c50f8105fe31d861701da18340298639092e119c3cb879502fe1c0c17381ad014600ec116861f0f2607cc40187ff10ba221419486cb0d4e114c2c38c430eba372a194c22104ce1a3a0bfc03b0c7608b428e817f1a36359413588c321dd05fe31c863b064e119c30b80ed0c1a014c24b817f04410c9e1de80532395088601d83bd0772097407680530f32185c30283ab160e1b1400484e109ba0ac439687a5166d05fe3658c8c807b1e5c3ca8bcb0d0e2c2201dc717074600ec11086cb08da119c31686391b0100ee1ae817f064e01cc3cb87950f2600ec01e8099176900f607680530c2e18341ed849680770d7401e822107461aa40bf832701da014c3cc87970f2a185c30686050ce200ec5ec8bcb15d22d745d684dd092e0f9439380d500da46144c3403b86ba03b402987950c2e183401d9207172900ee110871707461b2c1ae803d0d521b340bf832707e203b42b8803b105e22cc31c80ed00a61e5430b860d092e2b4c194872a8077014c3ca86170c1a181420f84210796125c5da8b3915a6137406a803b12fd0e8e1ae817f064e0fc438b80ed00a601cc3cc87970f2a1e4c30b860d17ea2f5457283290e320ff43388ba90fda15c46d7872b116221541d19207178d0e8e2748467083d0d76110871706ba1b2c3168c8d08d90d761e7846d0c7205fc19387170c7602fc316861701da183402984970f32181406685a706ba36046e584670e7e2efa1aec60d01da181406685a700e61e4c3cb8719017e) (ReplayFast.packedGroup 6 0x4840f941f9808a46bc10740f5845a1f1c62a80010c2a0edc0f183b10c1e0eec1d481e7023a046c0518c47001a07e40fe8c0316ca05dc07a8c4102da15142ae81a718b51f861db83bb002e002c1294099806a1f1c62a83b703d207941dd81e71266265401b8a290f920a3c3e683050432094c625801703fa083c61e8a37101e047c04c47cd83ce07944ca81e3143a00040b58a39029231023e4c1e503c628740f489330002037c3f08a328f8f003c00a8c0307520eec1db83b10036311c3e3822d04621f2462547c7801e00546018019187a1f340bb87c68fc302ec61d47c780020054620800f0796107c3e347cd801e005400d80010c2a181c1db81e903c607941dd81e7123e26fc4d68253083e310405b8c3b01c2037c0ce8219189e27c403f814f18ba28043e5c45b0b4211543be85668f9300541d483bb076e0ec400d8c470032082c00087c9046e319c322831b0451115e00084568f9330f40f389bf08af05dc22b47c780020edc0f181e507620eec1d481e70f8e006c00a8019188e094c61e8c03189608c451489bf02ee046c6208aaf03360b6c0b547c7800218541db81e303ca0ec430783bb0752079c62b8d271836004c0088cff04a633041188a29137e05dc08e8ce3158e06740b1816c811307a40f28087011224ca3e0c41d082e307a38bc4fb0e2d1eb6199832d04511eae009827f04111e9e0e788ab03361e962df85ec851710cc012840a850f0a1c1d7828a8f4718ac5d8479b876a0eb41968207040218dc14447998966444a3cbc3c3078a1824305843e8f2b0f0c1e286030c0210fa2f5c5eb03ad1e4e01081728f2312043e4478d8c4609f6115822905c20b941be82c706660bdc01e427b8afa15d4206427784fa09dc01e427584ea09ec01e47898cf22fea3bec4c708bd0a9e014864b054d1d7633e84cd08bd1d2e3ea88448e8b176c26f474189f21ba2396c22907060cb401d472b8c7a081a224c44908191c9e2de87748e2f0b2406a81128da31b4422f47098d7a1b4e36382cb232d1b4600d863d116e11845ee857d0bb616e427b80528a4f176429346cd8d961a3a362c5c70bd91aa641e83d48d1b17142f6468b883a0f4a1edc03107b51a1e28186ec8c2f003411e86168cc71814021461b8b82014a30bc20506d2081a309c031081d127e27a84dc8937127c305849a8c1b179c3c346058f7221122e9c55b0e41173620c83d28b5f19445e7457182ee01121f2c3e50cbd149e2bb812e89e716ec24c44e988fa109c02944e1865e11ba24ec38502d217940eb446f859a0d8c01e446d8c8a19ba202c1e903ce008c20244579896107c6204405801a101220fc1e303ce02fa202c23d00d103d607a8542880708c41098b6d100d10060f281e7027d0ff620b865d07ee0f96899888887b7194420543d98a061ba21e7c15907f61f8442843c18aea0efe2f08052877b191c3bf8718877319ec1d9c63f13e50eae2af8516874705740c6437788fe2f9a1aec3710d2e1dd21acc585067606421a3c2d7022d0ca62c2818c864f002c00485ec8533004409e428d913e05e2127c6250c4219aa121c59f08c108862498b70843f16ec2e08518816702cc05682cf0229087636c869c843719dc8b441c584860c4c114403b80762e8a0bdc03b164104ee01d8346825f00ec36940fb8076149a07bc03b0b9903b601d918c819b00ec8ce40cb80761e32063c03b2345014e01d861a807b0f0401dc03d00a619fc1e3803b142901ce23284a308bd014e063879700e61e4c38d87190e8a1bc4621803d078e00ec3f28629226e014c8df80ca80a700f401d83c700e618a433e87e5226e1e5c3c9871b0e8a014c3ca87ad1a76373c8e08d9f0e02261416d80fa819700f401d83c700e618a41d983bd00a60a143cb87950196033407690eb043903b601e867d0e95033601e803b078e01cc314867d0f2e1e540978dc10dfe1c0428982db15f5032e01e845708b603b2063c0c71b96014c6e8803d078e00ec03987970f260ef41d987e50e3618a469f9137060a19f46e98d6d0d960a5c10b880b11221ac48df84a312260a1409740c7807601cc3cc87970f2619ac334822d0822031c6d487e50e321c6c10d8d3e818f00ec3cc80730f2e19a4208866b045a1e548df80f70dfe1c0468f8d8d0a3a0b9c051c81507a9016e1908228807b00f4065805b158201fc66f403d921e014c3cc87970f2a0ef41d980cd007a028c5fa8689163e0a24142801302f5028e051805b121e00f42338465019a032c1e2803b00a601cc3cc8797077a0ecc342868b16360a243688629018e15a46c390f50275031e0a380cd007a243c02d8613077245640e280c700fe3062063c17701960f143cb80cd0f3200f44878685077a0ecc029868b16360a2402d8467018e2b2c8f28cc2814700f40668147121e028c06583c5018e016c01d80530c260ee43d3898922b230dc0e2817723ca334a0e2c7990f2e1e545068685142104ee35280cd0c2e18141de83ab09ba0ac4384403da37e033409d86170c1a014c01e8497018e2b2a01ec0cd121e014c3cc8797077a0ecc5e28285007904ee48780530f321e5c30b860d077a0ecc24e828d038903360a380cb00a6185c309860d077a0ee40bd80cd01ee006455f8015001e006c10f818d093a045c09d86c50f3227344b08b0716fa2a5209dc17b019a005402d890f08d6)))) (q (q (ReplayFast.packedGroup 6 0x1fc13840f5876e07a40f283b107760ea423284ed016232fc142807f0d0611ca05dc0bb18ed02f60f280990022029c0f1819d017a1684662807f197902f60f281e301320044053819b033a079c4ca87c70c2a181c307854313fe16c40d582b7118a03d405e85a681eb1cec3aa8a0306be1da205ec0a703ca02640088cc703c606742d286f119a1029e04c80110f8e000430a860703d2078c30c860f03ce02f44d680b7014e1f841078bbb01ea03846718d4300fe35d42d084c71af635c42b3854b1401029e0f381e3017a07943e380990022004c053819d057e27fc29081af1a190afe0f181e5033a18543078543035f1684683807f19f1029e0f381e3017a07943e380990012004430a860f014e067415f89ff035e150a15fc521184e06be2d08c2300fe305a053c1e703c602f44d681e5132a026405b819b014e16c409089ef05b627c41ba82bf06b60aec0d787e90fde45cc8f181cb0bde03e215fc1e7017a27bc16d800103ea1ff43d88045045a08dc1188759038e34d2053c3d5107a21143d887d5008a049c15f835703da272c05389fd0b6a13b4185c1af01e603e207ac1e703ca26540f1816d02d6058c4ff812105b627ba05fc6150c0e07a40f186190c1e0a3c05d80be817b0264004801100261f1c00081e303ce02f460d8177006e338c0b6816b060a107c2a28c1b02ee338c30a83b703ca183c1dd8d2704a6069c5148d71023a15742a18ac6817f037c5dd40bd813207a40f280010026002405e80f5023604741ea8845223607d413380b1017e00dc0f481e303ca0c2c60380e1182e01fc611845503390c2e03d8c16842307a40f1828f0172037c60341c78c8220ea07ac0010132004c0088009017e00dc3e381c701ea18540f181e50c1e079c0b68545041e0b6c51b811f147e0f542a1883d0aba43a41fc8c1e841f078c0f2819a838f07940f18a1d0c2a181c0f48c0f0296290405b8c0701c2305c03f8c230f96067207ac1e503c628740f3816b1472052460740bf817a0edc0f181e50776204450e8a2904a6082c05f8219147205241918375061620a43fc80b7038d02fe0f281e3143a07a406f8a330176301c0bb841f18f502f61db81e903c607941dd81e7182205dc01b8cd502d602f450e8a2904a6086406f80bf146502f60f381e3182205dc66a816b006e0edc0f483bb023602f45578a7904a6086406f8b23017f02ec64040bd83ce078c0b581e505b6066a04cc1e903c602644a481e5143a03d43548a7b017a088c529821914d6000406f80b9187502660f181e50fda02fc05e81e903ca026449989710d52046c331896c813302fc05e87c718aa0edc1d883bb0752084411183f5189603d43e68099060a300c107800d100e1f9462343f5817a088c05f87c718aa0edc0f483b107760ea40f383f5180610140388c4710221f2410c87cc87eb02fc1fa80bd0002078c0f38177188205b42a28814817f0fd405e800103c6079c61e800b1806026407a881708ae213c05f8c40909f052c40a4457987a002c60180990d5207a44b6897108ae198e16d896a88af002c60187c718aa005c0f281e705ce050428e84570cc60f5222bc3a907760edc1d88c4703d207b4141895e87eb02f41db81e903ca0ec41dd83a903ce0fd4116822300e224cc60180f50416115c61e8017188e08dc6338645107718b43f143f5a1d2211c05e87c718aa00041db83b107760ea41fa8c3d0fca311c0068c03013205dc620841f01e91f9687e87fb07aa047c0f943f5876e0ec41dd83a9002e1f94623422383d2079c116803700e2300a05ec7c718aa00040f481e303ca079c48f8995135a03d4354821113e22774111832118820fd42a2840d18b6152c63085170a3a47bc1fb800103d2078c25180bd01c230ea1fac157016e44f461d884d07e9205e0f181e50fdb0cf40cd46a981ea000418286a9045a1d6632782288d5300040f381e3060a05ac620875901ea1f1c62a87ed047a005c0fe8c03187a05dc02289ef0f62048435447ed8002079c0f1830502d631043e38c55076e07a41d883bb0752311c3f68c03001630f4408891f135a1f840a78a0102c627fc09081f30ffa43a440ac0b707ea30ea408c11d0236028a3f6c7c718aa0ea41dd83b70762311c00081e703c60c140b58c41006a00743f290e90f6201140a683f50fd730ec03d8c4e87eb00040f481e301c2128c62783f500fe316c2638c5c8fcb07940f387fd107a1f923acc1e303ce294c0a489be81eb1f1c62a8001076e07a40f183b107760ea40f38c4b01ea01c46018759187a005c623823112b6294c4df82110fd6083c182814902d631023f5c1e503ce203c40388050ff61f961ea81f30a3a0b9c0a04211800207a40f182108eb307a40f380f500e2300c62587c7023200743ac89bf046a319c31886410fc71cbc33741638c2a183c0b147e183c607940ce475981ea07a40f380711806312c3e38119003a0954000861503c6183c08e8177188205b42a28759006e2b1c0d385430aba316a3acc61503d2183c4bb855f0a850956182915c81eb312c0018607076e0eec1d487e1187a03d418282e105ca07f412a86410c5a0ba4397871b0cd21ad40fcc7590f0d03d6116800103d2078c0f380f5123e26b40fc8211851e02ec06f8c3a83f31f1c62a83b707620eec1d481f9180600346238211101e201c40287fb07aa) (ReplayFast.packedGroup 6 0x20c22a81e503d202b40048013000202c422d83c70c0e0edc1d886190776137c3288039044e09748b4828480730eec1d482b0806f020c22a845b076e0ec41dd83a902c61df401b8c8300f6348a01bc08308aa116c3be84c5017206bc1dd83a90566142c30a83b703d20794307808d016202b413380010026004400482530a8606a401b8c771966302c1188b3d225611d201bc1e903ce00e46408cff18220a742908aa113c600dc4b2403983d200e4053895d12ca08c414e8c06814f142c0f480a70a420a7460d823112b100e628581e30072029c290829d016e306c1188a4e8073078c0f281e703f608c451689c114aa2a8401c8811017d07ee0f18c07042202dc537403983ce27045508039042106a628586150c1e150c0f481e71b0a34646668c2f046214844ae89c10072056a0b1c0b90b4a1bc46d340998ca618540f481e50c32316c04680ad087e35c400487c10131020e15b861501720a340bc81e903c6038401383bb035207ec53e83b70052096c30c844703ca020c046816283931dfc8dd40838c2a142c30385670392072c2a580830836300c03b8c168397352403b8c5a810707a40f281e712f228045208ac90106088a0b1c1e903c60a3407081cb077606a40fd8a7d076e00a412d845f078e1864307816309420c8e319915282c70ec40f481e301c200041dd8c2102c60a1415fc2fb16ed0ade0fd8a7d017216943788dc8851b02e414686f10b4a32a2146c0b900f6083e2d286f11ad107ee0f481e507620eec33c84590cfa072c0d780b1015a004c14241cb83d2078c1dd83a901ca038401482ac835f06bc3f54089811202620e4cc4100ee33720d8c6150c0e18643078bbb00f6350a0d7c07700ea32220d5c411045a19ba0d4c1e903c644c2044c1e903ca02244b98083147905e60f481e3023b00ac26380e08237156c20340f5a25607c205dc419046225ba05cc0bb03d2078c0f2811d01ea046c03b81a902c605e41338013015a11940cd833d017106a61db83b107760ea42d08b9e82f318540f481e5076218641dd808d02c60a142438679015a1df40048441013205e42d08d7a82f316846ca8419184d046e08d80ba82c707a40f181e5015602c4000845501c1047605d807b023716846aa40f58176168464d40bb817603d403f807d191103d66a7807b192d02ee05d860703d2078c0f283bb075203d4056800101be038408d84d3055a194408e807f02c50476328860703c607941d4811d1aa9046e07a80150012000404086150c3206a4220807f013202f46a140bb8c2a07a40f186190b0e119405d80e101ea020408d84d3035201fc6aa8d4917562b2c00484411a8605e460b41a98102185430c8dab1b222eac56580091aea110461181798832026208dc0f503d2078c07086070c32135c06f83a907760ab432881e50236058e6d5811d83f61e1c18d85d2823707a40f180e1094601fc6aa84531596216c6a190fd07ae14742ad851681f31cbc38040bb817603d607a807f00ee317207acc4f00f2353a05dc0010052007c01580bb03ca07a405580f901ea124c6a140f5805200ac0f281e30336000400f80bb03d202ac07c83ed0c32183c24b83b1077603d46aa40f983c607941d886190c1e0eec03f8dab1aea07ec249835d01eb0a148b2853301e70bec38340bb88ca07a40f286190c1e0f2c24b84990156099c13f80bb100620141e980bd00fe308c20c8d90817b352420c8c1681770edc1d883bb075202ec03f8cf91a462cf460b40bb9a5e308c59e8d0681730edc0f481e303ca0ec41dd83a900ee01ec2d08b9f193602346bd80b9051e099440e880507a602ec05680010012038461384c70832365205dc3c703d2078c22a845901c20ba400f802b0f8236e205cc1e903c6079406f80e50002115405640a78c2a181c30c860f1776148464d409983d2078c0f281e700021f1c04c8013002200240538933123e02e408e811b12ee25ac37b86fd0176058c0ce40bb83d2078c4a481e7123e079449983b707620eec1d4816d12f2052c66a8c0f19c6204411682370462215c2368cd6817307a40f180a71292079c48f81e51266026400887c7000202e43f08163017625dc65785b10ade05ac05e80f30392175c38a897a81e71fd43fb914706a606c41cb8178817b0e3c1c8828d036102ee0f281e9014e24cc3e380990022000405c816312ee16c40f1894903ce247c0a4896d03561fa48b980bb0e2a25ec2eb8379039502ee04c8011035d02e60f481e31292079c48f816d12f2052c65740a78132002400880130f8e00041db83b107760ea40538c0b198232d405e8037017603d42f985ab0b62028c0ad8357057602e405b80f901e606a205ccc0b006e0edc1dd81e314a602e454340f58002026400980110012029c05e80bb03c6079407a819c8177302c01b83b703c607941dd81e7143a28a412980bb043205ac51c8149195d02ee0f281e3143a07a406f80bb146503d604c80110012029c60580bd006e0edc00983bb0f8e00040f180f514a602e612986150c0e0edc0f481e307620eec1d481e7017208640b58a7b195e053454281af18ee038465f807f0f9633120d7c07b197902e60f481e301be29ac05c8c7681eb33041d883b707760ea465a81e903c6079430c860f016e31dc0d580e10fde207c43080f512de099c1ad82bb0162115424b8cc50d06)) (q (ReplayFast.packedGroup 6 0x1fc80f4a0f80f6407a506c6332105281e34781f492cf259c7a44a058822056a501c5a508c128064078214903320641eb483581fe02b2231c463106a1182218c553086210324ffc38305551156231845508bd27f631690208c1b1c7c1c3860c88ab11541ed852708d927c621789ef8aa610324f1c41b02ee08d40224989846a084a4c3c0771cf915ce36585728ddf261c31e8635200d1b4e0e486d30dc21bba4c3d09b0c6e3faa153c245054d25e631d8978930b0fe42e78390930707740ef812292ff105c433497d8c5a3f823e4c1770f9125ee03c8ea892f318b480240f5846603d44b44977873a22924bad02304de3a4a4b9c5a508c525c6118896f8f4207ca348c7670d2125b603d8fde92d701ec830496780f642024b2c41710a221141fb80730f51232e14d84b311952586391865e92bf03fc055495d85ce07ca4adc557077925660ba8126923f10645fe4913882e38423ffc5810e3d1a3e3ff868e921f106c439829110cd243620c890b8a4221b2467c41907ed0a4e20d829310e517ce2f9806c918f216c0344819903220fa462c4191475230e8d7803e8ae71ac42b98968917b08cc11b8e1c916f0b2401e48b58d9609ac0f448b38a42227e11b8177083a17f4440c60500891b4e30f861d0efe1b4c0e44873883621c611b857090df152c1fd486d87aa47b44334869882e1fec87e887b03e21ea4344865c90cf152c1fc48638a4221862a5885d882e47c242dc189031a160c03648578aea150a42ac5ff0c12159a24ac49500a5213e0d9813e9077121402984b708bd20d6261848490670da41424829866a15ec8ac4817883a08dc05147e1882e1f8240ac7b710051a460fa86910fff22143ff4811863a470a3fcc48d0fef0434057438b87161c6a3fac37b0079121623d8484877f118c10783be8fe30cc40c647ef8712075a3f6c2c902291fae0dc803c8fd30e2c3c34281850209e401e47e1883237ca10fc4c508c6087c22f47cd86320b823e5c29712d11f2611880448f8f0a5c78d4555805e10bc2aa840c8f8316e42e084608f57105c1fc47a38f72222a25cc4b908f6117a3cdc84707f1090e2cf8243017f02fc23147638e460ef23adc025086610323acc233082e028a338c7330ce11bf620c82310145121624280528dab09ac7a546a98a4e118a339c4171e91198e2bd84068b6304f48b081448657077c19541638c76058a274c42509d116ae31f85b089db13d42d542b9857213b230cc32f0f35111600482c2831f00240c743c18c820f021ddc6410775088e33c822281e718ec07942598c7200642a0919084af09641da8256839319ec0e440bd886e02f21f0c01107c10e8e19883a2838b19040e242438cfe090a0f3c1e70889073601281cc81d700b407544df8702137a145c6430515185631b87aa8bd70e342f546138ca219ca1a3c507068d088631a822086530cec194460f8c7a2f72303c5c90da917f620e83d48be70cdc0c645ef89f6044a2ebc4671809174e1b885b58b861dd22d8c6d90cd516ae27b8b6e8b0f12cc14e87f08ae7224440540eb8c9e03aa2b7c31d05c1153616282aa89db1aac3304219858e0e0c10c82aa89c3188c30e847707d613dc22f44df8eb611ce2ee878688db1934309445b8c9e1c7a22bc2190559114e33a80fc889318fc58e443f905a231a191c6750645107e2ad851a880319d43d143f58cea454a1f6c679090e11821d8c77f07610f06316872f0cd10eee316872f0cd50ede1198c2886570cac2b98832876319ec3b243a98cfe18a21cbc2e50e2a146a1c8c5fd10e215321bcd1e310690dd618d91c286bf0d0c171435d842211221adc62521e50d5e0ee81e103b624ac0318a1c86a7077c0ed82b78a96054a159c335026615fc0c8428d859e045a12ec5390a7a014a111c47f08c1087e8db85271741084620684f7081d083e23084f508c507ee33b876d0ec507be00783e883d3107411b8ad70cba072e43e87fc8363168428d41af802a2baa0d4c48108b9058e1bd820909c22dda05fc4f5043e146c1e08518817b14ac55940b98cfa118a05bc3c303dd02663e88800811b002487940898c822c72041c31105e20b7a01bc60f0c0e02e428580370b4e07940f191b88073190c214862f0cd900de2c380b90106115401b80890c1e07940f486150a16023401c8098811b023405680110a85026628e84a3013231042a580b68133128c05b81e303ce151418e816e811300e40f481e50112023405c86f10b4a31ca044c0890b0e02e4041845b08aa00dc04c8077041d029e0fa912b042d022601b83f10106115430a81e903ca18640d780ad0012110404481b107e21064603807b0179026625183c703d2078c0f281e7013215142a580a7015a3104013816c814f0fc430a81e30c32079c000816d1882338c0048441181e1064044409987e218541db83b10c320eec1d48099014e315c00484411836022420d82e91afd029e1f886150c32029c00880090882022420c8c0b0a4202de1fd88670a21029e1f886150c320ba421f8c67082e022204cc1e903ca02b462a83fb109a21a420085110a4230f201cc077041e02e201bc037035e05e40e54037806e020c22a845b078e07a40f283b10776020405880ad002600e40bc8099050a366c315916a8073020c01b80a71926131401c831b0b5d029e041803700f6029c2628d48814f) (q (ReplayFast.packedGroup 6 0x29fc12f8a6a9503314c1348cfc94df2a0c12f8a6e94db29b412f8a80918309ac1368c4485d723048b682ea96fb18f41024b7191f2001a5b7c69f0a1a36f25b6cd39052a3282468c1ed18fe0a5467947798ef220b641688d09663141c5984b6b83c2076c2e385bf129625445abc3cd0a1a35e2595cd9919ce152c6db499f91ae001a4cdc2fb16550a9e1b7803d059a0a9a0aac15512ff0c7466d48b182722632441c6f11acd203616782d304010a9e167806882ab0c140aa8d53054e32ec36787d7227a445c4268ad30a3a14846a0800f0c724644208842b10ce351a1a9c42b04b10c96326840c854f002c0aa8d53064a21fc13983c70786351c6a68d4106a6152c89e884d00fa43844bf8c871ac60a9c6ad4325860a05546a98d210d9e44f4406884d00160c9413983c7000a351c6a682150a96219c11688830822321c03680ff00f23132192c6cf227a2034426800b04e6001c6a3801f042e321c062886e857b151428b415582aa0f2419282e3057a0f7a192c2fd02a9067e16d8519027206820b4c36b0bd9055619282e71976077c0ee81db060a260c3e787d9033e145c28c854502ca16440aa899b19b605a44c6419f99760c1419282e713061f3c3ec88b1189a067c2d080791a9922c61e481df03b622c24cdc3c903be076c1b585ed116311140a88cda833f32ec19282e713061f3c3ec82db0792077c0ed83050a3615140aa8cdb088a05a40cf868d86d61a322fbcc4d011a321a192c2e30792077c0ee81e103b622846b385f7064a0664344898d12561ca60248006864b077c0ee81d903c2076c28d85190e2a05942ba8915131a0c9424e85e50b86041c02945f799760b8c1af85f719b6077c0ed8305032e146c28c85450a3a05543eb911715a517de1e484450bee1ca434485ed0f4a171428c481f8a621462394c1690d47066428d468983be07740f081db131a015449545f787920b0a2b6c161000d13ae1988b56864b077c0ee899b133e1cfc4d042bd801607740f081db032e0664003813d009224aa138c233082e30141fe868907ee28ec275884710a21fec43d912903e6197c10a821306aa0c942b6808b04e222c43944271857a207c3518271052e17da344cc050d120ff23fac32d0fe909f6312800504f92d9e14b821296cb0c4417782e096bf0b84171832f018d2d764c58235235e28c25abc57b23e917762dc85dd00a50a8e118912e844b0a8c120822482230444128843b00e11cae00d872a96ab156428d4b238f822c8a5a8c4f90d722f4a176c2ed168f0c44170420385f6080a5a2c31d0e412d0e1d5855f063a15bc3c982b302dd080e31d8202967f0c6c3278720967700bc10f4b3989460dda59bc30f066a05aa59ac19b070a0b92598c2d702252cbe00082fb05c22cae0b182e296531ebc11887e500892c9e28b80010c72149a067c383059600f2059c0ad09f6033c05940bf8c4602fc2304b238aea0efa590c3d704de477258fc5b90aea176402945278a4e4642578caf10e09149e1f785270a31186e8c883eb0aea186a58dc42d171a19a258cc48107d52c5e833829d20312c4e14a829b20a12c4613580f4961f190c4f94b0b85fa2232574c5211465036606c81a2826b029409a86c4927b106449e4a798c8229e2560c62d15d10ea61e383a880cb008c03242438cfe090a3fcc0090ff103e631680f8945318b456049f1805628a2218c64d0861139632189f08573139415c45ab8c5616aa0c7c01f031d15563218554897319f425c475b8c861d6a505c64d14152c2600480ff003e01b241dc3c72205118e41d859b08c5198e2c18662960f10bc0974b018366066a53dc62d14f520ee231859310752bfe1e2910286e30b341b8828895fb22a42fe4afb8942117257cc2330f412bde26291b695df140c5cc472d8c621cb2575c67f13e509ce1e2827295d31904145843314f105e6263802b02f12a8e2638aa28f17131c3c54ae58eda45e2425d19310960fda501c67f140525ce33f897295c7218c8224adf882e08cc0d34ad383ba077c09248539fc619e47ee46cf83b6077c0a844ef89de108442986ce95a31174567c3c10cde13fc5634acd8822219a564c3c10cde2b1e16a86ea958719e4174472d8c8a1cb2560c72f0dfd2afe33c867d0dd52af633e915295771db434c4aaf8ff62572556c7110e092a9e11687e295430a547a64a998eda1c1a54ac0771cdd2a4e0bb8156951f01dc7324a8d866e45623d0c7a103e11a3e34781f0951708c40ad4a878bc61e1a542c72f0d521c042e1854282f3102c0bc840e94f7188c39787190e9e1c02306c60d0e311a46173869094f31cbc1e0866f05aa2d5253bc72315bd29d63788fc0880b1bc47c34065880a0192539c07f14d301f4783477d88ca1172354c72f0e0905e60bc84c70d521df2302c41d046a17f4302857094ab1bc480b4a538de2402a526ca4d217d293e39782090ba71c142e98700949b01fc8404a498cde0eec21686ea9193121402986178b261172032c61700ca08f44648229040e0b141c187ad0079291e39787188e5b2e2411f82070e5a0812522c7ad0075290603f807d1e3528fe1808208843f19f410f4a3d80fe3f7a51cc603092d12562468494946f18cc8274a3382ee049a518c41d0ae128b60e58b4e90e3107443844d189a212fc0294a298ac213442074a1d846e2d3a50ad0431423) (ReplayFast.packedGroup 6 0x24942fa839b072a0c9c16d85c9123a249c3a38769087e0d02096c12d00dd07be06389c7139a276447d89d6837b06f40f782c9058e01a20f7c1ef000d06fe48d891904be24720dac3b50506003430c412b813a01bc095812d83260b8a095c12b037e0e8a063c8c11a2609a4635409d80de0e140ec809d0662031c08587ea818f01bc04e815d0662031c004838502aa07640f0812d03ae064c0dc81b3011a237401e885b059a0b1c46c825f11b504b6037809d02ba18040d987f0813b031c00481df03c2027407f812c813b01bc1c281d9036a042c3f5815500de06d40858193013a031c004838503be06f400381ef06260aaa0f7c8e304be23920dec8e7000d06d6063800903be0784096c8d3000d031e037838507360e542f881df03c2008400f81d70bd618042ef819303661fc4063810b124a2474494874d0ef20d02063c06f00420e1400f81b303ae18043f881b9032617a42ef849d0bd6008c0aa85f5072a17c40ef81e113fe4664196832f018e2494491891d1252246c3a686ad04be1dec48c88cd015221d4490844d0b19031e012800903be027404f804d040211740da80c713be27844f289e7025a27720dac1df13aa273c4e989cd139604b622683f31b1d031e0ef825f13ea26f44f689f913ee07b4175406f82aa077c0ec81e103b604b448b806f001206e404e80ff02162694063802313fe269c12f89ab0fea012c0ed81df135226944d1820111a1031e0ef812d03b601bc00488e1000d01be0f081db03be04b448b88e1018e07ac00681bd134a0dbc2ea868300de077c0ed812d018e00340f0891711c206d20dec0c7001a07840ed81df025a245c47081b504ce031c00681550c3207840ed81df025a245c0ec820106d622dc4d3825f05b626aa063c8fd018d06d60258006818f055409681db03be06d40f789a5037a23040f0891711c207641b980c70fea098a1b9c155025a076c0ef81b503de26940de88c103c2245c47081d91356097c4d388b7065a098e19789a9134607b4037c06f135a0134003406f83b6077c4d181e1122e00d4208894300de26dc00f8b3083df0dbc14141bd83b6077c0f0891700ae268c02c89ad0016003c00081d9006a230454081ef037a0d941b589ab034626a412f81ed134e32c44a18717136e26c4283826313662c7c4da840905d70fcc681426383c2076c0ef8917079a14844d78d0b0b420dca0f7c1df03b6078448b8059135a002c19386c503dd06d60f081db03be04b448b8155075e0b3c16482d305ae26944d389a3136e230412f89ab036a003c0058059064e2a0436289ad03df17144d783cd136506d60f081db03be04b448b88e1006a001c02689ad05b6250c0f689a8825b05540f7800b036606dc095812d036a012447c880c836b07bc095800b036a2ddc0f781db03c2235c0058b24836b07bc09581db03c225140da895711ae06cc0058119164a05542fa839f073607840ed893f04c6250446081ed05d61daa131c5f5073e0e6c143868323ae1daa0dac1ef001607840ed88ff11ae460c0f081db11fe098c4a081ef025a253409581b50366002c2fd85f9006a25242118b77009e2402211c283050e0b4416686830d2e254c49f82c11296196445183cd105e108a131c1e103de04b40ed88ff129a04ac4a288d70366002c0aa803504ce098c0cb800712a209cc00f8051009e252449f8201114214640f688c10c0e342c6818c7f12860c8c28688cb1a2d098e0f081db02aa098c4a3494387420e7c32c82c112ee08ea47fc1ef025a04ac0db81b3101a0124005815511f323fc00383c707860dca45bc383116d2036024899e86e7140424c41ef91f22bb41b9806100aa012447c81ef128625544a7880d0402081c31b8bd692ab076c2e28954929f07bc1b9806300aa012447c887703b6253c4aac5ed06de2dc24a7c1650b8e16fc0de8515129e0b3c141494f83b6298452d8a5d14c62d5c52f494383de0dcc47c833102aa07640ed836b037e1b140c6831505b60c6401e87a7059e0b2416b8a6714ba2964532869f11f71a145b641ef86e6018c030805511f20cc40aa826712860dac0b481bf0d8a17140c681ef11f618ec10248fb83b2076c540831505b600f416488fa92870d7c1b9804911f205542f686c50b8a23fa47dca6b14da0f34537437391f2059419881e103b60dcc4a188fb11fb0d941b582e291f70e0c0ed81e1129e07642f686c50f4a033c01e85c50b92252c4a88953058a253428a89570d0a2dba1b9c37311f205940aa81e103b623f447d894900ba240247dc5ed0b8a1b1420881ef11f523f61b783651282097c4a348fb83b607844a785ed0f4a17144a6851516d50dce47c833100420ca40c686090afe06fc1b985ec91f3059419881e103b623e4012802100a2013c0248329031a252449f894f12aa15fc32dc65b0a2e2cac31686410cdd23e60048901066229fc47c81b902aa07640ed810b018e00f41c185d111fa097c47d48f9801207840ed894111f21ca253fc00902ca0cc40f081db015202744a588d7129e11140c685830afe25241f48517129a0f346708d790a9635bc0128324933f076c005812b16e224041b782cf013a01842ea82830c6e081a1b9c3730e05240e1e38006920307840ed899e91ff099c0ed805500c2018c10083e9150223fc48183cd1202001a481c903000d23fe47f800694d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ee01b80fa81ef00dc07b40ed806e03b2065c0370195014e01b8052807b00dc01e442188ee117a1f1c4c706ed0a3618e82e48143028414643cd863a1e4a1d1c33103210e7e1e1863922e9036e31e80da873b156c5d7439b8c6a21e20f2c00f0369078e3218b1c806f078c0f2803703390dce15e815286df18cc5724357879245121a0c41101450cd61e28b0e8653104450542eb85ce15ba164c23123620852160c7b714010ae68928216856318fc8a642a788fe1622131c3e30a31097e3228b1c84b710a45594245845a08ee20881a6847303e412d42198c8e1c6c35a866882bf0a3c0af41ef878a45520ecc67517f506fe25983fa837b193431441b5878e43ca0b2c2cd04b5058e3a9870082ab18bc337412d80c60632078c5b70afe05ba068c64f06360272067c2fb1535031e25986b2813b08a4163822a80df1c9c40f877480cf0cd417040638af615fc28b405d8aee434a02cc2d3022d015e2ba85c300a5015622685a9106e21d42c6404f83c207740aa806f00ae013c00f805902ba015446a80f102aa01bc02b804f00b2057402a801f03ba07844968063001601740b283a3065224cc49b857f0862196c49d406380b2015c0ae804f03c201bc0ee815500aa23548794055803e077402a806301fe034c00383c5079223ac476806707e623bc2f2857b0acd019e03b8c5880c3208c432405980de013c00f868901a1013e02b806f02aa17ec1d081dd03c2076c01a809d009e24ac1ab80611662285c511865900b2287c2f78717059e286c50c80671026227455586d7053609b461c406787420e7c11c823b052a09a461c40598cb207840ed81dd125617ec2fc8059144a0e1c03382b91556286c35282c90561019e451882f08420fcc38a8a2080b319642fd83a1072a17c4353866100ce2262027c05700de07740f0838502ba075c30083a3001606d402b815d070a075c30083a3001612742f480590c0617ac04e806f02aa07740f0804f009201845988113025a0b2436180cf018e23b400340c787e6031a067c8ef000d031e0ee8c911b42031c3538a34809f1044027805702ba0e140eb86010746002c24e85e900b2027403781550bf617e41d0839f03ba078401a8937126a0fcc62c8c911b32108442c839d019e24b403680c70476008c49882690a9a24ba067cc9100de05540ee81e1043209140678930809f015c0ae838503ae18041d1800b00de07740f08163009e018446a800682c7015c0ae838503ae18041d1800b00de07740f08163036b06d446a9183126506d6024806311d6001a0b1c49d00ae05741c281d70bd20164301809d00de05540ee81e102c624b45178a2b02260fcc1648c91018e289a0b1c41100ae05741c281d70c020e8c005849d0bd201642ef809d00de07740ec81e10cb204b45988937126a01b41f98023034234ac17e81630466340a096c93911e61ca2095c2c90d85027602b809d02560e140ae85e903ad04ae0ee806f03b6015c0f0892b00920024068c1dd03b623a4003409d813a07740ed806f00ae07840688049025628840b281db03ba23a48f2412b870a057424e81d711de18048f283a281a324ac24e8936813b002402b806f02aa07740f081db0a8a016404e802300a2013c024892b126624d4055838507e6153464880c7126102762a2805900ae01bc0ee81db013a0d5c50f83f3192201ec0aa40c7851e0a5414d8d2b1b42192c60e409d8a8a016402b833100de07740ec81e1070a05740eb85eb0c02177c1d1888f23ca23dc46a88f111da018c08588eb007a04ec1f983671b4a1cfc47a4059804a1934207405783be01bc0ee81db131a02741c2805902aa12744cc80570bd6075c30185e9018e078448a810b132e237c068899310fe0aaa068c05703be07740f0891511be001c43f8025009a26541f98c91019f0a5469540c783ba077c4cb89a103c2245459881130e4a267416982c913221a9c3618c6f04d209b468b8dcd0c6e081202cc15500de02740ee81df03b6263424e899900ae237c161405783ba077c0f089150bf617e41d0839f006a0034004805700b22cc44c78995133a196406789911182031c4a182c104d2229461c8c65073a18ac11c866d04160a5431f82af1325033e598899d0cb20b3c14385ef0d06265c16083f3114620bc210409d83ba077c037809d1322078448a81db131a03444c9826102a902760ee81df03c201bc48a80ff013a0eb40da409d80de07740ef81db131a078448a8105070a076401e836306d20b8a037c12b013a01bc1c281550bf2077c0ec8035025a0cb41b5803d032a0b6c06782d3059e22dc08282d7093a06fc0de8021009a075c2f585ff0bd205a409c82f903de2304131825f13ea26f44fb89f913f6196435583f309dd098e2fc81df137227744f089e513d227ac32c83f30d4e13ba0f7c5f507360e542f881df13aa27244e989d113b614343a6858a837f01bc1c2812d06d60764196803d019e0b5c08288b7059e04ac04e815503be003400583270d8a17fc2e481d70d3e0c640f740cf84c604ac037809d06d606540ef81e1124a055416d838503b20cb401e839b072a17c40df803b058e033c48c80690046008400f82af03ae17ac2ff85e9237605a433a82f9018d06fe48e81bf12360a9c010801f03ae17ac2f4892912461d34356877b105a0d02131c12b00de0dac0ca81df03c2) (ReplayFast.packedGroup 6 0x3484119889703e5034602f856519b5026e1e2805f0fe6336a02fc05f19ee077c0ed80d1197620b43e787d9027a026c15b8d46813700341e2809a827b034465d882d0fa221043e787b10a42017c67b81df03c230542fd85fd007e01046a38d5b045a104431886430fc5034602f8cf7028e005c0688c150bf6351c1e2911d0056321c03a8c4d03660be42d8813d066222e2068c05f053e33da02fc1df03b6017c60a804f01a2351c2a581530fae445c41683a11975034602f8c1501a21f5c88b882d0969034602f8c15004a077c0ed81530a8a1934206841101a2210436740d18c9a017c60a85450eb6356c01287d1105220244168cbb072a03446a6896915ee2a8c6b1829d190d20b62908ad290530094326840d082220f4367c3d50a4212d61398cba80bf077c0f081db096a1ff42fd8d4700be3484118803f03e61ed4173913d170205422fdc1df03c2076c2a5841902a601042f8c7af0fad017e0ef81e103b600c4328805f02a61f5c3d7803f008208b411b84110452356c309862d0e2219ba02fc3cb03be07842a286130822017c02083050f6a44f436744b583be07840ed87b10fb200fc02081530462104420c85451a42184c6a343a185fa0b821cac00b03ba078403e8079190e313400f80ff036602ac46a8a89015903460688d20853f013c45c4061990e1d7423286a5089617ec1d083950be2077c0f088291a8220ac6ad8235083600fc3db87af101e211c10983f7053e018425a482b8cfa18fc31783c70c5120a60ef81e1083201043d8883d0b991efe20c80408847013c60a830503be078425187bf1ac620a440791330f6e01f403a803f1a9a313411884c519ee351c21188cf1a8120a618284a30f7e358c0278c1500fa01d46a68c4d098a351c10a823119ee108c6a0841910511efe0f081db053a44543df80c8839319ec0e486c7059627fa414c1df03c2010414888ce90470be42b7413f827e19822abc37b070a066a22dc4b31095064618d845a82d721240b5855703212086308882090270b141428c21050504ee0e78813007a04ec5b04813854a040420940d196ca008c54d864f06360344172844d04551aee00085db8c9a156c28d840f8a2e103c10885db0b7209ec02941f98c9a103c39085e707021aec0fc480d8c8629223ffc5e10b111c06317800f0eb62ccc2b4828b0aea17042f085ef00a5170e39786a90b861c022b1c37b0412081c197843e8987190452344098ac6130c20447ed882215c2394c12d0afe1fc403346c58c8e1ca229ac5190a2e163c2a7805288fb1684240847708fa14d42958053067617940d8433b834606741b286c4828718e438283c3003209640a182e10676001c2b6805087db11c42e640d581aa1fb2153c3ed1842176c2438015054e18d427685470afa2ae402947f58ca213c2384c77f0cf6072438486e117391fae14880448617067418581a08f5b107411b81f30397072c32f47938a8a1e3641583d48ef710641188a088baf12ac2eb477988e209bc3e2476b846607ca039d133100a0fdc03983d281670004059457b8b4215ec28d4769820602b209fc829027d15ee30f85a10af51d3620e823710d21e6a059c1b301651d1e28d857b8af6146201dc2e3010600ea39fc15d03ad1cb616a832f00791ca63bf867b0d7d0136282804d02291c9629785188c3719d43b8861a8e2f15dc0294687800a2a9201bc03722b9199616a86650d0d04ae16b812a8b0b1ce40294117812e16140c886090c2217b41d781168b0b0ed41d681170c1617b21c9c61f0dfd0e3e19d858522b10c2e1bf81d680a301448ad414f87260e3c185414b8b8213f402940a18a0202820a4c7170292270c0a789ba829305240a58ab48e2f295c4d1814d14a11b4638b86d120e209bc75247179ffa3a1c1368fda8daf41bc83886cb20e51b4613582691d751b0e7878b13203d1ace14e82971e450276115809d0f5a0b94226c36106fa00f213ec645005a0c64316844d04fa18a2356c26f08d6162e365868e8447006c0188651044e13c43958b7d0706162a076c3770c6a088c07682a68d4f14ac02946a3846e28b457046998002117c34bc0ed08c1108e33e848108451536299854c8d13073c0b5466d9c16244c70446679bf61bc46fe46618a6e145a25ec4bd00a5196e24983ee8cb3284c0fa4637858a0ab230dc6d90d31172e1348e9e80ab172c27180548747006429a852682e7194423682110bb6014a0b6c16d02e615fc1d14619804e073c0b645f99686157c351828c8beb01fc03b8e988bbf177c2f2851a86bb085c89f815880bf19341e28613006213c4003805f0ffe0d74333871e8bdf13d42eec43507d51756299852682f718bc1f5848b02f5172620c886c8a4f149c28b45b7a24e084a2d4c4f70a06072201bc0371335163601b8b2e84fb00dc13e4527806e149a2c5c0371489162601b861a80af00dc02b457b806e2c8a1dfc037077d153601b8b26817f00dc05f450d806e1772283c037163d03c601b80f089df00dc59d44e9806e2c1a231c03708c5125601b849489a300dc396449d806e232222ac03708a9121601b84d0848700dc121446f806e121210fc037043d0a0601b828084bb00dc12e4275806e09d213bc03704ed113601b878c887f00dc2374431806e13a2211c0370da100ee01b803a82f700dc0bd413b806e04ea097c037025d)) (q (ReplayFast.packedGroup 6 0xc2a027c04f008e354c0ef81dd03b632ec17082e505ce048c3e790e907f6151428b851b032e0664078872913190266023878d1aa5016e20c805a8033006462680b7068d006600c80b7190d006604c8019008e354c050807d0c3e3534240885e816f006400780470caa354a050c00f008e354c88c8d4d00fa19546434099808e14cc6a940198c72006460a4095a36a22ac1b285ec8033011c6a985330031017e2cc8b548033011c6a980190756336a02dc1df03c20fe414880408033077c0ed801908221f7402382bd1aa500660238d5303be076c05b919107ce33dc00c801508ca32ec626837303be07740f087db0fae1eec3d79117012a00fc0f68982808f077c02d8cdb008e076c0648d4702a644f442687d7222e1ebc3ed87bb00be35040ee81e110ce104404c8019001e006c00a8cbb182a33dc626898309f600fc0f68639104a025204cc1df00b6336c02381db0192351c0a9913d109a219c208805f1a8209640ef805b19b6011c0ed81530fae445c02f8d4103ba049428e887680b7017c6a083c30266016c690805f1a82077c0f08c150132006400d8cbb19ee08c401f87b50f6e1f444078983013f226c10a409980be35041e190f700be3504643807d00ea353462684811406220a030c0b308bd016e02f8d4100b632ec00c83c323e5016e02d8cf70642457202dc02d0642193c114822d0131011e0648d470a96336c023802d0c9e016c11680611976027c04c8cf6813f011c0648d470a96336c327802d00b60c842a2823d022d01860648d470a96336c023802d056d011e02f8d41008e09640ef80c91a8e348404f8c1500c233dc11881e1007e1ed43e8854b19b60bac4c1406180c2027e0648d470a9604bc66d4061808e017c6a080b70c1e170400d863d0192351c2a58cdb0a8a077c0f08c1500c2028406d889305ce0acc0b780d3027232ec0b481511632122c04f81d107e6212426c892281a7077c0ee81e1122a265428082d307e6045406989968143305402f8d41016e183c2e0801b0c7a03246a3854b19b615140ef81dd03c2076c0508149122a24ac499841b07e6356c49a85ef0bd215fc0294149815221241a38c4c80c303246a3854b12fd011e6908411008e0c1402780611829011e0648d470a96336c02f8d410786011c099c00f058504be02f8d41001e00841e180068133077c0ee82eb03e6026409140618192351c2a58cdb00be35040f082c919ee0184116872b05ce05444118cba80c3077c0f084ef0429011e60a84110192351c690805f1a82077c0f08171008e04bc3d887af086e15f44238d5b07ee05246a681330192351c0ef81e1008e1ebc42383f70f6e203c109888900be3504453847f1abe2d3c06280611ac508360138aca82e330541188cf7045a03246a3805f1a821cac17381511976152c4118cda82a3077c0f0898300821ec43e7412f982a10440ef81e1008e1ec40978133826633da0a4c0c91a8e152c66d8545095a212464341338ffa03246a3854b19b60bac0f9412f8192351c20881df182a078402387af108e0fdc25187b7101e084c147854b19b6017c6a0863d0266009c64384ad08ea35346b18647017219f43638783025e1a62099c0c91a8e10440ef8c1503c2011c3d7884707ee128c3db880f04260a3c09986410c8e111c6b185050966038c64341338a8a03246a3854b19b6045e411817106b21c7a064c05f1a82077c0ed811719b604cc20884290856109c6ad8c1504461ecc3da87b70a9244f4444815302a21514182864d0192348411a80d592c21c7a064c1df03c2076c23687f50b5e128c14780d50192321c06e8a8d122d04ce08b8cdb03be07840ed8325182a04cc32880310c260f6c2a284a302a61f6c3eb85490f5e00fc1168229044e13ac14780d50192245c06e8c868267348408b8cdb064a305402f8d4103be07840ed864d026602dc67b8231007e1ed489e815302a21514182840d000200ac12d87210e3e095c2f5838f029104ce3268325182a045c66d851d09f6151420684070056128c6438423041a04cc65d44bd899e12f2099c1df03ba076c39082e10bd604cc458420d83be07740f081db024a1f3c3d887bd0fb200fc064820d02a113ee28e805f1a82077c0ed81530fae445c2a084b595a632ea192c05f1a820c9412cc25919750c9602f8d41004a045c66d81df03ba076c31c8b4b0a3a04943e787d902a61514192422383be07842088429008e356c1168235046e088c6904117805e017c6a081170aca2cb40b88d5b060a013c60a84b5082213ec18c8d208447088c67b44fb83be078411a898b09df46bc02344b5965a356c0ef81e10c26348411a88c31315045e017805f1a822b2c6268117039e0d1e03a8c868653006c01b4117805e017c6a08acb189a0f0c0ee81db065201d403c8007190e353400784c7023a13bc1f18b41022e0d1c6b18d5f1ab61b2c5114329805e0ade02f8d4101370f0c538405f80be336c0ef81e10136305415b8cbb105a1f3c3d883290f7e351a194cc1503be0784194804081ab13ec06a42b780be04f466d429f845a25ba04dc05f19b6026c09ec2fd0add026e04d8d47009e017c66d8cbb0a4220b43e8880110820f542b78411082e45741738d5b19ee07cc068c6410c5a2a9a04dc04f00be336c04d8cf701a22aa43ad8cbb1ab6148441687d1100221041ea84110c26) (q (ReplayFast.packedGroup 6 0xdcc4b38825043e00941b988011be201ec7154801900219f432484c508be119420e868b107a202443e8829104a19f42628455043e283c5c1482993121b0432e46fb91521a2a241c5970df511e6241847900a520064008825898a19f422f84c50c92156c20384fd0172165c0a585349003131405c8801098a192433e85bb0b362094218c13908621b3c029482586e6208e4b58f289003131433e845e8c8b131432246ed8462096232ec2350cb9136611881f287270e4c72f84d91de9191633e83c708be0ee437686448fff000410f47f5885e014a0abc57102ee10445c381568d23178c3488a288fe70bf417147ef891600540574205801a0812073c4cd01cd1fae3788eb48acf159c3c64173806205ca3f1c83d108a202488d8233060f0c1c04847dd8d3e1f6e5488b028faf08dc20d83e5160503562a280d48fa30c143d046b5a1de119c525450d8a2e146c32083c90c5a0ba426184730e5e14b435a850d087619a20a1c2fd028504d61a788a11406169409a81a08f9f0a341a7868d8de23b3217ac2f506bd067e28c82e505c606840cf868c8f8315ec30947bf8012240a3ded12922360c223ddc02d06321eea381c63304470bf41ef86610a6e0b8417182230e221c0a3ddc61d0f6b027417047b3878a4692226c333089919d6024833122b1159e197833305c10d762bb8566843b19d4315821c818b121c3ae40c38662019a059c0b323c90306060835d018a0f3a060c0c110a2030c1fd40c1a252030410b420f841e118424180528f271f042be878f8996014a3c6c25100791456296854f0a291dce37890128ec308d45b3475589021d723a0c7fd0f6215c239fc8030fa628ca213c42713dd0fa624883e887b30f643a0840a8e4f1204501472180fa425a38ec32509a61b4a384d02d0de240d2267c709099e3c22384cb17052a0a6c819413f827e051237dc58f00a511ce39784c30e3e0e1c23946ed8c920f1422946cf8aa6101a363c64d00622a6c18d809c849b0c04126824900791aa673382691df909ee0ab913f042d05ce2dc827b02e513c611f84f081bb037417145038e5e18b432083bb0cde140c22044ed89da1ffc20544ed89da2d2234fc23703e5086630f82188d3314ec57846658c5a2a12322c6470e11186e3168a788a8318ac30d41438a82050a0b9c03102e518f61a48b348c2b18ec4be42bb80220aea1c2c3850e7d170e31685c2881300bc2044613878e2af202ec4f700b9183e00a8b18844b19141124065801a01922f1c62d0d510c96269832484470d9c111414b8afa052a1ccc64d13e1011e0238d52803300646a3414f829e0e621b6c72f0c5a1bfc1b686a889271c7c2f1871a86030c043b980f884ff15f42ad842d0986143428d40db892609fc06d86148a8f0a1c1668b7a81b7036c00d863d0a8e183c37d869f0d4219d433245fb883608d43f58b028bef46c410945ef87d6190406483c10e5e180c56381548a0f078428345e58e421c6c42a81e10bca177e2bc80528bab39dc03b8f728b0b01fc77a45638de23cc22a4c26b1ca513ee03e8fdc87270e4c26c826b1cd513be03f8f2089b309a41378f1e89a317842f186bc86571e3c19544cf9e5e0a5c78a428381c2135414144b58aa6014a24cc07f1c590e9e03d8ee2871b15f438242838982014a0fbc07f1cbd066e3048611093102a61b480cb03ee0e9c1c0838d050602a40cd446d8b0a1bb20b8c6330eda1bfc33b817123861c2c16d875e88af01fc773443784b238e41198e188237193408d442395360c6c327809c88430b840a8c51b0a2e1bdc0a841f9805e0f1418e828d0c9a07e43144313863e0c4c01e43f3801619521edc2f105ee00f21cbc00915fd0e562d18bb711420d3c37d83970ec1045e17e82e30cc2045c1ef43939cb609b478043798e9e2c721b9c02b043d0d9600f80e3020a041c55f4201807a09d4123820086ab0f1c7ce807f1f350d1e1788b46864b00ac5d04321908a446c41e880906130854183c89b03e50bae20b8b4e85ab0b1c1c18456859300c43288226857b166c0d442bb836602aa15bc4b308ea0a7440588910d61023e11a841b0a96219c0d3884706120c1c3d787fb10f6010c56b81f30cba0aec047835506f10ace3b691e685330f241fa42918c72175212dc6f11fe909667048fef046a3f2211ecfc91fa2105c7e54229846208cc71642238eaa1c9a09ac36b0269072e11b81cb15c107b600d84d083c3180c308856683bb1ea48f687aa83b71d441c9417b802a05ea0b8c633153103c60788be082df08cc4b7416987920c8a0a8c2e50e3e1c7432384de82931cbc30f8623078219bc16a82528283165c30185ff0e8e146c33c85e115f504e625b842082671c7c38d8381150d04be0d98298824b11c41378a4b07ad045e289819702810456297805281e30be406ec56305c1034e27b850501c103268c883c109fe097205bc61d0e3e1bd41704099882e016e3c987aa809f17a406e87ee803300646a0804f182a02642a2805a8133077c0278c1503c200646a0841900821ec441e8098809f013c25180191a82011c6a980c9016e353405c845d1ac6119428c84b30a3a321c1eb81b5108a002c3ea84b4816f011c6a983c9016d03260238d53079216846a680b780f201f42fb404f809e0e546a6800b008e354c1e48963036a321c03a8c4d0b4206cc050c19d0bbe) (ReplayFast.packedGroup 6 0x7d43fe880911da0ee47a248ed852e085a475c0d900ea01ec8358ea7106212f610c8e28823712f408d46b58ab61ad2474c3c905d1239e39784c313021c6a472c67b0d210c1e1198803101e0c1a224c67b08910f9e31a83e691c701ec83e46db8cee1b6a470c50f07a9237e173912c91bb18e419948db80fe3c52418c3c51061236632688be916f0f1445b48d780f63bf246ac0771d15234e03b8eb28ecb1d940f848d185d24202466c07b119301dc73348c39e3601d475448c180f63bda06cc0d902cd029687b80a5236916961308212826b152c04e40d98b4a25cc1e38135069e036400348b99c4e0866450821923851d9613089688bcf446c4b241678b4a25cc33f8167069e22e42f387649173470c1a78ae70345059e2d283c7026a470c1a7800702ce068a45bc643043522c620d865c9153106403946db87b61b6c159480d80ee3f7a3f4cef90fb701ec7ed4185887a06140c747a9845a2d9a3b1c07b2109197e3b1865e89b318ac098409f813e1362127c305049d1e4e17382a28f232b748f6889c8d2f19340bc461d8c86187232bc011120518761e38aea81db003c07644e189c218743c8801509021a5c32b44e18c3a1e4488c865709c21e4a2c5c26f0b15070e00f81c28f0301ec8364767804a1efa010c0210f7d1d3e119841b0fba226c0d347318a8a2da238ec01121ed1c6620c88cf1652211a379c41b143916068c883ef09fa160422346b986361ade317872f01d50c6631c83a2813b1f6c56b402d805a0c6404e421d88ca087235ac5170de60ef2348c3c30c72454a328c3c30c7218a438c87810e9e097437f45af8d9627120edc5150e62076a10cc3050431162600f8aca8ac304cc17244f18e0213b62148154845708cc115448f88322ca2236c28d063a04ca1efc53707550e6e029843b0dc60f021c5c55b08e6107a18fc71d03dd02de2b2831d016e07e2189c01115fd0bc623386910a3a1ad48f0876705ce03e2164c62d079204c429b83df0ea228a213ec3c30735093e173816e84830b9c26c423f8cee05c417883db0dee1b94159824f050245c2115c3210f5108661738970838b00c4327823f09e20714276831f04990786397864f063609f40c8849303c20d7410c8ac881d7193c38d871f09261fa4075822b03c20d742c440398e5e18bc3278031169a00e458d81c50ac20904189825d06d900e60188b41169a178421486510c720b2401c866f05962d4435c84f908da097424783e68627193c189803d071616ba276c2c907761cbc316833505961adc406440d87b60b8a199c00f0c9a10ac012833286f3152c2fd433389da10320aac64107861cbc174814902aa0e94197833309261c6c10c80f906f21e1a180c4b3053a16da126c301049a00f437283ba914f139433248a58bc616d407c47578eae146a451c00d006d1d5e1e4850d05d21d5c261489d88320f520f6c64f0c76019411f85030a9a07b244cc7d714ee1f7244bc54d0845224e28e91f09107003c14845fb82ee17ea0d5d0e910120fe40d5821490ff2b7454884d890f3156c5b4455d8e9628ca207cafd131503be2fe88a9131100be2ae802f081e03ba43bc14905d121d620e84c490cb0f1c561485f853a116a2f9c5450f550f962a2872307ca1eaa0abc215101e1edc3ef815680d717cc03547338a26215a334c733087a19a242cc07f1d85177e2ec85de8e2f176438b485583aa0382420c58300a520be8938214900314b429a47ff883644d44c447f58de23dd23f1c07d20ed1f3603e87c78de241fa3c7c07d096f01ec83b44258636193c016809d813a1f32031c06303150fae31c8539223104e621284b702721f1c1f545358a6a165c28c45b586ce16d230fc6390a662da407d83e687d7187c1f544bb89761e3a14dc7e3053a0a6c80e47e39e1a0a5c78c46c38d4a1b0a3e3c00108be188c20546c38d860a743e3457d8afa15dc28b47258b1e1c92383d11b0d3d05b6013816c8ddb009c55246a78a36145c2cc86a68c8b003c32a44c58d9613122c4c0010b1104562ba811484d319147648269201d191613686cf1d1517c600a890287d3014c2f583e90c5e111a1f4c0150a5e0fa22f5c52f035d179654985f10ae113164c484b5915a197222ac56109690636119868e80cf1fc4033818c86b301ec82f41218a3a04641738121023e1c14383835915da263a218c5eb0bc9084632182110fea10320b9c64f083e156c0b98516817f168405f437388e20f4a10fc21f098a19f422f846508aa10c41b986450ffe19241e3882f204e27cc01b908b1fce1f8c345421f843e00941b988010c8a164a331c6f12115164e3788e3289d31bc479144638de23aba21bc6f11f5d10c61b988010c8a131433e80b908be166c2c98431080d096612c8436880f1bc483443d1901e26221b9c8010c8a131433e83731082195c1e8807b0ac5096612c86ed046e40ba1e8c7ff0c92131433e8463179a198c42780b908be087c012845509d2200423286450ffe131432483730aa6101c20888550a420f4403d86f1006e3d5478987e31e09215633e83d3107a01ec404887d1daa37844148ede90971bc47784431898a192433e843090832004378864506e620de03d8a94905f1bc4400482d85ca0d84170436386c60b8a367c26f04d63aa2274c4c50c9219f42cd846309d21b3a400c801104b19f453e4801904a)))) (q (q (ReplayFast.packedGroup 6 0x86424c802707e222848e1834f0106073c1738305062a22ac8dc896f0b2a16741b5822d064e00f43e790f7020a244c584868701a6135a235c07902f9093e450824f238505f609480d902fa20447d88417060e44cc40288e107f105f604b80d910223efa094c17d02520364060807f0eb600ac05b8acb130d04a60be80970182036437381290056236405b8acb1f563ea473d846b046617020bec17d0a86036403f8fb1016e42420bec17d0e0201fc2908097018203643d380b71f7e08cc03b8e7d072e194470047a781b21d6e4088fb68e03030406c86e700f21c041e280b704321d6a380c0790a42025c0608fa320de3a942b7823304320b9c3d98e268dcf3e9405b906a8ca31074077826102b5171604b80d90aab08647224485902e226c207417d890a05f403f85439f4202dc82e417d890a150c03f8219012e03042aa83c50c9a02dc3ad8fa908d208cc0be85c19f523eac18f858b1f59155609e8fa28a8701fc7ad80b71ed9121610c80d9090a204470082731f6d12167be80b71eb90f3e0ba827a8727071c57783ba826f43dc09b91b4853f01dc7584211845a140a04ad1b50b8a025204bc395012d069603c8ea4814f37641068e00812f025c05381a4839308343d340a780fe03043f3862f0786036445091c3069e0ac410c82e7060a08fc7248e47052e09ac05341a58182025c3f381a5043238aa0d2c219012e03040e4820d04220fc43f381a50796082c6ff88a123860d3c2a5870105ce0c14255896f079e08b4320831703820f6c0d181550e5e0eec373859d06ba19420e4c0c10fce072406087e700f20692108c0c10fce0694108801515fe22e2108c079039308646eb41a581b212f204bcadb012d04a68e1831d1f4503361408b630079025e04b80cd01b20864715807f1c85025e0668097043204a403f8e248253036410c8e34812f033404b8129043201fc6fb88a123860d3c173830512de1904146862d0e5e08b46ff81c90cdd04a606c84bd025214840d2823108322ca40ad81d5900e16920d2c0d90252148425e88a123860b9c182896f045a239c1c98e46825308646fc4097853e01fc14f80cd018222e41e2802b000e00741e2802b000e025c24282190a42470c18288a105ce22dc1a7802b1c5e37fc56c883d108a1f643ea8129034a46e40ea81a1038216540ac85450421121610c8df6853f033406c84bd01b222848e182e7060a0a7c45b821912de37e4723822d0a420e4e13588f3038d025e1a781cf0aaa22ac8dc8595012e1214376429f843238f20eac59d03aa06720e4c411121504ee2e08542819b228417e81c9018201e4066807f23860c1445082e7053e3aa2066c0c1039204ec03c80cd00f201fc8e1830511420b9c751829f853e10f2066c0c1019a470c18288a105ce25bc116843d00fe39c41c98e7a887b007c48a413b91420bf409d4185801622845ad81b3030a03fc2ca859d0c7a02ac0568053019610f209dc1c900f2030403f813a8f6707cc051880308221f4c4ac818e8277470c18288a105ce007c47f87b31d4903368e188a1065a007c0e783150f4e04ec2e880ff019a0b5406f443d89fa2c220e4cadb01b203040e491c3060a2284173801f11f610f448088fd12de3b041168915819a1742480d1c3060a2284173801f1d6223fe2e8829f019b03fc00491c311420cb41a7801f019923f68e1830511420cb4173834f003e25bc11688fd0ba2002407f80cc91fb1e9c73e83938726242a21ed1c3060a228419682e7069e007c73985d1001203fc4b7822d019b2c24463843d0876073c4558687019a46e247dc8a1069e470c06c890100ee036417388fb047e23f247dc0771edd1e9e1a788a1039e1e9c1b591b88393228417e88a1039223ec3d991c311420cb41738eb7001203fc47f4913a38622841968315027523fe182801f063a25bc11688c691f70b9c47d88b711fe240603b907691ff01dc47ed05f20f614842388b2091f701dc83541c9806a3dbc0e488f980ee39ca47bc015052123d603b8ec08fcf0f0c3f348f388221962478c2a50dbe0b62477c2a5007923ae272882185ce19923d9c8b70516134c560475b9bfe023473d45ef8c5a10e400785ee86830b9c1a047019c62112471246c594823cfa2f0c07f1e65137603f8f3e89b314cc5db449f81ea3d221d8c07d20bd0e4e20881c6839337e44188f7c82ff19dc26c40c1818205fc03e88a123860c14173816f00fe3c720bfc0c101b222848e182e7060a05bc7a0807b20f1030606080d904161b140bf863f0cf60d3c8e1828d0efe0ec40e4859d07720cd426188210f6505fe03e839502fe01fc8e1830511420b9c1a78f1b0fe608644b78ed71bd208b414681c71dce104421c890b1e2905fe03e807f0416036415791c31e2e3c8478f83c5043237a4145875b004a1c042f087150ba23c5426e849f07260a1c23384f902fe2c32362d1c3069e228411fc67705d219dc11f876d070e1d7a060c39501b2030445091c31e320b9c18288eb12de08b44778f4304d607d43fe8809042e0a3c18b86c50dbe0f6a477c5ab0dee05c2475c30505ce3c647a28297042e201c3fd88e7162a3d0a473c6770c5604c418b823e896f190447340c191d6036425b80d923860c141a780c100f623ba060c54b018123be1468fa491d703644758f331142470c1e288b71e320b9c1828f4304d6) (ReplayFast.packedGroup 6 0x44cc58188670a8a1a1c7ca44c5839a026c262869882d715bc18e8027039e2cdc17e816a8d3303643b944c581b2295406c84c50ceb1bc480044c58cea131406c83c70d3202340a286f10d6b01dc748469981b208f414b86f11fea385407787610a1e203c89987aa898b19d411e8699052e106c3b084c50ffe203c251913306ee2c0c43385450d0e3e5a34cc1e501b212d2343c31d109119d611e80d90ca301ec2ffc6f11e0912d63788e14847b03640a2c6f11fcd026e0e6823d01363fdc80290090b123bec0a28fdc88d712d44c54145828a3fac1e4846b0bef38342f9c08d08fb01dc744446b852e03bc3b0851d101e145c89985f2828b3f743f38e0d046a106c1e582970ec211ac3ff880f0dde128c3db83a31ec215c42fb81451f29026e0e6823d0b420f2428c851d01363fec7ff8fdb052e1fa423e8fe901de382c04680771d0d176e251845c8137168428d85450a3214743a3809b0a5e176c77f807b1fc1176e32885ff00f6176a328c85d1ded176e77a8fd910a6105c42f452f8b42458a04dc5a10a36151428c851d08fa026c7f7852f0f223842297cfe10792023403b8e8c813711f42d087470cf2146c2a285190a3a14bc42e8e090836026a297c47d0b42146c2a285190a3a0f24046885d1fb201dc742447d8b42146428d85750a5e11f4169423d9ff2400c808823d12da3bf211ed00d0bb63fb420b86511c1e08d47ef876108d6203c11e900e8ca30f1c00f85d1101a3a2a2edc1e51c1e3f7c11a841b052e11ac3ff8b39201d156e0a38e0d0ab63d822dfc481002a2dd22adc063122111e633c84bb08f2117a29cc3a105fa198429b870315590d4e259829d0ffd098e17e8703022e1a648ac423d8cf201ca0e6cfcd1faa03647eb81cd0de23f3a0e6c3c71fa23f2c2d085190a361d1c7e3851d0a8a15d433c8fd30d96232c77981cd000e08f4131852f05a712ec22e423d9f9608f48f88fc8839b007c7028b03108e43f42fe854d1f9106de378908e828b03a4376411380f201fc6eb406b801e10ac01283530a7201ac2808113076a0b4c5cd81cc8017002c0db81448aab16ec2df8834813709647f78ff11fe611ac7ec402f813600ba24cc07f00f23a4a242c5f52039115e03f80791d45107e18285e4873b0c142a285e4871709b41378fc6848f1bec4c54205848e0812058c19501610dae03c8eae82f319e40bc43598056126214ac07500f63a4a017c55510f200ba13fc07b204d05ce2d08746805f1944017411b8cf203f2017c27f071600bc77d8457023605cc7e68feb200a156c2ed8517004a147470682951fb900be13f802f1e4e0e7408d827f02e63c347a0855b0bb6145c012851d090a37ba017c27f07160e540b9811b0c9200bc1ac836b00f641e42ad85db0a2e009428e8e290cea226c40b436b9f3a41142ad86bb0bb6107c28b80250a3a386c40b889f05ce3d9c1718b6506d50e2e2fc827f072a1a1c8048efb1fd605cc7e6829d0ab6176c28b80250a3a3834077838b20091a1e1ca827f0d0e3c9c775855b0bb6145c012851d1bde0e2c3308f41113e3b6a343c27f11c609fc343807b1f491a1e1ca827f06b21a1c1c5855b0a2e14742ed8025053a01ec71480ef20f11a1e13f839502e60d642ad85db004a386c1c585170a3a1984822889f1ecd19d682f8e29081e41e2334c6790c5119462d0841e8c873bec2c4c07b1fb9030678680c11df509fe2aa827e8a0f006c1484165840e0594104436b832e16c214ac29501dd09fe2c4836b04fd115e32486b50a0d09fe2ad807d023619845b485bd0bf2115c2ad85170a3a176c012858900fe3c7476b86051bd1046e2ad8517083e16e42ad81ed04fe14b408d45ff80f63f922e2c537111917061358af8844f0b3411341f780f201f40fb45bd80fa236a2aac6bb006d11ce009803683db190423941c5838a07b2278c5ff0aa9076e29681da807300e4278459d8c8219a2107c679041d138600a84e08acb16e4399450787924532213c64d084d05860b08674856719dc15944778a26141a0fcc56503f104e623b8138889b0b1c226409783d6025a2cac631149d032631780c88b2301f478e458980fe05cc534438b8c860e2a2aac5bd00ae14622a1c591103d0c2e2ff81bb0b220c2a25fc0791d0512f61ed82e0893312fc5a4446b96ce22b45a7436b812e0c5603e8584807f05dc01f423b860a08ea183cea3011a3892127cea920c21624715413780f241da04bc24f072a025a04dc6bb15fd025e04d809701b2293204ac1370129086620b83072266016e402805a83931cc43a740a780fe029a0becec3011a3912094ceab011a38b204dc09b012e030406c8129049e01fc3f385548253026c1e18097018204a412780791d56023410c8e2c8253026c06080d90fce12f204dc09b049e07240be8097018222848e1834f01060b9c182807f0a96051c831887f12de38b4116801f00f204a475541c982fa025c06088a105ce01fc837906300f23aac18983971ee608a471685210e7e07ca0bec147012e030406c90790b8a007c45091c3069e020c173830500ee25bc761822d0253002407f87f3118d026e094809b049e025c060807f1f520834053c0791d55026e09480c101b2026c03b82190fce029a04dc0c101b23e94013809b039104a6094817d08d6093c04b831500fe3ea2193c54516890c5606c80c1012e)) (q (ReplayFast.packedGroup 6 0x15842a2854f060a0842052c185014a022416182431fba116403e8ef488b3090c7ee84ab1fb20f2422c8fe30cee05c4174851d14863f8222cc2431fba12ac7ec83c908ce247c703808d097d029616180a51dea13ec1618185014a3bd425983f10896161c7e384c508b20a74320872f0a1a12dc38a85608b0f2a6c18d864f0ac21bdc2d08518814b061404482c3014a3e4c7ec83c907e2161c7ee84ab03823f1c03c8e83011a381c22c8419119e247c7f082570886211c23282350f5e2b142b880b31ebd161e0c2808905860f241f8844b038213144328459011a14340a0854f0aa11166320872f0ac20c147e380891fb206141e483f11c0e12d420c85450a9e084610881a6814b17e40c24095814a0252161c07f030a022416185870e0211641e485f7079f10641e74459879217cc1f88e0d083207047e6809b052e18042a284588c030f2425a4587858606142c3857b017e16840b985190a3619e428e854500f647c420884171dfe17ae397861b15a1161e161818501120f241f885a102e6146428d86790aea161c04681410e7e154404d45878b42146c2a285190aea14740b9867907e22d548f884190aa219b21fdc3d707f611942ed45518b4202fc2bd85430e5e12ec029845d09fa2b3a21ec419074f146c1d38518879f2ebc5db83a78a8a224a052c3c90b4202948da40958792168404a8518858706140448feb07e201ec77b824303823f2404d829710ca168428c851b16aa15142ba80771d0a116423784110c36117212dcb5508dd029605281bb036211742a884ba830b06147f2807f04b606147f29009078e08fe03d80771e060234747418584b606147ef807f20060f1c37341858586096c04481851fb23e4c2a5823d0de243847f3884723860d3c45090fd0fe63d7c4318ad91fc208fc7f1418580fe1cfc1d38077030a0364378858700123a420c2c07700f6152c1f8809b1f9a3a2477d82970e5e0f3c8e186bb1142061418b841105ee10f439683c0879f00241ad84590ac2104418283cf031d161e37881b501b21d1a1d3c5eb1f290cee03f8fea85870b0c7ef86b505863f7c12d802111a90b0e161881102890b0e03f83f1084a1ccc04d425b84b63f9403f825b2022402406c8a5484b7022412d8fd91fbe381c1618f930b9214847af86f115b63f9a161c25b058601f40b58ef48587096c7ef823d847a3f7212dc07f0112096c7f590031c1a01ec77d816b1f2a172428e852100ee3d845858e8884b7022419d825b11ae23041d382c30b921474290807b00ee3b4c5858e5a84b703641e383f104b63fb4707841903823f3c04d829708b2151425ac64105d21cbc1a384c30ac205241c387870c06180422044598c820ae4182845884b7036412d84b501b217ac2e4851d00ee1a4458585868bd703643788f9884b7036412d45878de23e644868f62867703641f8842506ee026a161c07b1bc907060148422822b10d408a408981123f9419d815980fe402205ec07b1e05022604480bd1fbe220c0ac40bd82b2003c04483c30fce3bd405e8fc705863e4c378854b1fce2b542c3415981120cec0ac87251fbd05660448e0706763f7425585eb1f261bc42a5886f1fce213489e91c3069e0c1454981591ebe070458084be8bd7022419d87311fb902f637883751fcd022603f869906760fc41ca875b013618bc044868100ee3a2400a85eb044202f421a86a70ab2014a3adc8970d3301fc34c474780f63c12399c81106ed1a6619d90030d321cca39fc02308451cce19d8e0d07e21ccc7ca854b00f601dc77d8e89159600a47e6809b052e3e540a18f6102ee09ec18291c30e73190422c4733867601ec03b8efb041a3a22392c7251fb91cc603e80791dea083474147258a9a2b2c25f470180f63bea37dca3d20051ad603f90028d0f1ce456444cb8eee209a19dc3f10a5e132c19d855b8c5e022433c81e089970fc4225809b0c5e14bc1e180d90c8218a433c837707de17bc265847f88fe1ad2265c62f0be2183c88c8033086a097425cc4cb057911fe37888d488b30b94218c72f02650fbe7f386f11fbd0dde320872f08d90cee1f8844b0136050c44b80d9084a193c211831b15360004014856108621bdc1cf863907de446422c833a864f11fc39283768137026c1938ff701b240043e086f11ff10c9e04d84b9200a156c80186871fd6191c378900b0efe0c9c56d8f60864f218c2908f95064e2172343d0030de21bea2adc6870bf23e542ad83c90646088a2add0051fd6105c1e4855b0b123bec0468e8900ee3f722adcfcd200a095c7068443046a156a343cfcd063240143438f608df72394805468791062da42fc8e0d0a8a17ec7ca44b989721a1c377c6f101b23f5a25cc4b90d0d1a463788e908973036433e83c70de2404c3488ff509723c143ae84651fce1bbc7b181c30742385418282468ddf218c7cc807702d6111474844b98de2036403d8fe6890719f425c87471002120a343c6870f824032343c6870f823f3a1bbc61f06ed1a1e33e8173039a3fb433e8173078e3f7c32386870dcf01ec77e808d11a91a1e20b867d1c1e01cc407888900f620a42668efc839b19f4348409b839a026c2628ff7201240143438feb082e3f7414b8a530d77470c40883051f2a152c15c46879fba40143438e0d0d330f0c03b807b1d12023477d468788361d841a9880f1df6) (q (ReplayFast.packedGroup 6 0x19f41e3831b0e7e0b8471582e711a2059e3838964826b087c836402d805a008c327831b013a1cfc1708df105ce0dd42b087230f5a1cbc7a4402d8046027403d80d90c9e0c6c54d873f0ac20b9c71587230f5a1cbc8404023813a04d41ba81670046064432586f1005a3bc20c8c67d0c960f1c378819110c62ac4770419193e63d52011c07b06ea04d401186f11f5e1eec345402382ce0dd409a809d0de2152c33e83c700ea064443181dd08ca117c30080231d5e02cc7ba41918c9627cc845416786ea04d410f874700f60dd409a821f01d504d604e813501b2059c03d864f0636158418d82e105ce1cfc21281910e46378c3d6872f1ddd064639f86f11bea2ac44868ee082cf036409a809d084a10dc39f86f11c662ac44868f74826b0274327842506361cfc2118031026a3ba46f680d90ac22ac43978ed911663cda09ac0d900f6108c01880eb8de241d204ec09d026a3ca40758720826b027409a86f106ea3cc209ac0eb013a0ec2075c09d1046027407581670ac503ae04e80d900f6101a04ec73f01d6190c1f8813503c20c340db8df11e363d2c7a4841b04d6072c04e87230a8a06420dbc6a50f1d04d607581350f1e1b1209ac0eb0786190c1cf81351be206dc7a68f1b07e23d2c0bc86b91e9106de31a867922e904d632180eb073e04d43b184b300f60c6c1f88e2b15621adc7b88293210104d6212807b1f4d03ae39f864307e203ac352842506ea0c340f081b709d201fc7a18def1e823bac135813483c30c340f041b780f606da2adc6f11c9506de1ba87cc81d7190c1f8831b0ab606dc3348581063610941ba884b07e2152c379863501d61c8c3b0c07f1e821f5c6f746f380fe3d047a18f4502f237ba334c6f106ea3c8a0dbc1b706360fc42c0c3750d6d06de03d864f063610941f883751536108c2b081b70dee000431a85808ab70fc437987610ab6193c1cf86690ee61bc47ac47738de23d546fa81791ead1d861cf84e88de701ec1f8855b084a193c1cf8669036f10dc0db84b310de1bc4423908d211638cc43d86f28cd30f0c31a86688eb71bc46fa46438c861b1c79a83750e8f1bc479e47338de23ca20b3c5bd02ce3c9a0f0c62f03c1190e36383750f021bc43214731a12a1bc484945858b0a3bea2c4c07d0b110266422885101310ec603d83b08e5b1bc46ef47258cf205ca38ac62d06d91c067aa86f11e911bee11685708dcf1b741e0436d8e5e1bfc1b6806e8d7715ec34546a58c721a2a351c0751d4d1a663ee8f1c847f18bc11f46918cfa0ba2345c3c70c964602270c62309c11a1e7258419213d19d672a8419214d19b629b813e8cb7153c28146518d3e2054438464380f641d230bc07f151d021e20e87b7100a010c043868a8c033abc32b8f748bef005431a865a8be708b40ad45dd80fa3c5a2d7c4190acb16841d3455180fe12fa295c3c913e5149e0778ffe84bf01fc84b41e183c2097a286d0790fba38a2276c0891fb5139603f88f4899701dc73a439f8cfe0e7a262c0ef20210c36325827c854303bc80b422780fe42b2014c02923ca00440d986250c7a1ed417a830d007a0a841138b6286cf0d841b380f8896f03bc52a43e98de20fa225ac0ff0012231a23ec6f108ab01fc1f4c0771d890f6607f800900d1046e1e3811a874b1e7c54943158aca07b210dc62d0d0d07e6308843b020e1fc4038417988361a8a077c0ef005e1a9404487e90d4a0224077802f1fb6070403f80ef005e1a940448ff7013616840b9851b0a3219e42ba8b550aa103be07784550df503be22a86a5074a0f14077802502f207e403c85d11d0507e635283a508aa03bc03f81799fba190c1e2808d08b103be22a80ef062a190a077c47d07b211543528179074a0f1401580ef016e19340fc8f5f1c0e3f647c985210c0a3f8410d84e51fc62b6442287d507d107e623e86a5074a05e422a83d900fe03be7ee8f611c1a3fac14b852101de470c450830505ce085c40787d3146625e40fc8f9488fb11543528179074a11f41ba807f1f8d11f63638fcc87b30f6422a847d09f63bd223ec07f08aa1c041ecc7e70d4a0e9401584270c9a02dc0bc88d908fa062c27683d9096e095c7af8fc71fc2381c7c984b51fc512de35283a5016e115423e817911b200ac213818b09da19341ec807f04ae3f347b08f951c1a401480384b582ee08d42d7447d8d4a0dd40bc445980fe11f222ac6a501b205e60bc8fdf11ae05e422c8fdf074a115435a8fdf1f9e0a5c1d2802b078a001c37384c700563fb4707801d1842403c43a900d170a10b42178399093911660bc8fdf11ae05e47ef83a500562b2c46a44558056108a0bcc1450ca205e40a243e9904228ca0bcc07f028a0e941f486f102f10f7609c83dd0c2e11520bcc02b20163f5c26382970c9a0e645518179081615dc80a80771d221d9c2f8849d1c2a3fd4216887520250fa636383a581120fa41d28ff687d3036404486751ff10e9603f8fda861f0364161c07f1fed06be31c81af14520db43ba4211874a084211fc0150a4e14ac08a851b0b320fa40bdc48b0bb904562ac811502f508461da830f0979061610b84b70996202a05ec467123d0296174809a811302240528fe5030a090c0ac4089814a3f9405e8185014a3f941e4823f030a02940448fe5038205647ea8ff31c2610641e483f108961314320872f096a) (ReplayFast.packedGroup 6 0x132e37882f380ee39e2101c3c70f110166378801b87d2006c009858d1205006e45180f30b1a0bec00d83e9043e45741718305067a0dec03d80771cce3b2c17984c7052e085c405881b04ca099c10182d5065e038c01e810900b1006e07980f10996228c1f4863b0036184c079858522ba142418e80771cfd142601b915d060a03cc1e580f116ba01dc763886503f9006e07980370036234a1f4c3e90a1203cc0ec45098a1200dc00983e906d71bc41b5450988e60fa4079897a8983105c840440786520fde203906087d311cc03f83e901e613921c4c6f1213d0bb607f801f05520ce2123c41708ce2a7c12382ed10790ce60e980de85db0c14874887d084905962e983390b2a059213bc31705c907663e3907681e711cc079834f0b46067a079c2f303b203cc239802f04ee00bc239819a84ef069483540f38a0e0bcc07981d982e6168433c851b00de04ae8ae82fb0e222f22079c47303b20bcc176863522ba228c17d830501e614241268277040608b410a880f225244cc1c4828901320fdc83c84ab211103ce23981d905f60b8c2a188a322ba0bcc31a82ed007a00bc1e48323093601bc0798bc901f2147429687110e16110c28d85990332014c37084c10a4e0a2409541d98c6a0bb417984730cd219bc8ae82fb060a01ec0ec850904ee080c11682152252026403b88588a1318ec1e4806f0d022f24387862883b30bec171802f1146110c2a1915d05e618d4176803d0792191c0ec849b00de03cc5e4851d0a5a1c44385851b0b32066402986e109821f84095ca3b094604ac28444c1898218da337c2f30c6a0bb401e863104920bec397824d0ba6080a334c473053d024e31f802f0cde15f404942f385e60d7a32fc255048d190e33e8bb08c6f0a9409580e4812718fc049866f0dba110231ac3170c2d081601e82750409185e1a482e48813102412e4611803e037c0e788c68c1b01dc75a460b853e0e22304c07f11f1128675780751e450e2622b905e823b087c01584c7023a038c1c4863684370aa447741fd8e5e19040fe86090c22086c2bb84a103da183422e41fd8cca07f42814601895642120cdc07700fe3ada09dc19b027517fe838886520dd021e11a80868b1301e483f458783da146a2c2c0771bb516064328ecc8513105c144447b855e0b621f7c47b0fed0a7e03f829e86e30fbc8364289883238b2100c2f905c20b8c1bd8621002e06cc17a812f0ada030c10085b081e318ec0784239859a0a241b883ad0471158e1838f1482fb05f47a04555a0be12ac83340f1802e03c223ac52700f601dc73043e588ea1e620d3c4170c8e1dfc0d38305229e0f9438d41a7842a069c403854510f6197a293cf1500ea3a8a27dc37503ed13c614b8aa08917122c3b44475a24211d20afc6472376057c35f444795fe023422344b580fe3b020fbc1f70d463c6224cc305084b191c11a841b01aa2c0a1f7c21f21090f7e00f84b48437184410d423f805e08fa131c3df04c50f6600a8afe876719dc55d43a3893212121bac07b0c2d0c6e0448526861f007c1ec427380121552112c60b09e10776008884e838300bc5c141519f9e02960e08030813b027477a809d014a3bf4018802f1df202241e4807f1df604d633e8150818300bc1e48134814b027477a8031014a036403f80c0814b17fc04ec09d014a25b204ec09d01b216220e5c011110e06cc0978273032f0cc42d841518766026a09fc02f079218d41fa83a30a4d029601787db0112162433e83c9089600bc01880a4826b100404d4133861e4002018c133004600c477e83750bfd04ce018802306ea01ec1f74031912e00c401181331dfa00bc77c80890d761612099c1330062008c03d8fdf005e3f6a099c023011200c403d8fdf0d7613ea018c023084a04cc77b8ee308461cfc0188de51df217242908ab11da504ce1ba809d80f60512011c02315360c6c0a8813306360b941a4822500462a6c2a2813f013a04cc18d82e5069204d439f86bb05ce01fc0cb413f80460274099831b05ca0d2409f813595360b9c39f831b005e072c0a885450269072e18d8224832f37bc3ee8f40827f1aec01785e0826b3c5c34c8de88267008c18d82e50846000454d82e70e7e193c2fc809d005e07741ca81330a9a072c2898197027e1cbc09a85631dd104d6011802f013a1cfc0ee854506360e5454d864f05ca04cc0e585130e5e1bd41cf8723026a1d822b1cf251bda3cdc3288ed8873f3c5c6f488991e390c363dc8870813b01ec04e41e185ce196204ec02306362a6c04e854502a1027604e802303c22a6c17386bb06360b941a4807d0e7e0c6c2868225844a12f20f0c07b013a008c54d864f06361cfc17381e103ba15141ca85610e5e01f428641dd86360b9428d84df167d04d61218586813b01ec011813500fa1aec04e413580fa077409a8023005e078454d864f06361cfc2b082e71c7a1c8c3d6872f215d07860ee8587004507761ca8022826b008c03d81348397146454d831b0dee158209ac02f112e4172011c1cb026a008c36241cb804604d43c741b782160aea0c8c0b71f7904d60c8813500fe19a20c8c13500460dd40b3c6f11e8d04d603e807b00460dd43e3409d8d8e41aa016c6f12165008e04e83c7004600b4325821f0cfa04d479a831b0e7e0b846f882e702ce27cc7a4413580f60274011802d026a))))) (q (q (q (ReplayFast.packedGroup 6 0x2340b540c5878e02d40938081011a1bc404b8d8b1b1242ac7da8e3b052e023c20190a704d6219485440b3812e4294059856f05ce0ddc8508233225a1f2a059c297078e234c0468e3704622d9c40787b70166039485140b3878e21942438c2101660372061c0c5030215bc18e828d004e039c1b0868906fa0a94061803c83030f1c05a8127010202341e380970de21a446c58d891f6a38ec04790a6824f025c09340c58c8e234c3ae8465099a19f41e380c5011a428c71b826b0462100c360868e82a709cc10185a6829f097c04b807f0711049e378860c824703fc09380270d120604091412785520dfc2094123807a0a941a64103805a0ef400683e904160f1c19d40e584d6100a016c3c301ae003401680d904b2048c00a820d0eaa18e41f591190c1e14f425d81a908ee07b4223848b02061fbc0dc819510260392091c1e501b218e430983ab07da01dc09186f11d7d048e0f286390c2603641d583ed016a01dc09186f11d01048e03b8143001a082c2a583f50462101414b8b670b6e203c25884a722661edc3e987df10ce10440aa81230e9e1752091c17704f60c14170803f02a60b9c09381230a3e053a202c6f11da10fd603b872c87db050c006820b00ee39d46ed8eb91cfe3b2c1188b67101e1edc2b889e308220554763402d82860f0c06b863907da1024106808d085600b41fa8221082201fc20290b11f6e3df422c8e3c880b01fc1108411012e050c26584790809132e03f84d488f3025c43388470de21ebc3e48e4a805b025c03f802d00fe025c0a184d50a96156c265874f046211e47c244d5812e29d2265c07f012e156c118837908f21bc4863447980fe025c006820b04d607c437887fd218a11a68748acd02a910ae2158221082201fc31c8143078609347218fbd1f06116614b82310ae246bc109442b844e050c006820b00fe390c7de90c11f0608c41358177167a1ff43d8804513c610440aa90be884b1bc485e4409812e11f427243ed8c720f0c00681430636455c1f6807f14a50fb600686b487571f9c0b5438f801a1162107c4790b1e083a08bc3c9022d0cee22581348507007c0298107050509660a1844b001a082c04d831b0c5e190a06bc3c901ae045e29b82fd0e06045c0e185f9071e1c1206bc34704b214bc1e480d7011a05042fc812d05ff007c2a185a10c6a067c28a83430976014c01e845d020e13f407182d9858e01c206bc2bf001a0f240a0801d000e0d1c006820b02e61c942a185a10c6a0a1c0cf8515068612ec02985ed007a117427e850109fe06740a480d704ae0b6214fc44b001a082c04d8691063509660068259012e0cec131c097001a050c472831a84b30eac12c83c9011a0a7a12cc3ab05fe0f24006820b0bf20d1c12c83e9053e098c1f68b67101e1edc03f90911f6238d47bb88730ae24264203c41110ed0fb603f909c84c7004413143e981123fa21d5c645052200541bd8b690a8a14cc1d5814300fe182403b8dd91cfa3adc2fd8ec286f7458c5b486390a660db4006820b02aa28a421a87710e2d0d2e182873885ff0bfc1bd834b00120a7a1a5c2ff06f60f24191829f002205b41a543bd801a0cea1bdc647001a0054007827d16d214cc31c854506da116403f80771d86376444c8eb682db0eac2af81cf02d90bfe1e4832305fd03365b282f50366033217fc65505fe0f2487b834b8c8e0f24006820b068e088c12c807f1fd6426c8488fb11c6a3ddc13581f10f421ff418290e90f6221f42128571213210440a489f284b30034105825885ff23dc148829e84b308b412c81c70afa140a179c2a50dc2042416c4205802607f431d8275147e081216fc07b1e510afe2a185a104b60af628a82d284ef4464307813923160af412e425b8b42145412d42559086203a035c1390ad22d2c21581e5081201aa126c3f52185032629480c884971e8c4584249838e08b441742398bca389a0ffc72f0c82256c3bf83bd0a061c6c2a2822d03fd02f625580bc840703fc00f84d510a9021e043880e83fb092c17f4165888a3bc2078cea908d241da06ece3721423de484989e31f65016607882fb0c6203e42f185c30c82016406e876f0df21d4c53d808310ae00f4124872a81e70d2c13b400d915e003206ec34b062e0b7a02cc00301b9006e7dc8aff1dd9003645182fb001a0fa4078801b0d06080c02c80f322ba0c142b7864d0bfe389c7b68b5d1f4503ce19482fb001a03c40fe801b00b2003407983e90cf20f1c71581650ca623420b2c0f3210203c40798f7105f615bc7d3825516b9016600680f3080d006e17d863b0416006c00982bf02ca082200dc01b0416016417d858d001a03cc078856f07ee08e43788f7520ea38cc7d78521114e1814845423985f6163407980f11c56420c8368ea9114e11c432f9080803703c4006820b00b20bec00d81fd8de215bc8348f751c6624347d7401b87e2082c02c801b05f600341f480f301e23dc471590831d5241841f6883d0ade1ec47d389e3210207f42ca405985f61cac11c8af280370fa431d8612801b11cc00d80f109960bcc19482fb0b1a006c07980f100b200dc006915d060a01dc453824c85e703c41bd805905e50dee194863b07d203cc07880370c2607f400d832900b200dc006915d060a01dc126ceb51bbe3b34290840e83fb457417d82e306f600341a3824d03f9) (ReplayFast.packedGroup 6 0x53603d8df0808700b402e80c10086025204fc5a51679010e0d183c7011a010c401880f029a08c404f414d801a036433383c70796082c1a3816b029a1bc42908e0310da218420888770ce9053606c814d1ca206b4476834b1c9905361e3875d0d2211941158e4c8087068c06c91330f6e20141118231083222a44678add008a010c44e83d30cf219f425185450b9e05d427385ad0a1e119430c845d046201142b581df0a8a07b41228571029a040c2e08f88848b33941c8422381b2068c1e3808d0cce0d1c0b5818910d6201489980d90446091412686f10a42380c6198c3500ab0f541eb886f0a96105402a8510849b0d1c00680d9078e082c7288e4d052e1cbc17486410ac205241828411030a0ae41e984a30a8a11940f6845c848b0f1c1e5867d0d2201cc72686f10ce9088e40283cb001a082c32984170466095c22183d500e626fc290867d0fca39444038b6683470afc0d141d7862a176a0d1c2190b4205f41d3881d00f610440b9867d0b421c942fc825b0c6a2d5422e81d70c36068c7a98f51067a0a5c13582648283196c2c34095805a030402e809500ee050406c81e083f31a440ca41e180f620dc3788e66828301dc10c80d9078e05f4407807b1cd21a440a08e6c82fb201489985a10a3614642a2851d07f5025606c83c702fa200c4078077012a06b40ca86910282075676886f11d9506b61198764832b1a347634141869623b204ac3cb0282035c10c8135012a0c841a38565045a04b420882ff038e01dc6ee417d900a04d440280d902fa01dc0ca86f1035a148473c41ad878e0f5444e8411082e377c76685810c821cbc17483c10c36071c2b082d506c9065600680d902fa01dc7658297035a19e413480f508063b1c6ed8377032906b61e382e900e6105c76341959d960a5c00680d90c4619e413480f51d8e1cbc2b083050f42061411684a3077607e45e9836482fb20141e3867d0eba1a440398465082e0f5c03b85d50a423b1a09ac5430b42146428a851d09761df41eb40c1801a017422583c7041604d4044405d805a030403f817d00b9030e07281b300220f84056810b018505f604b817d0de201ec1d082fd0fe63d1c182813d1f82152c03b8adf1d8a431407c85e3019a16d20bec09702fa01ec17a83a105fa0604182888d1e7e14fc06690c10eea09ac07c8af9217d05f6272811706e9017603f802d0182017404b86f11f0e14840ca90c700ee3b1403d8f4702fa392c0b5890d1f8105f604b807b1e8e0d1c004808d02fa0d6c13381ad08ca08ac862872f0445065604b83cb04d601dc03d8ec51e8e05f47258687151505f61a3825916120f7c20881e10add017603f80c1005a01740ca809702fa3e0c1a3807b1e7e091485f86410e5e09340ea822384460f7c2d5846c8447000c116825904a2099c130895f0426237c5af41d580f63cfc72182230462123c0ea424d8c66025c191824d011a15847218305091e201c47642459f060f2c3298417046609cc0018005048a059c13380ff04b203d4463828f069909ce319824d011a1f2c721848f100d09161e58653082e08cc115807b02ce11940d68f3e82fb020404b83c90432035c03d854302fa10040d4c6410e5e161c2b085450ab2153c18280530dc60f0412283ba832b017427280970792086406b832300ee150c7618dd90b0e15642a7839a80bb065404b83cb00f606a47c190c11e7e09ac1a382230012007c07f8259118e2c2418e80f30dda21241bb805c84b303fc00f8009045a1e8418282e505c20d24226843f01be064c4af42239c8605ac1188419167a1d047de41a981020f2410c80d70a8605f431680d70792025c174836d0d02147429681a90eae06de2a2855923e2014c20886e68353025c1e482e90d021cbc1a3862d079600341058e470292024c13584110be5065604b807709ca0f2410c80d70a863b0c6ec82e90eae1a042ac854f0307014c21d86e683030bf42e240e581ca0bbc0c1812e82cf0034105825708862412091cf4b0de23d5a073cec90de23b3a06bc23108320c841ea851d0a2e151449e8add060a211c55782e081830034105808901ae01fc06080e681e70c74146816b105a048a066c011036618f406640d781ae01fc073c00d0112082c801809b0de218fc805867b0efe0d1c079872f09861c6c2a2830502be1b7c01e83450819035e016800d013a0f2411180890796082c03f809b1ec20ee431685f906da3e5428e852d00ee3a240468e0d0a0610640bb822d11020f52068c5cd23da2b72016c02d01ae039c03d800d013a025c79887330e4a003404e8f2d04d6025c1e3820b02ce3cac316869106da1cbc3208587099e14c429685610ab2100c18280531bd61e8421d80d082cf003404e826b041603d423a8483099d039e06b802d00f6039a0a7d0b50de242ea093c425216d040e7c786f11f15039e297800d013a025c07386390c263d6414b8837054e3d5c13580f508063d542f78df481cf003404e86f10c72184c27880e71e960a9c43286a9093d039e278800d013a1a0c13580f508063d242f78df081af00b406b807f07623c9a072c2f5036618f401e8281036d037603d85e081af00b406b800d013a025c03f807b02ce3cfa06bc8f706e902ce21c81c6805b035c0168103012e02cc39840c58c8210c2061c28510660d8a059c14f078e030c05980c5024e)) (q (ReplayFast.packedGroup 6 0x6c016802500e60f14046802b23ca0f2c04b802f0de2033410f84c70f860114118809f052e2d9c151880f100e0b9c40287fb167a09ac0818521114e17f4867409f8de23e44868864d0a4209ac502840a808b1f0c263821f012e0f14046802b0de200bc0228e570c9a0e6414b826b1546102c07a8577013e3952066c0970de200ac1e5802f01ce037403f80cd1f0e43244598297218a23ac15140e7812e1bc41e28649064a1044073823100fe3e1c2298521218e09ac0ad40e78de2037603f8e4a80e700b4012804300e60f1404680970f86131c10f802b078a479401780dd0462039c14b8b670546201c17387fb05c207c4182826b0206193405b81571f85039e118802f1f1a433432680b704d6102c7e28b3d08221d0206ec7c3098e087c015802f1c9e3944326839904d60a5c551840b01ea15dc726809f885a1272039c02d004a010c00d8397012e00ac1e291e5005e01fc7218f83046219340c88157060a0b8417282e70692194415184bd217e0a3c08080c509a6038a012c02d0086006c04f802500e6131c1458077043e1bc404b802f1da20654326811b052e2c440734025805a010c00d809f005a010c01284c7051601dc10f802f001a3b2c763864d02360a5c13480f4804b009401640cd816e3f0204fc3cb012e00bc006809f0de201dc0668ddf1076193408d8231003a039c1d0826b0fa1033604b8454813f0f2c017800d004a027c03b8ddb0462193408d83a104d21f4204fc3c5001a00748814025805e139200dc043005a006c0128831013e025c1e286f11c76193405b82311f6a01ec798802b23ca3dec0ab830500fe427c10f90ab05c20a5c3c9409f87b2005404b86f100fe01ec7a380958c7209da012c02d0086006c03b802511ba0252012c077004a025604b87ea804b033404a800d012e082c329823304ae009437888370056050c04b86f10c9a02dc1cc842706b2062c03b8ed11cf23a0414b863904ba05dc15181211381025610f8073812e11f2012c09707e9006e01683c5003600942e8802f11a600bc466802f03ca139200dc02d008601cc017809501ba0b7c01784f1012e005400d809f0462084c40387fb03e209ac08f8481054e2de4865411f805e047c21482210d02078a08fcf4900fa42fa00dc02f0286005404b83f1046625a407a880f04d61edc03d8df11dba048c44382210fda006a06ec02f11990256016804300e600bc1e2802b012a429471b829704620a8c03b82e70c9a02dc7598fb323ca3de45c08156819b025c017800d00ee00e40ca4095805a0f1404a864d005e00ac03b84b51076131c55183dd081501ce039821f018300bc03d84dc813f00bc0a6407380e6087c01783d904bd025600a910280e700bc10f84e4808700b4006809d00560f1402180d9043e01cc04a91e5096d025600680d9005e11fa039c00d013a087c01784c506262352021c02d0086003404e838f062603bc0ac405d801a3fd40a182a0808700b4021800d0de2017403f900a80bb19241e28453013a134c19281ef07721b4a021c02d001a00bc35a402d808600b402e8073012a025c04f807701821bc475f807b004205ac79e40c1813e01dc04a8eb900f600840b58f34813f02541e38097013e1bc403b8fbb1d7e01ec79e808d1c8208c406e826b04c2049c1098865019a203c0a780c11f01037611880970f4207c4182880307420b843e98f8105ce2ba204fc095078e3ee403b8eb900f63cd40468e3f0462027c1358261216e084c43280cd101e42d47bf80c18f6e28c204fc231078e025c3d081f1060a1ff41d087b110123dfc4388b67029e1a4485c4095812e089c378807f216501ce0068ff9001a1bc4099405d805a010c02e8073012a027c03d84830a861c9412d85a11e763ce40d8845d052e09ac07d80f50c363cda04fc07301ba025615f8117079202342fc83c9068e01fc7be8e3d1f6e08c404a87b10f6e1ff4407809e812b38f4118800d041621c42b88407215d01ce039807700f6398a039c19b001a01dc09a87250b421f0441f86d1033e3af440d833d052e099202ec3c90086003404e8117053e0b0a028c1b300220f241f9871d0cd9010e060805d005a014402140558eb637c2028c539001a03641e3807b07420bf402a80730cae00440d9812f111a0cc42b680510a7616c40f380c3038e1194115870080e701ec06c88c90de22a5202ac3a1060a0bf41e381c300aa00440d9812f0e3a065a02ac0d9078e0154407807711da02440fc81d480ab036402a88052266003411888a915ba22743d086790a1e09a202ac0770e5a376a022ce510de23962021c02d0182017404a81a3008603641e380451006203c03d80550de23b840398ef102ca15bc1208df480e703641e3886312163d542088691038e1ea47ac405581b20f1c02a8691035a3d2202ac4f1042e25a418287391e91011606c91330f6e201402a8231083222a456e8045113a19e433e850f09e2100c151826b023e040a02ac86b100a44cc06c83c700e61bc40ba807b1dc2329c65581650a4201520bac6f100f637d2039c14d0f7e008406c820b068e05d427882af00e601ec7a78f491e9a1cbc32088650ac23d2c182826b11da1e84403880b045a08bc3fd881b0726071c0fa826515ea01441a8833f0656271a039c41700f603d4039826b0cf23d2a0bac3c70cfa1a44039807b0ce5) (q (ReplayFast.packedGroup 6 0x25c04e40bb8176406a068c3c9080103361e48130819302947e3406b906e128202ec06b00ee0174847406b81a2006c757405d8796017406e80c90c72034403580cd0416003412b813900ee039c1f184a081cf1ba484682870d9609bc54b40dd8192034476680772115034600a8094819b08cc1188e548193003401c40b98992166c05c40c18de2409a05dc00d1fb6025c83a40b1873200ac3268aa3098e154c205849d08de1414069845d023a02c2051c07b14e6407204fca731e19024e03d807d2039013629b862d05920db2025c10d0216013402580530dd619c2047c4610e8a117a031c547015d01161738778808701e4750400f8002010c04b801b001e03ac0478045078e19f4348809f0126018a047c1cd008b025c3e3400f8002010c00d800f008a41ac241906c808b011404783c70cfa120c83088d1012708cc3de8964811f011404b907720be0f2410c9079080218b41b680d70a6214b471480930ead01160e688f720ed003e000801b001e41ac3e0906c801f0004021801b001e011404783c70c2619f43e088d11d522834238822a811f025c006907720fe3a9c1e485f9043241e4200849b050e41ec238826f017638a4316836d0eae147423b81250e862c12022d05f0f824182007c1cd012e006c83b888306f62da471490790a8a1d3a000c043003601140078001011e1b6404f809707760f04116841106420f5428e85210de2178c17e8f74811f014404f809700fa03ac04b808f0de200241a3908d1e460bc407f80f304ce257c15d81b901460f7a047c6f1012e38cc047908c813f142c02ac09707ed000600780450086006c02a8001013e18ac36c82990b3a41841dd83c1148208b4208843b06420f4c10184650a82014a04fc0010012025c04f908320c20d1c17882671482257c00f80ff036606e407988c701470bb43c6409f8c5a0db43ab85310a5a024e2ac81828003003410580010c561b6414c906d20c238ac1188419068e0eec190825307a609e410e4001800241b484190611c56023e118841906422a7a000c647001a025c105872f0c5a0d1c295836d0126052428e8ab70a5a08b4129841108820ebc166810f09ee01bc05780f900020b9c01280a30b79015600d8043001e011402a862b053225ea02ac055012e01e422b8ea91d4a18b41b687570a86147429681b680ab015403c84571d52035c752400f808a010c00d800f011e191c13e80510c5e00540bd8143012e0034105807d0de241d47198f751e4608c41068faf0e5e05540d7825d0a96104420f849280ab01e46eb400f801e006c022804300aa1f9c1818b33092218bc00a817b1482045435340558c5e00540bd864704fa050c04b800d041608fc7b88e2b148208c41068fa70e5e05540d7825d08221e0c249839d0985003e00d80450086191c13e844b00aa003c18184390191015604b807906f63aa2022c0430036011402a809f00a2025c0758097001a1bc484590690466105c115832108ca0f5406185211ee9027e02a808f8786023c04b808d00fa13a2047c44b0fce07da039c2330cc5015602880810032025c03186f100fa41d4791816b00a9018e04b866280ab025c6b58e33011e3eba028c09706d5011600d844b0086025c022805100aa018c836908120c201f478d815300fa3c6c119808d068e08ac227845104e209644834063879202342ee8591043216f202ac01b0086011402883c31106023452040518c8e08a402a805120da420471590610836091c0b384532105014622182290416003412b85f900a241bc82e8e271f4610741a38181031224447b640518452082c006825700e601f402880d720c5014610c841b1e2a3e84028806312223daa039ce2d0432389202ac05511ee41b202ac01502860f0c47b90811c563dc452090f71f4e21cc3db87af101e222442384990121011600d8043008a0154441897a808b006c021804500ab06944bd80a70432115a022c01b0086069400d8079014e044c0e48ea88087006c006820b0086026c7ee83c70089010e021801b00e6003404e80550c8e3f6c060801f00121e743f38fd921ea027c3bf872f09861c6c2a283050356057c56d883d0db23d7c56c8fe2818300347ed80550c8e381c04f877f08923f6420c872f03fe130c38d8f930a8a0c1427585c9074a14740ee8f5e813f00340a240738036010c02a800d1fc23f6c0398e07046a1bc47f3809f034e3f6204fc00d013a050c1068f5f06f23e4a039c01b001a3f8404e8647003e00243ce8145229a2b2c7ec81a7045a2c2418787970b521e544204055801a1542021c00d0036082c021809b008600347ef800d079201163298fdd12fa190a021c00d008a010c7ef83c9080217e43298035001a3f6c7c98fe300aa3f6420c8a9f08ce20f4068897d0f621514330872f1ebe1bec0494055806a0152021c043008a00347ef800d0792191c7f08fdb11ee3f6412384531fc50156131837a808b010c0068fdf013a0f240468e068087003425f4025854a2dca00dc043005a006c012807b008a087c3788097005e3d6432682970236048c135807701ea39bc7aa87670e5e01542b082310fa1011603d86f1012e01fc7a340258036010c0168025008a1d9c03d802f043e13c46f882310426201c32687fb02361b5459e4045803603040164025805a006c021802f012e01dc0f0401b8086) (ReplayFast.packedGroup 6 0x14bc0324031805a13641488015008500b60178263041600bc016801b017500b6441802f06f600b400685330a2e1514719908b0e9e3f9a014c1f3045208cc11885488017060417e802903660044097800b0cf2121c32b80ad00920182014c03101f606cc00880d90cae00a400d83a105fa04340808305039602e405584ed04ce01a2014c1b3005206742cd810d8cae06cc00882fd111a040429d846f015900a617e8657036600443f98101033200a40554101911a04bc170857f02c101a60758af921161bc48404029911e0d0c07d8285076a06cc0ce8011005206d40e782fd0b6100a65ad8029013e01ec03440e582f24132061c44b030200c617e800b836618f417a801105c204bc198803d001602b416783e0801706cc0a1800b033a228444685b90b4e180c097857f05c20cc424b80e5027a4562005c2e1025e0cc4446857f05c603ec0ae9159001600ec1ff80c301ca28e41c2402981f600a401840db8de214e480f40c181fe1874060408d92ea09ac2e54065811a0194815408d811a3f34051c47307450236089810d1f3a02dc051903680cb0e8c06d9047011a410c08e847300ca040206dc08d2086047406d86f10201023604685330bee411a08ec7e7013e01ec80e410da03a028c81b802f20860d1c32683c51c3607ac1e585f500f6027c189802b1ece1484459904513e6229c0a482e7082228cc3a583d48147386c0519043079214e42fc811b1ece3e7404c90450802407408690468147386c05186f1209605ac56d8f9d121a3d9a08dc02f206e0f2c29c85f91ece3e740898e1b083202648228395023608b42b885870f5e15143cd411b805e050204cc30d0131045600584448227028c01d8484821f01ec027410d84d61a0c01790370bf23e741d1807b072a027c01d8e1b0832043428e85170a8a1d3438a9044821b227c32c904505ce039a032c08d00c9040608090372096407470d8fcd078620444508f9d05ce152c3ee904502fe411c13581f508d21ff2080d01d00ee3a6403d801515fe027a07fc081074503ee00981b305f20804103812f04120cdc13a83490aae0b72046c32909b21a0c7e6802f206e18e42998b691106151470d889906da4112032c6f12085013e04f803b811a002e004800b03fa03ec002804f01fe00ec19c404f80ca002c006804e81f7081400540dfa06e032e03f901a815f0f141e3809f056a0abc057890900fa0a6c82440af815e40dc257903e815f12cc2569048815302247e5404f878e028a005c3c700ca002c02780a38146027a036c34f03f501a6060901e809f006c00580dd0792013c005801b01ba0f241e3807d03b1013e2748f1a8017013c032800507860f141e3800901fe0d3488480df0bd2074c03483b50152064c41a8b6308ca13d413382cd0502135c03683df092e10440a5800b05ce003c057807f20321f1406440af9f9a1f1481540a980d20ed4002804f01fe037c0e991090bd2128c1a6806507860f141e38009010200d417180a9037606cc30880cb04a202bc23284f5092e135c36d83c907860f141e380fb001e0d54080870900fe3d9c571903682033d9480d901910c6408207dca150036093c8368c05210102a61da83c3078e00240d0883516c616ec27a8281092d01a6002804f01fe037c0e9800900d20b8c041803d03720da44af4069800a013c07f80df03a644242f4834d07920f1431280090686064c01e883512be0a1424a8187031e0c4439b835d0e3d013e31383c900ca0f1c3128009020200ec1da83ad01060aac156834f0406054c07d828500d220d40ce84950d2a073c02781870d7a0c3c054832f05c101a60808065076a0aac1568203010606ec03440fb820201941da82ab055a080c07f8083001202bc05585c700d3064c1418187061e11345af403b820201940048069055600f41a181b90076257a034c62700ca00143128009058e0b2c08582c500d201b405782bb0156216c2c184fd0b8e014c0e880fb055e13441e640fb89fa014c0e886ed01f60f32080c3830c2d0196310862500ca0292073c0f90b860d7c4508774813f039c04f40eb8c82219431687f305fa0ea445240e781d63c3c37880d91e2502fe2998b6922c610d437f82250e2d0006017810101d6003400d809d1e2e000408688830a662da431c8545073d000608080eb003600bc78b800101ce0404075888306f50006073802f079202fc27d8473006203ac2a1801b021a3c643168641000218a40d48680817f1c9405f410d801a027400d8f1504323c7205fc10101d6003404e801b005e0f242bd80bf0b4214bc314867d1e2e3c5410c83a71e3a10442f54101819e00c2075cf07020200bc2fc803314e63c3408685f101d504360808de7005e3c2c784841914e61594786410191063c24783802f1e160404788807f1e1a040e20b8564820304040868ee502063c1c07383c9028e0c2c03f8f0d0eae1a44316836d0a5a168412d855900a6117421d861a821b0f2422241038e4a027a080cf0701d701dc72e40e7805e03ac0738f3300fe3c5a073c0e7020213642de410181d6136479340e781ce00c4327863b00ca03ac08083cf1bdd040607380310792193c8a281db038a18ec03287e1020213bc2558a3b0a3a2eda080c0e7006219ec325835681e71b2c1368471103103ae073867f0062193c1ab40e781ba090c04f40dd801a)))) (q (q (ReplayFast.packedGroup 6 0x18d41a3872901c60d0c16c803c813701e403b802f019a082c00683a70152086404d40cd88e2029c28e83d7107a43a403b80cd015216cc28d40cd88e2029c28e83d7107e221403b808100ae01bc03280d90b421f040cf851b204a16d4366812b0715029e23880a707a620f487485b30a2d029e053841700ee146402b83c900f202a4316836d0ea20ba2053c41700ee020428c8a29014e02a62d0907880af01bc02b40998036010a02bc05700361c94021405780de015c066872500ca03f41d1405782d200b40668057000a00bc03780b12032385c20c83a70bf2036c7cd8f6501a202a404c90210c82161c39785450ac20c141d240d18c660bec23980f7052a0e8c09a8000819b03340688081005a03a4392860a81d3194c02b800d041600bc10c8079013503460668653001a082c02b802d01a21c9409940d1805a033402b800d0792112c0518089043208cc2aa812500fa44cc5cb8562819b015c00683c9019a3f84016906301ae034409480010e4a04ea068c0790e4a41e2066c0d100ae00142c381a9044a14c4514408389660612033c4b3053a061202bc0e9003600bc1058057027e019a02bc057062e185c02bc02f01d2006c0c08f6d001a3f6c105802d008e001402b82e105ca12f417382790e4a150c05185f91f461084062805f0a9e41bc02986510ff2389a02bc0e9001a00bc00d8fdb04160c1402b82e301061034173828112e2389c01d810b02de25bc837822d01a21b9423d4057860a00bc074801b041600b402382db029a147402b906f081e389c01d800100fa019e392804880af18cc07b802f01d2006c0c08f6d000a034408980cd0bf2130c07c81230ab21a4c7d1806706ce151402b83c1077600f40888411045a08e20a6c63305b62ab428b40e980de00bc07480611d2d051603d8000828308b418040418906010209dc07d20f104d62cb820e81d300bc03b901a819f00bc09a40a38bf20102023c02f20ba006c8144041808e01fc06780a3005e01040078fc68083033c09d8539008e00bc020800f203501060978f9b1eca01e474980412042026407e8e16808301e474980d12046119c539803b1c2e10642e68177107a1ec431a80e705e215c402083db04ce08b407488f0827700b4017813a827f00bc0d240cf814a028e00680cf0145011e023802f014a003c0324047819e011a09dc00f203104d603b8e96826700bc032809b0036417c10c9078825f00bc0074127862a0db202dc233082e21a4175884700b62222092c803101e0c22091c64106221cd42b041218462233c46288470a3a1fec4ae85e2823f1cbc1b68587062a15842a283a7060a1044124411d846644b44b4411389be0e04543851a81fb00ec53940fb91ca038207bc52d0e0a15e428b40e18de202c607e80b101ee3a82058c0e101f602c482940fb81f640d408f85af1c4503ee13f811d013d02c608f80fb206a02c482083c71c46044c7cf890d1ed200440909026822709fc0b5809e81f703ec089412180f6027c87b800b00763e7c7b4890d1c45047607d811c823f00ec089411d8b7e414a070d041016303840588064822709fc04f410d805e229a02ec21f00b9037606e86b2821300241f74101802a05ea023c00d00c9006600c802f008d03ee00a8aff041a41047cf80f71d4203ec15380fd81c2019207dc0f71d42005401b8fd702863da407d905701fa019403e809f0076243c71140fd81ee3a8400a80371fae03ec82b90590c72152c309905b0d96409c4658179013e1f9c71140fb8c7200540bd81af204e097403f807b00ca12e404f40f780ee409a058d02700ee01ec0588ea081c301fc81340d5a1d221f406a83f881bf00b480c40d3a03e01fc03b807b00ca3a6c058c0b1013d02fe80f80b980ee3a6a057c0771d2902b62fb81ae8157092c439406f819e0292027c07700f6013c74a406d808601b406c81730e1101b603d809f0cfe40d403b8e95057e1bc481640698de240e2030c0df203601ec15f8f0a808701fc032400580862b6c3198677072a22848e180d9069e01b43b6875f070e001403080f705a20ecc09d817080c31a8434d84ff09e500168e18677069e1db43af83871142470c19682810cee00c436d800480630f140de4005869e22848e1832d050222bc05280d9081a0c6c04b86770eda0dbc159875f0062123416582d7176603f400280e3015d010e8e18677069e22fc3b680318e261d7a016c54d084600c402182e70a66145c2a28507110600bc030802d064e01a4037809a80d30184016807d0002010c2998519063223dc17b87a5064e18f41ed85430a2e17642a6854f00a6122408483e70c3e1044034406f80ca006c28640698a32145c2a284fb01c60384147819905ca0c1415c83a2805b00c4283888304ae14cc28c831911ee010c17b87a50a2e00b439d8639078601bc14386ff0e1a18a429786810a8618f42ef806907b5018629780310a0e220c12b85330a320c6447b804305ee1e9428b85d9005a1cec31c83c30a8618f403083db0a9e01bc14380530dfe1c34314868100d30bcc27d4061806214cc28c88f700860b9c28b85d90a0e15342a1854f027e014c24483e700d20c14172819900c101a6017819b20de05bc80d406181a613ea024c065003641aa021c5330a2e18e4382871105c100c644b8507110618e40aa872f017d00b644b802d0062) (ReplayFast.packedGroup 6 0xa9c05f404b800201dc80f404980022842023c03b117900c651b80308047008c023804900d9008e0258047004600bc000807700f63a6c0e08aca809b02dc01740238002012c0268e9b009e019400084e1008e0f0c31c860f223218a433e905100f6008c25c81e504ba387421a80e4809f01fc023404d80ee011a025c04d008f0004024901f2032012c0178053204a011c03284ab00ae3e6c437854b0de22134058913d009e470c7b283051526385c3f38a7280af000480f86f1102202c2023c001008d014e0008052809700040258053a03e012407d90188097000480f804b1d26030481081eb0d060a1c04680492032409436580531c2e095c11b86ad152e019409c86e880a7012446e9018809700040249019203e005457f809f0de202c4393809280930004024804b1d26407c37880b100a6036403240538002407c539803b001622840b58e171eca0b9c7cd85210aba2b62027c6f115b602c2025c04b009b1bc405880d90085012e025800101a5012e00080491d3609ac341804b100607d40f8807b05ce008c01d88bd01ce4132025c00100923a6c017807f00ca44cc402807b0046036401d8e1d1152106446785cd0cfa0fe4251846520a2151422e88b503da4132024c0ff000201dc023d01f00830364070402f805e011a016c00100820294016404780820294065802f00820294032804701b202c2023c00100820294017806880830004006804100de40e2020c6f100de003401ec8af016100be00d8001041600b683686f1017500a618282c10ae1009e00080f0801300040a18f70800300240978000801301bc004809f000201f40328483052900260178009001e0002004c02d0012009c037800100fe1f04032402780de00bc027901a801300a40138008805300ec1e491e502da00260208001801200048e1400980020b9406280288003017c02d80290c82011c02680890012025c00d802d060a015c01e90670c5a019c075872f06da14c42968001062a0124169403d808e0134044805f0012025c02d802d0052190402380570c5a03ac397836d023e01240eb400980de0c4402f805b00521904023802d007a013c02b804d00c200ec3df80090042090c058865301b627f4096872f06da14c4296804900a6012c21d806300e10186023824301624064014865300ae385c21e89fd01b6049a01ec145007a017c01480570076039c2d082db033d00f6037805f0136018402380571c4200f40518dd481370184016804700ae017c0148419074e167c31680eb024d0186016806f00d9017e016806f00c2017c032807f008e015c8119025203202f470b406180de017c0328047005a01fc07e804e80bf013401480470112015c04b868111d1016e2cb8b54809f015c8119019007a3a4a026c02900ae0bec073404780de00bc023901b001a02ec39d802900ae0f2432085f902463e8c31682e9009a1cbc2c3836d1eda15842a285590aea14c4182831700a6013c0e381490ace09441b3840c809f00bc0068fdb082210ec71382310bc901260a58ace808f00bc00d80610036033a014c02d00de00a400d804f00ae00bc023903b207e40f402d8e9701e6147428c807f0b42012202dc02f00360182014c04f00ae00bc36b907120e641bc82e805b000201bc15780bb2036136c39d800d005202744b48573023a03d440584af05ce099c368889100920b8c08486af0a6a1ba439e85b516b1016e027802f20ba015c36b805b1d4a00ec014806f203500a6017906f1c4e107402b800d0cba11ac7ed888b060a07a488d82e105ce00a202dc04f005e4174837805720e21b5c040847100de406c0068fdb0da20632027c06f009e022402f805b001a00b423980ae809f026c02f805b00ae0284016902f206205e40278e188143006c02f409b80be016c016806f003640ca02fc02d00be022402d800d00de406202fc05f00b601bc02b80df046600b483290670d960adc00081171ed617e47d0823300ae419436582b700020f240558e25060e00ec2c5860b08ca16842a182bc8133050c04b8f751f5e278c719405f80b600b4831405b80ae00bc02f809b00b60264053908900de40840068089012e422c066907901a20abc78e829d0966035c7168021015205f428c851b0142225428e85450c0e1ac406388390d0a1d245a940d7801a0f2c01a82310832110c12b8a9c81a3029c02d805f00de408400680890792035c09440cd8792119c255807d123e04a478e40a78132029c2398088814f006c02d806f013201fc08d85af021e387a04cc05f00b63aac00d806f1d39016e02f809b0132016c081801b00de17d202dcead00b601bc749409982060262051c07b057e000202dc00d00b6022204cc09b013211cc044821900de046c2eb90248047008c04f409b80be015c04d800d00de11cc74f409b80ae026c0819087003601bc82a409b8112015c04c9087043201bc811409980de026202fc06f007a015c02f80772045017e01e8057001a006c0448219210d00f601e80a70a6e0f2c02f85130136167c41283148137168c05181ec80bf00f4053808100be028c02b83c9072a1a04174405f80ae2094121819f0b6a03e416d80c4807b029c298852d0a6e11c428e83d7107a43a403b80810136104420b828900f202a483c851b0a8a0efc33e908900be157c0df80530002041c25d801f033e)) (q (ReplayFast.packedGroup 6 0x7ac05280050032050c04b800b1eea219401885ef004238ca00cc00903d6029400280970cc607ac05280050286002404b82330de200947ba81f305ce0062012c00703d60294002809700121bc475780751e4600940f28014804b002437881eb014a001404b80071d5e01d479187fd0f6205ac04c801500ba00ba00cc00703d60294002809700121bc4757823305c215bc1828faf00ea024479180150f42203c04281e50f6e00fc7194015801207ac0528005000e025c005804120fd002e37880098002001c4618001001607ac0528015001200140038ea90c72006403c87e720ee38ac3098021210200942b889e3082200bc326878a804b07ac05280050f621edc3fe880f0d3e226c0484019800207ac0528005045a08cc1189081016638aa00ac001000e3aa409b800103d602940029061000e3aa400a90810466006484186790d2e00bc115896501162dfa00cc00103d602940028233000e3aa43678471076e162c1b84015800207ac052800520c2001c75480970c822194412872f2106158436783050f4208b40e380e708220112005c001002a002c78d83ab1f4d00560008fa7009a00047d3800b1e36005484081eb014a001404b82110e5e15bc18e864106ee1c6c17b821b0f0a0d3425e810502d5005600081eb014a00147d39061000e3aa4119822b0ade009c23882e7210607cc33c85e6801700047d3800b000207ac052800520c2025c05b856f063a0a3401782e7002a4204062800105ce00548408001104a1f8a00ac00103d602940028233082e0f943b590850ffa191c06a400b800207ac05280051f4e001c75486390ade0b9c005811d053a42143098136801700040f580a5000a025c840837710561f8a003c0010016009478d81eb014a006400280970c72001c8408101015a1cbc320803904ba00bc2498305001e42143618082800f000400c81eb014a001431c800b004a3c6c0038e2b066600bc007878f210a03b430786c32106104422d4007800207ac05280050016009478d8019006a001c7d380b7005e0d4c0079084800f00040f580a5002a0f0c0a3878f000e02540194025800207ac05280050016006400480150796020401d820d049e2bfc7d3802f001e4214010908113c60a4c05587b70d560f42010c1eb014a001411880970e5e0554320841100521582005c01903d6029400280970016008411682310de202cc71940218de207ac0528005004200bc00c800b012e19040078031211e152c1808f230e5e00ec2b0823b02a9002e010802f03d60294002809700160094378802d1f5e152c180800f211d00b60f580a5000a025c010800b0de2422c05a856f001e0b9c84780dd023900960f580a5000a025c039400b8de2002c010802f003207ac0528005012e3c8c845803b041a38cc1bc8fae8043006400a8aff03d60294002809709d207ac05280050032025c03e86f100ba41fa00cc025003207ac0528005012e00b421b80190046011c29081eb014a001404b80b70ade0084017800f05ce0ddc37e87591c59012604b87f4804b0094023c019001707ac0528005012e1bc40058f74804b00040f580a5000a025c01283f6805b0004015c1eb014a01540024025803207ac0528005012e1bc4012802f001e2434485854b10c6423c7198411211600ec0e381411e45009600081eb014a001404b80190232051c01686f120fe0f1c1a3864d0ece087c71988b321161cbc4f9856102920c14217882112e10066000801920c2011c02581eb014a001483b80252102290401d8e2b0ca2226c5ae40258002418402390770032012c31a81eb014a001404b8347023219043978a41007638ac02783c500560124086830507b615842698024809f00040f580a5000a00bc00786010241012e000907701863dc200cc0011f4e011c83080b70ade00bc1738019027a3dc200cc0011f4e41dc6ab801900960454715404b83d60294002848f0e321bf420c8847094a12a4292852307220fe2023c00120c2355c0f580a5000a00640238147016e008409e856f005e38ac7b882e7091e1c6437e84190ef6211c27185250a462612023c0011f4e011c0058f70808f00048308047060a07ac0528005068e0f1c0248e2b00761d9c78d802f001e421436184b31176061426040498002046483081eb014a001401a8b5d12e2420446882e70c5a1cbc332838d0291011e00081eb014a001404b82e105ca0e841738f71008e38ac3289081104a0312023c00105c20b9c0f580a5000a025c01d8767001e421406286c3023a4202020c1eb014a0144002403183d60294002809706ee3eba011c1eb014a001404b87c703d6029400280970062051c37880231eea02dc2b7828d063a1484017800f05ce03143ac908a806300c4016c3cb03d6029400280970de23ebc7ba83470a4201e4757802d00fa3c8c01d8e330c0a2434845802f066a00ac0a48341021900b60f580a5000a025c11682330462422c71981c7082210cc485802c806307ac0528005012e1bc403c80c31d5d008e378813d1f5d001602080650062008c03f8005204501060208030800b1bc400280b0806300040238023209e012403286790061011e000804900ca008c827804b1d363084251802f090e19e41e386330c52191c027902d10ca0d1c826863505021a7436484f907fa011c047404f800201240328023209e) (q (ReplayFast.packedGroup 4 0x400180590015000e0058653000e002430a86f1000603bc7f382b11fc9004600586530006002400380170de218547f381310e5e1fcc17e816280170024003800b002e004474180790479002e0018009000e002c006809d01de3f9432386f11fce114c18f800e801701bc00380c900121bc401e40098002001c7ef800d00de407a003c001001600ac010800103d60294002800b012e0fdc00a81eb014a001400480970b260064017841903d6029400282310012001c04b86f11d5e0c841b9889d211a143c432874f2115006600a800b001207ac0528005000e025c00f883b003a00643788eaf1c660e840758231060a422c0438214803f07ac05280050012001c04b801e8043008c00440198002002c01540158002002c0f580a5000a025c1fb8015078e002400381eb014a001404b80190386007e378806a803307ac05280050032012400440198012148400a800903d602940028007012e1bc4757806b0c6a007c00c82e707b60414010908b0e5e18b4432864104a219ac84686c908e209bc503402183d60294002811d0eb20a3c01784c701c500660f580a5000a025c00380090de23abc17083050032422c57c80910116095200cc86501cd002e0f580a5000a0024003809708c6002437881eb014a001400580970b11002e00c862f0c26) (ReplayFast.packedGroup 2 0x1c037800500de0024006803d0002000c004800d0de200dc00980b88013000c00380a50086000405280070dde0542003c01b0007002400380030192003c27640098012000e00180368013000c0038aff0139000e00880090de2000c006806f0162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36530 : (runProg 6 (evenMask 217) (s36530,get4 s36530 0) p36530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 60] [15] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 60] [63] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 60] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h77 h85 h89 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u73 := (R u89 (R u77 (R u65 Z449 65) 77) 89)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s36530 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3493,Z7538,(R u65 Z19 65)⟩,⟨(R Z930 u81 81),Z5015,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1799,Z5930,Z1799,Z1799⟩,⟨(R u112 Z2473 112),Z6771,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z247,Z3762,(R Z7667 u85 85),Z247⟩,⟨Z1141,Z5259,Z1141,Z1141⟩,⟨Z1957,Z6114,Z1957,Z1957⟩,⟨(R Z2731 u85 85),Z6931,(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨Z382,Z4220,Z382,Z382⟩,⟨(R u122 Z1351 122),Z5472,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2071 112),Z6364,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 (R Z2994 u121 121) 122),Z7090,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z599,Z4875,Z599,Z599⟩,⟨(R u96 Z1602 96),Z5704,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2285 112),Z6548,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u123 Z3249 123),Z7264,(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3533,(R Z7572 u85 85),(R u65 Z116 65)⟩,⟨Z979,Z5067,Z979,Z979⟩,⟨Z1843,Z5996,Z1843,Z1843⟩,⟨(R u113 Z2509 113),Z6813,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z289,Z3830,Z7748,Z289⟩,⟨Z1180,Z5333,Z1180,Z1180⟩,⟨Z1976,Z6149,Z1976,Z1976⟩,⟨Z2785,Z6970,Z2785,Z2785⟩⟩,⟨⟨Z478,Z4742,Z478,Z478⟩,⟨(R u123 Z1406 123),Z5508,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2145,(R Z6401 u85 85),Z2145,Z2145⟩,⟨(R u123 (R Z3051 u121 121) 123),(R Z7114 u85 85),(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z4920,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u32 Z1639 32),Z5778,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u77 Z2339 77),Z6585,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3328,(R Z7333 u85 85),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3637,Z7604,(R (R Z163 u2 2) u3 3)⟩,⟨Z1022,Z5151,Z1022,Z1022⟩,⟨Z1866,Z6038,Z1866,Z1866⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6855,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨(R u5 Z314 5),Z3876,Z7798,(R u5 Z314 5)⟩,⟨(R u32 Z1219 32),Z5370,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2013,Z6194,Z2013,Z2013⟩,⟨Z2836,Z7009,Z2836,Z2836⟩⟩,⟨⟨(R Z508 u73 73),Z4769,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R (R Z1489 u13 13) u25 25),Z5562,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u122 Z2182 122),(R Z6453 u85 85),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3109,Z7146,Z3109,Z3109⟩⟩,⟨⟨Z724,Z4945,Z724,Z724⟩,⟨(R u96 Z1658 96),Z5808,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2385 112),Z6640,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3392,Z7376,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z184,Z3675,(R Z7645 u85 85),Z184⟩,⟨(R u5 Z1045 5),Z5216,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨(R Z1922 u69 69),Z6074,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2664,Z6891,Z2664,Z2664⟩⟩,⟨⟨(R Z348 u69 69),Z4056,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5409,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2029,Z6253,Z2029,Z2029⟩,⟨Z2876,Z7052,Z2876,Z2876⟩⟩,⟨⟨Z546,Z4804,Z546,Z546⟩,⟨(R u96 Z1546 96),Z5586,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u123 Z2232 123),(R Z6476 u85 85),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R Z3154 u121 121),Z7207,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4971,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1755,Z5849,Z1755,Z1755⟩,⟨(R u112 Z2432 112),Z6731,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3430,(R Z7506 u85 85),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3500,Z7542,(R u65 Z62 65)⟩,⟨(R Z934 u81 81),Z5028,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1813,Z5960,Z1813,Z1813⟩,⟨(R u112 Z2477 112),Z6796,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u5 Z256 5),Z3799,(R Z7674 u85 85),(R u5 Z256 5)⟩,⟨(R Z1145 u85 85),Z5284,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1962,(R Z6122 u85 85),Z1962,Z1962⟩,⟨Z2750,Z6951,Z2750,Z2750⟩⟩,⟨⟨Z389,Z4392,Z389,Z389⟩,⟨Z1377,Z5478,Z1377,Z1377⟩,⟨Z2079,Z6372,Z2079,Z2079⟩,⟨(R u122 Z2998 122),Z7097,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z612,Z4902,Z612,Z612⟩,⟨(R u96 Z1606 96),Z5731,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2317 u13 13),Z6565,(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3264,Z7272,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,Z7588,(R u65 Z126 65)⟩,⟨(R Z986 u81 81),Z5078,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1847,Z6004,Z1847,Z1847⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z6821 u85 85),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z293,Z3858,Z7762,Z293⟩,⟨Z1194,Z5337,Z1194,Z1194⟩,⟨Z1988,Z6166,Z1988,Z1988⟩,⟨Z2796,(R Z6975 u85 85),Z2796,Z2796⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4750,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1431 32),Z5538,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2162 u58 58),Z6412,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3075 u58 58) u59 59),Z7130,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨(R Z692 u13 13),Z4924,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1646 96),Z5784,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2350 48),Z6600,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,(R Z7337 u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z172,Z3644,Z7608,Z172⟩,⟨Z1028,Z5177,Z1028,Z1028⟩,⟨Z1870,Z6048,Z1870,Z1870⟩,⟨(R u113 Z2613 113),Z6859,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z325 u3 3),Z3880,Z7814,(R Z325 u3 3)⟩,⟨(R u96 Z1235 96),Z5376,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2017,Z6212,Z2017,Z2017⟩,⟨Z2840,Z7017,Z2840,Z2840⟩⟩,⟨⟨Z518,Z4774,Z518,Z518⟩,⟨(R u89 (R u77 Z1504 77) 89),Z5573,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨Z2202,(R Z6458 u85 85),Z2202,Z2202⟩,⟨(R u57 Z3117 57),Z7152,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z747 u13 13),Z4955,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5813,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2390 112),Z6670,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3397,Z7491,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z188,Z3703,(R Z7651 u85 85),Z188⟩,⟨Z1101,Z5221,Z1101,Z1101⟩,⟨Z1931,Z6080,Z1931,Z1931⟩,⟨Z2675,Z6895,Z2675,Z2675⟩⟩,⟨⟨Z353,Z4124,Z353,Z353⟩,⟨(R (R Z1330 u25 25) u58 58),Z5415,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u48 Z2041 48),Z6270,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2887,Z7059,Z2887,Z2887⟩⟩,⟨⟨Z557,Z4825,Z557,Z557⟩,⟨(R u96 Z1556 96),Z5624,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2248 48),(R Z6490 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3181 u58 58),Z7226,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4975,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1760,Z5859,Z1760,Z1760⟩,⟨(R u112 Z2436 112),(R Z6736 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3451,Z7522,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3506,Z7548,(R u65 Z66 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5054,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1818,Z5974,Z1818,Z1818⟩,⟨(R u112 Z2481 112),Z6800,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z263,Z3821,Z7733,Z263⟩,⟨Z1152,Z5312,Z1152,Z1152⟩,⟨Z1968,Z6133,Z1968,Z1968⟩,⟨(R (R Z2759 u50 50) u53 53),Z6958,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z398,Z4720,Z398,Z398⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5486,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6380,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u123 Z3035 123),Z7101,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z617,Z4906,Z617,Z617⟩,⟨(R u32 Z1628 32),Z5757,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u77 Z2328 77),Z6570,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7289,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,Z7592,(R u65 Z130 65)⟩,⟨Z992,Z5101,Z992,Z992⟩,⟨Z1853,Z6016,Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R Z6825 u85 85),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z297 u69 69),Z3862,Z7772,(R Z297 u69 69)⟩,⟨(R Z1198 u85 85),Z5351,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1994,Z6177,Z1994,Z1994⟩,⟨(R (R Z2810 u51 51) u53 53),Z6993,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z500,Z4754,Z500,Z500⟩,⟨(R u96 Z1445 96),Z5547,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u122 Z2168 122),Z6420,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7136,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z697,Z4929,Z697,Z697⟩,⟨(R u96 Z1650 96),Z5788,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2361 48),Z6612,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3352,Z7354,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z176,Z3651,Z7614,Z176⟩,⟨Z1034,Z5196,Z1034,Z1034⟩,⟨(R u5 Z1880 5),(R Z6056 u85 85),(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u113 Z2617 113),Z6865,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z334,Z3886,Z7845,Z334⟩,⟨(R u96 Z1242 96),Z5386,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2021,Z6230,Z2021,Z2021⟩,⟨Z2862,Z7033,Z2862,Z2862⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4779,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5577,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2219,(R Z6464 u85 85),Z2219,Z2219⟩,⟨Z3139,Z7158,Z3139,Z3139⟩⟩,⟨⟨(R u77 Z763 77),Z4959,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5828,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2408 48),Z6688,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3417,Z7495,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z192,Z3719,(R Z7655 u85 85),Z192⟩,⟨Z1119,Z5229,Z1119,Z1119⟩,⟨Z1943,Z6088,Z1943,Z1943⟩,⟨Z2679,(R Z6905 u85 85),Z2679,Z2679⟩⟩,⟨⟨Z359,Z4172,Z359,Z359⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5423,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u48 Z2048 48),Z6292,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7067,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R Z562 u73 73),Z4849,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1560 96),Z5668,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2259 48),Z6534,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u122 Z3201 122),(R Z7231 u85 85),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4992,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1765,Z5865,Z1765,Z1765⟩,⟨(R u48 Z2460 48),Z6741,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3456,Z7526,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3519,(R Z7568 u85 85),(R u65 Z70 65)⟩,⟨Z967,Z5058,Z967,Z967⟩,⟨Z1822,(R Z5984 u85 85),Z1822,Z1822⟩,⟨(R u112 Z2485 112),Z6808,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z285,Z3826,Z7742,Z285⟩,⟨Z1163,Z5324,Z1163,Z1163⟩,⟨Z1972,Z6140,Z1972,Z1972⟩,⟨Z2781,Z6963,Z2781,Z2781⟩⟩,⟨⟨Z459,Z4736,Z459,Z459⟩,⟨(R u89 Z1400 89),Z5501,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6386,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u123 (R Z3046 u121 121) 123),(R Z7110 u85 85),(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨(R u77 Z660 77),Z4915,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1633 32),Z5764,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u77 Z2334 77),Z6577,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7319,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z159,Z3620,Z7598,Z159⟩,⟨Z1014,Z5128,Z1014,Z1014⟩,⟨Z1860,Z6029,Z1860,Z1860⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6842,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨(R u5 Z303 5),Z3868,Z7778,(R u5 Z303 5)⟩,⟨(R u32 Z1210 32),Z5360,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2006,Z6184,Z2006,Z2006⟩,⟨Z2823,Z7002,Z2823,Z2823⟩⟩,⟨⟨Z504,Z4764,Z504,Z504⟩,⟨(R u96 Z1457 96),Z5557,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u122 Z2176 122),Z6429,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 Z3092 122),Z7140,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R u77 Z705 77),Z4938,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1654 96),Z5798,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2375 112),Z6630,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3359,Z7363,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z180,Z3660,Z7626,Z180⟩,⟨Z1039,Z5208,Z1039,Z1039⟩,⟨Z1905,Z6065,Z1905,Z1905⟩,⟨Z2647,Z6880,Z2647,Z2647⟩⟩,⟨⟨Z344,Z3992,Z344,Z344⟩,⟨Z1250,Z5394,Z1250,Z1250⟩,⟨Z2025,Z6244,Z2025,Z2025⟩,⟨Z2867,Z7044,Z2867,Z2867⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4785,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z5582,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u123 Z2227 123),(R Z6468 u85 85),(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3146,Z7169,Z3146,Z3146⟩⟩,⟨⟨Z777,Z4964,Z777,Z777⟩,⟨Z1749,Z5835,Z1749,Z1749⟩,⟨(R u112 Z2428 112),Z6723,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3424,(R Z7502 u85 85),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3756,(R Z7661 u85 85),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1137,Z5237,Z1137,Z1137⟩,⟨Z1953,Z6104,Z1953,Z1953⟩,⟨(R u113 Z2713 113),Z6916,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z377,Z4196,Z377,Z377⟩,⟨(R u89 Z1341 89),Z5453,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2064 112),(R Z6354 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 Z2989 122),Z7086,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z588,Z4862,Z588,Z588⟩,⟨(R u32 Z1582 32),Z5686,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2274 112),Z6541,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3234 u59 59),Z7250,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z921,Z5006,Z921,Z921⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5871,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2467 48),Z6756,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3465,Z7532,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3495,Z7539,(R u65 Z23 65)⟩,⟨(R Z931 u81 81),Z5019,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1800,Z5954,Z1800,Z1800⟩,⟨(R u112 Z2474 112),Z6778,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u5 Z249 5),Z3763,(R Z7668 u85 85),(R u5 Z249 5)⟩,⟨(R Z1142 u85 85),Z5261,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1958,Z6118,Z1958,Z1958⟩,⟨Z2734,(R Z6947 u85 85),Z2734,Z2734⟩⟩,⟨⟨Z383,Z4228,Z383,Z383⟩,⟨(R u122 Z1353 122),Z5473,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u112 Z2073 112),Z6365,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7091,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z605,Z4882,Z605,Z605⟩,⟨(R u96 Z1603 96),Z5706,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2286 112),Z6552,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u123 Z3254 123),Z7265,(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3543,(R Z7573 u85 85),(R u65 Z117 65)⟩,⟨Z980,Z5069,Z980,Z980⟩,⟨Z1844,Z5998,Z1844,Z1844⟩,⟨(R u113 Z2511 113),Z6817,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z290,Z3831,Z7749,Z290⟩,⟨Z1181,Z5334,Z1181,Z1181⟩,⟨Z1977,Z6152,Z1977,Z1977⟩,⟨Z2786,(R Z6972 u85 85),Z2786,Z2786⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4743,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z5511,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2151,(R Z6402 u85 85),Z2151,Z2151⟩,⟨Z3052,(R Z7117 u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z4921,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u32 Z1642 32),Z5779,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u77 Z2340 77),Z6588,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3331,(R Z7334 u85 85),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3639,Z7605,(R (R Z164 u2 2) u3 3)⟩,⟨Z1024,Z5156,Z1024,Z1024⟩,⟨Z1867,Z6040,Z1867,Z1867⟩,⟨(R u113 Z2604 113),Z6856,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u5 Z315 5),Z3877,Z7799,(R u5 Z315 5)⟩,⟨(R u32 Z1221 32),Z5373,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2014,Z6196,Z2014,Z2014⟩,⟨Z2837,Z7010,Z2837,Z2837⟩⟩,⟨⟨(R Z509 u73 73),Z4770,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u89 (R u77 Z1498 77) 89),Z5563,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨Z2184,(R Z6454 u85 85),Z2184,Z2184⟩,⟨(R u57 Z3111 57),Z7147,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z741,Z4946,Z741,Z741⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5809,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2386 112),Z6652,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3393,Z7378,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z185,Z3677,(R Z7646 u85 85),Z185⟩,⟨(R u5 Z1050 5),Z5217,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨(R Z1923 u69 69),Z6076,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2670,Z6892,Z2670,Z2670⟩⟩,⟨⟨(R Z349 u69 69),Z4064,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5412,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2032 48),Z6254,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2878,Z7054,Z2878,Z2878⟩⟩,⟨⟨Z547,Z4812,Z547,Z547⟩,⟨(R u96 Z1547 96),Z5597,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2233,(R Z6477 u85 85),Z2233,Z2233⟩,⟨(R Z3156 u121 121),Z7214,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4972,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1756,Z5850,Z1756,Z1756⟩,⟨(R u112 Z2433 112),Z6732,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3433,(R Z7507 u85 85),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3501,Z7545,(R u65 Z63 65)⟩,⟨Z936,Z5035,Z936,Z936⟩,⟨Z1814,Z5962,Z1814,Z1814⟩,⟨(R u112 Z2478 112),Z6797,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u5 Z257 5),Z3800,(R Z7677 u85 85),(R u5 Z257 5)⟩,⟨(R Z1146 u85 85),Z5303,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1963,(R Z6124 u85 85),Z1963,Z1963⟩,⟨Z2754,Z6952,Z2754,Z2754⟩⟩,⟨⟨Z391,Z4512,Z391,Z391⟩,⟨(R Z1381 u25 25),Z5479,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2083,Z6373,Z2083,Z2083⟩,⟨(R u123 Z3032 123),Z7098,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z613,Z4903,Z613,Z613⟩,⟨(R u96 Z1607 96),Z5748,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2318 u13 13),Z6567,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7273,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,Z7589,(R u65 Z127 65)⟩,⟨(R Z988 u81 81),Z5080,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1848,Z6008,Z1848,Z1848⟩,⟨(R u113 Z2549 113),(R Z6822 u85 85),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z294 u69 69),Z3859,Z7765,(R Z294 u69 69)⟩,⟨(R Z1195 u85 85),Z5338,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1989,Z6167,Z1989,Z1989⟩,⟨Z2797,(R Z6976 u85 85),Z2797,Z2797⟩⟩,⟨⟨Z497,Z4751,Z497,Z497⟩,⟨(R u32 Z1432 32),Z5541,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2164,Z6413,Z2164,Z2164⟩,⟨(R Z3077 u59 59),Z7131,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R Z693 u13 13),Z4926,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1647 96),Z5785,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2352 48),Z6602,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3339,(R Z7338 u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z173,Z3645,Z7611,Z173⟩,⟨Z1029,Z5189,Z1029,Z1029⟩,⟨Z1871,Z6050,Z1871,Z1871⟩,⟨(R u113 Z2614 113),Z6862,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z331,Z3881,Z7818,Z331⟩,⟨(R u96 Z1236 96),Z5377,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2018,Z6216,Z2018,Z2018⟩,⟨Z2841,Z7018,Z2841,Z2841⟩⟩,⟨⟨Z519,Z4775,Z519,Z519⟩,⟨(R u89 Z1505 89),Z5574,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2204,(R Z6460 u85 85),Z2204,Z2204⟩,⟨(R u57 Z3118 57),Z7153,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z748 u13 13),Z4956,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1712,Z5814,Z1712,Z1712⟩,⟨(R u48 Z2403 48),Z6672,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3399,Z7492,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z189,Z3704,(R Z7652 u85 85),Z189⟩,⟨Z1102,Z5225,Z1102,Z1102⟩,⟨Z1934,Z6081,Z1934,Z1934⟩,⟨Z2676,Z6896,Z2676,Z2676⟩⟩,⟨⟨Z354,Z4152,Z354,Z354⟩,⟨(R Z1333 u58 58),Z5416,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2044 48),Z6272,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2890,Z7060,Z2890,Z2890⟩⟩,⟨⟨(R Z559 u73 73),Z4828,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1557 96),Z5648,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2249 48),(R Z6491 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3184 u58 58),(R Z7228 u85 85),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z883,Z4978,Z883,Z883⟩,⟨Z1761,Z5862,Z1761,Z1761⟩,⟨(R u112 Z2437 112),Z6738,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3452,Z7523,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3510,Z7556,(R u65 Z67 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5055,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1819,Z5980,Z1819,Z1819⟩,⟨(R u112 Z2482 112),Z6802,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z267,Z3823,Z7734,Z267⟩,⟨Z1159,Z5313,Z1159,Z1159⟩,⟨Z1969,Z6134,Z1969,Z1969⟩,⟨Z2762,(R Z6959 u85 85),Z2762,Z2762⟩⟩,⟨⟨Z403,Z4732,Z403,Z403⟩,⟨(R u123 Z1395 123),Z5487,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2110,Z6381,Z2110,Z2110⟩,⟨(R u123 Z3043 123),Z7106,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨(R u77 Z647 77),Z4907,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1629 32),Z5758,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u77 Z2330 77),Z6572,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7308 u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z139,Z3616,Z7593,Z139⟩,⟨Z993,Z5105,Z993,Z993⟩,⟨Z1854,Z6025,Z1854,Z1854⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z6828 u85 85),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨(R Z298 u69 69),Z3863,Z7775,(R Z298 u69 69)⟩,⟨Z1199,Z5353,Z1199,Z1199⟩,⟨Z1996,Z6178,Z1996,Z1996⟩,⟨(R (R Z2813 u51 51) u53 53),Z6994,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z501,Z4758,Z501,Z501⟩,⟨(R u96 Z1450 96),Z5548,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u122 Z2170 122),Z6424,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u123 Z3086 123),Z7137,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨(R u77 Z702 77),Z4930,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1651 96),Z5792,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2362 48),Z6616,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3353,Z7355,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z177,Z3654,Z7617,Z177⟩,⟨Z1036,Z5198,Z1036,Z1036⟩,⟨(R (R Z1892 u33 33) u53 53),Z6061,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2628,Z6869,Z2628,Z2628⟩⟩,⟨⟨Z335,Z3976,Z335,Z335⟩,⟨(R u96 Z1244 96),Z5388,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2022,Z6232,Z2022,Z2022⟩,⟨Z2864,Z7039,Z2864,Z2864⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4780,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5579,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u123 Z2223 123),(R Z6465 u85 85),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3140,Z7159,Z3140,Z3140⟩⟩,⟨⟨(R u77 Z764 77),Z4960,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5832,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z6700,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3418,Z7496,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z193,Z3733,(R Z7656 u85 85),Z193⟩,⟨Z1121,Z5231,Z1121,Z1121⟩,⟨Z1948,Z6098,Z1948,Z1948⟩,⟨Z2680,Z6909,Z2680,Z2680⟩⟩,⟨⟨Z360,Z4176,Z360,Z360⟩,⟨(R u89 Z1338 89),Z5427,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2050 48),Z6349,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 Z2986 122),Z7082,(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨(R Z564 u73 73),Z4859,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1561 96),Z5669,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2261 48),Z6536,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u122 Z3202 122),(R Z7232 u85 85),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5001,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1770,Z5866,Z1770,Z1770⟩,⟨(R u48 Z2462 48),Z6742,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3460,Z7527,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3521,(R Z7569 u85 85),(R u65 Z71 65)⟩,⟨Z968,Z5059,Z968,Z968⟩,⟨Z1828,Z5990,Z1828,Z1828⟩,⟨(R u112 Z2487 112),Z6810,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z286,Z3827,Z7743,Z286⟩,⟨Z1164,Z5326,Z1164,Z1164⟩,⟨Z1973,Z6142,Z1973,Z1973⟩,⟨Z2782,Z6964,Z2782,Z2782⟩⟩,⟨⟨Z471,Z4737,Z471,Z471⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5503,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6388,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u123 (R Z3047 u121 121) 123),(R Z7111 u85 85),(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z4916,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u32 Z1634 32),Z5765,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u77 Z2336 77),Z6578,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3318,(R Z7320 u85 85),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z160,Z3632,Z7599,Z160⟩,⟨Z1015,Z5137,Z1015,Z1015⟩,⟨Z1863,Z6030,Z1863,Z1863⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6847,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z308,Z3873,Z7786,Z308⟩,⟨(R u32 Z1215 32),Z5362,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2007,(R Z6185 u85 85),Z2007,Z2007⟩,⟨Z2827,Z7004,Z2827,Z2827⟩⟩,⟨⟨Z505,Z4765,Z505,Z505⟩,⟨(R u96 Z1458 96),Z5558,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u122 Z2178 122),Z6432,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z3105,Z7141,Z3105,Z3105⟩⟩,⟨⟨(R u77 Z706 77),Z4940,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1655 96),Z5801,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),Z6632,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3375,Z7369,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z181,Z3661,Z7629,Z181⟩,⟨Z1040,Z5212,Z1040,Z1040⟩,⟨Z1911,Z6066,Z1911,Z1911⟩,⟨Z2648,Z6887,Z2648,Z2648⟩⟩,⟨⟨Z345,Z3996,Z345,Z345⟩,⟨(R u89 Z1281 89),Z5396,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2026,(R Z6245 u85 85),Z2026,Z2026⟩,⟨Z2870,Z7045,Z2870,Z2870⟩⟩,⟨⟨Z543,Z4789,Z543,Z543⟩,⟨(R u32 Z1533 32),Z5583,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u123 Z2229 123),(R Z6469 u85 85),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3147,(R Z7176 u85 85),Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4965,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1750,Z5836,Z1750,Z1750⟩,⟨(R u112 Z2429 112),Z6724,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3425,(R Z7503 u85 85),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3759,(R Z7662 u85 85),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1138,Z5248,Z1138,Z1138⟩,⟨Z1954,Z6106,Z1954,Z1954⟩,⟨(R u113 Z2718 113),(R Z6920 u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z378,Z4200,Z378,Z378⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5459,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u112 Z2065 112),(R Z6356 u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 Z2991 122),Z7087,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z590,Z4867,Z590,Z590⟩,⟨(R u96 Z1599 96),Z5692,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2275 112),Z6542,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3235,Z7256,Z3235,Z3235⟩⟩,⟨⟨Z922,Z5008,Z922,Z922⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5872,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2469 48),Z6757,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3488,Z7533,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3496,Z7540,(R u65 Z27 65)⟩,⟨(R Z932 u81 81),Z5025,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1809,Z5956,Z1809,Z1809⟩,⟨(R u112 Z2475 112),Z6793,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u5 Z250 5),Z3793,(R Z7669 u85 85),(R u5 Z250 5)⟩,⟨(R Z1143 u85 85),Z5271,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1959,Z6120,Z1959,Z1959⟩,⟨Z2748,Z6949,Z2748,Z2748⟩⟩,⟨⟨Z385,Z4276,Z385,Z385⟩,⟨Z1360,Z5476,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z6368,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 (R Z2996 u121 121) 122),Z7094,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z606,Z4900,Z606,Z606⟩,⟨(R u96 Z1604 96),Z5707,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2287 112),Z6554,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u123 Z3255 123),Z7267,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,(R Z7574 u85 85),(R u65 Z118 65)⟩,⟨(R Z984 u81 81),Z5072,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1845,Z6000,Z1845,Z1845⟩,⟨(R u113 Z2513 113),(R Z6819 u85 85),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z291,Z3832,Z7750,Z291⟩,⟨Z1184,Z5335,Z1184,Z1184⟩,⟨Z1978,Z6156,Z1978,Z1978⟩,⟨Z2787,(R Z6973 u85 85),Z2787,Z2787⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4746,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z5531,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2154,(R Z6404 u85 85),Z2154,Z2154⟩,⟨(R (R Z3073 u58 58) u59 59),Z7128,(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨Z671,Z4922,Z671,Z671⟩,⟨(R u96 Z1644 96),Z5781,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u77 Z2341 77),Z6597,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3333,(R Z7335 u85 85),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3641,Z7606,(R (R Z165 u2 2) u3 3)⟩,⟨Z1025,Z5164,Z1025,Z1025⟩,⟨Z1868,Z6045,Z1868,Z1868⟩,⟨(R u113 Z2605 113),Z6857,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u5 Z316 5),Z3878,Z7807,(R u5 Z316 5)⟩,⟨(R u96 Z1229 96),Z5374,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2015,Z6202,Z2015,Z2015⟩,⟨Z2838,Z7015,Z2838,Z2838⟩⟩,⟨⟨(R Z510 u73 73),Z4771,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u89 Z1499 89),Z5564,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2189,(R Z6456 u85 85),Z2189,Z2189⟩,⟨(R u57 Z3112 57),Z7148,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z742,Z4948,Z742,Z742⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5811,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2387 112),Z6656,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3394,Z7379,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z186,Z3688,(R Z7647 u85 85),Z186⟩,⟨(R (R Z1064 u17 17) u53 53),Z5218,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1924,Z6077,Z1924,Z1924⟩,⟨Z2673,Z6893,Z2673,Z2673⟩⟩,⟨⟨(R Z350 u69 69),Z4068,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5413,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2038 48),Z6267,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2879,Z7055,Z2879,Z2879⟩⟩,⟨⟨Z548,Z4819,Z548,Z548⟩,⟨(R u96 Z1548 96),Z5610,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u123 Z2235 123),(R Z6480 u85 85),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R Z3157 u121 121),(R Z7215 u85 85),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4973,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1757,Z5852,Z1757,Z1757⟩,⟨(R u112 Z2434 112),Z6734,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3434,(R Z7508 u85 85),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3503,Z7546,(R u65 Z64 65)⟩,⟨Z941,Z5051,Z941,Z941⟩,⟨Z1815,Z5964,Z1815,Z1815⟩,⟨(R u112 Z2479 112),Z6798,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z261,Z3811,(R Z7681 u85 85),Z261⟩,⟨Z1147,Z5308,Z1147,Z1147⟩,⟨Z1966,Z6130,Z1966,Z1966⟩,⟨(R (R Z2756 u50 50) u53 53),Z6953,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z392,Z4620,Z392,Z392⟩,⟨(R u89 Z1388 89),Z5480,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2084,Z6374,Z2084,Z2084⟩,⟨(R u123 Z3033 123),Z7099,(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨Z614,Z4904,Z614,Z614⟩,⟨(R u96 Z1608 96),Z5749,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2319 u13 13),Z6568,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7274,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,Z7590,(R u65 Z128 65)⟩,⟨Z989,Z5081,Z989,Z989⟩,⟨Z1850,Z6012,Z1850,Z1850⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z6823 u85 85),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨(R Z295 u69 69),Z3860,Z7769,(R Z295 u69 69)⟩,⟨(R Z1196 u85 85),Z5339,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1990,Z6168,Z1990,Z1990⟩,⟨Z2807,(R Z6978 u85 85),Z2807,Z2807⟩⟩,⟨⟨Z498,Z4752,Z498,Z498⟩,⟨(R u96 Z1440 96),Z5543,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 Z2165 122),Z6416,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R Z3078 u58 58),Z7132,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z694 u13 13),Z4927,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1648 96),Z5786,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2359 48),Z6604,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3341,(R Z7339 u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z174,Z3647,Z7612,Z174⟩,⟨Z1030,Z5192,Z1030,Z1030⟩,⟨Z1873,(R Z6053 u85 85),Z1873,Z1873⟩,⟨(R u123 (R u113 Z2615 113) 123),Z6863,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z332,Z3882,Z7823,Z332⟩,⟨(R u96 Z1238 96),Z5378,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2019,Z6218,Z2019,Z2019⟩,⟨Z2843,Z7026,Z2843,Z2843⟩⟩,⟨⟨Z522,Z4777,Z522,Z522⟩,⟨(R u77 Z1508 77),Z5575,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R Z2212 u59 59),(R Z6461 u85 85),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3121,Z7154,Z3121,Z3121⟩⟩,⟨⟨Z749,Z4957,Z749,Z749⟩,⟨Z1723,Z5815,Z1723,Z1723⟩,⟨(R u48 Z2405 48),Z6673,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3412,Z7493,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z190,Z3708,(R Z7653 u85 85),Z190⟩,⟨Z1105,Z5226,Z1105,Z1105⟩,⟨Z1936,Z6084,Z1936,Z1936⟩,⟨Z2677,Z6897,Z2677,Z2677⟩⟩,⟨⟨Z356,Z4160,Z356,Z356⟩,⟨(R u89 Z1335 89),Z5417,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2045 48),Z6276,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2891,Z7061,Z2891,Z2891⟩⟩,⟨⟨(R Z560 u73 73),Z4839,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1558 96),Z5649,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2254 48),(R Z6492 u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u122 Z3189 122),(R Z7229 u85 85),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z894,Z4980,Z894,Z894⟩,⟨Z1762,Z5863,Z1762,Z1762⟩,⟨(R u48 Z2457 48),Z6739,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3454,Z7524,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3512,Z7560,(R u65 Z68 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5056,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1820,(R Z5981 u85 85),Z1820,Z1820⟩,⟨(R u112 Z2483 112),Z6805,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z273 u2 2),Z3824,Z7740,(R Z273 u2 2)⟩,⟨Z1160,Z5318,Z1160,Z1160⟩,⟨Z1970,Z6136,Z1970,Z1970⟩,⟨Z2776,Z6961,Z2776,Z2776⟩⟩,⟨⟨Z404,Z4733,Z404,Z404⟩,⟨(R u89 Z1398 89),Z5493,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2130 u121 121),Z6384,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u123 Z3044 123),(R Z7108 u85 85),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R u77 Z648 77),Z4911,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1630 32),Z5759,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u77 Z2331 77),Z6574,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7312,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z141,Z3617,Z7596,Z141⟩,⟨Z999,Z5114,Z999,Z999⟩,⟨Z1856,Z6027,Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z6840,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3864,Z7776,Z300⟩,⟨(R Z1200 u85 85),Z5357,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2001,Z6180,Z2001,Z2001⟩,⟨Z2815,Z7000,Z2815,Z2815⟩⟩,⟨⟨Z502,Z4760,Z502,Z502⟩,⟨(R u96 Z1451 96),Z5550,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2171,Z6426,Z2171,Z2171⟩,⟨(R u123 Z3087 123),Z7138,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨(R u77 Z703 77),Z4931,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1652 96),Z5794,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),Z6628,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3355,Z7361,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z178,Z3656,Z7618,Z178⟩,⟨Z1037,Z5201,Z1037,Z1037⟩,⟨Z1899,Z6062,Z1899,Z1899⟩,⟨Z2645,Z6873,Z2645,Z2645⟩⟩,⟨⟨Z336,Z3980,Z336,Z336⟩,⟨(R u96 Z1245 96),Z5389,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2023,Z6238,Z2023,Z2023⟩,⟨Z2865,Z7040,Z2865,Z2865⟩⟩,⟨⟨(R Z535 u9 9),Z4781,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1530 32),Z5580,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2224,(R Z6466 u85 85),Z2224,Z2224⟩,⟨Z3141,Z7162,Z3141,Z3141⟩⟩,⟨⟨(R u77 Z765 77),Z4961,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5833,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2410 48),Z6718,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3420,Z7497,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3735,(R Z7659 u85 85),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1133,Z5233,Z1133,Z1133⟩,⟨Z1950,Z6100,Z1950,Z1950⟩,⟨(R u113 Z2708 113),Z6910,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,Z4184,Z366,Z366⟩,⟨(R u89 Z1339 89),Z5428,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2058 112),Z6352,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 Z2987 122),(R Z7083 u85 85),(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨Z565,Z4860,Z565,Z565⟩,⟨(R u32 Z1578 32),Z5671,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2269 112),Z6538,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3208,(R Z7237 u85 85),Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5002,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5869,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2464 48),Z6747,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3462,Z7530,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨Z87,Z3524,(R Z7570 u85 85),Z87⟩,⟨Z970,Z5063,Z970,Z970⟩,⟨Z1834,Z5992,Z1834,Z1834⟩,⟨(R u113 Z2506 113),Z6811,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z287,Z3828,Z7744,Z287⟩,⟨Z1167,Z5330,Z1167,Z1167⟩,⟨Z1974,Z6144,Z1974,Z1974⟩,⟨Z2783,Z6965,Z2783,Z2783⟩⟩,⟨⟨Z472,Z4740,Z472,Z472⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5505,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2136,Z6398,Z2136,Z2136⟩,⟨(R u123 (R Z3048 u121 121) 123),(R Z7112 u85 85),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z4917,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u32 Z1636 32),Z5767,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u77 Z2337 77),Z6580,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3320,Z7324,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z161,Z3633,Z7600,Z161⟩,⟨Z1018,Z5148,Z1018,Z1018⟩,⟨Z1864,Z6034,Z1864,Z1864⟩,⟨(R u113 Z2558 113),Z6848,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z309,Z3874,Z7790,Z309⟩,⟨(R u32 Z1216 32),Z5363,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2009,(R Z6186 u85 85),Z2009,Z2009⟩,⟨Z2834,Z7005,Z2834,Z2834⟩⟩,⟨⟨(R Z506 u73 73),Z4767,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1466,Z5560,Z1466,Z1466⟩,⟨(R u122 Z2179 122),Z6436,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u57 Z3106 57),Z7144,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u77 Z707 77),Z4941,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1656 96),Z5806,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2377 112),Z6633,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3384,Z7370,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z182,Z3668,(R Z7643 u85 85),Z182⟩,⟨Z1041,Z5213,Z1041,Z1041⟩,⟨(R Z1919 u69 69),Z6070,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6888,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z346,Z4008,Z346,Z346⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5404,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2027,(R Z6246 u85 85),Z2027,Z2027⟩,⟨Z2872,Z7046,Z2872,Z2872⟩⟩,⟨⟨Z544,Z4792,Z544,Z544⟩,⟨(R u32 Z1534 32),Z5584,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2230,(R Z6472 u85 85),Z2230,Z2230⟩,⟨(R Z3152 u121 121),Z7180,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4969,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1751,Z5837,Z1751,Z1751⟩,⟨(R u112 Z2430 112),Z6725,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3427,(R Z7504 u85 85),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3760,(R Z7663 u85 85),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1139,Z5257,Z1139,Z1139⟩,⟨Z1955,Z6108,Z1955,Z1955⟩,⟨(R u113 Z2719 113),Z6924,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z379,Z4212,Z379,Z379⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5464,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R u112 Z2067 112),Z6361,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 Z2992 122),Z7088,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z591,Z4872,Z591,Z591⟩,⟨(R u96 Z1600 96),Z5697,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2279 112),Z6544,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3236 u59 59),Z7257,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z923,Z5012,Z923,Z923⟩,⟨Z1796,Z5874,Z1796,Z1796⟩,⟨(R u48 Z2471 48),Z6763,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3489,Z7534,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3498,Z7541,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R Z933 u81 81),Z5027,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1812,Z5958,Z1812,Z1812⟩,⟨(R u112 Z2476 112),(R Z6794 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u5 Z251 5),Z3794,(R Z7673 u85 85),(R u5 Z251 5)⟩,⟨(R Z1144 u85 85),Z5272,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1960,(R Z6121 u85 85),Z1960,Z1960⟩,⟨Z2749,Z6950,Z2749,Z2749⟩⟩,⟨⟨Z386,Z4296,Z386,Z386⟩,⟨Z1368,Z5477,Z1368,Z1368⟩,⟨(R u112 Z2076 112),Z6370,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z7095 u85 85),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z611,Z4901,Z611,Z611⟩,⟨(R u96 Z1605 96),Z5728,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2295,Z6556,Z2295,Z2295⟩,⟨Z3261,Z7271,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,(R Z7577 u85 85),(R u65 Z125 65)⟩,⟨(R Z985 u81 81),Z5074,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1846,Z6002,Z1846,Z1846⟩,⟨(R u113 Z2516 113),(R Z6820 u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z292,Z3854,Z7758,Z292⟩,⟨Z1193,Z5336,Z1193,Z1193⟩,⟨Z1983,Z6165,Z1983,Z1983⟩,⟨Z2795,(R Z6974 u85 85),Z2795,Z2795⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4749,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1426 32),Z5534,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2159 u58 58),Z6410,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3074 u58 58) u59 59),Z7129,(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨Z689,Z4923,Z689,Z689⟩,⟨(R u96 Z1645 96),Z5782,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2342,Z6598,Z2342,Z2342⟩,⟨Z3335,(R Z7336 u85 85),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3642,Z7607,(R Z166 u3 3)⟩,⟨Z1027,Z5171,Z1027,Z1027⟩,⟨Z1869,Z6046,Z1869,Z1869⟩,⟨(R u123 (R u113 Z2612 113) 123),Z6858,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z320,Z3879,Z7811,Z320⟩,⟨(R u96 Z1232 96),Z5375,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2016,Z6206,Z2016,Z2016⟩,⟨Z2839,Z7016,Z2839,Z2839⟩⟩,⟨⟨Z512,Z4773,Z512,Z512⟩,⟨(R u77 Z1502 77),Z5565,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2193,(R Z6457 u85 85),Z2193,Z2193⟩,⟨Z3115,Z7151,Z3115,Z3115⟩⟩,⟨⟨(R Z745 u13 13),Z4952,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5812,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2389 112),Z6660,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3395,(R Z7489 u85 85),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z187,Z3699,(R Z7648 u85 85),Z187⟩,⟨Z1095,Z5220,Z1095,Z1095⟩,⟨Z1930,Z6078,Z1930,Z1930⟩,⟨Z2674,Z6894,Z2674,Z2674⟩⟩,⟨⟨(R Z352 u69 69),Z4080,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1307,Z5414,Z1307,Z1307⟩,⟨(R u48 Z2039 48),Z6269,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2885,(R Z7056 u85 85),Z2885,Z2885⟩⟩,⟨⟨Z555,Z4820,Z555,Z555⟩,⟨(R u96 Z1549 96),Z5621,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2237,(R Z6489 u85 85),Z2237,Z2237⟩,⟨Z3158,Z7219,Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4974,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1759,Z5857,Z1759,Z1759⟩,⟨(R u112 Z2435 112),Z6735,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3437,(R Z7511 u85 85),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3505,Z7547,(R u65 Z65 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z5053,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1817,Z5966,Z1817,Z1817⟩,⟨(R u112 Z2480 112),Z6799,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z262,Z3813,(R Z7684 u85 85),Z262⟩,⟨Z1148,Z5309,Z1148,Z1148⟩,⟨Z1967,Z6132,Z1967,Z1967⟩,⟨(R (R Z2757 u50 50) u53 53),Z6955,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z395,Z4716,Z395,Z395⟩,⟨(R u89 Z1389 89),Z5484,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u57 Z2086 57),Z6376,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u123 Z3034 123),Z7100,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z616,Z4905,Z616,Z616⟩,⟨(R u32 Z1627 32),Z5750,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2326,Z6569,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7286,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,Z7591,(R u65 Z129 65)⟩,⟨Z990,Z5082,Z990,Z990⟩,⟨Z1852,Z6014,Z1852,Z1852⟩,⟨(R u113 Z2551 113),(R Z6824 u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3861,Z7770,(R Z296 u69 69)⟩,⟨(R Z1197 u85 85),Z5342,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1993,Z6170,Z1993,Z1993⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6981 u85 85),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z499,Z4753,Z499,Z499⟩,⟨(R u96 Z1444 96),Z5545,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2167,Z6418,Z2167,Z2167⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7133,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨(R Z695 u13 13),Z4928,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1649 96),Z5787,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2360 48),Z6608,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3351,(R Z7342 u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z175,Z3649,Z7613,Z175⟩,⟨Z1031,Z5194,Z1031,Z1031⟩,⟨(R u5 Z1875 5),(R Z6054 u85 85),(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R u123 (R u113 Z2616 113) 123),Z6864,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z333,Z3884,Z7836,Z333⟩,⟨(R u96 Z1241 96),Z5381,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2020,Z6220,Z2020,Z2020⟩,⟨Z2861,Z7030,Z2861,Z2861⟩⟩,⟨⟨Z531,Z4778,Z531,Z531⟩,⟨(R u89 (R u77 Z1511 77) 89),Z5576,(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨(R u123 Z2218 123),(R Z6462 u85 85),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z3133,Z7157,Z3133,Z3133⟩⟩,⟨⟨(R u77 Z761 77),Z4958,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5816,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6676,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3413,Z7494,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z191,Z3710,(R Z7654 u85 85),Z191⟩,⟨Z1114,Z5228,Z1114,Z1114⟩,⟨Z1941,Z6085,Z1941,Z1941⟩,⟨Z2678,Z6900,Z2678,Z2678⟩⟩,⟨⟨Z357,Z4168,Z357,Z357⟩,⟨(R u89 Z1336 89),Z5422,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u48 Z2047 48),Z6280,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2892,Z7062,Z2892,Z2892⟩⟩,⟨⟨(R Z561 u73 73),Z4848,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1559 96),Z5652,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2255 48),Z6533,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u122 Z3191 122),(R Z7230 u85 85),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4981,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1763,Z5864,Z1763,Z1763⟩,⟨(R u48 Z2458 48),Z6740,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3455,Z7525,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3515,Z7563,(R u65 Z69 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5057,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1821,(R Z5982 u85 85),Z1821,Z1821⟩,⟨(R u112 Z2484 112),(R Z6806 u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z284,Z3825,Z7741,Z284⟩,⟨Z1161,Z5323,Z1161,Z1161⟩,⟨Z1971,Z6138,Z1971,Z1971⟩,⟨Z2780,Z6962,Z2780,Z2780⟩⟩,⟨⟨Z405,Z4734,Z405,Z405⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5499,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6385,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u123 Z3045 123),(R Z7109 u85 85),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨(R u77 Z654 77),Z4913,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1632 32),Z5760,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2332,Z6576,Z2332,Z2332⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7315,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3618,Z7597,Z158⟩,⟨Z1005,Z5117,Z1005,Z1005⟩,⟨Z1858,Z6028,Z1858,Z1858⟩,⟨(R u113 Z2555 113),Z6841,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u5 Z302 5),Z3866,Z7777,(R u5 Z302 5)⟩,⟨(R u32 Z1209 32),Z5359,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2004,Z6182,Z2004,Z2004⟩,⟨Z2817,Z7001,Z2817,Z2817⟩⟩,⟨⟨Z503,Z4762,Z503,Z503⟩,⟨(R u96 Z1456 96),Z5555,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u122 Z2172 122),Z6428,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u123 Z3088 123),Z7139,(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨(R u77 Z704 77),Z4933,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u96 Z1653 96),Z5795,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),Z6629,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3357,Z7362,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z179,Z3658,Z7622,Z179⟩,⟨Z1038,Z5202,Z1038,Z1038⟩,⟨Z1900,Z6064,Z1900,Z1900⟩,⟨Z2646,Z6877,Z2646,Z2646⟩⟩,⟨⟨Z343,Z3984,Z343,Z343⟩,⟨(R u96 Z1247 96),Z5393,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2024,Z6242,Z2024,Z2024⟩,⟨Z2866,(R Z7041 u85 85),Z2866,Z2866⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4782,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5581,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u123 Z2225 123),(R Z6467 u85 85),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3145,Z7166,Z3145,Z3145⟩⟩,⟨⟨Z775,Z4962,Z775,Z775⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5834,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R Z6719 u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3422,Z7500,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3739,(R Z7660 u85 85),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1134,Z5234,Z1134,Z1134⟩,⟨Z1951,Z6102,Z1951,Z1951⟩,⟨(R u113 Z2712 113),Z6911,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z374,Z4188,Z374,Z374⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5430,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u112 Z2061 112),(R Z6353 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 Z2988 122),Z7085,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z567,Z4861,Z567,Z567⟩,⟨(R u32 Z1580 32),Z5679,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2273 112),Z6540,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,Z7249,Z3211,Z3211⟩⟩,⟨⟨Z920,Z5004,Z920,Z920⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5870,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),(R Z6752 u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3463,Z7531,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3531,(R Z7571 u85 85),(R u65 Z115 65)⟩,⟨Z972,Z5065,Z972,Z972⟩,⟨Z1839,Z5994,Z1839,Z1839⟩,⟨(R u113 Z2507 113),Z6812,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z288,Z3829,Z7747,Z288⟩,⟨Z1172,Z5332,Z1172,Z1172⟩,⟨Z1975,Z6148,Z1975,Z1975⟩,⟨Z2784,Z6966,Z2784,Z2784⟩⟩,⟨⟨Z475,Z4741,Z475,Z475⟩,⟨(R u123 Z1404 123),Z5506,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2143,Z6400,Z2143,Z2143⟩,⟨(R u123 (R Z3049 u121 121) 123),(R Z7113 u85 85),(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4919,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u32 Z1637 32),Z5775,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2338,Z6584,Z2338,Z2338⟩,⟨Z3324,Z7331,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3635,Z7601,(R (R Z162 u2 2) u3 3)⟩,⟨Z1019,Z5150,Z1019,Z1019⟩,⟨Z1865,Z6036,Z1865,Z1865⟩,⟨(R u113 Z2602 113),Z6849,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z310,Z3875,Z7797,Z310⟩,⟨(R u32 Z1218 32),Z5369,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2010,(R Z6188 u85 85),Z2010,Z2010⟩,⟨Z2835,Z7008,Z2835,Z2835⟩⟩,⟨⟨(R Z507 u73 73),Z4768,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1481,Z5561,Z1481,Z1481⟩,⟨(R u122 Z2181 122),Z6448,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨Z3108,Z7145,Z3108,Z3108⟩⟩,⟨⟨Z723,Z4942,Z723,Z723⟩,⟨(R u96 Z1657 96),Z5807,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2378 112),Z6636,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3385,Z7371,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z183,Z3672,(R Z7644 u85 85),Z183⟩,⟨Z1044,Z5215,Z1044,Z1044⟩,⟨(R Z1920 u69 69),Z6072,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6889 u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z347 u69 69),Z4052,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5408,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2028,(R Z6248 u85 85),Z2028,Z2028⟩,⟨Z2873,Z7047,Z2873,Z2873⟩⟩,⟨⟨Z545,Z4803,Z545,Z545⟩,⟨(R u32 Z1535 32),Z5585,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u123 Z2231 123),(R Z6473 u85 85),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R Z3153 u121 121),(R Z7203 u85 85),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4970,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1753,Z5848,Z1753,Z1753⟩,⟨(R u112 Z2431 112),Z6730,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3428,(R Z7505 u85 85),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3761,(R Z7666 u85 85),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1140,Z5258,Z1140,Z1140⟩,⟨Z1956,Z6113,Z1956,Z1956⟩,⟨(R u113 Z2724 113),Z6925,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z380,Z4216,Z380,Z380⟩,⟨(R u122 Z1348 122),Z5469,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u112 Z2070 112),Z6362,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7089,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z593,Z4874,Z593,Z593⟩,⟨(R u96 Z1601 96),Z5702,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2281 112),Z6546,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u123 Z3248 123),Z7258,(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩,⟨⟨Z926,Z5014,Z926,Z926⟩,⟨Z1798,Z5922,Z1798,Z1798⟩,⟨(R u112 Z2472 112),(R Z6767 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3491,Z7535,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36530 ok36530)
