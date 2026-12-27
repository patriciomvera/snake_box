import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s25208 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 693629111956094984) (lf 1138821) (lf 1138821)) (node (lf 11879653521) (lf 107756703334420) (lf 11879653521) (lf 11879653521)) (node (lf 120410684874907) (lf 111057922768934) (lf 120410684874907) (lf 120410684874907)) (lf 3482023)) (node (node (lf 7527046286980775231620) (lf 909801898767892488) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 67623924883483) (lf 1098960780235456534) (lf 67623924883483) (lf 67623924883483)) (node (lf 140203907735727) (lf 1071972167417741362) (lf 140203907735727) (lf 140203907735727)) (lf 1116982328255512604)) (node (node (lf 12349284488) (lf 909804095509184524) (lf 12349284488) (lf 12349284488)) (node (lf 918844288368394372) (lf 891797393312727066) (lf 918844288368394372) (lf 918844288368394372)) (lf 9372081034555501134042) (lf 954870335600754742)) (node (node (lf 22542605918217) (lf 891790796242894862) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 882795694166409252) (lf 1728595) (lf 1728595)) (lf 3227943) (lf 78073982926862))) (node (node (node (lf 882795696314450053) (lf 7305649318299359805448) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 134702859460773) (lf 945866977925742612) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376087631) (lf 1126030756914511910) (lf 6376087631) (lf 6376087631)) (lf 3416479)) (node (node (lf 927837191354310794) (lf 9076897037348888281096) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685107381) (lf 9076680872263355498518) (lf 12685107381) (lf 12685107381)) (node (lf 16846332147) (lf 9076707919149887209540) (lf 16846332147) (lf 16846332147)) (lf 927848736896958504)) (node (node (lf 15944730714125) (lf 891789699281633292) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490512009) (lf 891797395863027738) (lf 13490512009) (lf 13490512009)) (lf 69827243729007) (lf 954875282128011340)) (node (node (lf 26941055131661) (lf 9002902898769591320590) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327135158293) (lf 9076707901557701165092) (lf 64327135158293) (lf 64327135158293)) (lf 3522863) (lf 630578717441228808))) (node (node (node (lf 110510650499205) (lf 1107960283042988040) (lf 110510650499205) (lf 110510650499205)) (node (lf 135802505322647) (lf 8781343815899115896854) (lf 135802505322647) (lf 135802505322647)) (node (lf 958533) (lf 945864778902454314) (lf 958533) (lf 958533)) (lf 918823943845543952)) (node (node (lf 14161240211) (lf 675616912469835788) (lf 14161240211) (lf 14161240211)) (node (lf 8523341879) (lf 9224443976037650251798) (lf 8523341879) (lf 8523341879)) (node (lf 2023543) (lf 9224281872839343685702) (lf 2023543) (lf 2023543)) (lf 981891932693938220)) (node (node (lf 105014032031895) (lf 7305586271203111387150) (lf 105014032031895) (lf 105014032031895)) (node (lf 44535388921869) (lf 90163309232164) (lf 44535388921869) (lf 44535388921869)) (lf 1056881) (lf 981902377450422358)) (node (node (lf 103365905588364) (lf 738675003700232212) (lf 103365905588364) (lf 103365905588364)) (node (lf 103367511432038939215052822) (lf 111055640805414) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3227973) (lf 7305550239107557474312))) (node (node (node (lf 13624369291) (lf 1125974681821003784) (lf 13624369291) (lf 13624369291)) (node (lf 12416622761) (lf 82466727837718) (lf 12416622761) (lf 12416622761)) (node (lf 7584194637) (lf 945863679390810162) (lf 7584194637) (lf 7584194637)) (lf 981891931351760920)) (node (node (lf 118208171548823) (lf 7305649320498383061004) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564857) (lf 882790193923670042) (lf 1564857) (lf 1564857)) (node (lf 13872528070710125068344) (lf 9224480033421971603530) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 900818892459933748)) (node (node (lf 3557105701) (lf 7748371179367729233934) (lf 3557105701) (lf 3557105701)) (node (lf 100949364644900102929432590) (lf 1071946878649974820) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3408153) (lf 9297996769550045495326)) (node (node (lf 130854635823246) (lf 1098968476816801812) (lf 130854635823246) (lf 130854635823246)) (node (lf 8120901657) (lf 891820483057057830) (lf 8120901657) (lf 8120901657)) (lf 3227987) (lf 74774038609928)))) (node (node (node (node (lf 1204363) (lf 7305604282303086018568) (lf 1204363) (lf 1204363)) (node (lf 32439284441139) (lf 134148203626516) (lf 32439284441139) (lf 32439284441139)) (node (lf 1794261) (lf 1126010965704917030) (lf 1794261) (lf 1794261)) (lf 3408249)) (node (node (lf 3154370575) (lf 9224281838754483224584) (lf 3154370575) (lf 3154370575)) (node (lf 137451705696443) (lf 909809593067388950) (lf 137451705696443) (lf 137451705696443)) (node (lf 1144046262788374734) (lf 1126034055449444402) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 810737553727979550)) (node (node (lf 50031738724379) (lf 882782497342373900) (lf 50031738724379) (lf 50031738724379)) (node (lf 47834058006599) (lf 1098962979258777626) (lf 47834058006599) (lf 47834058006599)) (lf 2072701) (lf 981891933365026870)) (node (node (lf 97318121808009) (lf 78072573739022) (lf 97318121808009) (lf 97318121808009)) (node (lf 185823505580115) (lf 9224254832549881741348) (lf 185823505580115) (lf 185823505580115)) (lf 3506473) (lf 1125984577425514522))) (node (node (node (lf 581641) (lf 8781388844198808289288) (lf 581641) (lf 581641)) (node (lf 134153036538020) (lf 130849266565140) (lf 134153036538020) (lf 134153036538020)) (node (lf 6375989279) (lf 107756703334442) (lf 6375989279) (lf 6375989279)) (lf 3539325)) (node (node (lf 82209907356971112272592904) (lf 6051171644292049518604) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12685058221) (lf 8781541974282720559126) (lf 12685058221) (lf 12685058221)) (node (lf 16846315731) (lf 9002956971651933814852) (lf 16846315731) (lf 16846315731)) (lf 981891932425502760)) (node (node (lf 10478020867438799962124) (lf 1098955282677858316) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 50033081294923) (lf 9224263834251578359834) (lf 50033081294923) (lf 50033081294923)) (lf 115457138711701987074490430) (lf 1135019267223158860)) (node (node (lf 33538124898317) (lf 9224281842053018107918) (lf 33538124898317) (lf 33538124898317)) (node (lf 134704470319301) (lf 9002956954059747770404) (lf 134704470319301) (lf 134704470319301)) (lf 3277107) (lf 7453115184498247565320))) (node (node (node (lf 110512261177481) (lf 891787497708011528) (lf 110512261177481) (lf 110512261177481)) (node (lf 135252682399894) (lf 738672805079711766) (lf 135252682399894) (lf 135252682399894)) (node (lf 16712081577) (lf 945866977925742634) (lf 16712081577) (lf 16712081577)) (lf 963877532305375248)) (node (node (lf 46732801187861) (lf 693631310979350540) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325111) (lf 738675004639838234) (lf 12819325111) (lf 12819325111)) (node (lf 1684415537855774774) (lf 9224317901636362715206) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 810743601377476654)) (node (node (lf 87421510402190) (lf 6051225688587089690638) (lf 87421510402190) (lf 87421510402190)) (node (lf 59928551661581) (lf 945846087204519972) (lf 59928551661581) (lf 59928551661581)) (lf 3514795) (lf 1144031966183538774)) (node (node (lf 61026184060971) (lf 882790193923571732) (lf 61026184060971) (lf 61026184060971)) (node (lf 135804116066455) (lf 134148203560998) (lf 135804116066455) (lf 135804116066455)) (lf 3211591) (lf 8781289765007005958152))) (node (node (node (lf 42334217805837) (lf 882780301003620360) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622825) (lf 945838390623125526) (lf 16711622825) (lf 16711622825)) (node (lf 8389501005) (lf 1107993268392067122) (lf 8389501005) (lf 8389501005)) (lf 774708756574732316)) (node (node (lf 118209782210711) (lf 8781388846397831544844) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515697) (lf 84669643407386) (lf 1515697) (lf 1515697)) (node (lf 2056315) (lf 1108019656671527020) (lf 2056315) (lf 2056315)) (lf 954870335466537012)) (node (node (lf 810742502202319010) (lf 9224110705267177717774) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 131405532684431) (lf 882795691481907236) (lf 131405532684431) (lf 131405532684431)) (lf 3277083) (lf 8043618181331607306286)) (node (node (lf 3288719377) (lf 107756703236116) (lf 3288719377) (lf 3288719377)) (node (lf 52232909905947) (lf 1071964470836232230) (lf 52232909905947) (lf 52232909905947)) (lf 3359063) (lf 1125974681820758024)))) (node (node (node (node (lf 1597587) (lf 8781343808202534502408) (lf 1597587) (lf 1597587)) (node (lf 1482805) (lf 1071964470836232212) (lf 1482805) (lf 1482805)) (node (lf 1745101) (lf 1108000964973576230) (lf 1745101) (lf 1745101)) (lf 3187075)) (node (node (lf 113810124972175) (lf 9076743914961557405704) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094124085) (lf 1107967979624480790) (lf 4094124085) (lf 4094124085)) (node (lf 13577380161132323242064) (lf 8781541999571487998020) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 927848736225869854)) (node (node (lf 87421711769747) (lf 1125976880844259340) (lf 87421711769747) (lf 87421711769747)) (node (lf 118211393167559) (lf 7748515301152875118618) (lf 118211393167559) (lf 118211393167559)) (lf 14020102025499227553852) (lf 954870335869190202)) (node (node (lf 11342749833) (lf 882783599538503694) (lf 11342749833) (lf 11342749833)) (node (lf 8929206034056162730178) (lf 8781541981979301953572) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3244331) (lf 7248068641))) (node (node (node (lf 319511) (lf 74770146443272) (lf 319511) (lf 319511)) (node (lf 34638307680295) (lf 6051225692985136201750) (lf 34638307680295) (lf 34638307680295)) (node (lf 1925315) (lf 891820483057057834) (lf 1925315) (lf 1925315)) (lf 3539327)) (node (node (lf 97316511015053) (lf 8781289767206029213708) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091053) (lf 8781559988681230073878) (lf 16980091053) (lf 16980091053)) (node (lf 8389566517) (lf 1098986069003436100) (lf 8389566517) (lf 8389566517)) (lf 837764099630121004)) (node (node (lf 12684861595) (lf 78067875872782) (lf 12684861595) (lf 12684861595)) (node (lf 120410416455883) (lf 945840591391571994) (lf 120410416455883) (lf 120410416455883)) (lf 140204310388927) (lf 981897981551394894)) (node (node (lf 59926403915789) (lf 9003083042754686468110) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106587207) (lf 1107975676206350372) (lf 48934106587207) (lf 48934106587207)) (lf 3350935) (lf 9224002615577585745928))) (node (node (node (lf 900812294115631236) (lf 1107960283043020808) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3825639465) (lf 7453223278585886048278) (lf 3825639465) (lf 3825639465)) (node (lf 16644964520) (lf 115455969345578) (lf 16644964520) (lf 16644964520)) (lf 810737553325326360)) (node (node (lf 1243039680132513813) (lf 7453178237092054122508) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819292335) (lf 7748371185964799000602) (lf 12819292335) (lf 12819292335)) (node (lf 1144050661371822294) (lf 1126008766681940038) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 954870335063883822)) (node (node (lf 270367) (lf 693632415188598798) (lf 270367) (lf 270367)) (node (lf 13758931085) (lf 1107975676205776932) (lf 13758931085) (lf 13758931085)) (lf 3293453) (lf 1144034165206794330)) (node (node (lf 61026049810447) (lf 90162503909396) (lf 61026049810447) (lf 61026049810447)) (node (lf 135254360244374) (lf 108856349179942) (lf 135254360244374) (lf 135254360244374)) (lf 3244363) (lf 675614712372822024))) (node (node (node (lf 95117487743115) (lf 9224254817156718952456) (lf 95117487743115) (lf 95117487743115)) (node (lf 34638576115755) (lf 1107967979624382486) (lf 34638576115755) (lf 34638576115755)) (node (lf 1957999) (lf 108858899480626) (lf 1957999) (lf 1957999)) (lf 819744752848519196)) (node (node (lf 963870386419859607) (lf 76969169698828) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1663171) (lf 1125984577425555482) (lf 1663171) (lf 1663171)) (lf 69827243499579) (lf 981891933230809140)) (node (node (lf 30239724216359) (lf 909805195020779534) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071970524325265550) (lf 90167201644580) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3391773) (lf 9371783759039157452854)) (node (node (lf 7583703057) (lf 7248068628) (lf 7583703057) (lf 7583703057)) (node (lf 67626072629275) (lf 909835981346619430) (lf 67626072629275) (lf 67626072629275)) (lf 3539297) (lf 7231799291609604079624)))) (node (node (node (node (lf 13221568645) (lf 738665108229881864) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412517) (lf 945864778902454292) (lf 64324987412517) (lf 64324987412517)) (node (lf 1679517) (lf 135247849947174) (lf 1679517) (lf 1679517)) (lf 3309947)) (node (node (lf 783713206245908618) (lf 1107960283043561480) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107765) (lf 7748515298953851863062) (lf 8389107765) (lf 8389107765)) (node (lf 13577380161132188794928) (lf 7748542345840383574084) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 1134996726899245086)) (node (node (lf 8043492070650799079562) (lf 9002893890470824935436) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1646665) (lf 9076680874462378754074) (lf 1646665) (lf 1646665)) (lf 16980598973) (lf 981891933633462330)) (node (node (lf 163830319906859) (lf 9224254820455253835790) (lf 163830319906859) (lf 163830319906859)) (node (lf 1744981) (lf 7748542328248197529636) (lf 1744981) (lf 1744981)) (lf 3375405) (lf 630578715964833800))) (node (node (node (lf 1677860873) (lf 945830694041731080) (lf 1677860873) (lf 1677860873)) (node (lf 65425170161703) (lf 7231817313704694988822) (lf 65425170161703) (lf 65425170161703)) (node (lf 133056612024482) (lf 1071964470836232234) (lf 133056612024482) (lf 133056612024482)) (lf 774708755769425936)) (node (node (lf 96766755192968) (lf 882782497342128140) (lf 96766755192968) (lf 96766755192968)) (node (lf 4228341791) (lf 1098960780235997206) (lf 4228341791) (lf 4228341791)) (node (lf 1135043461982863572) (lf 9224480030123436720196) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 954857689941966892)) (node (node (lf 86440483642843358226989070) (lf 1125977980355641358) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8634004080183119200394) (lf 9003083049351756234778) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140204243271870) (lf 981901280086278228)) (node (node (lf 103915460010125) (lf 891795194289242132) (lf 103915460010125) (lf 103915460010125)) (node (lf 65426781003799) (lf 9224471005331995918372) (lf 65426781003799) (lf 65426781003799)) (lf 3473729) (lf 639585916427550728))) (node (node (node (lf 10403029131) (lf 909801896485994504) (lf 10403029131) (lf 10403029131)) (node (lf 12416639157) (lf 9002749780780306956310) (lf 12416639157) (lf 12416639157)) (node (lf 16846282987) (lf 137447141638186) (lf 16846282987) (lf 16846282987)) (lf 954852741401444376)) (node (node (lf 47832447049751) (lf 738667307253137420) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325167) (lf 9076536759274302636058) (lf 17114325167) (lf 17114325167)) (node (lf 1144050111280234678) (lf 1126010965705195594) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 1135002774548742190)) (node (node (lf 1351843) (lf 738668407570071566) (lf 1351843) (lf 1351843)) (node (lf 43435743043599) (lf 891802890870800420) (lf 43435743043599) (lf 43435743043599)) (lf 3490065) (lf 6346436645261274316816)) (node (node (lf 131404458745999) (lf 891802890870751252) (lf 131404458745999) (lf 131404458745999)) (node (lf 5973385289) (lf 130849266090022) (lf 5973385289) (lf 5973385289)) (lf 3359055) (lf 74769609424904))) (node (node (node (lf 112710479093893) (lf 8781541966586139164680) (lf 112710479093893) (lf 112710479093893)) (node (lf 67624193450027) (lf 909809593067323414) (lf 67624193450027) (lf 67624193450027)) (node (lf 1648386740299874350) (lf 111057922768946) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 954852741669879836)) (node (node (lf 84628054252200188107210760) (lf 1125976880844161036) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 5167980613) (lf 84669643440154) (lf 5167980613) (lf 5167980613)) (lf 140204713140467) (lf 1144013272338382900)) (node (node (lf 1324087980348211239) (lf 1098956382188912654) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5436448841) (lf 1125990074983792676) (lf 5436448841) (lf 5436448841)) (lf 3408159) (lf 9298140900131284402234)) (node (node (lf 16174686383) (lf 3355787284) (lf 16174686383) (lf 16174686383)) (node (lf 16846119115) (lf 1098987168514752550) (lf 16846119115) (lf 16846119115)) (lf 3342703) (lf 675614718144200712))))) (node (node (node (node (node (lf 1204357) (lf 693629112224530440) (lf 1204357) (lf 1204357)) (node (lf 16174686377) (lf 108856349179924) (lf 16174686377) (lf 16174686377)) (node (lf 138003407855771) (lf 1071967769371164710) (lf 138003407855771) (lf 138003407855771)) (lf 3506545)) (node (node (lf 1171471) (lf 8781559980984648679432) (lf 1171471) (lf 1171471)) (node (lf 138001394393243) (lf 1125982378402332694) (lf 138001394393243) (lf 138001394393243)) (node (lf 132507191861423) (lf 1126015363751493682) (lf 132507191861423) (lf 132507191861423)) (lf 1134996726765027356)) (node (node (lf 1269787) (lf 945832893065019404) (lf 1269787) (lf 1269787)) (node (lf 954873085387358340) (lf 909811792090644506) (lf 954873085387358340) (lf 954873085387358340)) (lf 9372081034555501134010) (lf 963870386754863158)) (node (node (lf 89462576903014139050622984) (lf 78072573673486) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 50033618231379) (lf 8781532974780047196196) (lf 50033618231379) (lf 50033618231379)) (lf 3260711) (lf 82465922490390))) (node (node (node (lf 122889) (lf 7453223270889304653832) (lf 122889) (lf 122889)) (node (lf 103366442524836) (lf 111057922768916) (lf 103366442524836) (lf 103366442524836)) (node (lf 6376087583) (lf 1108019656671526950) (lf 6376087583) (lf 6376087583)) (lf 3441021)) (node (node (lf 1187857) (lf 9224470989938833129480) (lf 1187857) (lf 1187857)) (node (lf 12685107373) (lf 9224254824853300346902) (lf 12685107373) (lf 12685107373)) (node (lf 16443662547) (lf 9224281871739832057924) (lf 16443662547) (lf 16443662547)) (lf 954855490918711336)) (node (node (lf 33537051025429) (lf 9224263826554996965388) (lf 33537051025429) (lf 33537051025429)) (node (lf 13490495625) (lf 8781541976481743814682) (lf 13490495625) (lf 13490495625)) (lf 69827243728991) (lf 981896879892283468)) (node (node (lf 59926672416811) (lf 9076689875064563744782) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135043605) (lf 9224281854147646013476) (lf 64327135043605) (lf 64327135043605)) (lf 3162419) (lf 630578717978099720))) (node (node (node (lf 110511187370117) (lf 1125974681820905480) (lf 110511187370117) (lf 110511187370117)) (node (lf 104465954168982) (lf 9002704744784033169430) (lf 104465954168982) (lf 104465954168982)) (node (lf 958501) (lf 108858899480618) (lf 958501) (lf 958501)) (lf 927848735286345744)) (node (node (lf 115459056910483) (lf 7305586270103599759372) (lf 115459056910483) (lf 115459056910483)) (node (lf 4228243487) (lf 9224470997635414523926) (lf 4228243487) (lf 4228243487)) (node (lf 69826975031351) (lf 8781596043866528170054) (lf 69826975031351) (lf 69826975031351)) (lf 1080958479508570156)) (node (node (lf 105014032031887) (lf 7748308128972945932302) (lf 105014032031887) (lf 105014032031887)) (node (lf 59928551710789) (lf 882795691481808932) (lf 59928551710789) (lf 59928551710789)) (lf 3350935) (lf 981902379597906006)) (node (node (lf 103365704188044) (lf 84664945688596) (lf 103365704188044) (lf 103365704188044)) (node (lf 135804116164807) (lf 115454224187430) (lf 135804116164807) (lf 135804116164807)) (lf 3260741) (lf 7453124191697502322696))) (node (node (node (lf 1155085) (lf 7305793433487435923464) (lf 1155085) (lf 1155085)) (node (lf 12416622745) (lf 882787994900414486) (lf 12416622745) (lf 12416622745)) (node (lf 7584194605) (lf 107759387836466) (lf 7584194605) (lf 7584194605)) (lf 1134996726496591896)) (node (node (lf 118209782161559) (lf 7453223273088327909388) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564849) (lf 891797393312628762) (lf 1564849) (lf 1564849)) (node (lf 16712130805) (lf 1098993765584830546) (lf 16712130805) (lf 16712130805)) (lf 918833290969448500)) (node (node (lf 3557138469) (lf 738668411462385678) (lf 3557138469) (lf 3557138469)) (node (lf 131405532717255) (lf 1098968476816850980) (lf 131405532717255) (lf 131405532717255)) (lf 3424537) (lf 7822338313941447966760)) (node (node (lf 1450033) (lf 1125990074983677972) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 909834881834975270) (lf 1794139) (lf 1794139)) (lf 3277139) (lf 1071931485487005704)))) (node (node (node (node (lf 1335435) (lf 7453178234893030866952) (lf 1335435) (lf 1335435)) (node (lf 168228903354419) (lf 891820483057057812) (lf 168228903354419) (lf 168228903354419)) (node (lf 1794253) (lf 115455969345574) (lf 1794253) (lf 1794253)) (lf 3424633)) (node (node (lf 43433863667727) (lf 945830695786921992) (lf 43433863667727) (lf 43433863667727)) (node (lf 137451571470490) (lf 82470620250134) (lf 137451571470490) (lf 137451571470490)) (node (lf 1144046262788374702) (lf 7453376426261984362564) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 837759151492251678)) (node (node (lf 1270046982769180699) (lf 891789696731332620) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 5839069255) (lf 1125984577425653786) (lf 5839069255) (lf 5839069255)) (lf 68727732084845) (lf 918836589504331834)) (node (node (lf 11879653541) (lf 7305793436785970806798) (lf 11879653541) (lf 11879653541)) (node (lf 185823505596499) (lf 7453376408669798318116) (lf 185823505596499) (lf 185823505596499)) (lf 3522857) (lf 1125984577896005658))) (node (node (node (lf 188431) (lf 9002749773083725561864) (lf 188431) (lf 188431)) (node (lf 1499191) (lf 134148204101652) (lf 1499191) (lf 1499191)) (node (lf 8523603999) (lf 108856349179946) (lf 8523603999) (lf 8523603999)) (lf 3359103)) (node (node (lf 82209907429036952849072140) (lf 639588115450806284) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058205) (lf 9002902903167637831702) (lf 12685058205) (lf 12685058205)) (node (lf 2007157) (lf 9076743947946906239044) (lf 2007157) (lf 2007157)) (lf 1134999476013858856)) (node (node (lf 10478020867438799912972) (lf 1125976880844734476) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 181424653697099) (lf 7748542322750639390746) (lf 181424653697099) (lf 181424653697099)) (lf 140204578889967) (lf 1144026466477916236)) (node (node (lf 59927477723179) (lf 945833994321805326) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443416773) (lf 9224317882944665042980) (lf 16443416773) (lf 16443416773)) (lf 3309875) (lf 7748263089678137262088))) (node (node (node (lf 110512261243017) (lf 909801896485928968) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515577) (lf 738672805616582678) (lf 1515577) (lf 1515577)) (node (lf 16174882985) (lf 111057922768938) (lf 16174882985) (lf 16174882985)) (lf 734172511369134104)) (node (node (lf 1243022086335823893) (lf 693631311247785996) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12819325103) (lf 7231862351899992031258) (lf 12819325103) (lf 12819325103)) (node (lf 140204444672215) (lf 1071965570348187718) (lf 140204444672215) (lf 140204444672215)) (lf 837765199141748782)) (node (node (lf 104464276209814) (lf 693632410490978318) (lf 104464276209814) (lf 104464276209814)) (node (lf 13758980293) (lf 90167201546276) (lf 13758980293) (lf 13758980293)) (lf 3547567) (lf 1117012567442522202)) (node (node (lf 34637770743847) (lf 891797393312530452) (lf 34637770743847) (lf 34637770743847)) (node (lf 135254360342726) (lf 135247849406502) (lf 135254360342726) (lf 135254360342726)) (lf 3424585) (lf 9002650693891923230728))) (node (node (node (lf 1207006483456327693) (lf 8781532959386884407304) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 16711622809) (lf 82470620151830) (lf 16711622809) (lf 16711622809)) (node (lf 8389500973) (lf 1126007667169984562) (lf 8389500973) (lf 8389500973)) (lf 783715955829489692)) (node (node (lf 819742003801809042) (lf 9002749775282748817420) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 104466222612656) (lf 1071941381091803162) (lf 104466222612656) (lf 104466222612656)) (node (lf 69827377979483) (lf 1126034055449444460) (lf 69827377979483) (lf 69827377979483)) (lf 963869287243235380)) (node (node (lf 774711505958748292) (lf 78068681326606) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 130855776895174) (lf 891802890870865956) (lf 130855776895174) (lf 130855776895174)) (lf 3293467) (lf 9371765743541136310324)) (node (node (lf 7583703087) (lf 108856349081620) (lf 7583703087) (lf 7583703087)) (node (lf 67626072694859) (lf 1098986069003108390) (lf 67626072694859) (lf 67626072694859)) (lf 3318163) (lf 6051207670890045292552)))) (node (node (node (node (lf 873787397950750852) (lf 9002704737087451774984) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 31339638579221) (lf 1107993268392067092) (lf 31339638579221) (lf 31339638579221)) (node (lf 2072789) (lf 1126015363751493670) (lf 2072789) (lf 2072789)) (lf 3219847)) (node (node (lf 113811198713999) (lf 9224317867551502254088) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124077) (lf 1125982378402398230) (lf 4094124077) (lf 4094124077)) (node (lf 13577380161132323242032) (lf 9002902928456405270596) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 963877533244899358)) (node (node (lf 102815008792731) (lf 7305793435686459179020) (lf 102815008792731) (lf 102815008792731)) (node (lf 113263121064130) (lf 882790196608270362) (lf 113263121064130) (lf 113263121064130)) (lf 14020102025498824900668) (lf 963872585778118714)) (node (node (lf 12416524425) (lf 8781532962685419290638) (lf 12416524425) (lf 12416524425)) (node (lf 8929188018558074372242) (lf 9002902910864219226148) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3260715) (lf 8657928230))) (node (node (node (lf 581655) (lf 882780298319020040) (lf 581655) (lf 581655)) (node (lf 65425170161715) (lf 693636808537489430) (lf 65425170161715) (lf 65425170161715)) (node (lf 1925283) (lf 909834881834975274) (lf 1925283) (lf 1925283)) (lf 734170311808974864)) (node (node (lf 97316511015049) (lf 693631310173995020) (lf 97316511015049) (lf 97316511015049)) (node (lf 1564735) (lf 945838392368316438) (lf 1564735) (lf 1564735)) (node (lf 68727329169461) (lf 1126007667170312260) (lf 68727329169461) (lf 68727329169461)) (lf 900814494413422636)) (node (node (lf 12684861581) (lf 882783596853755918) (lf 12684861581) (lf 12684861581)) (node (lf 129207314800843) (lf 9224317877447106904090) (lf 129207314800843) (lf 129207314800843)) (lf 140204511772910) (lf 1144027568137027662)) (node (node (lf 90673421238059478307651596) (lf 9224443971639603740686) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 65426915254355) (lf 1125990074984267812) (lf 65426915254355) (lf 65426915254355)) (lf 3375425) (lf 639585915219591176))) (node (node (node (lf 900812294652502148) (lf 1125974681820938248) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825639449) (lf 7748371183765775745046) (lf 3825639449) (lf 3825639449)) (node (lf 16107765928) (lf 1098993765584617514) (lf 16107765928) (lf 16107765928)) (lf 837759151089598488)) (node (node (lf 1237015) (lf 7748326142271943819276) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 738675008532152346) (lf 12819292319) (lf 12819292319)) (node (lf 1144050661371822262) (lf 9003083073541012045894) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 963877534318641198)) (node (node (lf 270365) (lf 9002704740385986658318) (lf 270365) (lf 270365)) (node (lf 112713499443340) (lf 1125990074983694372) (lf 112713499443340) (lf 112713499443340)) (lf 3326221) (lf 1135039058432458864)) (node (node (lf 61026049777679) (lf 90162772344852) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108003719927611542) (lf 111055640870950) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260747) (lf 693629111150739464))) (node (node (node (lf 86321394720901) (lf 7453376393276635529224) (lf 86321394720901) (lf 86321394720901)) (node (lf 34638576115739) (lf 1125982378402299926) (lf 34638576115739) (lf 34638576115739)) (node (lf 62129856700463) (lf 1071965570347876402) (lf 62129856700463) (lf 62129856700463)) (lf 837759151358033948)) (node (node (lf 963870386419851410) (lf 882782497342275596) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1728707) (lf 882790193923702810) (lf 1728707) (lf 1728707)) (lf 13946306041455445753914) (lf 1080962877555081268)) (node (node (lf 3154452519) (lf 945833992576614414) (lf 3154452519) (lf 3154452519)) (node (lf 5436465229) (lf 1071946878650040356) (lf 5436465229) (lf 5436465229)) (lf 3473693) (lf 7822338321638029361206)) (node (node (lf 11879702701) (lf 134148203528212) (lf 11879702701) (lf 11879702701)) (node (lf 14698569931) (lf 945864778902454310) (lf 14698569931) (lf 14698569931)) (lf 3211631) (lf 7305586267904576503816)))) (node (node (node (node (lf 11074117765) (lf 738665108498317320) (lf 11074117765) (lf 11074117765)) (node (lf 64324987412501) (lf 108858899480596) (lf 64324987412501) (lf 64324987412501)) (node (lf 2072733) (lf 137447141638182) (lf 2072733) (lf 2072733)) (lf 3342715)) (node (node (lf 927828394321764490) (lf 1125974681821478920) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4094009373) (lf 882787997585014806) (lf 4094009373) (lf 4094009373)) (node (lf 16175194289) (lf 909834884116725828) (lf 16175194289) (lf 16175194289)) (lf 774711505823563816)) (node (node (lf 8043618171440365453450) (lf 9224254819355742208012) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99135164195684672269221896) (lf 9224254827052323602458) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16980549821) (lf 1080966176089964602)) (node (node (lf 163831125213227) (lf 7748524301755060109326) (lf 163831125213227) (lf 163831125213227)) (node (lf 48933972369429) (lf 909817291930681380) (lf 48933972369429) (lf 48933972369429)) (lf 3457325) (lf 5534653800828964536328))) (node (node (node (lf 4899086345) (lf 74774038757384) (lf 4899086345) (lf 4899086345)) (node (lf 65424633159703) (lf 7305604289999667413014) (lf 65424633159703) (lf 65424633159703)) (node (lf 958573) (lf 1098986069003108394) (lf 958573) (lf 958573)) (lf 878297594512916496)) (node (node (lf 96766755176584) (lf 909804095509004300) (lf 96766755176584) (lf 96766755176584)) (node (lf 8523341883) (lf 1107967979624955926) (lf 8523341883) (lf 8523341883)) (node (lf 1135043461982863540) (lf 7748542346939895201862) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 954870334929666092)) (node (node (lf 86441664369572614550798358) (lf 6051207674188580175886) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8634058123378647646346) (lf 9076897047244492931098) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1056895) (lf 1117009268907638868)) (node (node (lf 846773498580074636) (lf 945838390622994452) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 65426780905495) (lf 3355787302) (lf 65426780905495) (lf 65426780905495)) (lf 3506497) (lf 639585916695986184))) (node (node (node (lf 13624254603) (lf 945830694041829384) (lf 13624254603) (lf 13624254603)) (node (lf 12416639145) (lf 9076536757075279380502) (lf 12416639145) (lf 12416639145)) (node (lf 16040943819) (lf 1126034055449444394) (lf 16040943819) (lf 16040943819)) (lf 954870333587488792)) (node (node (lf 87421443301523) (lf 738667307521572876) (lf 87421443301523) (lf 87421443301523)) (node (lf 17114325151) (lf 9224110711864247484442) (lf 17114325151) (lf 17114325151)) (node (lf 2039929) (lf 9003083075740035301450) (lf 2039929) (lf 2039929)) (lf 1135014320159031342)) (node (node (lf 1351717) (lf 7231862345302922264590) (lf 1351717) (lf 1351717)) (node (lf 61028197556239) (lf 909817289648717860) (lf 61028197556239) (lf 61028197556239)) (lf 3293461) (lf 8043618171436002656284)) (node (node (lf 104465417232526) (lf 909817289648668692) (lf 104465417232526) (lf 104465417232526)) (node (lf 8120901717) (lf 134148203626534) (lf 8120901717) (lf 8120901717)) (lf 3457359) (lf 882780298318872584))) (node (node (node (lf 6346382602072256233604) (lf 9002902895471056437256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32439015923739) (lf 945838390623158294) (lf 32439015923739) (lf 32439015923739)) (node (lf 140203907735787) (lf 1098989367538040882) (lf 140203907735787) (lf 140203907735787)) (lf 954870333855924252)) (node (node (lf 84628054252200188107194376) (lf 76969169731596) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 5704884293) (lf 1098962979258712090) (lf 5704884293) (lf 5704884293)) (lf 140204713140459) (lf 837769597188259894)) (node (node (lf 1384489) (lf 1107963581577871374) (lf 1384489) (lf 1384489)) (node (lf 7583965261) (lf 7305793448880598712356) (lf 7583965261) (lf 7583965261)) (lf 3490079) (lf 9371927876426256826426)) (node (node (lf 11879686313) (lf 107756703268884) (lf 11879686313) (lf 11879686313)) (node (lf 14698504347) (lf 1107994367903711270) (lf 14698504347) (lf 14698504347)) (lf 3375473) (lf 9002686722688942260232))))) (node (node (node (node (node (lf 1335429) (lf 693629112761401352) (lf 1335429) (lf 1335429)) (node (lf 16174686353) (lf 115454224252948) (lf 16174686353) (lf 16174686353)) (node (lf 138003407790235) (lf 1098989367538040870) (lf 138003407790235) (lf 138003407790235)) (lf 3211639)) (node (node (lf 25840603766799) (lf 9002920909869565952008) (lf 25840603766799) (lf 25840603766799)) (node (lf 138001528610971) (lf 882787994900512790) (lf 138001528610971) (lf 138001528610971)) (node (lf 140203773485263) (lf 134148204101682) (lf 140203773485263) (lf 140203773485263)) (lf 1144003926019784732)) (node (node (lf 32437673631771) (lf 76973062045708) (lf 32437673631771) (lf 32437673631771)) (node (lf 954875284410613892) (lf 945840589646479386) (lf 954875284410613892) (lf 954875284410613892)) (lf 9298289549712696230074) (lf 963877534855512118)) (node (node (lf 10920724719606218145828) (lf 882783596854001678) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1522266157846528083) (lf 9002893903664964468772) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3375401) (lf 82472029437974))) (node (node (node (lf 188425) (lf 7748371176069194350600) (lf 188425) (lf 188425)) (node (lf 134153036562613) (lf 1107996566926999572) (lf 134153036562613) (lf 134153036562613)) (node (lf 6376054815) (lf 1126034055449444390) (lf 6376054815) (lf 6376054815)) (lf 3473789)) (node (node (lf 9346855575561) (lf 9224479997138087886856) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107357) (lf 7748524306153106620438) (lf 12685107357) (lf 12685107357)) (node (lf 16846348531) (lf 945863681135755332) (lf 16846348531) (lf 16846348531)) (lf 954870334661230632)) (node (node (lf 85835946946058649289785356) (lf 909804097791148044) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 110514207752328) (lf 9002902905366661087258) (lf 110514207752328) (lf 110514207752328)) (lf 115457138711704186634616894) (lf 1080976071694614604)) (node (node (lf 24741897609229) (lf 9224263827654508593166) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916741) (lf 945846088949710884) (lf 14295916741) (lf 14295916741)) (lf 3195187) (lf 7231754255613330292744))) (node (node (node (lf 92919001391241) (lf 74770146476040) (lf 92919001391241) (lf 92919001391241)) (node (lf 135252682408119) (lf 9224065673668950442006) (lf 135252682408119) (lf 135252682408119)) (node (lf 565285) (lf 1098987168514752554) (lf 565285) (lf 565285)) (lf 954852740864573456)) (node (node (lf 29139004497941) (lf 675616917167456268) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341871) (lf 738675003834531866) (lf 8523341871) (lf 8523341871)) (node (lf 1684415537923153974) (lf 9002956972751445442630) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 1135001675037114412)) (node (node (lf 105014031999119) (lf 675618016679084046) (lf 105014031999119) (lf 105014031999119)) (node (lf 42336231399437) (lf 891802890870767652) (lf 42336231399437) (lf 42336231399437)) (lf 3449251) (lf 1080981571400237142)) (node (node (lf 1433647) (lf 84665214124052) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 7248101414) (lf 118211661586583) (lf 118211661586583)) (lf 3293509) (lf 7748272096877392019464))) (node (node (node (lf 24740957921293) (lf 7453367386077380771848) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622837) (lf 891795194289373206) (lf 16711622837) (lf 16711622837)) (node (lf 68727060930637) (lf 1071964470836232242) (lf 68727060930637) (lf 68727060930637)) (lf 734173611149213724)) (node (node (lf 100615985488019) (lf 7748371178268217606156) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548473) (lf 909811792090546202) (lf 1548473) (lf 1548473)) (node (lf 16712130745) (lf 1108000964973789266) (lf 16712130745) (lf 16712130745)) (lf 927840490224205876)) (node (node (lf 1315079681447624741) (lf 8781388847497343172622) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 113813078204559) (lf 1107975676205809700) (lf 113813078204559) (lf 113813078204559)) (lf 3490073) (lf 7527109346167288709164)) (node (node (lf 3288719405) (lf 2818883604) (lf 3288719405) (lf 3288719405)) (node (lf 52232909905995) (lf 945863679390810150) (lf 52232909905995) (lf 52232909905995)) (lf 3293523) (lf 1098953083653881864)))) (node (node (node (node (lf 1597579) (lf 7748326140072920563720) (lf 1597579) (lf 1597579)) (node (lf 168229171789875) (lf 945863679390810132) (lf 168229171789875) (lf 168229171789875)) (node (lf 2072795) (lf 1071972167417741350) (lf 2072795) (lf 2072795)) (lf 3449251)) (node (node (lf 113809185431691) (lf 8781596009781667708936) (lf 113809185431691) (lf 113809185431691)) (node (lf 137451705688218) (lf 1071939182068645910) (lf 137451705688218) (lf 137451705688218)) (node (lf 1080995317913600174) (lf 7748524331441874059332) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 878304192522305566)) (node (node (lf 1270064576834273307) (lf 909804095509250060) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 5839118407) (lf 7305793443383040573466) (lf 5839118407) (lf 5839118407)) (lf 14020102025499227619436) (lf 927843788759089210)) (node (node (lf 101716168319113) (lf 7453367389375915655182) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410953392339) (lf 7748524313849688014884) (lf 120410953392339) (lf 120410953392339)) (lf 3162411) (lf 891802890870751265))) (node (node (node (lf 319503) (lf 9224110701968642834440) (lf 319503) (lf 319503)) (node (lf 31339772796967) (lf 137447141638164) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084340326780502048) (lf 111055640870954) (lf 12987084340326780502048) (lf 12987084340326780502048)) (lf 3383707)) (node (node (lf 82209907429036952849072136) (lf 7231763265011608305676) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091061) (lf 9224263832052555104278) (lf 16980091061) (lf 16980091061)) (node (lf 68727597867093) (lf 9224317900536851087428) (lf 68727597867093) (lf 68727597867093)) (lf 783720904101576748)) (node (node (lf 103914386186381) (lf 9003083041655174840332) (lf 103914386186381) (lf 103914386186381)) (node (lf 181425459003467) (lf 909811794372542490) (lf 181425459003467) (lf 181425459003467)) (lf 140204578889919) (lf 954876383787122766)) (node (node (lf 59926403964941) (lf 1098956382189486094) (lf 59926403964941) (lf 59926403964941)) (node (lf 134154714497220) (lf 1071946878650515492) (lf 134154714497220) (lf 134154714497220)) (lf 3326259) (lf 630578721870413832))) (node (node (node (lf 756688309946753156) (lf 945830694041763848) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3825655849) (lf 7231862349700968775702) (lf 3825655849) (lf 3825655849)) (node (lf 16711753897) (lf 1098989367538040874) (lf 16711753897) (lf 16711753897)) (lf 756694357796782104)) (node (node (lf 1243039678521868309) (lf 693631311784656908) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12819325087) (lf 7305649328194964455450) (lf 12819325087) (lf 12819325087)) (node (lf 140204444672183) (lf 1098987168515063878) (lf 140204444672183) (lf 140204444672183)) (lf 918829992434565166)) (node (node (lf 104464276209806) (lf 7231817309306648477710) (lf 104464276209806) (lf 104464276209806)) (node (lf 112713566560397) (lf 1071946878649942052) (lf 112713566560397) (lf 112713566560397)) (lf 3178765) (lf 1135026963804553306)) (node (node (lf 25841409253391) (lf 84669643309076) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211594469526) (lf 137447141097510) (lf 118211594469526) (lf 118211594469526)) (lf 3162443) (lf 9076437670186895654920))) (node (node (node (lf 1207006484530069517) (lf 9002893888271801679880) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1531963) (lf 1071939182068547606) (lf 1531963) (lf 1531963)) (node (lf 7315497005) (lf 909835981346619442) (lf 7315497005) (lf 7315497005)) (lf 878297595318222876)) (node (node (lf 963857191877664914) (lf 9224110704167666089996) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1614019) (lf 1098962979258679322) (lf 1614019) (lf 1614019)) (node (lf 69827377979451) (lf 9224471046013926146158) (lf 69827377979451) (lf 69827377979451)) (lf 963877534721294388)) (node (node (lf 810740302977712260) (lf 882783596853903374) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 113813011087502) (lf 909817289648783396) (lf 113813011087502) (lf 113813011087502)) (lf 3326235) (lf 7600896327959819272246)) (node (node (lf 3288703017) (lf 111055640772628) (lf 3288703017) (lf 3288703017)) (node (lf 50033349713947) (lf 1107993268392067110) (lf 50033349713947) (lf 50033349713947)) (lf 3490145) (lf 675614713446580232)))) (node (node (node (node (lf 9463472261) (lf 9076491713382424199176) (lf 9463472261) (lf 9463472261)) (node (lf 33538661834773) (lf 1126007667169984532) (lf 33538661834773) (lf 33538661834773)) (node (lf 1745053) (lf 130849266565158) (lf 1745053) (lf 1745053)) (lf 3244411)) (node (node (lf 113810124955787) (lf 1071931485487726600) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094124061) (lf 7305793441184017317910) (lf 4094124061) (lf 4094124061)) (node (lf 111225898279995991998988336) (lf 9076689904751377694788) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 981874339568369694)) (node (node (lf 120409073901723) (lf 7748515293456293724172) (lf 120409073901723) (lf 120409073901723)) (node (lf 117661167575234) (lf 8781532969282489057306) (lf 117661167575234) (lf 117661167575234)) (lf 16980599029) (lf 963877535123947578)) (node (node (lf 828759099802157192) (lf 9002893891570336563214) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8929206032956583854226) (lf 9076689887159191650340) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3309867) (lf 137447141163041))) (node (node (node (lf 581671) (lf 891787497707978760) (lf 581671) (lf 581671)) (node (lf 65424633258023) (lf 693636808805924886) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990851) (lf 945863679390810154) (lf 1990851) (lf 1990851)) (lf 734172510832263184)) (node (node (lf 97316510998665) (lf 738667307118788620) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228341815) (lf 9002956946363166375958) (lf 4228341815) (lf 4228341815)) (node (lf 139104933028021) (lf 9224444001326417690692) (lf 139104933028021) (lf 139104933028021)) (lf 918828892922937388)) (node (node (lf 1302559) (lf 891790796242714638) (lf 1302559) (lf 1302559)) (node (lf 8634058124478226456770) (lf 1098962979259252762) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 140204511772862) (lf 963886881576763476)) (node (node (lf 90673421238059478307602444) (lf 82465922400276) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 65426781003847) (lf 9003083054849314373668) (lf 65426781003847) (lf 65426781003847)) (lf 3408193) (lf 5534662808028219293704))) (node (node (node (lf 900812294652559497) (lf 882780298319118344) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639541) (lf 738672809508896790) (lf 8120639541) (lf 8120639541)) (node (lf 16644636840) (lf 1126015363751493674) (lf 16644636840) (lf 16644636840)) (lf 878304192119652376)) (node (node (lf 30238650343447) (lf 693631315676971020) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325175) (lf 8781388854094412939290) (lf 17114325175) (lf 17114325175)) (node (lf 1117028513516011702) (lf 1098989367538319434) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 981891932828155950)) (node (node (lf 270361) (lf 738668406764765198) (lf 270361) (lf 270361)) (node (lf 1695823) (lf 90163309264932) (lf 1695823) (lf 1695823)) (lf 3375377) (lf 1135043456478969976)) (node (node (lf 91277957943850287122137102) (lf 90163309215764) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5973401685) (lf 115454224252966) (lf 5973401685) (lf 5973401685)) (lf 3293515) (lf 738665108095533064))) (node (node (node (lf 95118293082253) (lf 7748524298456525225992) (lf 95118293082253) (lf 95118293082253)) (node (lf 67624193450035) (lf 82466727870486) (lf 67624193450035) (lf 67624193450035)) (node (lf 69826438094895) (lf 1098987168514752562) (lf 69826438094895) (lf 69826438094895)) (lf 900809546141335580)) (node (node (lf 1253401) (lf 891789696731234316) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 891797393312661530) (lf 1613893) (lf 1613893)) (lf 1702428837122097210) (lf 1116991674574110772)) (node (node (lf 3691323431) (lf 78072573640718) (lf 3691323431) (lf 3691323431)) (node (lf 7583965263) (lf 1098968476816916516) (lf 7583965263) (lf 7583965263)) (lf 3490077) (lf 8043735281518988918842)) (node (node (lf 11879702697) (lf 135247849373716) (lf 11879702697) (lf 11879702697)) (node (lf 16846119123) (lf 108858899480614) (lf 16846119123) (lf 16846119123)) (lf 3285391) (lf 7453160220494521352200)))) (node (node (node (node (lf 13221601413) (lf 738665109035188232) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 1098987168514752532) (lf 64324987297813) (lf 64324987297813)) (node (lf 1135026967093543068) (lf 1099009158747635750) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3375485)) (node (node (lf 927837190414786698) (lf 9003083039456151584776) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8389107757) (lf 8781532967083465801750) (lf 8389107757) (lf 8389107757)) (node (lf 16175186096) (lf 8781560013969997512772) (lf 16175186096) (lf 16175186096)) (lf 810740302842593320)) (node (node (lf 8043618172539877081226) (lf 7453376395475658784780) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13490512069) (lf 7453376403172240179226) (lf 13490512069) (lf 13490512069)) (lf 139105000128700) (lf 1135009371618508858)) (node (node (lf 163831125229611) (lf 891790798793261070) (lf 163831125229611) (lf 163831125229611)) (node (lf 64327135158341) (lf 8781559996377811468324) (lf 64327135158341) (lf 64327135158341)) (lf 3506477) (lf 5682227753418909384712))) (node (node (node (lf 22541666230281) (lf 1071931485487153160) (lf 22541666230281) (lf 22541666230281)) (node (lf 93696104730989123407757334) (lf 7453178242589612261398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 892997) (lf 1126007667169984554) (lf 892997) (lf 892997)) (lf 810737552788455440)) (node (node (lf 10403111059) (lf 76973061865484) (lf 10403111059) (lf 10403111059)) (node (lf 4228309039) (lf 1125982378402873366) (lf 4228309039) (lf 4228309039)) (node (lf 1117027414004367540) (lf 909835983628353606) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 963864889196724268)) (node (node (lf 86441664369572614550765582) (lf 675618011981463566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8634058124478159274122) (lf 9224470999834437779482) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1056893) (lf 1135023665269669972)) (node (node (lf 103365905588388) (lf 82470620020756) (lf 103365905588388) (lf 103365905588388)) (node (lf 103366625961301253300994070) (lf 107756703268902) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3522881) (lf 639585917232857096))) (node (node (node (lf 10403045515) (lf 74774038855688) (lf 10403045515) (lf 10403045515)) (node (lf 12416639129) (lf 9224110709665224228886) (lf 12416639129) (lf 12416639129)) (node (lf 16846250187) (lf 891820483057057842) (lf 16846250187) (lf 16846250187)) (lf 963877532842246168)) (node (node (lf 118207768879251) (lf 738667308058443788) (lf 118207768879251) (lf 118207768879251)) (node (lf 96718788214909369626001440) (lf 84665214222362) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 113643749955258445950812216) (lf 9224444004624952574026) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 819754099167117364)) (node (node (lf 29140078370853) (lf 7305649321597894688782) (lf 29140078370853) (lf 29140078370853)) (node (lf 61028197523471) (lf 945846087204552740) (lf 61028197523471) (lf 61028197523471)) (lf 3326229) (lf 9297996768450533867548)) (node (node (lf 130854635831471) (lf 945846087204503572) (lf 130854635831471) (lf 130854635831471)) (node (lf 5973385241) (lf 135247849472038) (lf 5973385241) (lf 5973385241)) (lf 3539279) (lf 891787497707831304))) (node (node (node (lf 7526974222789667537028) (lf 9076689871766028861448) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 67623924949035) (lf 82470620184598) (lf 67623924949035) (lf 67623924949035)) (node (lf 132507192090831) (lf 1126010965704917042) (lf 132507192090831) (lf 132507192090831)) (lf 981874339434151964)) (node (node (lf 101715094462601) (lf 882782497342308364) (lf 101715094462601) (lf 101715094462601)) (node (lf 1459212463857270853) (lf 1125984577425588250) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 140204713140411) (lf 918834390481076278)) (node (node (lf 26940786663461) (lf 1125977980355788814) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436416017) (lf 7453367401470543560740) (lf 5436416017) (lf 5436416017)) (lf 3178789) (lf 9298113888429124780108)) (node (node (lf 11879686289) (lf 7248101396) (lf 11879686289) (lf 11879686289)) (node (lf 16846119067) (lf 1126008766681628710) (lf 16846119067) (lf 16846119067)) (lf 3408241) (lf 9224047651573859532808))))) (node (node (node (node (node (lf 1597573) (lf 7231817306008113594376) (lf 1597573) (lf 1597573)) (node (lf 8855234388183685070992) (lf 7248166932) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1126020317460381850) (lf 1107996566926999590) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3252619)) (node (node (lf 43432789811215) (lf 9076707886164538376200) (lf 43432789811215) (lf 43432789811215)) (node (lf 104466222637210) (lf 891795194289471510) (lf 104466222637210) (lf 104466222637210)) (node (lf 140203773255855) (lf 137447141638194) (lf 140203773255855) (lf 140203773255855)) (lf 774708756708950046)) (node (node (lf 50029859676187) (lf 1125976880844193804) (lf 50029859676187) (lf 50029859676187)) (node (lf 1630279) (lf 84669643505690) (lf 1630279) (lf 1630279)) (lf 9372076526007534436538) (lf 981884785264377910)) (node (node (lf 10920688686960707141640) (lf 891790796242960398) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 185823237144659) (lf 9076680879959936892964) (lf 185823237144659) (lf 185823237144659)) (lf 3424553) (lf 84671052791834))) (node (node (node (lf 319497) (lf 738665112927502344) (lf 319497) (lf 319497)) (node (lf 134152768102564) (lf 115455969345556) (lf 134152768102564) (lf 134152768102564)) (node (lf 8523604047) (lf 1126035154961088550) (lf 8523604047) (lf 8523604047)) (lf 3506557)) (node (node (lf 82208726765350394861289480) (lf 5682236762817187397644) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16980091067) (lf 891795196839772182) (lf 16980091067) (lf 16980091067)) (node (lf 16577880275) (lf 8781596042767016542276) (lf 16577880275) (lf 16577880275)) (lf 981877088682983464)) (node (node (lf 10478020867438799962132) (lf 945832894810177548) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1663051) (lf 9076689881661633511450) (lf 1663051) (lf 1663051)) (lf 115457138711704186097745982) (lf 1117004868713644108)) (node (node (lf 59926403964965) (lf 909805197302775822) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443416787) (lf 8781596025174830497828) (lf 16443416787) (lf 16443416787)) (lf 3227955) (lf 7305541231908302716936))) (node (node (node (lf 110511187435657) (lf 882780298319052808) (lf 110511187435657) (lf 110511187435657)) (node (lf 135252279746710) (lf 738672804811276310) (lf 135252279746710) (lf 135252279746710)) (node (lf 16712081609) (lf 1126008766681628714) (lf 16712081609) (lf 16712081609)) (lf 954870333050617872)) (node (node (lf 46731190542357) (lf 6051225687487578062860) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341855) (lf 738675004102967322) (lf 8523341855) (lf 8523341855)) (node (lf 1684412239320891446) (lf 9076743949046417866822) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 1144008874291871788)) (node (node (lf 855771350710796430) (lf 9002686725987477143566) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 59928551710733) (lf 909817289648685092) (lf 59928551710733) (lf 59928551710733)) (lf 3482023) (lf 1135024764781297750)) (node (node (lf 26941189349415) (lf 84665750994964) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804116164759) (lf 130849266024486) (lf 135804116164759) (lf 135804116164759)) (lf 3342661) (lf 639585921125171208))) (node (node (node (lf 42333143965709) (lf 7748515291257270468616) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416524441) (lf 909809593067290646) (lf 12416524441) (lf 12416524441)) (node (lf 68727060930605) (lf 1098986069003108402) (lf 68727060930605) (lf 68727060930605)) (lf 756694358065217564)) (node (node (lf 118208171532435) (lf 738667311950757900) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548465) (lf 945840589646381082) (lf 1548465) (lf 1548465)) (node (lf 136905708437688) (lf 1126030756914511980) (lf 136905708437688) (lf 136905708437688)) (lf 954862087988478004)) (node (node (lf 99517413531813) (lf 9002749776382260445198) (lf 99517413531813) (lf 99517413531813)) (node (lf 131405532717199) (lf 1125990074983727140) (lf 131405532717199) (lf 131405532717199)) (lf 3244315) (lf 7822338316140471222316)) (node (node (lf 3288719401) (lf 3355754516) (lf 3288719401) (lf 3288719401)) (node (lf 67626341195859) (lf 107759387836454) (lf 67626341195859) (lf 67626341195859)) (lf 3342675) (lf 1107960283042840584)))) (node (node (node (node (lf 1335443) (lf 693629116653715464) (lf 1335443) (lf 1335443)) (node (lf 168229171806259) (lf 107759387836436) (lf 168229171806259) (lf 168229171806259)) (node (lf 1794205) (lf 1098993765584617510) (lf 1794205) (lf 1794205)) (lf 3506553)) (node (node (lf 96217938927759) (lf 9002956938666584981512) (lf 96217938927759) (lf 96217938927759)) (node (lf 1548349) (lf 1098960780235522070) (lf 1548349) (lf 1548349)) (node (lf 1144045712696787118) (lf 891820485607211076) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 918823944785068062)) (node (node (lf 1270064576834289691) (lf 76973062111244) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1468220762757857351) (lf 7453367395972985421850) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 14020102025499227619388) (lf 954865386523361338)) (node (node (lf 12416524453) (lf 7748515294555805351950) (lf 12416524453) (lf 12416524453)) (node (lf 120410819158163) (lf 891802893421166628) (lf 120410819158163) (lf 120410819158163)) (lf 3195179) (lf 891802894830452772))) (node (node (node (lf 581647) (lf 74769609572360) (lf 581647) (lf 581647)) (node (lf 65424767508531) (lf 1099009158747635732) (lf 65424767508531) (lf 65424767508531)) (node (lf 1990891) (lf 7248166954) (lf 1990891) (lf 1990891)) (lf 3473791)) (node (node (lf 79724190736521) (lf 639588120148426764) (lf 79724190736521) (lf 79724190736521)) (node (lf 12684992669) (lf 909809595349286934) (lf 12684992669) (lf 12684992669)) (node (lf 68727597867061) (lf 1071964470836559940) (lf 68727597867061) (lf 68727597867061)) (lf 810742501865848876)) (node (node (lf 10537361549) (lf 738668406630416398) (lf 10537361549) (lf 10537361549)) (node (lf 181425459019851) (lf 9002920919765170602010) (lf 181425459019851) (lf 181425459019851)) (lf 140204578824383) (lf 963883583041880142)) (node (node (lf 59926672416805) (lf 1125977980356362254) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761367) (lf 1098968476817391652) (lf 1761367) (lf 1761367)) (lf 3359031) (lf 8781280757807751200776))) (node (node (node (lf 900803498022609028) (lf 74774038790152) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3825655833) (lf 7305649325995941199894) (lf 3825655833) (lf 3825655833)) (node (lf 16644964552) (lf 1126010965704917034) (lf 16644964552) (lf 16644964552)) (lf 774708756306296856)) (node (node (lf 1243039680132481045) (lf 7231817308207136849932) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 17114325179) (lf 7453223280784909303834) (lf 17114325179) (lf 17114325179)) (node (lf 140204310192311) (lf 1107994367904022598) (lf 140204310192311) (lf 140204310192311)) (lf 927848737299611694)) (node (node (lf 104464276177038) (lf 7305604285601620901902) (lf 104464276177038) (lf 104464276177038)) (node (lf 13758980237) (lf 1098968476816818212) (lf 13758980237) (lf 13758980237)) (lf 3244301) (lf 1144034163059310682)) (node (node (lf 61026049810471) (lf 1125984577425457172) (lf 61026049810471) (lf 61026049810471)) (node (lf 135254360342678) (lf 107756703334438) (lf 135254360342678) (lf 135254360342678)) (lf 3195211) (lf 9224011622776840503304))) (node (node (node (lf 1207006484530167821) (lf 9076680864566774104072) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 33539064487979) (lf 1098960780235423766) (lf 33539064487979) (lf 33539064487979)) (node (lf 68726792233005) (lf 945864778902454322) (lf 68726792233005) (lf 68726792233005)) (lf 810737553593761820)) (node (node (lf 963870386017198226) (lf 76968632827916) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1630403) (lf 1107970178647638042) (lf 1630403) (lf 1630403)) (lf 68727731871803) (lf 981883685752750132)) (node (node (lf 810742502000967812) (lf 891790796242862094) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130855776862350) (lf 945846087204618276) (lf 130855776862350) (lf 130855776862350)) (lf 3375389) (lf 8855274924974350483510)) (node (node (lf 7583703085) (lf 115454224154644) (lf 7583703085) (lf 7583703085)) (node (lf 67626072694811) (lf 1126007667169984550) (lf 67626072694811) (lf 67626072694811)) (lf 3514795) (lf 675614713715015688)))) (node (node (node (node (lf 11074084997) (lf 9224065665972369047560) (lf 11074084997) (lf 11074084997)) (node (lf 29140480991253) (lf 909835981346619412) (lf 29140480991253) (lf 29140480991253)) (node (lf 2072781) (lf 134148204101670) (lf 2072781) (lf 2072781)) (lf 3277179)) (node (node (lf 113811198828687) (lf 1098953083654602760) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094074909) (lf 7453367393773962166294) (lf 4094074909) (lf 4094074909)) (node (lf 13577380161132323012656) (lf 9224263857341322543172) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 981891931754414110)) (node (node (lf 6862900449933387776138) (lf 882782500026875916) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117661570228418) (lf 9002893898167406329882) (lf 117661570228418) (lf 117661570228418)) (lf 139105067245757) (lf 981886984287633466)) (node (node (lf 32438747504683) (lf 9076680867865308987406) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056095482002) (lf 9224263839749136498724) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3326251) (lf 5239505895649074839560))) (node (node (node (lf 1122313) (lf 909801896485896200) (lf 1122313) (lf 1122313)) (node (lf 65424633258007) (lf 693636809342795798) (lf 65424633258007) (lf 65424633258007)) (node (lf 1990819) (lf 107759387836458) (lf 1990819) (lf 1990819)) (lf 756694357259911184)) (node (node (lf 96766755192972) (lf 76968364245004) (lf 96766755192972) (lf 96766755192972)) (node (lf 4228341807) (lf 1071939182069121046) (lf 4228341807) (lf 4228341807)) (node (lf 136905641074869) (lf 9076897070334237114436) (lf 136905641074869) (lf 136905641074869)) (lf 927836092177694764)) (node (node (lf 17044242358287) (lf 78072573493262) (lf 17044242358287) (lf 17044242358287)) (node (lf 8043708269824413548682) (lf 1125984577426128922) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 140204511707326) (lf 981901277938794580)) (node (node (lf 97318390243469) (lf 882787994900283412) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834326425623) (lf 9224443983734231646244) (lf 47834326425623) (lf 47834326425623)) (lf 3440961) (lf 6051171642093026263048))) (node (node (node (lf 9597722763) (lf 891787497708077064) (lf 9597722763) (lf 9597722763)) (node (lf 8120639513) (lf 8781388851895389683734) (lf 8120639513) (lf 8120639513)) (node (lf 136355549610152) (lf 134148204101674) (lf 136355549610152) (lf 136355549610152)) (lf 918823944382414872)) (node (node (lf 3691241495) (lf 9224065668171392303116) (lf 3691241495) (lf 3691241495)) (node (lf 12819226783) (lf 9002749782979330211866) (lf 12819226783) (lf 12819226783)) (node (lf 1144050661371592886) (lf 1107996566927278154) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 1080971124630487086)) (node (node (lf 270353) (lf 738668407033200654) (lf 270353) (lf 270353)) (node (lf 61028197556295) (lf 882795691481841700) (lf 61028197556295) (lf 61028197556295)) (lf 3457297) (lf 1144052854756982908)) (node (node (lf 131403519221903) (lf 882795691481792532) (lf 131403519221903) (lf 131403519221903)) (node (lf 5973401625) (lf 7248166950) (lf 5973401625) (lf 5973401625)) (lf 3342667) (lf 74769340989448))) (node (node (node (lf 112711552868493) (lf 891787500258377736) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638576050203) (lf 882787994900447254) (lf 34638576050203) (lf 34638576050203)) (node (lf 1648379043718479918) (lf 1126008766681628722) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 918823944650850332)) (node (node (lf 84628054252200188107210772) (lf 76973062012940) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 46734412161093) (lf 945840589646413850) (lf 46734412161093) (lf 46734412161093)) (lf 1702429936633724986) (lf 1135006073083625524)) (node (node (lf 3691372583) (lf 1071934784022036494) (lf 3691372583) (lf 3691372583)) (node (lf 5436465169) (lf 1107975676205875236) (lf 5436465169) (lf 5436465169)) (lf 3359007) (lf 9371900854828492554298)) (node (node (lf 11879702673) (lf 137447141064724) (lf 11879702673) (lf 11879702673)) (node (lf 14698569883) (lf 1071965570347876390) (lf 14698569883) (lf 14698569883)) (lf 3309935) (lf 7748308125674411048968)))) (node (node (node (node (lf 13221798021) (lf 7231862342004387381256) (lf 13221798021) (lf 13221798021)) (node (lf 134702591025317) (lf 1126008766681628692) (lf 134702591025317) (lf 134702591025317)) (node (lf 6376087639) (lf 1108016358136594470) (lf 6376087639) (lf 6376087639)) (lf 3391869)) (node (node (lf 927837191354318991) (lf 9224443968341068857352) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107741) (lf 9002893895968383074326) (lf 8389107741) (lf 8389107741)) (node (lf 16577896691) (lf 9002920942854914785348) (lf 16577896691) (lf 16577896691)) (lf 837761900606865448)) (node (node (lf 1286173) (lf 7748524300655548481548) (lf 1286173) (lf 1286173)) (node (lf 110514274869385) (lf 7748524308352129875994) (lf 110514274869385) (lf 110514274869385)) (lf 2089087) (lf 1144016570873266234)) (node (node (lf 1417261) (lf 8781541969884674048014) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 9002920925262728740900) (lf 46734814781461) (lf 46734814781461)) (lf 3359023) (lf 630578717172793352))) (node (node (node (lf 84122371432581) (lf 1098953083654029320) (lf 84122371432581) (lf 84122371432581)) (node (lf 135802102669463) (lf 693636813235109910) (lf 135802102669463) (lf 135802102669463)) (node (lf 892965) (lf 909835981346619434) (lf 892965) (lf 892965)) (lf 837759150552727568)) (node (node (lf 14161207443) (lf 1125976880844013580) (lf 14161207443) (lf 14161207443)) (node (lf 4228309023) (lf 9003083047152732979222) (lf 4228309023) (lf 4228309023)) (node (lf 1135041812513849524) (lf 9002920943954426413126) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 981879287706239020)) (node (node (lf 87421577519247) (lf 7231799294908138962958) (lf 87421577519247) (lf 87421577519247)) (node (lf 1679437) (lf 90162772361252) (lf 1679437) (lf 1679437)) (lf 1056889) (lf 1144030866671910996)) (node (node (lf 96768634421388) (lf 1098960780235292692) (lf 96768634421388) (lf 96768634421388)) (node (lf 103367511432038939215151126) (lf 108856349114406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3547567) (lf 7231763262812585050120))) (node (node (node (lf 13624270987) (lf 1071931485487251464) (lf 13624270987) (lf 13624270987)) (node (lf 16711622839) (lf 82466190966806) (lf 16711622839) (lf 16711622839)) (node (lf 137454927306954) (lf 909834881834975282) (lf 137454927306954) (lf 137454927306954)) (lf 981874339165716504)) (node (node (lf 100615985504407) (lf 7231862344203410636812) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564861) (lf 84665751093274) (lf 1564861) (lf 1564861)) (node (lf 13872528070710259286072) (lf 9076897073632771997770) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 837768497676632116)) (node (node (lf 3020234789) (lf 7453223274187839537166) (lf 3020234789) (lf 3020234789)) (node (lf 100949364644900102929465358) (lf 90167201579044) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3375385) (lf 7895963155152276619294)) (node (node (lf 130853696299150) (lf 90167201529876) (lf 130853696299150) (lf 130853696299150)) (node (lf 8120901705) (lf 137447141163046) (lf 8120901705) (lf 8120901705)) (lf 3195219) (lf 909801896485748744))) (node (node (node (lf 7527046280383705464964) (lf 9224263824355973709832) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 67623924949019) (lf 1071939182068580374) (lf 67623924949019) (lf 67623924949019)) (node (lf 140203907735759) (lf 115455969345586) (lf 140203907735759) (lf 140203907735759)) (lf 1080953531236483100)) (node (node (lf 12349284502) (lf 891789696731267084) (lf 12349284502) (lf 12349284502)) (node (lf 954875284611965122) (lf 882790193923768346) (lf 954875284611965122) (lf 954875284611965122)) (lf 139105067163835) (lf 927848737836482614)) (node (node (lf 31338833174565) (lf 882783596853936142) (lf 31338833174565) (lf 31338833174565)) (node (lf 7583965201) (lf 7748515306650433257508) (lf 7583965201) (lf 7583965201)) (lf 3211559) (lf 78067875979278)) (node (node (lf 16174686381) (lf 137447141097492) (lf 16174686381) (lf 16174686381)) (node (lf 138003407855819) (lf 945866977925742630) (lf 138003407855819) (lf 138003407855819)) (lf 3457393) (lf 6051225685288554807304))))))
set_option maxRecDepth 524288 in
private def p25208 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2940364def870e082c1cc8211097937b61978deb875e0d546b24de987da0c4c18a8355075e379e1978d350be137961f68d370be1378e2a885949bc30e8410d86209bbf0d541894ddd894214542824ddb84f6178a6ecc059003a0bb40094dd784f63686106819b1b2f08440cf816e9b27116417786069b0b128410785ef84da17ba6bccdab1b960714136819c9aef007c6ab45f585de05642fa4d2b86aa0caa683c01f02dd184e02e80bd00251836187832b06320cfc180460782b23582302c2ef1b15180e1f6827b065e083c300c5ad0bad17d600d8d8a8be30fb41c545ef89920e2c28f83e30a0d04960a981248bd714f46bb45db82a635e21eec3dd0c0516fe0a98d92892b054c695440180c210021bcc54109290c6e1bc831a8b6314f46d045578a7e155a29dc5411b09138629f84e089bf14fc26f412982a604a2093c153024d04ae0a9812a8a4b14ec29245278a76149a053c157014d02a60ab80a889bb14fc26e44938a82124a248c541092103de0aa80f681f3055407c450f8a7a143a289c53d0a25143629e850c8a2314f428845a18b7e16822bdc5ef0af516b62d885ac8adb16c42b6455d8b6215722a9c5b10aa515ae2f5856a8ab717ac2ad45518bd615422e5c6010bb5166e300859a8b7718342e545698bea15a22a7c6070a9d10b62f8842c85bb16ec16e415185da341a09dc151027504e60a88138815b055c056413d82a204f2181c01f060517961788d968167005c05940ab82ae02aa180c2ed06010ce6178833887270bcc1c9439185e60e4217fc2ed05fd0c56177831486270bbc189439585e60e521cbc2f3072d0cd61788334867b0bc419e433785e20cda19dc2f1067505ae0ac816a82d305640b4416f82b205ba2b8c2ed0ae1161e30685868bc7083c2d4819a8b670e2c2ef85e30bca184c2fa85eb0c0a174c2d584c9098e0cbc10584270a4e09542d945bd85ba16fc2de4dd5841e34fe0ce85a99a7e16a26e9c13f0135374602b80af00fd373e6e6831785de0c5a6e6ca4f159a372e05e813f1add0c5e1b48316860b0bb41968389067e0e641824dc986d236aa6e3c0af013136ae02e8daa9b8b0fac6e1c32f0c5b34d41c541e183a607445df41df83be0b8c0f0459f8c5a167a6e0c2ed1ac134ce25484388bab13dc69985d49b7f00546c54dbd87de0e226ddc3ef07151006200833c8c2f17d430b4db987c60e2a6dbc52109ed36d61f8832e9b6706940cd4db189ee34941c54daf817a04fc07945978b2e13dc2d8861a9b5b17ac2f2838a9b5704fc05045f38c2617ca6d4c355065d369e1a381ad1a4334840cd4da583fa02da2fbc477065633f42fb44978a82125a24ac1eb0929368e0fe81c09b430a7c2884d9f8aee18722b8c0190ae1038e0718d9d84ba03fa6cdc4470892014218dc3d905ee0c6a6ccc153052a04240934a03843208745014d9780b60cda059c0b3031201426cac1cb1a4d360606085b68c07031c6c045598c0617bc2ac40ab83e20dfc0554d799af23644289431f85de006418f83009b270a7c28981271b23189c2bac5ef0ae9363e24f843899e30bbc21c45b985de02fc2518cf0893316e424c4d8d8502066a07dc3db02a6095c06380fb0ac2049a6bbc29f0a1e35dc26e4d8182aa36026c5c0bd0b6f0164009456385ba03e42db860d0ac536262db82dc8b5f18b42d74d878c1e15962f785649b0b07ac24c4d8380be004a6bcc29f0255155e2578d788a8f151c2ab45fb8bf615de31685769b0303ec2b0812a9aff13242d28d7d8c261812310c3871a12082a038c071002517fe1f58d7082db05640b6457186460c022b0c5710c4215822c5c5470bfd152e2a5858a9af701840094d798532144a6bbc6090c3f188430f45c58bd617126bac4a3087135ce69486089ae309f46854d6f80ba04726b6c13f023135ae1e28d649ad3030402e80129acf0fac1c44d6585de0c5a6b1c2f3079917b616e85ed0b6d358625084389abf07cc0e04d5d85da1024205830486630cc41b645b58b6a0b726adc2ed060516ce2d982dc9ab305640ca4d5785da0c126aac2ef0025182e13e820e8bdb137c2a2c5450c1504966a381248a9315242f6842c9aa7166c30086248b6716cc315c62d0c5535465d583ed1745353e2f085678c0e159a6a6c27f11f5352e13f8c289a93129421c4d478aea0b742a485ba9a83043c6a0819a9a8b2f3c13d8bbc9a872ee421d8bb29a8315a469fc5f50b2534f619f832a9a770cac67f819a9a730bb421c4d37865a34d62e885e09a6717ac30c4d2b853e34aa698c459087134be29584d88a5314ec21385289a5b14ec2944d2b8a7a0b7409585b51a5318842b84d278a82125c2dcc2dd0bfe18042dc4d258bc2185630386149a47003418b45e98c5a17a22ecc62d0bb1348667f832c9a0f015c68345438a86165a68fc32f19fe06722e8c6070ba1347611a820e9a370bc400e834d06093466090810c9a2f08d41da8d0a9a2b083468483889a2717ac2f24d118bea178a687c31d089d34360e781989a170e2c1078d098bca17ac2d54d07803a004a308c12101a1168e2d1857d8c2215f2682c21904191536308854c9a0717d42d44d0199fa0cba67fc59519fb17ac2ea4cfb80ae02bc04e4cf983620d1c67bc12100dd33d600a8cf380ae004a2e4c6130b911646303859099e30f141cb457f8c2615fa677c1cf0339) (q (ReplayFast.packedGroup 6 0x33f421e8b7f063a34f4189801d06aa23941a38e029adf0c8c6b74de7878a0fd46f34e2f895238ba71bc07f1c6e01f269ec31d1a7a0c4a71ac19b1b0b16a41064ba7887e2e9c71a8e3d1c7e3612719c4a91c6538fe21e843b006a11642548b7b17260ea47198d389c7b068c21f8e35174e092601a8b8c848f092417082469c7709ec68e4e398876296271bc2af037938d621f8b4d1c0e068c5a4845909520bcc21d8b4f075210e4719c005001e2ed66ab840b07292e9e21e843f174e12a421d8e3317062ed41d4831d1ab6000c7174e3389520bbc22c8439001e38cc5c283f5074e0e52719c4a905de116421c80051c630c747074e2f87ea0e525d3c1a316fe068c5d3845905de10ec5d48d61063a0014716c3ab1ab538ae18e83009c530ea46ab4def9bde0e52712c00f087134f61aa8d3d0601387e6a28ae09c370e4c6f7c0031aad379e25483969b9b0c84012881e9af3017405e8d79027e04642ca811f0aa201ba6e4c5cf0ba635f46818d111bde131a4e4c32f12cf34d41c448e98876259a46cc4591b811e3e46c832a8e072c5c1d089c88bef04bc08c45f387da379a1c2c4e708a1071e00c80508347068c0e38385087e118c0e785f3087a380c1aa835716f617dc18945f3870a068c0e3843f08c6073c381846d08c206642c785950be6344c70f84768e070d0c1d783b516f60c542fbc3210b67009c40f4463887a2e0a1c2ce09038f068c3c7843f11d21c0c6e483851bca118c2ca8cfd06560cb41aa835706b62b344ae803100ba293c0e3813f1b560a1404d81f703b9118e6f281cf0332067413684630bee0d5c1ad895d0b660cb401881c68b67174c68880311c510e160e7833f068e11b423081990b1e16542f98d1308ee0d5c19488e10b660e126e4c703076a0ee46e48e1b0b2a164c67e8d0306560cb41ad83e307da25746e6826d1a3a2daa70dc1cf076a0ee46e48199033a06b4231826d11c217dc00e835b12ba071c19685d31a22009c1c4882107320c8c6ad4dc9876a0cfc2b88e228e07073c3818dc91c23373c701c32b0bee175c2318df78a8606626e7c31d1bbd372619f846d08c206642c785950be6344c23b8329070a0e6418e82fe9b730c7418948e9887e23a46c2c03517212b561b58daa91d310fc260831d1b0a0e047098de906262b546dc81ad1c3623a26dcc3550656175c2a18d3b033209b40e68965079e0ff46e54d85867e0d1c180801d11d123662e98d11070d1e3e0d1843f169a23645a28357076a1e3c19585d31a223874014838710320e646b7c0191ab51e3e70e878e9a5734446fb48d9834610fc5a684c10e060c747098de906262b143c78d2b035a386c46c4d2b86aa0cac2eb85430ba634441c08d3b033209b40e889551b72372c1e7478f867e0d1c180801d11b11c0e1d78e128db300a43cf45b3873200746ab430f80521fb20d5c357061d068e70881a3006206ac2d9843f0db210f42368a4d005a256c381826d16d21d4e11a8dd48e0737945658dcb07c618b6316832c8db306ac2d9843f08b20ebc1da843d0876118c2358b7b170a0bbc6b284a1087214543a984830db1071e1f183ed1b9906ae0188035087e16cc0d581cd038a10f42368a4d12b62dec6f28702835707341d783b50356071a2d9c0310b651e361aa8135014116ce01a85b28bdf0f8c6e545b3887e11642d9878d0332163c2ca8d7d1a2610f421d8b8509422da411a85ef0bc51e360e381cd038a10f4526895b06d236ac5658b69046a376a381cdc9159516ce1d781c7005a06aa0e3c43d16f506ae6b28369087a256a0d1ce11038e00c47128dcf087e00d40d581a308b211c4274878f0f1a293c5b58235087611b45c984a11b82002c00787031baa09b413d8271159a16cc1f18e028e0708d43c6878f038a07340e5819712ba16cc68e83ed0b562b3467e8d2b1b55071e22c8e111c4a373c21f8471087638ac069823b006a0e0427484c10f1e1e345b58b931b0a178c6e0819904da09ec1378271001e07340e38acd0b6625741f18d6f028609241e987029c57116471580351b0b164c68185951a26163c6be8b6b172608d46c24e2b88e213a40cd8199039a072c0e3803504da1e3c3c6895d16d608d4137827b0b660f8c6e64e2992ba36e46e64e259b9e10fc22c831d06260d541b4802d1c3622a41a3832b0ba6344421d89671b8200146fb8d5a9b9f10fc22c83af076a0ee47098e251c52373c0d68e1b11c138a62ca85931a26340c21d8b931b8200145b58d5b046a083c1cc826d04f60e241f18dcd1c4f00b44ae4dcf9c2611640cd819904da10ec5c98dc10016003c5b5827b1b9d38961d78e13076a10fc1918e23804e20826e7cacd149e07344ae8dcf027e388620781169c3f0ca41c54e13863a0c52708c43f1c22381a6f7c4db1bdd3846709843f168a116470e843b169e38446e04e1d864600a440c4e13887e10f45a184591c26128421d8b4e9c3700747074e1988a6113c70bc26909cd385601188329c270c7469c8e11800a383e6ad8e0d88220c02705c43f1689382621f8e07887a2d0a702c3ed15c1380e282841b0235380605780509bff007c6898cfd060b0fb41824dfd867e0e646ab4dfb8506145a6fcc2371bc137de1cc83869beb04fc04c4283850637d228bc4a108b2141c282852f0a2e0baa6fac28505d51826304861f0a1d37ce1a88d569be3) (ReplayFast.packedGroup 6 0x18361da83570c1924b6571889d80522002181c61f0b69001e0d180071a8a0c0c0018017003e10f4435802910d632446f38e548607068c6a28007060610f45ec8c651ad200d463948118322380c735816a8607068c6a28007087a20441818be9005a00d401389931922396443543038876351400384a9034605642608d6906062e9c44e832b065a0f8c6c08cd306b226c40198abf017e05444968a2f035a04840cd8de300dd36061d48395072202fc1e8489d88760cfc2b88e29113a00a466943039ad210ec0ac83031b01204621d843d02b209ec4088be9162a081c0168992902309ec0ac8d69102236066698b39040e00bc4d8481184f60c0e25482f307520c0c19183f5072a030405f8e53102135a6179831d074a0c0a6a2c00709520bcc0d181591a6132060ac8438962f08dc107497791e6015c4b6458185e63602103c2f31ad102ce0a580a0800f068c0598007040e3984606801f0b020644013888c8b0334f46404207800e068c1038581087a39746c98035191916060d18e0d006a37ea103c0071cda11640038e670345001e05981a3000e081c2c08977002e10f472d4977834610f44bb81911cb525de69e8c648b03081c0d18d2b005a00d46a24207887a2fa40d18d2b17ee00bc4bb40078b0200d42c080b303462c5c21e843b000e081c6fcc1910a2f00a4419400788b205640038d6117d5081e58b843b087a068c1da8307005e081c5f5816b03e62f3c0b6821f02d6067c0cc85931a0616546898211041a0e2c13683e30a2d2c5e0d1845902b2370421d802f1bf1160622c80b30346056458b8e790b0210f421d8c931ac2001c73e81911cd139f669e8c5c8b03068c6c9843d0876319c11a8e7d1ca205ec2c04e7d802e39ee013886c9cf3068c22c8159003e3704695843b18ea08d42c18e7782f6394273ac23502f1365e11a820a8b07007c11a858182f216042c185911a0606646cb820a9a7b08d47284b17962e34f421e8be0962f11640d18d2b162d39ce1a38343121139c61ce89f29ccb0d1c1a188f29ca305b40b58211033e362e10585a903312c5e7288d8a816702cc58b8e65181a00d46614e6f84c603fa735c1ff0939399673280351cd639b621e8be49cd7068c22c8e6782b2370421d8c0e9ccb37ec21e8c8c9bf711640d181591b8210ec66240b383462c5c0598dfb005e00d44bb4e53804a29024bbc9771ca60ed47328aeb1bca0cfc2b880291079399600f82ed02b2184c0198a6c9bf72fdc0e68d45087a32426a2c99f034635140188aa89a8b007c17681590c262c8c7238c728167068c21d80b3038a2c5c1da8dfb005e00d4103c43b087a068c4b68beb040e2b842f88de50bc211b42c88d450335081e0ac84591ac212842608bcf1cca3724733815908b23584003832b065e0d1c1f1820711e53996260822b1cbe0f2c6d74dfb88b205646e0802f006a37e600f82ed02b225e45ed8e4715da184c0198a6e816710ec21e81a3038a116458b81590166324c5f08d61039a001c4c58dfb161a0fb47328df9065a0d541a3891319f639a601388629ccb38f462e4dfb9316056422c8d6109422f842608c5d046a39946e48dfb1ccf0d546d5824707a61c126fdc15908b23584003832b065e0d1c1f18913040f37ec0c5849b016206dc1034e659316056422c8d610022001c00684c1075e0ee454a813f1b5e03b412e824505c60a147108dfa8167068c0ac82ed003e37045fc8c75039a391c4d08b250c262aac012887b032215c419180b302d605b402882a900ee0702731c54509c1397e5e7823714c5371e017843d006623cc4b68a630052016409f8dc7106537e621e832f07da2c326c5c1a315c6362c6fc896e962f068c58b8e5f1c1a398621e8ca69cbf068c6c98e0d1cbb10f421d8ca89c1b0bbc00f831d1c1a0c0a58bc1a3162e34ac72981cd087a264c72c8e5b804e21aa72cc3211c0602cc24e4e578142039c1e74e55804a2a72729c43d17d12c5e0d181c50982364c6958d3d039a10f421d899518ce0da472982351aca2c5c1d783ed04f6342a69ec1a31b2610f421d8bea9a570bbc00f8e131a7a0c741d785d31a560c0a729c3691b560f3c6b24e519c8e2f426fcc15905da007c6e0861317a237e45fc4dfb9bf6393e0c78e4d843e05b26c5c1a302b20bb400f8dc117a22fe47238ae31c9a362c6fcca651bf227aa726c01f0106008c41a8191064601446d2816a9c970bb419f83470ae223d441a8d8b1c9300945324e47803e39166ff8e438b2a16ac6eb4e4182b20d1c1a188f312da38fe00d8cf29bf30ee46fc4e3d8bae150c2e98d031bad380e0c8832108a537361d78314974f175c2a185d31a06007c6eb4477867e355a0d1c43f087a11dc0d18b7b174e0d5c23081cf1685068e21d8477034610fc5d38e0308c20d5c5c983a91c5e030405f8acd149e37345b54df79bee175a70ec033148d380e5d3843f034611dc0e7843b168a2d3c1d48e1d0052356c00c88189bdf0ea46f74dcd84f608dc6ea4477834610fc5d3843d08ee2d0c0e7846106aa35ac1898dcd149911de21d81a3087e2e9c23b8e029c2309ec6ea4e03969e0c741d48d5b000638ba23bc1cf1b9e11820d1c43f174e068c7088b8d06ae11840e78b4888c3380c230846d08ee06642fcc5430bf1384621f81a3169210fc5d381a3039e38f40cc843d08da38445bf4e3d8b2a))) (q (ReplayFast.packedGroup 6 0x14842644ec1832205aa75fc4e3089d3af627184508bdb095c1f085ec8c1f183c2704df7885637da304c60909c13aee18e8de89d0f0d3400e8e869d7309fc1f88db50a42175275bc40b1bb93ad675a89e1073e2e1275ac39d0742275a074c0e902953ace154822299030bcc2518c809d6306fc35a4d6d800600046b64039807203326f9c01d1be53abe25c8265097d3ab61a683369d5712a44e34ea9873e0e22753c45b067934961c48d2509e9114e18e84529d4b0ee46854ea389c612ea750c29f0a1d3a7e02e813f1b9602f47104e9d86420c4a0e1cda5009906fe0df82e703853a6e0f8837f092d3a6617782f108fe0daa74bc2f305de0f2a74ac2ef05e20db226ec25709b93a4e0168023106906de0db81b905d53a4602f836506713a3e22d836706713a3616d814c9d17005c408409383ee024c05b4e89803e3a1e6ab8409067527261f589c89d0b005c0c6816a9d07005c0c6816c8adb15b42eb4e8182d60aa40b64e7f854205ba73ec3eb07152436739890c9cf30aac0404e6d854a01ea733c2d301d2053a730c1fb05460baa72fc3f109ed39760148035106d39661a8831e9caf0ffc19d4e5580be394e22e833a9c9711646b0454b817e0f1c2538392830b152c2de823103090f5e06283d701ed391e034846f025236442884e4181be03fa267c2d5099e14d201cc03900d5387e10280ba9c0b0f246b249c7881610441ca428d810201f40fe80b8851709f414089c684530a2c16f828c844f08a417282269bff01dc0284dfb869a15c26fbc2c70a4d3796057804e815704a405585470ae537661368dd49ba718542c8819b08de13d26e8c2810339372602e8dd29b8f09f46ea4d89802a37426c0c3ed071135e609a81c5014135162908db09a7b16b46824d2b9bee0caa2cbc5970339340667e832c8083010405d4aa580ba045c0398098945f34042ca4977867e0e646bb462f87d618b22e5c5cb0c5d1e1613e85e28be70b5c0a6404b8096099c080446d804e1e0a216c4a9080603041ca41398272001c23881a3087a26c42168be5131e073c2308357191a39643c0442d800e10f40d18139085a11841ab846d17c239a400b81911cf911b6003842d08c20d5421e81391aca0c4c1d783210be611b46f28785004e201a3c2c1a3000e04e4216846106aa35941d78313064217cc23689b1087a28bc19683e3154a25dc26087851af20f3a5d3c0a101362b560fb80ba954b009c3df4a2f887a068c2eb8543033225de0d68785804e1e942fa878380621fc22f9c2ef000e11841aa89b1087a068c4b6883308da3794570862d07c617cc0d688f300361e0a2f9c02514c617d46bc88f288db11b419481991b5a1652216c007136210ec21e813908e20c9c0e281cf12da2fac250842d17c20ed41ab85f315c22f3c3c2832b1b922b5472f4785887a2f841ab83b50be62b841a38dc6885b001c4d88139087a073c4b681c508e2068c26082ef0f0a10b41aa8d65075e25dc6f28ae11b560f3a4bbc96d068e39044bb8e568f0b001c0e7843d0272068c4d8896d08e2396441982ef08762fac25081c50b9a174c2a68d031a221e145178ae107da0e241cc8515097e084470f820d179d28be02e802514c617d409f88f3013206b4051806c8f0b175c2a1843d000e26c44b681a308da39040cd80031c3e1e0e0ac86130af51e0601388668b9f009c01887f2885b0cac732801b085a20442fa88330af70094531442d887a381419741e386ae0caa09cc007034604e470681e3085a173c2bd475f804e21d22e7c5cf03221d7c3bfc1cf17b11d7e5f9860d805220e2216cae7085a2c7a2e7c27b1a79078e0d18007027238340f1857b97aa31bc216c1cf06ae11820f1ce0d003e26c4176815903c6064421681cf08c20d5c4cd88750c260094552442d82b225cc41c8613004a29a20f1c01f05da11c40ac816b03c62e9c4b98bf30c2600cc53441e3863a39ac22941398272068c00389b103c634ac2bd8191085a073c23083570b0f009c42b442d885a001a2bdc01f02d6067c21681cf08c206641ab85951bfe2c02216cbd1076a0d5c2f98ade83c734ac72381e302f606442c1892c83c7007c7238d2b02d605b45d382a9129624b41918051015e368a09cc1a3000e34ac00f82ed02b204e40f18613045e073c230835704df00c4543422f97a200cc53041e39362261c1ab8461039e25aa09cc007136210ec0d181e3017a34ac09c817b0322160c0e4c1c90066009441a41c9861e299209cc4c1017a040c2388d2b136210ec00f815b02d605b45d38d3d055209bc13883d9085a08dc11787830f0a29941da835708c207140e482dd1b1215ec2c38139030a173c3068a6f043e0baa306c009064e07f41b5809c8b9f02f40a183d30ebd10b600f816d04222e9c69581591ca2082c2d285ab1afa33f42168e4b14ca0cac1dc8a2e885b16ac67e85a50b9218321ecc93d006625ba0f1c1a3000e34ac00f82ed02b2004c6ec805d0346078c0bd81910b060df63dc802912dd078e0d1801f02d605b45d38d3d033e0aa44b788ab12f21dfc3c0826f04e207041da8357068e12840f1862d06560f942e785cd0ba637242e4854d1a2208bc0d5806d070e16f41ec837d085934f600f8cd382d605b40cf82111c692f6613d87528b07073c2c14ba7803e073c69e45538aa6175a517c475099126c61ad81d108c1) (q (ReplayFast.packedGroup 6 0x3e8a6f5c43d1eb126d63b489b513da037401387de936b26d46f48fb91dea08d40138d0b01ba1f62685c3ed04f6180c6f58d0a9deb10f44f849b5936a009c7c280dd9eda3b640c880dd1de93ee64fa802706421f9a7b9c49f1ee53dee21e8f7a9f6f10f45cd4fb580622d4a7d9c44112f13ec601888429f5700b43e547698ed23eac0188faf887a3eb62228b4a9f571da47d2c02501a610f47b680311075223e221888e9f1f11145cc4f7b888a2e924b3c3ed12ce3b9266ac0311453009441d40d7841e035c08749af83a206724d3c47509ed1da622287689023085c1cf8ed28eeb00b44d547698eea3dec76b8769087a009c190888a8eeb3dec70283550ed210f4008800f0eea10e4252849f10223d140168937888226b2408c0bd087a3c7c51488111b7a3b4c2f085d11f4a36d410d8cd49023110467547759ef6381405e8769087a0bd4008800f1022269c22d8365066608a47d38937073e26bc13f83ef0eea3e3c1d649af805a26ba49bc02d126d3e9e0168950934f1da47bd88111dae38141e480bd1f4e10f4217835508be12141b484d904563eac7a4802d134d3eae511860313f93ea601388169f4f10f41908fa29f4b28b46da8a22902338141aa8011001e3dfc1eb88111f4928a62208b34902310f44088c4b1e9227f2408c43d000609ec5148f491736204401388809453288c51483ed039e347a7d2c0bd087a000c56988111f47009c4074fa1887a110455c4ac388822b0a7bdcf7b0ed13e5e01387f4950311045404f7b887a29547accf6d1e4b009c3fc4769887a3dec7ce8f9718163b5c70280bd087a00440078f2506ca1da421c849f1eb20e7c7d08ed30436305a7d0c97d0642008c4214f59888227ca3b4c36306ca0ccc5e28c1b182a25d411481df04f607441f787689e4b0d54008800f1eb210e424f8f249eb30d542178f2513e20e7c7a48c0904fe0fbc76984e31a4a08447ac4f9f887a2ba27cec43d14d529be2208a6e9f370fb46044f259e4a0e7c7a48c09180a3e6610d8ed29e4b27dc4f689f307de0cbc69a8f249ef710f4008800f1efe3e5c6058c0113e229ac7bd8f489f2f10f47caca6b1f2702f45744f9183fa3bca7c7cf8f1b1d3d466898f509b5b0f8c6d64f8f885e3e3427183111d233a442684f8d89c63afc7c5c455040612727c4c41505193e1e01187ec9f0b1f4405e87d29f07297c05e8adc9a130ee46848b169f03127c7be4f7f88ba35227bec4e309793dee1aa8e049ec336f466ec5e11ec2179a4d4ccdd06d226a27bcc4e309a13db60c883211eda3bd27bbc3f106593b0e11a8ec29eeb0ebc18b4f7389c612f47b8c41309753dbe28a84ba9edb3b3c22a447d9d3a11f47014f6b86d23a727b4ce8104493d9e13e8af09ecb0d9474e4539859e14e27b1c22102dd3cf622e8f3c9dc7116c7714f618b223d7e2d68dd69eb714247ad4f5d84f609fc5b34d3388ba34ca7adc211097d3d6628484ba9eaf26e405f8a189eab086c5c94f5387920c5a7a8c3af1b753d3e5e180bf14bd3d3618a844d09a93d2e1fa83a7072117c678c820e8baf0fb42f385d71bda17c27a4c3ed065e34d47544f47880a0cea7a2c0090bed3d0e1c081389e8302bc03e4f3d87f23cf279fc3211bd133be13d8cee9e7b0d3c19d4f3b84fe311a748c4d505aa14da2fbce9106ca17da79cca85017e318279bca8b017e31fa67cc34719f2154e2a9832c9e6b2a1405e8afe94633cd406080bf14613cd656880bd14a53cce5bf80bf14993cc619f8d889e5f030405e8a98938726dc05f8a0c936b270c4da4c53950202fc6294f2d94ee02fc61a4f2b962202fc51c478d838a1e32682c1a704f63c2c2d48d048b3f167c0ea4f2984fa0672186c30d0be13c8e79180c1017e28fa793cba5017e2952792c39d1b0101be0d6806e9e472acc05e8b309e4308746424f1f873e0e745154f1d843618424e1c0bd13853c6e5e281b111dd3c66087856b0b553bbe10d8eee9e2f09941124f15880a0cf2306c0350c193c4e10b89fc9e2300bc01a896c9e1f30f458d827b18d53c36057807a9e1709ec0cd4f0981ea033a783c39f0fa935fe11b8d7e9e0b16b430d4f038746338a780c2df05c63bfe0de807e9dfb03fc0264efb83ee0baa77cc2d7029501fe03d841900fd3bde1e28314817302e403d4ef580060c840294ef3855206f2684cd09070d3bc616c84d29ddf09ec1064eed8a561402775c51f09a53ba61f6827b1a293b9e29584d29dcb0fb41964ee386c60cf4770c40b06713b7e1408cee9dbb1024208833a9db708d46854eab9d56395a76cc32106293b5e1e483149dab09fc1f78d0a9da709fc1f78d148bef102c19e4563823e067c0404185849a061224cc1550ac5055e0ab84988bdb05542f6405980b217da2edc05b1d0d11ce14f85da83d707ac2394eb182b23ac21ebc4591a91094e12983d69c8f0a747234de5802a37922dfc53d0b7d137e1f084de9d2700bc74944dd87c21372756c05b1d59390612e8e409caf117472b4d2f894a34ba200c2f3080103a616980e89da30b6c29a414f85b6053a767c26b01fd3b360018d5a9d9707cc0ed449784c60892239c473092d3b2616881da9d8f0ba417382228abf03e411e85af0abd137e12b84de8ac70f8412b8562893307c41bf849889f313e469c4def894637ba762c4a707860e5a2fcc3671d4d11e62fc84789d87) (ReplayFast.packedGroup 6 0x184615182868bef005c41a44f386c635921f4c0330c2210f41f48fbd12f600c45e2827b1d4a34241f6839f13d90fa62798fbd07d210f42228025006217da1f4c3e909c611140128fb51f620644190845489e7184422084f31f9118460198611087a33521f4c3ef07d118464fa8441199e064400b816b033e005c0c8803701a600c43088e4d1a460c846a4c0ff00a5348e7f18bbf046e376a667c445199e3a741b280311e8927d6222843d088227d2667c031168927d601b82f11f2e05640c8801702d618446c78ebd03fe354a308c0d31f9600ac308497b806225ec60380251e7e21024bdc02b004a25ec7b288408c2300c441f8f6512f113ce01884f3180917de41d8b4b1b261662279c031004a3cfc41f43e989e60e6413f83e88b3b064400b816c8b330c847c6452786c60e241c383e3075e348c75344f389c6127c13f83ef1b7a3b4c2f085e7042218542d68ea3041e14241158eeb09e5131609b869687d3127c7be8fcd042214241d9c20d1e0a13d2185c2f11b050be61b28d6483cb0d9418941b580be17da0d5c35703560be419540d1887a03440da8f93036a10f47e98a6a836b00d47dd8fd31fc2034621e8fbb01a2375c63840d1887a003c00889f5088206d40688ef5006a30047e28c16836b10f40688d491dea3eec0018fd919ba3aa41f68cbc81a310f406889f508ba352477a839f000600240da8cdd1d520e1c1f1833b067e390c2e2830b05f906d60688035178903464fa8fbb0022003c21e8fdb1efe333c5fa8ef5073e000c6a48cdd070e0ecc75483e904f6056c7e989f509d208d471d877f17b2009c2f185a50b5607940e5819f1afa156c0b782110c2203440678123036a16642ce862b0aca149c07c825709893d2610f8e829a933eec222843d171e00d47dd89f51dea11146a4843d08822e3c008800f168e2d3c7a48e4b06ae2d326a4c445087a2d2c01a8d489fd700d459f4d49888a3eec5a284451f762d644fa845d0022003c2208b931c9635245c8877f17293f167a48e4b06ae305277acef5006a3f127a3c45d1e8d3c5622e8f149f7b10f47de4fc59f763f127f4c43d18853f8e0188bfa9f2b2c0405e8a8693eb3f4c4fa8fe3087a00d47ca4fe7959a02f45274fe5806a29aa7f1cfd313ea3eec7f0c43d1fb93f7e4a080bd129d3f7655380bd16413f6e21e8fd99f76310a7e9c033087a3eec7de49f593ea00d47e949f593ea3f5621e8c1a9fa727d47dd843d19a1374622d8d8e93eb10f44fa8dd11baf00d45eb4d25876a35124facdd11fa612ac7ea8fd9088a27d41cf843d1a4927d613f83ef0006274466e83891b760e641da89f5093e185c2c98dd70b4e185427a85091f993f667ea8fd7887a2f127eac0351ba13a8e24f8ea29fa7374422080351fa310f460b4fcf8732185a7e6c49f09c612e27e5caab1f9300c45fc4fc7887a31c27adc49f0c2f340c30b8f5b041937467dd8dd11f8b10f450d4f5b9eb613d27e1c43d154d035e68180d69d4b08dc7524dd1873e3eec222843d088234946214d5388b61272692c3ef1b7a0a042f08d250ace164468c810d1ba2066c09181e50a26354c0da4fc1804e21227dfc3ed189d3ef60188bf499830fbc6604fbb87022ec27dcc02710393ebe21e844119093e9e2228b709f4b0fb41974f9780622d2a7c2c3eb1d51256601689588f7b00b401387bc9edb2564011881c9eb30fbc14085210b2d342e0e28dd099cf009c42c4bb182f6111421e8bd7004e10f45b880dd10b905ee222817a93533c1427b417b935205ea4b0c02d12c105ee21e817b181526d6013884c935305ec21e8ba501ba009c4454851887a302a3b4c33f12cd05ee4288ce702f61da40188445176226a421e8d0b136a16ac71d8b5e936b10f44da8b9a9a1708d46858f3f004e206a5d8c43d17613d1601589549e4b10f44b14ed5888a10f45d94deb8022003c7254d4f83a23742673c17b1f5d26d61cf843d001217146898ea91b7a0e1c1f183af062a0c6417e833f067611745d949a9887a295405e8ad290a305ec21e844513bd13262808505059e0a1a1b0cd4f1a3105ee1b0803106c205ec3b4843d1dea0e7c2e583b9070e179c2d68b17178a10f4015827d12ea306c22e8f4486c305ec4288361136a132421e89a901ba009c42749a9873e10f43bf8e3b0b5616b468989a91b7a116c22e8ce689930e7c21e84c901ba37ac79280bd1f4d39d622e86069bd73d141b2845d1aca0ebc1c385e70b5a347413e8b37017a2af24dac851087a037401387e086c321443b4802706c121460bd8851087a2f1453580dd017a20ec574827b136a008c4ba49b580123b8c60a8f4506ca11746b28c1b075e0fbc6a249a9873e00242f385c71d520e1c1f183af06760c5419f831905f921463b485cb887a3062264ca7d017a2be20bdcfa502f511d61a288f686c310f406e889882f705ec22089b50ed210f4139836118960e7c23a8e3b17b21dfc01385ab039a344c1c38dbd075e359476c89a91106364c442447581ba009c443436181ba0d8405e8427804e202a1b0c0dd1f2d09ce21e8c0082f726d41cf8769087a0c1c0018deb1e920fb44b3835506e63aa46b285df0bc2179c1d7857f1afa16442d68dd7178a00b40138851046a365c68e8ed509920844139842702da05ec73a84750a4e172c1b0485181ba21426f5c43d1f2a37ac05e843d01ba)))) (q (q (ReplayFast.packedGroup 6 0x42459e8afb04fa2c2201ec159044e103420b809308360ab44688159096a145401e822281f703ec0d881a515f103ee46a81a7119500f6002800b010210cc19d8d57086e003c1ca82e105d2092c130826304b20a2408d803d0d7e197c39b87230cfa031c03488bb117a0d0c45c403d800a002c040815915a2303c01e86690d02199c32586710ce614fc0f68181056a0a4c2f6823b093100f60028d571aa200f405d803707ba18cc31b87270cae0a54385810901f518de03483450692193c0638a228c671ae4034872087bb22cc1ee870f021210f446a43dd801e001400580c7073e194c08488d2807b303c0ac8ad1000a013401e86390c8219143198637053601a40c083dc807b00146ab8d51181e056456888bf1166193438786590d46042401e879c8c9b031c1cf864d03021eaa45fc06500ce1ad2459c8bb117e0fc445948d182b2120c468841708362e6a468c2a9012610dc0ac846989720994111414182b206fa049c15911a2050403181bf0125050623481409ae711147384469882a10440ac846917372e6c0df448382b2089a0f8c48303b9050620a841102b22e6c0df814103e219a25cdc0050016056403e8f91010105062048b9b082a104c219800b1dba0e640ac81bf03e21b1414f81409737003c0ac81ef044d23460ac83ab044d024e0f884150cd2104435a80670c7211a420486bf000a002c040800f11a20d141948be7186e1adc04986ad039a264404886870232041c58948d182b210cc0058edd082211a40f886b5051e23162228c9a88d307c420984110d6a11a43624755887e2df20f8c15903e2089a304c43d11bd15160ac828f034a13866258345186d0a3e5c08345173508e62228c3682830844007800b124a23dc493890f120a401c77480310aea235446286270232050408d85b1054213a41444233888624a20f8c43308261044002800b082a02042048edd0732084400784ab096e07c41d384e104660a3c1508ddd023608e42a287290e9a1c74034810911a915160ac85130c4e15d480380690e461c2c56884ef09bb069462c42398016003c08d81590cfa2b442228d508467138425b84ab082610540ac82230496098413182590c121a0c34086670c9619c429e829d0a2607b40aa86230c5216f42a284dd047208cc5eb460989c20e9c25b81f1095610cc2098411000a002c20a808108123b741cc821105361d5428986270aea401c03487230c121c9a3aac1590e5201a4331c917088a239a270c4b703e212ac2098411000a002c20a808102b2402414d900b0e521d5403488d10542088c170824b04c60a1c331810307c204a46b984e091a31024209874d08221ca41d384150866002c76e800f1bba046c38e8d5102120d0c468500b8822104c20a900905360e9c25b84ab08660014005808108123b74007815908de1c8c39386090542377408d870b15a213bc08481b111ad18260ac822305c2092c131865707c2182427484ef05121c2a763c1591d8d4026341846f0ced401e4928927121e2414774812883e310dc00283ab1aae105c25c40ad83e202b2802c2e705d208927edc0ed1fb603ca801c13f01d90a9608c82a5051140061e28ffc8b2f148414081cf0b2d3ffe0008e311ffd11e60e8852108f206727ffc445087e2c4a7fec39308120e5a7fdc27d15fd3fe625183a9176901c6177801502b23b040c880dd00e23fde19080509feb10fc5654ff3887a2e927f8cb3304fa2c127f7c43d16693fb622e81b48bf3017c2fc45b7802a16da7f1c13f1b5e03b47edc25d02013f6600c830a9a0f08446834fd389520e427e5c3631b713f261f5832c871f000c1c78d569f8b0f0c7094ec1802e3b02747c05f1d1d27d64fa8d188a1314247514fbd834a0662776c1cd17b137b618e8ed688f7134c23d844e9a430cfc6904a2f945e0662252c4a51dd90e2e6898cfd1bda0e2a1bcc18b06f13eee02f80a08a3b147420681ee8403080405d4fb5850209f45644fb188b212723b2c2df04450a5614d82950ec933067d88b1d198232ea7d8cfb119920fc458f4fb187da0fac5944d7b85e235ea32ac05b0025194e329865500253e6e00b816a9df70b4477d468d8d161a34009407580ea3692731ce630c45166e155822286f307f40b541ef874e3a2a0d9c1ef0b36162c0d981cf06f1361613d8d851e153e6613d85950b563c2c0b1820c9f270e847cc4d519aa239c673883ed07de328a738ccad07e232626a8cb1b16220fac5874ad19aa22b6c56883eb159d35466a883f107de2e62610cc2115d60fc46014c0f981e304c57383f117fd303e60783ef07d62b92607cf9b15e127be4f78be517d60e844f449ef981e39c44f74c0f87460e7c6074631829602622d0c5a10c613dfe10280b69d17128c1ca447d88fa3a2a776c4591dd93df61a2832c9e9710fc5e24f47978a056421f8b3e9e8b08a414482cd02313cae15082229e2b12dc22a4c3984fe2f32180c34d0601074e61c81d3177930360e681d118193c1621e884e9deb3a7440d40cf8ab6033a665c43d199515062548f4a82af15040ab4aa580062a92699c2f11a6511ce7978f2a86eb14f423941eb86ea07aa775c0611e8d38060308f149bb700547004dd7887a209a6c1c44516b1354e2228b4499e70bbc6794d2380b63b8a684c43d1339335621e8876999f10f45c749f58ad6390a4bdc2f11efd) (q (ReplayFast.packedGroup 6 0x6bc08d80b7045b018c0ac8294825704ec2cd808f081602dc0d780d9020a08b409580630016003c08d8437138e056433980650c7e0a4c14ac2b501f606b456342938e2e003c002800b08660fc41f78121020e1a347468091067a2882095c00b001e046c342874f0e3e0424277812a845b04142cd808f081606bc09d84ed09d61c5a09dc0b701b2002c007859b011e102c0d7811b02b204ac09d8673024227fc0d681a5176504ee031815902762d9c0d884dc827705640d2827b16f104ae0ac812a820b0364005800f0b36023c20581af023602dc01e81590d061c743a68109020a1d5c278812b95fa069456d4105807a024c39e808f08161d34005800f0b3606bc08d8437138e1c743418109052a0e0c3a38483097209940ac84cb0eca14d206cc00b001e166c047840b035e046c05b8437138e00f4049848309720364341873d0e3a1d3414d810902520a54082856f07ce0e0c27885770e8e1d5c26583cf0a6a3b4406982b302761a6206cc59b011e102c0d78093025603643878737021213bc082412b8016003c2cd808f081606bc08d80b7086e271c0ac86730cfa13bc08282bb069e2b440958fbf18a904ae13d81a7190d0416005800f0b36023c20581af02360a4c05b40d9816e0a74047840b086e00f40498483097209940ac812b045a088c16f831b09de13b434a874f0572041429a8129099613342b787410e0e15dc21280d902750c6e0ac8437007a024c24184b904ca04ac116822305be02dc14e859b011e102c0d787170d1613ac21181070e3e04a429a856f0982132c26685e90e261bec1c180d907aa0efa116c12b011e102c01e809309060c6c27784ed045a1d3a18dc59b011e102c0d7803d0126120c38b84eb0e3e08b67e68ed0829b08b46a6412b816e0a74005800f0b36023c20581af023610dc4e3803d0126120c25c8265095623440ac8ea10c3a189c2f48575025204ac063822305be0c6c38b865f020a040434a814d077a0aee15d8906877b00140058f0c8637003c002800b0212041c329868d1d9e03840698713083e0e0c1ea83bd006a304a05bc08f081610dc00789c70b36120c255803d11a2024c36286b9063602da1fdc1291b223a820d7c00f001606ba18dc03d011e10dc049848309720994219815905bb3cac75b40b7801e002c05b86b1035f0a847a240b78d7e19a4007800b04da0424277811b1d422c2c5788b3315fa18743138271070615dc2ba86bd0062366452280c70c9e038434384230275023e2cd803d11a2024c002800b1aae10740408469011e1ad436286690d6206bc033863905ba11943618205016e127216ec2dd09320d1418d8c2f18b2312c13f83fb15f10c6e18d8c8718f20a041fd8b06863709f413d8b3707f6336216ec3f907fa0b7418484e104f62c4c1a28b2c8613318c1a28c7885bb0d241a38c3318be09ec58741af91a200f404786c50b3619a414f84690d62024c35c86b5086600140058081083a355c21b84830972099425581af09d2140c75086230c4e16ec2ba8129025604142a280c70d0e1194763864f0d861274767810101c2111c23f80370d7a1acc35b8309063506be14f83dd035e0aec08183fb025215d4313850f04fa243215dc22d122209ec46b422d850209f446641af8bda241a047c46911a200f4002800b0b360204049841d1aae023c34187290e3a01a40d7827507f60fe411684b5050217b213ac1590472069c47e8343120108e646f834311c508b60ac80fb118d06be1ee854507fa0ad2047c46911a20014005859b0102024c6ab81590a4a1c2c04781af07ba1374116827d034a2dc2116c159047106be04784690a4a1c2c2cd86770422024c01e84830956001400588d1010210741f182bb053a14f421b84b9001e05642338725035e22fc0d881ad0c822d545b38f7f04fe2b1c2718117028614d20d7c70b02b212d4319870b096a09d433b8153001e002c0ac8f4711b623ec0d7827f01f604a408b85751da20b74266822d0df9023e23485250e16166c33b8211012600f424184ab000a002c4688081083a0f8c15d8d5707fa11ac0ac82b5020a1a3c7468545117e190404786cd032e08e611c8b5e8a8b243c13d89048a4b234401e80050016166c0408093083a355c237852507f2151431b4525890612ac2378211012600f42cd800500162344040841d07c611a415d851f1aae192c292867300d2243c4d4820c8a4b0f742a283fb056a09fc1408c2e85770a7421b84330a060aec09a852508de144c31385750c961934342871f00d20f72326c46f053a13b433980690252243c78c820c8c97137449580690ce514960ac870b0e5613b426e84b5036206b45b344dd82b20f7426e8bb28577003c0058117057619dc385872b0d1e13b408282928577003c0058117053a11bc15a85130c3a18ac2bb864b0d0a1994339842b057613b46fb85251836321c3bf8c588c9701a41ee88f70e3e1a2c018842b058e00b409e4469854200f40498159086e11a42414645887a2d5a31bc1590cc5166e21b803d0126120c25c826502b2166a319c1a704fa23722f6c8fd11f60d0c13f890107f6232a13ac27904ea23ea25ac15911da069c48340b78d6a05640338349068e18e405b8e8f0ea912666598c3704fa318a1eec92b121e09f448242b582b203ec56942959fe22bda149c159166e2b6c0d38afc83db) (ReplayFast.packedGroup 6 0x19dc1bd803d0cde038c341829900ce10dc002800b086605f425584bf0976144c20482690c4a04942828501059e398417580810cd207d40d2866b036623da092c4090866002c76e800f043a046c149812881c700f43378437001e00140058433081a104c20b8395067619f433c8d5702fe05f428d821d023635440948217073e31fa033c03d001e002c0ac8067081a023c337866702fe057412886690562087408d86730522038c092867f02ae07b431a4125856205640ff81bc81c709c413b408f800a104c20b8d57007a003c21b840d072a002c09586e70dde023c17182e705d2049428a80e3050e13f408c86f904f2031c32880ff1c82038436e86eb09b2130c1c18ce484f3283c78f8a2681c7103401e86ef08261b9c00284171aae003c005811b0dbe04240714125881a00f437784130dce001420b8d57001e10cc005833b086e0e5410e811b0dbe35440848124825710340bf812b054e0872095c00f02fe1034005811b025505fe28a817d82fa085c790417d940e0864515412b8826105c219800b081a0cec09482170192321c58382810e1d04a64e68a23145a0fc41458716811f001420984171aae00f400784330016103419d8437072a1b9c377808f02361b7c08480e31aa204967f8839f1399038e28a8b3516260e8c4e6408f807a104c3738005001e10dc2068395082e002c0ac82a7043a14540de80810d5e069445e89290742249a033c03d001e00140058433011e038c76e84110812049403386f70cde1a7437186ef053e054c0be817f030204ac13c8229043a040c08c82a301021abc0d2892502520ca42b9802d0dca151c05388af012218f213cc03d0dee14f421b843309d2140428882cf0c4a18a42c585bd03961b240ee84710902124c379412b807a19bc17182e7043a024e14381030125019e09280e308121044219800b1dba023c095817d02fe05740a086c50cd21ad435f853d0532054c14a82cf04f20b9c10e828709d2040c28886270c5215d42de81290396019c35681f70c710a5635f86c5086e10cc363850109d608a46438103042e08642df4279853214f4167827908e20a54361848108fe1ab435b81cd039610841b983290b7a17741af429588e20a641bd84931a4e17f40e5861f0d5a144c24382190d6e0ca463c4279893a077436186ad06f6073c6ca4141800a002c0ac82a3028201f40f6c1fd037904ae21b84330d56199c14c812b03da07c4151821d09d2140428882cf0c4e0a1c2ba810302510876007800b1e8907c6002800b0102243a0f6c063034a050434d412581c61024047803d086e003c00584330a0a046c092869d0d56199c34f86a7021213bc585812b842e086409541258016003c204811b086610dc2828411007a00140be817f024a02040f6815d0d8a19a435886bf043a04242778217161507b636f86af034a0f72092c17f02fa102401e812502c21bdc33786df053e07c413881ec843b002c0078409023610cc21b8505052207b413d827d139d07b6005800f023610cc21b850504ee07b429e81f10cfa13bc2888795060507c629e81530b6a187c69485b10502049a0f6c6830e9a054c0848d990f0e351a092c40902fa05fc092800b001e046c21984370a0a3b7401e81f10dee1a0c38e874d042e08740848b03161607b41f583a7160907c60bf817d0016003c204811b082200f429e829302a60a7c0f886df0dde042427785b1161618a413885bc83e314f40bf817d042e0874289861d0c4a18a42ec858b0b7a072c13b87170e161b2c14d8ecb03e611c404184930e3607c4386842106e60ca41af427784ee09e458542938016003c204811b08663b7401e866f0ce619f410b821d09de31f45858c8907da0e9c6414125886610dc282803d056605040318125052614f414a866f0ce619f414c8217043a13bc3ca83030a250a5629e803d02a60a7c2da861f1a52144c2d88129043a0a0436f42938016003c08d803d0dee1a0c38e874d052e085c0a981090f0e351c09441258016003c08d8433086e141401e82930dee1a0c38e874d052e0424092878b04fa1e1a149c00b001e046c01e853d092a19bc339867d053213bc28886290b7a1e5413d878881c7110c047803d0526038c34e866701921a8a071c03d02fa05fc14a80e30dee032439e40e382a600f429e829f0a26187431485e90b7a0acc14e821704621b9c36e80c70ca2038c12e8e411b3a00d437582450d12034c21283d509820f0214ec437097e321214dc1f303b90a5601e8437097e19bc10b8c84852700f421b84bf145506ee1908ed682570564355866702560dd4081827b00c6069434f869b05460a1c17181ba82770a8c08d408f8886023a05bc1a511ed024e01e86e30dee0a7c2748e470b621abc31381410aea018c094408f811e024c05b813b042e2f6c1d581af888a2f3a09dc03d0dee19bc14f85130c4e15d40948063034a050435740b7807a10dc05b4093811e00f421b810317ae085c13d866f0dbe048404980b7897e305a049c229086e001400584330822102428082cf050e0a8c04088f6811f110c01e843713e612fc1d5844513d100f621b843302b2024c01e84830972099404782dd016d04ae35585bf0ccd04163228b5e81b3381c5a540b7811e102c2cd80d9020a04ec09584ef0cfa02dc13f8281024227e205bc08f0816166c06c800b001e))) (q (q (ReplayFast.packedGroup 6 0x12421b800f000a056401e8417081a355c1ca806503da024c35c812b037d024e01e841702b201240028d57001e106c21b840d072a01940f687210cf2002c0cf8069010207ea032c437001e00f420683950866002c20b833b000a355c20d804902b2145428d812b043a06fc08d8ad10cfa1c8c35f871700d209d415a814d0c9500f60238049007a10dc0ac84bf021201944f0817f042a04a404981ed1be606fa049c04702b200f40078109086e12fc024806513c205fc0648093072a0fdc1fa822903e219ca10ac065007a10dc25f804902b22ebc0238159007a003c0848437097e012403289e102fe032404981ad201223ac4e38df303d905fe023804902b210dc01e84bf00ca2dd4007810913c20854049873d0cf205fc5d781ad08de23ac390840b138e0d3c39b8ba9173e0fac1f683fa82ff056401e8437097e01240328baf0d72056401e8437097e012403281bf1be610f45c24065808e0564024822d007a10dc25f80651be607b40bf422d8126011c0248437001e0e541fb83f5045207c438e84b30e1d07c60ac81f080cb024c084804700ca05fe258873c80cb011c024815909661a0c06481bf00ca1b12084c437007a12fc0238049000a056420c8d5702122da45c2821b13ad042621b800f081e0e5400284191aae00f425f804902b205fc0f687210e6e0d1408481fb83f623aa084c4330016103c20c833b009210dc0ac8133025e04220fdc0470092056445a821b11b905fe219800b081e106419d8437007a12fc0abc04700920564071cb6d173e086c4ed4093886e00f425f8047009205645aa8b630436274a023c049007a0014005843302b2055c023809301c6106420784150dc6355c19d8b5706862d6a071c157008e024c01e86f7009210dc0ac80e3097e1b9c5b189d30a160e840fd8b6716ba38cc5ab40e382ae011c01e840902fe038a0fdc157008e012401e843702b20e641d184bf16c5055e024803d086e003c002800b0866056420b840d0826106c6ab833b0dde0e5437381ed0a2a146c568821d0235011e024803d086e003c002815902ae12fc37380470832103c6ab839503d904262648ad0808f00f40ab86e7086e12fc024800502b204240fd80471aba0fd40f6404782ae04240fd84e9007a0014007866f0dce10dc25f86f70092002c0ac86ef072a10740f683511ab606fc3578065018e194402381190d12041c11688c6808f012401e81591c82011c36e824b04d61bd425683db0bd62d3c11a8b7480cb277c0d688b4808f012401e815901fe040407080470dd618f41c1806511c907ee01e800f0dce10dc25f86f70092056411481fb072a08740f682e50466278c5dc83a1175508ce01e866f0dce01240ac82330ca2031c4f0850b13bd08ce6b7810083f7012400281591aba0fdc0f64109807a00140ab86e7086e12fc02481590dbe04246ae81ed07ea0fdc0f8cfb5036507b675a8b7f17520e8c4ee41b382b22de47ae8ada821300f436f866f0dee012421b800f001610cc0ac86ef0236141408484ef15b5055e024803d086e003c005843302b2102420a817f0dbe055c08d850504f609f456d417f807a1bdc01e84150cde10443718049000a002c0ac81410d5e0204237806911cd05f621b800f001610cc0ac811b0a0a2b420abc6df0cde1bdc21b800f001610cc377811b0a0a04242778b0a824b0fc4092412b800a002c0ac841b010201f415881ec82531ae40648668824b0a0438b4049887e01240498f13185d024e01e80930dce10dc0078005024a315c25f8515082e146c4fe851d1aae31441cf8c36824b00f404986e7086e003c0028125072a2ed41fa83f704521b7c09483a3138a27fc13f89f8825330a461e827f15e5049601e80930dce31441d089fc812700f4002800b0822104c20a84090dc619bc07180930d5e0204034890481c71bbc33786f7086e003c00584330dbe141408d810909de2bf2047c5950ad60432024c049086e105401e841b097e05f40248419081e10dc20a800f072a00146ab803d083612fc373806780ce09e478f8f0280cf329465883a1141d012601e80050016056403380e3011e049409586e702fe07ec0df81bd1be60b941518d590252102c371807d02ae012432886e1018e0bdc507417f807a049409586e7001e10dc071808f097e1bdc03386af034a05fc4e381b319c624a4515839f1be632c20d9c6e7000a12b437a844d1ab609e41d183a1194905fe002800b1aae020448b8929074622f2095c0e3011e00f409286f7000a002c20884090252024c3578081034a08cc219800b1dba0e6414f84ab074e144c3138575200d04a637786f7086e003c00584330dbe141408d810909de2cda049c43708660a8c10e8501059e024a092c005001e00f4071808f00ce10dc005843302b204ac0be8edd0822102425d83ab04d20494040807d03f606f46ac82a3015e377408d8129042e2f5c0168988824b049410b8a0f144622f40d283451d61055e13380050016020403e81fb008a3562092c90f034a0c2475840e380ce00f4337812501c61a0c224844b0d0219d41ef82550aae12bc7314125807a19bc0718683053219fc033800b086604ac76e8411081219dc092867d06f60b7c17382e51ab215c40ab85fd0c3e144428984ef043219cc18482a303e1055e248853b08e20774335412b886e12fc0be41258cfe) (ReplayFast.packedGroup 6 0x3b8a0ffcd5f038207fc246422184420baa2abc31d095d050605781408a933a3c20585f88a8f2db45678b9907d229422a2cbef07d62f9229ec0df01310f5e00283d68a77005428d414b81c2052a292c2ef1ac5147603b8da48073157409080388a370bc432a451180f601f40cf8d208a1f0d6c0e88d1e86670d1c037c12100dd0c7e08b840f023904260018009069a346c08485e5063e0d947c441098bb60ccc08444fb805200d440c44f980123a1a278c035159913be5a28031149d13b60198b44876709fc28583f1076513ae1a68e8e89c313ac01884e089d713ac49e80270f6913ae016802b1f0d138601580250f71137e58980bd15351366777827b09b2169a26eccef0b523bba26cc591135d118e0688f22889f3e2c22741d383a6118c4b641d383a607340e88be888a3126c22842c583e607dc03f41d5858a0752255c0191a91093e127855e869312ac1a444cd817a3f8a265c0bf200110ae1788dd0858f0b1c21544c9893e3de210ac4a9042912d605e90028967004471244b1817e379a257c369062509de2538276895b12847b7449989c6127c25c82ad1f0112560018e3089272f9c21f8b4289230f3426c448380122e9a23fc43f1321023e13d808f033911be11184bc88d300d44aa446788861f2a215c42b0279118e231899288cb28440e789fa88c7073c4bf43a3888632fa1a4c34907420e8c630445392da11144aa4437884231d45018b6a8867118c5d640f784ae03da214cb8d076f1114646400f801e10a45fd83b7182110a61dc83bb17e510965238423887e29aa210c421042e086450e44219eaa276220eca85088a292a1ffc2d90596140a024c429009105c62d782bd02e10fee2228a9487cf294c2228a9881ef137c1f08d8701ed0f7e0d68df087bb005467943db93522c5a1eac4fb09f10f0602f8ee2877f07447944397894e0e5a1b0c3ef06c236f21decd8d0502023a02acf9d14c615c41918ec10b3a064403b8e6f00a90e9e0cf8ec0873b29ac176843d14c50e4e2228a62870729bc531437f888a291a1bdc057015e18c21bac44511b90dce04d8ef901390d7e00480011ff10d461a889bf153e0e7c55a435186a226ec1d18a9886a30e841ce89b681230bbc178809106d90d265028a09073a280219ecc95006a2fb219dc3ab1a35080e01687ba832b138c75f845504060652194c40906690c6e1d48e8a86230ba42738e1904061152181c05f1d550a6e285829a86030cbc06bc5d30ad2035a17bc445108d0b9e18e8321108d0b7600e830081c7016c07142c386ca36e215dc3b5070d0ae61d78ed8856b3a040e042b3887a110444b42af879213ca14ec827087620aa14dc1370ec10a6616482d3022d0a5e21e888a852b09f471a429390ee10ec43d429189520bcc698428f887a28fa145c5f3080e017c04b8ee084f304d41d780f284ef000c13ac3c31ff909c6204839284a7016c79e4127818a0a5c1298561024d095624e845084a335bc208831e849b138c24f8e9106223e320aacd9f02a908f61cc8768847311746e04233834621a2118c5e10ba2377c197422d85be0b9c0ed421d8832046210ac3ff072907ae16d814a82e309340b8823c83ab34b42d081d4809307ac04582c30091084e18e83ab06960bfa0fdc2d90a6907c601a8b2083db2b340d9c43f164105fe2218c7482fb009c4394159804e21fa0abcd0f1c2e114a056ce9b0ab202b2063c0c5018e1ba20aac29f0a25054e64b827d186103ee07d88c7158e06b4569414d9ada184a0a0c01500ae3624157807c825705541f08548815b0dfc0564129825604a462181b111fd04ae5c788e1035a2d62094c1a7034a2482092c973181a2f0a084cd1b08123ab2071c45b01270d3474440699afe2c5a032c3eb04fa27241c485e10b2218544d3819c809317ec09e4047842e08d43f3403d84fe09ec429400f94ca29c41da8a688017296c2228aa0800b0014005843302b2012401e84110826105476e806501260204023800f0e521b1403488e7021208e2023c433007a104c208806501260014005841501023b74023804902b219dc334900916e2239c14783ab175e086c4ef400f808e01240ac800f01c612c45b140e3801e0494023804902b2038c2588bae81c701940498433001600f476e8411008e01240ac81ad0d6a0d1c071400f824a00f402481590756003c5aa812916e1003e01e815907560124082803d02b204941d584ab008e0a64219841100ca024c002800b082a020476e804902520a3c2898eb10c5206844ef8159007a10440248b4b024a054c02382990a7a1054204800f0016084c062812115a6195c08c85bd007a104402481590062295406f82310df904a603280930866002c01e8edd082201240ac81ad0d6a0d241a38b7c824b00f42088065012600140058415010201240ac88e70c120426002800b007a104420a8065012602040248159075607ea032c03d082610240248437086605642828065021204a4095812507e22d547ae87168257003c01e840903de10cc0058edd02ad04a6007803d081201940f784370866104c2828047009205645bc89e304362ee2084c00f007a102403281ef0016105408d8047009205645648ad704362702049c03d082a10440a040658866002c01e8edd082a104c2048049086e003c0ac811b0a0a05f438b81f103662d5413f8ac6807b)) (q (ReplayFast.packedGroup 6 0x17a6002897a8bcb001467a45dd800a392a2edc0051b7d16060028580840f001410345d9800a34e22e3c0050c25170e0028dc08b83001430245bd800a35520a8c00502a1004e0028012830306045654427884e115623e8ac4884f109c1948027102a094401a8b26884f115419485c10b7a02342e18427004e00d458089cb1012085c6cb8d6f0b560e646898d66884f2c2c5948235076a009c40b8d6f0732109c4e745c384a20c747d48027100a1f4c10b8d970b56344c6e68e7c89e735bc27985708b7b170419485bd0b8e16fa2dec2510b8616f22e3c5c7006a2c7a2e3c3a91ade009c01a88088b8709442dd80271019170619480270ffe0944278453788762b4a22ac32908aa07c412885368b7f110c01a8b248b7b110c01388128b6b10fc59841f1887e07c229bc43f1f45115656c84550119132e0188f3488fb10fc574447b878a09c222ac455158d0ca61948445030111560d18ad287ab00647074195800a0bb424f84e31b1e065422a82e104b60984269847b1d460f5429b4427842e1882046c42715ca023412885b4811b2b945878427099616d400282ef002e11f4068801300e3005c0c88e9d00e2380c7fb808d1efd132e2658b0e884f109c57245b9800a33c221cc0050871132e2228ace88fb11f458e803515c909c625180bf04e216e223ec5bd159e11f47068b0e88fb2cac2de8acf08822cbc64084a308fa132c4058025147916f65958443088a2cbc58785bb892a0ea418d831d08160bfa2dac035163909d625382748a77001429d45b19f3a298a2d7cd3d0bcd16a6733814f09a116863d68869068a22022cdc035086d0a96152811c8b172aec21e8aa08aeb3f94553456f888a20ca2a2c54517c515665b5844518b9153e01a8cc08a4f111414d4319806a0c6228fc27b1ecd0d9e16d8e8d06ce14da28dc44518bd142e014883089e70cfc1cc832d080334d46b343b384320eca1fcce131b720f7e1d783551b890f6e16581dc87830f141e0420584fe083204fc0a1013e015c1028e9d01750a460028290878302fc7ed439187ea3f4a1c2c019040d0dce29083da86330c646158f3b15e90c661b98319050231da1b9cb0104fa2ca21b1d00505530aa40e0434982420ef219bc3a909460e4218cc27f04f6311a0d8c1b1124e06945d241b1835a06c447241098212007428d40b380be0fcc19b834f138e030405943138036146a157ce9f161908561d28df284032f8c3bf8c3283f70c7422741f799ee28620dfc55119ed02ce1b980bb15aa0b8c05940fb800a3582052c0bb0402387c17483848083184c02e8dab013607dc0204067829e124201cc3c108b60d8c2ac803900ce0c641898ee3055e3594691806103f60ebc2258e9d03fe3f2c1a480a501f610f44c18023109d03ee10a8ed4814b116c1b185590632348c18982af03f6112c01c81ff1dc6018407d8e9d0782019c7bf8fcb069206fc0528181887a2b4a052c0a5114e00b446440a5887a25444078ae9014a06043ac434986923ffc56543499aca0ebc1898349042a25fc01182e6869326640168bee867310f45b84335887a2a2a194cff516250c661b18e9d0782138210ac3ef050236ec6d885e10a3e1644685848e83ff05ac74081fe80cf019c10a83c1087a1dd460541b18362069c48141fb80720d8c22d848d03f6122210ac3f3042a0d8c22d84010ade3a2c18c84411fdd0c662b7821507823a2c7628faf088210f46748c57135a3bb460b4107835a3c2a033c067063208547e583f306c635ac22d8401147200e4551856f07820cd4745814904520a6c54f8a9b0a16106420b87610eba041c3bc431986c6116c18c833500720ce420483e300c2016c1948ca5195a245461a8b11035a0a040cd85950ad6346450643298ab2355a18cc33f00720d8c1e08ee31a463f2c0308c35194a263c6568915162206b4140819b0b2a15441ef8e9d10cd08561b1845b09e60e34208833480cf019c7e5836308b608541f98334842b13cc1a783c301a60f0422d83630802052419f80390ade102c2088e8b082e085414dcf0f05360a047fd429b9a962bca10ac29b123632cc10a8c3c85370a6c015899085370a6c456821512fd0a6e1148319053608560d68214853730ec14d8af28633233c14d8918842b066c2ca85930aa2340c10a831915fe33dc4844319841a2c5c10d8cb6842b284c58b8a0080cf00e41b183c100ce0854753805b00c23f2c588898f195a30d448a8137050206b40cd85950ad6042c0908a0c842b102c033803906c6116c1e08339066a016c03083e3042a2c444c78cad186a245409b8281035a350210ac36308b60cd42ac8d5c80cf3f2c6524039800a116c1788d6106c60f047e58e9d069200e44c8802310d100e62b78d23065208547e5834900ce116c1b18e0106260fe419a833f1d3a0c6417e85c10b8e170c2a78d110a4e222c5988a270072249a1a4c3c108b60d8c2ac856f1c0213cc7e58329042a0fe419a8417094a3a741d785730aea10f41a48b111956263c6308eed17c90d262c589ef0e06166c1d0834914263bb4499459b805a26522c5c58b129a008c403458b870e33745e78577805a26122bac3c106c63f2c74e843d12fe008c4234573887a10ec21f8b848adf002477145618886290a0e6cc29130a07345e7455f888a10f45af455d870e3142194c36308b6104419445598002) (ReplayFast.packedGroup 6 0x110c02e84c910ee384c1fa83dd063a06541e743f5863a0bb402e813f07fa087610e814d082a0bfa1eec0310ff50c460188ab28467009c42e4041827e01020b2c165088a00d418881f7004e119c423886300621fc426683c904650c4607d8309804e21920b2c03502c905de13685ee82cb0c4423380fb02ca111421f891707ba323a0b2c32f034a11142328309042e0fd47de817302ee05942d1820a87eb16342c9857d1a060fd40b24309834a018c62e8f6b1d3a31941aa81cf1a5639cc184446594163dac74e8a1108ca0d542308a0e87eb05d4105431181f600d401b84450d3107de0fb86ad0621094e21f8cbc83ef00d407d81f108ce094c18881f70746009c43a855711190e8e0138875111e216c42684850efe22420fbc2ed04a215c42f28c41067e247c0d28c6f1e1616542a881f6862300d41d183f509523ff41e183110c7211140138847046708cc43743f58622094c222878087470c442228e68862318e41298467088a18dc7b58e9d06423b641ee8355074612a41e18e2f07ea07bc209850506223862282c5010a7214121d1cc35194e24540d281cf1a560d1c652425381f607c41d18253087e00d411e80271d7621da1d1c2530a3603ec0f8803508ce03ec34386050aae0e8a343c0fb0d0e0e8c12880270d391a1e07d8695087e32f412884850d0e1dfc66b469581f60bd4013869484a700d412945b9887e111465742538c72146c07d81f108ce094c17b85b9088a110c6498f6b1cf516e622c843f094216e42228c8e85ef10fc2228c8f0bae150c6778cae84a718e407d81f104a63cfc01382f68d0f009c441463981f6170e21f88c48a3700d42e180fb08ce07c428d86870c72181475d817e8c7318e435c802710ae1e8c00e8e308d731ae4013885e8d7306941f681cf004e28bc6e788568c730bb412885710bca31cc19f890b1dca069431c468798da0944673451b8a361a1c2228c5d05de177434d46b7894216e2343c687088a1a2601388548d0f0fb42228c5d18ca3a741ee81cf06aa1adc484463999fe343231ac323003238b22e1c4451852170c01a8c2a8b870944013884488cf00b407d863503e2170c05e80c10d12170c068802d01f618d40f880bd0006119c718803500623f7a2e1c0350b8600b407d863503e218e434346898062250a343c6870d5a094435c46879336100c18d86868c73170c01680fb0d1218e235cc0270f891ade0d28a2e8ce70bb433944c985da132235aca7d087a29da357c43f143518d63578635005a00c405f843f12891ace4c2843d13111ac649f843d12891abe31a85c30d5b0e9471746ab85e60f5a353cfc718b91a8e21f888a8d3f0db4247469d8886221211ec571047a35ba34dc44318cd1a6621f8cbd1102094464d4695987e212c1288c328c6b00d431a45d988b2176213cc22b04f11a3e22288668d1b10fc22189ac88ff111423f468b888a322a31ac6350b8600b431c80fb04a20c740138de90f851a26128802709c2080c3e387c31bda3d0c3e6468788862682340c443196119de2218c9e896712cc181466380120d2c72b44b3895211742594655806a31ba03cc5c700f205322e1c4450ca90cbe222866284a7111461840fb806a03ec12986770d023fb43438acc81f703ec343832e836710fc62140fb806a03ec7f6825303650cbe01a80fb065e38041b284051dd6017c2228031152a02f409f821c865f00d407d825308ba06d419740fb806a094c07d85c30d0f0d2c7754685805a00c44a04673817a13222e1c5c3005a110c10989528003000471845c3805a253a233c031127d03ee222845d05e200b422180fb132910860188a4c84a7094c01a867308ce19dc3408fed08ba04a46c285c308411a0e5bd83e9149d119e33b84671fda2d62340c67708ba06d4233867f999e2dea33bc0350ced19f647489628cef19dc2338027005a1edc128895c8cef19dc233802d12b519e64ae803912c919de233802d1e4919d601689568ce700d4339846708ba06d45b5467388ce2562338c02d0f6d19be21f8ca48c6b00b431a466b888a19a621f8a9a8ccf111421f8c628ccb10fc6284467806a119a331c43f186d197e013802d0f7d1956016847e88cf19547f6845d05e2197c013802d01f6119a32fc6551fda11741788251005a03ec22284431329080e01382028cb3009c3e04657805a268a32ac2f108ba03ec329c443087e3332328c43f1241193e0188aa68c9b10fc01388768c97085c6c24645805a2672320c02d130d18de22286368c7f10fc638463d805a18e621f899c8c6f10fc6474635887e26aa319ccab194e1dfc61a4631888a189e016898a8c4b3fa4618462380622a5230ec4451225175601689808b7f34244c5456180621fda29bc0bf02a113c601a889c899300640094455878a384a188c3111f61109e21e8b20865f111458643298baa0cba0f8c4550652109c27881f1099113c6213832909e214dc56b44f1890a13c20f8c48503e113262df8ded006215821eac32307a91216128831d03290c4e271849f0626127c2dc8e0507921214264431387923a42002c00506250e160028384821300140844041800a0102309c0051ae908e6002823887bb00141ee4605800a23620a6c005029910ae002842a8b6f00142db45fd800a3f622fdc0051af517ce0028e3e8bdb0014679430b800a0c2a2f5c0051a65))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad4123828f046a08a404f80a5087a2af40248a3e814b09f413d8a44813f08a42ab829b14722a8c024c3f100910276018806984e2001c2ab846304e2001c2ab80690b6101261b48dd50eda17c40e28049026a027c3b7406984e2001c7b586e700d20a4404e8025106d027611b82711ed6155c1b480b300ba07bc2cc813d0a7e029404e81c51baa09f47ea413d804a206421f883a8167147c58b85ab0b4e33f40598025108620041a1883a81672b845f78be707e2374c7bb406984e23dac3194007800e02cc06e858a800f01a411a80b303f6001c09e81ef02ae05540e7858d153905566e38ac3154504f61388069016607ec00385330dce08d41238083045203741c1838d14822b0413d8e3b17b210f422087710b56169c0e585230ad6185409e83f1156104f62f8813d021a055427a438d846a1dfc522827d0a421dc2003c393000e0a3e0f78698800f1b9c0038ab10efe0232003c39307060a3c0038ab6851f1dfc1474383953a1dfc51c41fb816601a411a824714fe07ec2998a830a420e0c0f781570dc90e0e54186f5146907ee1c986b4816700c4034c069016607bc0ab8c2308822fb2059caef14e202cc61380dd03f6009442041fb8dce301c03881fa81bb16ec0ab40b38726118a034c06914da02cc29980dd03de055c1c140dd94be1b9c53380b314e61484519827b04521bac75c83f10c320d543bd8cfd1b7235941c68f7714c60bec3bb40b3872616c2034c247093a17ac29980b303de055c03481ef046e037434a8441004a20fa34ac1ef00e2089c3b582198432085c35840dd83de1a5406e80251079037629080dc8d2b07bc0388695183a110c5a646958a421a52034cbe917de166413e82b900d102ce24e85eb0a6608dc37382470a3e08a43b880b30df61ae40ab86f8816709c425185bb0df21ae437d83651d3a02ca37dcc030a42302235cc51f162e16ac67e80250d721484222884300e22d4a35cc327107a308435c46f997d214845f746f3887a20ea2f5c5eb07261be43798be28df310f451486f780e23eb2379cbe703461bbe01280711065127611b8247178e12745e685210de62f2429986f70dde09c41c286328def2f3456e86f5845209fc3b846f3978e12745e68521046e07bc56e822904fe14cc3b8449d872612721a1c3431eed1bbe2208bbc8dd7148472f418983123e6a373c27106ca06d474e842f01651b965408a7681af035c7be46e3888211145b14105865e0412034c52100d11b862208c7a8dbf008c41146dd88823012366c03115450ce619c8b688d9708ac3c246c9834a178a363c21713d919de54b847b0ced1b167db8b7c8d8729440b28a668d7f2a5c21e8aae8d7b10ec5f3459787e2165a35ccda91d391ac610d8b4e8433274410c89f28d5b0f1476c4613856621a421d886c8b0309fc1f885f084e3160430982710b7611ec35842718c2609c46b4869d8d3a264421d89948d3b10f449b46999f421a62340cfaf0d011a6654f843b15351a06633843b18c509c6340847b0c2609c434c869b806224ea34cc6810c2611ec138843f0062251219ac33515091a062c086130ae60c7477b8947088624ea309c02d04e1172e7e285728b0300c413845738ae616043408b808b0311042228bae8adf110c55c453f8036160226fc5ab0b2a09f40cd820d033e341a138c27109be01c47068e1512d9137e21e827100e2138423d84df00463eca26fc071107503762208c2480e30374177801700e2004a24ecbc5087a2ef2231c5cb17d9114e21e896c87271254356437388c6137a095c53f02550c06179861282cb056c0b241fb84fe0fc40fd8a47169a0dcc5a841fb872609fc1f8830106aa3a74012856e82af055c0fd849d05d2139a138c27104a20c7477b84e084e3114c1e282710b46110c06c45a39fa22faa229c5a308a51a562228b528b47168c015837e835f06bc5a04687979e10f45eb466b8046207a31cc9570046206a319c025105d180e21e89748bdf10fc5f345a394c600ac4b64599804a20ca2c6c441157d15f65c18479170d14e6011881887ef00ac52341ef81820fdc0f7451b878e152c07783991e11141648181511869119e20181f7085911961f6827b1c22180c3c685f0876f06946c242f780ba1322173ca1902f628320bfc0270fb9059601a816502fe0b9c0188495087e3f720bfc16501f60b9c0f880c102fe0bdc1db817b00623cba17bc16505ce0344018843f09bd0b9e0b282e7017e0bdc24a8443004e00c43f98aab07470ea46b742f7817e00c433542e782ca11940bf82e705ee12540088443198a1774661863507450bde1738443076e05ec6548deb088605ec65480270c66166443342e785ce1254013843f047a21da173c0d10022009c17385dd0886324c79f886c85cf0bdc61882e71bd108ce1918dda82ff05940bf8031006a119c79c84950465119e21e8f36846731bc05f8a8682ff00d4119816508ce12540bf446781a21a6a119c03502ca1194119803108ce125431a858688cf00442ee80d11e6a30a463283ed039e009c62e8c63034e28bc1aa8e9d1aca21bc1e487f0846700c401a816508ce12542328c2b1f2a068c11e823288cf059406884651852068c6314465806a059407d8639092a094a1eece6b1d79065601a863e82cb06543568164879f00c454b41f7882a05320cac165006a009c23381f7087e) (q (ReplayFast.packedGroup 6 0x944038809f007e06ec052812b01a2132a095c03f029902960dd803f03e2027c17785b7029a04ac0528e9d06aa2da44848165034a31ac1f58a2f039a073c7b58c64825700fc04f81bb03e205341188ed91d3a0ebc1aa8257068a1114317812b16f1095e5b481651b8a31aa118c2ef0b6e0dd4484414d800e09c4630409f84a201c40d7803f80e2094404a809f046200fc5d08ed900620f24528403f812a08c45be81bb011a027c12b814d05de00b44af89db073e130411a803114a200fc1d783870c4237842ef85e704222e7c6be85ad098e182c26d84ad1745095e04a8b5b046302542e1409f812a027a0a6c0071f1e326204ac2510129032e0e782351cee160a04ac071029a02540658231068a111412b4231819606ec04a814d04ee08c2065c1bb078602540a6827702ca0ae41a28ed91d3a0ebc1aa832b0ba634441c3843d01950ae60b2843d11cd09de003817b05de16dc0f8425784ae0ae4317425793c60e7c76c8e9d075e0d543c74231888a23b412b832107d608c212bc8b51f0a23b20a6c07104ee0252095c2ef0b6e059401b800711b63bd476c834506aa0ebc19589d30ba60e7c21e8d110ab9032e1cf89de812b01c41e183c5012a032c1778257068209f41cd814d025600b423083c1059200fa1e0c997115a08d4364439b800e2dfc48a8ed9034a00c40cd8a990b260f246818d1d19550d060038cad1db23a7401683af06aa00c44cc8dc315463dac1f183c9196a372c65c81cf04da1d4a12bc2ef0bb6118400383de819701c404a83c3019605360a68ed91d3a0ebc1e48454829b001c76c83c907bd032e1e280950786108421c80cb02570f045c440cb887211841778ed91d3a0ebc1aa8dc51b8632e448d8a1507c60f9411a82171bc200b46cb8621133216942d5839b029a35f42ad8cfd023e131c19580cb04ae0d04095860e88c33b6474e83af08ab0d546e286cc8873001c61a4421878a0f0c17785db087210fc210443985de0f142ed8007012a0f0c1ef8ed91d3a0ebc1aa8dc51965103e10b8d9687bf00c454c409587860f7c038816505de3a741aa809507ae2e0c0e7846117010256003809502ca2e1c7a18b8087bf0f0c038816516ad0f3e7ad85d287870f0c21e86f6878b06ec03881f0878701c424943c19db20b261ef8e9c8377094416481bb18be11140388b6c87270e7c1c6c27f06c1080621f8c0083770b24100838d07820e4c1e283c300e20b2408180070376151a1e2c77f1dda01c45ce8f6b12bd0f0e0388ba087270b241c943c184020b240388b7c871b08041648071168d080622283c102ca0e34164810319460a6c76c83af040236ec2d78c9e84030b241e08165078626341e78f6b062608021e1cc3302ca00c47768a97062632821e0c44505922f8a1c9c07116b50e3612882c9000e32641648007088a01c45cc42c984a20b221a1c0570816103c7a043158a863d7a164cf3f00e209d6003827504ef001c7bd42758cde2dfa138c44516dd09564b08b48812b2f940b28b7e800f001c1e2827105f209d412a8095011909d613b82c8812b09dc00380bf05de0d0c13a801f07260254009427584aa0c5413a86e118bd09d61388007017e09d41e2831704aa0c541c682010882337c66d877f18990e3612a83150dba2f8a1a1c34308aa001a1a1c31504aa0d0c2208445173d0d0e12a800701a619dc5be4255871a095418a8fae84ab09c400380bf04ea09541c68277062a0d0c16483c5062e11041e08b3916762cf411a838315f50f061c6844104ee0c541a18007017e09d41e0802711410f061a18235071a1104138800704aa09dc18a83c5062e0e4c09a858119da1dfc62d438d800e0f14709838d068609dc344438d800e0f14709838c812b001c13880951ad50e4e1e08006871b0d0c13b82c904aa09c400380bf04ea0f1418b838d16322c6c58a823507062bca1c6c34304ee001c05f8275071a0e46013886e871b0d0c13b82c904aa09c400383c5062e35ac1aa829b1a3a16ac67e8db5196a1dfc61e42c984e2001c05f8275078a0bbc09f805d0b8e12d46d7825d048a0b8c16882c901322a9405d4383839e371a01fc13f00ba171c25a8daf01fa00fc12282d101310d0e1a18277062a09541388007017e09d41e28317088230945ed8c23183a35ac1aa84cd1d722bb21a1c007078a384c13b825504e2001c05f8275078a0c5c5f78be917da2f3c6b58355099a3ae4570431588f6001a13bc6ad000d09562588006840332841008c9c8373399423a4007800e09c41e184a7062e06e417782f908be10e20dcc007094e09c413a800907860c5c13b854106860e4418a8415082205b40dc836302d506e60b6807d010202c40dc8f1704a90c5618a8f4d031e1134121852d09a10d0e00383c30a82172a19ac3f10502369a147c3f1050234620fdc02702a9072e0128a4882ab00c43f5413d804a291a098c02514e50376098811a816710fc5eb40a5887a3e9a04fc5c3168d027621f889a800f02740038a9100622f7204ec00704e2027404f85570669027e003809d14ea1b9c5448a61151a027c54980dd150a110454781ef0b2e28da04fc39306690276018800704e202742ab8686813b03740038bcf004a20c40388069888a2d02024c43d179d001e13880070aae012404e858a809309c400385570dce027435f8271000e155c034809d0522) (ReplayFast.packedGroup 6 0x2dec5ac800701f62e2c1798031149e02fc2f288e107b62b343bf827b172a0f0c0324255827a001c0588b4502ae2dac4ec8385159a2d64003803109ba293c5c980bf0641060605f839682af04f4003815682ab198c181413d82aa04f401f802101f6036409e825102ab02c433f80b108aa02c40aa8b8b171a060409e41cb87da0d020c0c23d159a2d1423382f682ab02c401080fb168904f60e5846307ee00840ab8255027a05540c0832703e2175c2a18cef01b109561e780fb169106067f686c482ab04f40ab80211fda07c41e78ebb04ad04f615c8157004204f440c849507ea055209ec157004212541fa813c804302c4010839b016200840038b6b172e0954566818116b209fc00389d905e62d14018877f19de293c5ca8595017e0e5c2b585e507c6346447042558162008412a839b800e1152190c0191ff1095601080b1000e2e5c5b58b59000e09f45a281cf00623754527822b046a36bc1e38b94830302c4010800708c101967be856d1a3100860108065030209544ea8b7916822d545648b6f07de3b7c2ca8d1304a23aa45b4425580ca060401f839b078a1084128825508d205ec29d8321073e0e3446d808f115111a64eb895b011e2d5a210c47b078b019419c8180873701940c08021067225240168ac486733d9401f41818302072a190c92f005a27420c0c06500420c840c08b6f07362db41fc833887372dbc56483ef103a0d945aa8fb51aca0ebc6a28b77004a381452542b987360f120c0c06503020ae41e7c04717310ae61908181079e095c15c83f79036009c59f4181879e029403283cf064200840c0827f07de0d9402f82f9075e36ec08285e10ace16440878d7903390f3e03283cf008e0b0c5cc43cf80420c8403282c315a20f3c3ea802713a10f3e0f8827f1f26384c75d83af173e35142428ba080cb00840588b6b172e01940ab408f87de353c0e885950b26023c6898d03071203241024065959a09fc5c689d916b20f3c5bd80d1073e01941b08b8b0a7623821e7cacd13b22e347c98b93079e08f45c543cf971a2b341f789d906762d64094c8e102520d221cdc02701b1072e0e58023004e255212bc823004e2d1a0e5c67110310086058802103960c9c04f89d916d62e5c5c68b5907d609f4032850f07320e7c1d0895d16f62e4c02e80190ce6355c527833f1d4a0cb41e78b94839700840ab81cb1eda011c190863907d609f4287839b004e1eda0e5c1570042095c231804706420fac15c89d310362cfc5ab8ea90bbe35f437181cb062613345b283af1d850ae603282b9004e3c1c40f42b993a20e7c5a1425782ae008415c825706432d4c013882c85732dbc1fc8b7882af02c423040218162008415c845502ae094423b83210cea2cfa190c0b108aa11ec1fb8e9d064210821fbc469005a0fda210c35504fa3b5c2108f25005a11e45a84463903a009c5a0415788c6055a23dc969005a2d4a231c0b108c6115223bc959168111d61a68e2a88d31a6c4aa446380e6138222ace2716890ae65c5895f007e1b7a0abc2b9087a055a15cc66b12b5055e4b18023104d01ce1098ded02ad0086058846308d211d41b28e9d067211d401080bd02f60ae2010c47506ca01742de802100e6115415c4475816219fa231c0b108c611a65c58b47007e009c4114463820602c42318495168a119e0188fe688c702c417b82c308c104f6013813c829b05346d544619c462d1222ac43d1f2e29521f2c2f3017e0f9221cc3ef04fe3492210cb890afa256a15cc2b914990ca629083f106510f9602f801287b70bcc23342b980622d0a0d5c3b5035509e613c810e81630ae4058843d006a2d2a0d5c3870bbe17842e485d1035502c601a8b4280e70bc42e3813f00c23eec6e4807301620f6c08b407985e23bac202807887bf00a41e2cdd7103d0f0e1f1839687831d6c1cc84191aad0e5e1e3839686530a04194439b92aa2d4c1f5850e870700bc234437584fa14841944347847a07c21a0c121011d0cae13f831187de346215cc2b9006a00a431a881885930d346c442b9806a2d3c21d8b4a84ef3f3c6de42759c72295210ec43b16c506c621d88ea829b2b546e440958362009c02381b1029a059419380951c2636e41d783551b8a02720ddc477065906c60a68e131b720d541d781bb0362011c6e280471c260ebc6dc8355004a29cc0008495063a0c9c1778ebb0046370c0f8897d07c604fc10e425787f2011a0e6c1a51c6906ee0d8814d008e0c9c21f8025092a3aec0f8802312ea0fd453541b1887e0c9c04a883a829b11140958327012a0e440958165008e009c11a8327012a21c442383eb005a0e0c6b887bf1eea21aa095c4450bdd011e0038327012a011c4128027000e2d24023c14d039a0c9c04a812b04ae009c00381bb03621eac13e81a50bc638d46f6804684e309f410b8e3482570534095801d0b82095c003843f0621095e0038231887e302a0d8c0070ac220e20a6c14d000e06c20e6c00717860c9c04a89b4837720e40b28892836311140138be4829b0c9c04a80070d1d04ae13a812b000e2d7419381f104f6001c5d28e311b7200741aa88e503620d1c69d412b864e07c413a812b092a0c9c04a8007029a10fc01189ab02a206c46c28217144d053600386a28257001c33240a59fe62dfa01fc071007e027c5b6809f007e11141288c5e813f))) (q (ReplayFast.packedGroup 6 0x19410384030b6e195a032c9cb1476146c5934041811a00f400b803103223b042ce819f042200b40208e351b0a09b40658065084d032e0cf899b126a267c0e1839f1a1a03d4067859480cb3a7c7e140418b3a0844760819f002e064422c80650082181c7278deb05e207fc15485af1b0a0b8c07f8245079603cc1b6813f084d01060208064811b00f401a859d04223b040cf8031005a361471a826d04fa2ab45948e9f1349019676083630b39010600b81911d82138c7408451038100f6013808d007a21547068027007a00d442b403d804e023401e88471c1a0c5a01ec03d004e0234020820f0062001c00f829705e600b40328035052221e2032c0350fba21ec26e819c808300f4013808d008201943d580350f4e06fc06587a8837f007c1768e45005a00c43ce85410f2d019670680648197007c01c85e91fda0acc01680cb0f99019603280350fb9019601a8065039600c4439845d0622202429c801f00be3a2443b833f035a06fc7214311803e0bb4081802d0339072e018801f05da39140168035033b1fcc40485c70f81019601a88748083219c01a88630082219401c85e910d621bc0e78031005a1dfc3f887bf00ca201a020c7db0f4a00d4431804110d6073c018802d0fe21efc03281cb100d01960bb886f046a37541368e9e80831f6c6c9886d04360e8401680311dd21efc3f88041100d00f60138311007a001c18b403d804e02340ce8311062e007c01887ef040621343d087d910a60bb42e38065100608a4203803d071a0fbc09083c0862f00d44244311811a009c0ce8311000e0c5c0038031074a00d443f43a5800e007c13e84df0ad600d429c87dd0fe6081c1f28809094e21ca188c027011a0674706831080cb0c2c03280e705f10c461888317806a1e9a188c19d006200d400f82ed0fba21fc43a87f304fa00b426f87c10ad6171c1888808833b211c0ce820f800e00d4431419d8f4a21c413e80310fe21f6c01687bf10ce00d443182ef033a171c40383ef13e906764338871005a1efc13e80310fe2000c18b886b039e37540ce82350b2621bc10783c9099a201a18bc86700723d4c020831710de35441d78eda872f16345914375874a2ed21aac0bd0bf50a5e25083a91ff238a405f840b0a2a0cdc25c84e307a106d600f8ff882ef0f24266408d804e05dc0468027006a335478281b5052d0ace01687c8836b11740da86b708823eaa14bc297087a1f8214bc297073e10f40bd82f51102168415989671b26203c44a81cf005a00c43e387f9027e3f6c1d783c90c5a22641f182351bb2372a046c027011a05de21e885c811b009c7828035004e33540468031087a110444d827d112e05dc1aa81cf1baa08d444c4355807222520bbc3130ff1023601a802719aa001c17a808d0f561e643d887a9080210f42d0408d852e110404687e90fbe1f94016839707d600c43d983af0fa2359418b831306aa1f8c1ba87e6811b11042e485bd02ee2224443827d072600b411a80311baa02343e187f5039e01044414177873e05ec1a2840112ce229440b8235005a00c43e787fd027e01047ed889f075e073c31681771ba9172644285bb114516f618985b900621fd42ddc345080116e601887fc852f001c14b4401873e10047e4404185de12bc1b480408b6f060432745af82d63a046d1804c8b5b00b401387ce8b330d641ad8c9084df00d4137417d806a05f22b1c3991ec10bee2b18e4307da0bec680449d893a31722cbc3e3030116364cf85c71551162e64c8039194d14ee29d803e8b070fb41c58e428b0306dc0b5457d804e21cc43b8f4310e915b60ec81450131158e66e8d808ac300b434e455d805a009c3e3409388ba024a258c4b118e1151e7bb86010409150e01a86848a7300b429c45418b8e1e6a29fc5d304fe185a255c191064612aa196ccfd1a260cb44bb8d668a7300d432c44b1887631d206ec2e501b906e617a81b8853b12c414e45338d1a19f2233c4671a85148e02b8f40886716e4219409582b60252290c15b008d0d0e00a83428a3f001c5d8409f864e027a0bdc00702f5146e05f851a8707143c28f838312b9147e183850f12aa040433c8027007e1eda287c02d005e2d140808b4d007200fc29c44f385f6359a270c3eb09e5136e5298007149d132e0808a56898f12a42ec44b1888612c225ac45b060112c621f8896894f0fc468c449d888231d2107c5691a06083a241c3cd09a911ee2ca85ab041a058c0cd42e785ce0344505427987f22162107cd1104fe0fbc6dd8279041d101621e898a80c3101477580610832046a23cc99b01a2262a23bc1010865095e1f8825688d3001c31b4467888610fc675446381622e2a06ec3fd0506037222ac10116e50c1667e8d1300060c12210c25317150fde21d8b630c0a04121fac10117050f3e0808bb6878f18dc5bd43c59e620cb20ddc003041a34542d5839919fa06ea1e1c00300120a046c6856302190e6e13e8db2872f0d143174385888a02c21abc40b00f9008605880208693085c0e64341887e3342194c35706510c867cc830d99fa344c1868fa4860702bc00a8efc857302bc00a804c84af06941a44255842e0812010c0211721055e221843f1571040623880208087010c080413d889a134a032c36504a204242414021827a001c0588455027a001c0588021168a27645b5815704aa) (q (ReplayFast.packedGroup 6 0x15c1f88281019d071e0e38577038e02e4013833910a9071e05c82510f7a02e412880b9058602e40ca81c702ca009c13c8860838f02e4003802704a2216a0cac03d08aa00f405c8039007e3ee20c0c027105105f601e83ce82cf10fc1c140b9832a02e208fc4e110ad033e288811f021a0ef42b4819f0ba60f12065c03d049102e601e803516d5028601e80350062136a03cc0b116f501062a58409030100f603c8071007a080c01e8079008201c400d8e31099a0e5a01ec0b900f200f402080a102f60012050c03d0082006c03c80a108ea01c432f40a1817200f40208079003638c42668fed014208d406581cf0efe371c0208079003600c425840cb80f200f4020801b1c62133401c80711cb5028603c803d0082006c2668e31044a02840388390817300f403c8041003602e423a802d0d6502e6112803d008201e4050801b1c6213347f6817c814301c401c822105c6016c00d849f09c605ac0ce85e9049a3dcc18981670172001c2f680a10286030a03cc0790196033a0e1c02d1305032e03c8225007a010417882fb0676032c01a82771881032e0658079838601e401a843d0c89070e17d81c700f2010401e82f10a920c0401a828d0386034c2f980d11fc21dfc66341c38082089400d8e4f03850c0601e804105f601e4178803504ee31ba17dc2250082006c72784270387070c15a40b98172106c20a8fcc838f089401e842b038201e417a81c6851b010401e82f1198609de06885f2838f138c2158325089d01e603c81c7043f00d431341c7808200f46fd853880f3087c0e38225008200f4178833b04ee177401a8c9519221dfc58680790c4509de10f8225007a010419d81c70a9200d464a8c9102a608d40e78dd4843f0894020803d067600f4112842b0382083a0e3c225008200f401a833b18b9063e00d8451036e3d8c0c4417d806200b401e8039000e31a46328c61185231ac4c28a85039e0c2c1aa8f5902f903fe13f83ef1a2209da020c041051a03fa0becb0501a22bfa01ec17d007a063c01f80270781063e706817c807b00f40e3817d007e087c013801b000e00c421e818f0b821fe210fce0d004e001c00d884710ce1e0c2fa8583100d00f60be803f0079071e0be803f004e0c1c42e843d1c1a0dba0c7c84f1116203c17d8e4510d105f60c78035197a071c0c7822502fa06442ce8d6f06463c520e3c43d191501de03b81c6833b0b44778418f831e067422c416b87ba05aa0cec22508ae063c15982a8831f089410f822108ae006c7278035031e0674016840100ae070c057830088031014322419d831e00d4112821f0442115c200819d0036083c24e84971996009c29c877f0afa081c404449d893a08920c7c457033a087c00d8225056612840c782251ff202fc15a44a1844a0884159849d8942138c29684d304820ad2110c01b1c9e06dc1e4816f0316088222bc225033a12842ec845708b300d43124457844a06742508459043e006c727840108ae3b042ce819f036e08442978e3504da14542814457806a067424e8225094217641074401833a00d43538225094217642c382b39d8206442ce8d6f064639ac22b419d806a0674159821f003612dc200445f9f9237f46b344018a72067610f805700360894727819d1d82064405784dd036e0c0c180c14504670dac04d419d806a100401a851b043e006c112851d08be0c040ce819104651476112801b1c9e137410a819d85da020c018802706c60aa4722819c8a37147401b803518ee146c63784e11f8e0dba28dc0350a3a087c1128641003611440c8851a8a3b00d42c3451b884e0c0a26ecec1036e015c0e180af0ad912de2b88ec103220c8c6ff449d804e335207fc03501fe1a9a24bc02710f9087e07f803500821a9a0b4c21f02d1115e25b845688a30634726436f98ba027c42a42938646064476085710a3a071a146c0710079089601a849d00820894146802d0d3a125c228428d80b6006c1a68d1b01c6357420a8ead051a148c149428d86de396414644cd8a3e17b224ec681099a006c24e44cd81fe1a02213c2f3084d12c658d85c11545125e00d81910b3a3a0424b82b8884f02fc2f94225884e006c25884cd0b3a0644740822504c60ae42b044cd87aa12c62288427003600d4149c0271c620a4a253c0571e19127601a8e31096111460138612884f109c020803d18f601442208c5e884f109c04f803c884f00f40208051006a1272201c0350c8910060138cd5041d0f2600d85808783220421e88648387064418181c2831f009c0c743a7806a32ea0c7c0350afa21f20b4c18f02d105fe01a817e874b00d40ac43a1806a33221cbc027108d0d8e01a875e862f00d43114311804e16e215ac0350b9d0ace01685be855f009c3d342a9806a3f02107c0351cd107fe165818985d606dc0c441cb802e064415a8ec0808300f403880408387005c0c8859d1cde16ba0e0c19107ba3b02020c03d00a200d40208624837f0e7c4b340ff80a200f207ac05d013204fc77e40cf806a1752065c035186102360188a7a808300f40208051802e064476083231d02368c0284065874e178a020c03d00e200d401e859d04223b040cf804100622a540168e351b0a262c13682ae808300d4046803d0082005c0c88ec10b3a067c108829105e600c40168d85072e10f40e78d0d1ca2165411582350ab6) (ReplayFast.packedGroup 6 0xd0c1758519094904f615c8de5086a14ac09e42639a5e008209fc21f015e002c17982ef05e209a407e8263053204fc1e582a5055a05941b78b8b17420ed411a8704855b0ab417982f11f1e0ab417881f105d22894670881117410ba617882f3080e0bbc11a87050e120ed466042ad85e60bb417782f116fa322c64c8ca102ca0ed42038d510e850a96179813f05e207c417682ef054a0ab476884071aa21d0c3a8870909860cf2156c2f305da0bbc2748165072e0d9c5c38b7f04f60fb468b42a585e207c417982ef054a05941cb824905de003401a8465046a2e52152c2f105e60bbc203844515a21c2411a803517290a66179801105de09ae1e580f284d302bc00882b91d2e03bc09382638566091210fc383088a0bb4177821e84b710d402b846e84670bcc1768435001a0eb420a84110826020475984ba824f004407e825b01dd015e21a84bd055a12e2005c05705c20b94005823b08361394018826904b20974131852504660bcc17682f1080e1024081812f1ee60d4433d86e90e6a049c32d423388360e0c008800d05e20a94144823303e109a617784e505e610d42414263886a16a211dc2f3086a0bbc046826309050236134826b0571002e17982ef07a6091c005808d00160bcc12382ed07ce0bcc17783d305da0a6202bc0570476002e01882ed001508ee1798057048e0bbc1e982ed011a08ec14cc29907f6293a14cc2ed076a1c1411a841c84770bcc17683e6811b0bcc17682ef04761c141dd83b90851015e179843505de003404682e905320e0c05780990286090c248813b0a56015a09dc0af0022003400a813a85330ba40468011001a00540b28299015e02640a1813b86ae04ec00a80af06ae00440068289059f04bc08d429985d2004400682cf048604bc14c42cf82ca0ba41798011086a0bbc006801500ce0b3c21282eb016a0a941abc00d025e0d5a212c011001a04b408b811905460fa62058080859f0bcc21a82ef00ce0ba4008800d063e0b3c24842e9811a0f641c1841b05d10f66179843505de0034057837b01320acc0f5849085d30bc4179840703e208a4119c23305d21c62119c2ed0a4d07d6177800d05e207d4057823285d30bcc17682f11ae5023604681f583be005417481db016a07d477e42e985e610d417782d10a621242046c2ef001a0bc4057808d04670f64174814304650ba617481dc87b30044006801503ae07641a182eb027704b409d84a6811b0bcc17682ef05e207c40ca808d04f60f640b280350d062e321ecc2f105e60bbc20382290783153c38c408d85e207c417982ed072e0fa4046831984520bc4179840705de0fb418c8718871b360c618437d8de21aa40ae86c086ab02bc006853d06f5098e12e825b05710986131826105710b8e15584a68567003416882d30131049617982ef05e20dc409286ce835727945e08bbf177a2f1c0d58bca805700ac0188166849b00e401f4167878225d40b3824d0f72007c71881fc8427084c30182b312d9084e21284270c06084c4b642b386fa093612682e3084a109c4ba82b302cd09361aa897d049a25aa1aac25107b10b8e17685dd05c509361268973003235bc270839912e20d546fd894b12620e3445541ab873e06aa227cd050171109e4bc84270d3a25e412880270f95109e01a89a084ef16747608211033e0a52126c00712de093405f8276849b001c4b7824d078200647fc82e2884b10ec4ba4311884a106c003896f006624f41888f1103fa1ee400c80bf1ff214ca188c311084b106c213842512d9109e20d800712de00cc49e80bf036a0b8e1718974884b180c20dc03d02ca0e0a202c27b04fe313a1f4ca79185a30cc1f48c48880309ec61c436f97fe00f40b28b98869f0d3c5df41fd80520dba05dc05d017607f46fa426784c6099c0b640bb817637d207dc03d01f50fde0808b4c843308640d743dd875a0f3e1e989ef001e1cd2062c227002a0ae4026838300ea05944f786e90cb619ec10c80c513cd0f1609f8059868601621e0c45312e90ef60b2803d00410e5e01e816516be0e5c1fb8b60872f00f4080417d8d562e1a04ec03d0072009c04e803f105902760be8397005a02744cc4397807a0c46222838282fb009c01c803f11120c444308f53012902760138251063a027401e817d095e0e0a182c03d1a3a3a942d583051fcd0cb626f83eb06590e463f685c710010dbe011896e86cf00f45bd8165192d0d3e01e8b5902ca311a19dca65005201443f642fb860e0bea181ca65060616c2192ccfd1a26117a181ce0d08490bee06d893c81cf039c17d8ded02550bee07382fb087e20ec180c02514d50bee01f8109821204aa110ce930f71039e14680e7022310fc11240e787aa04aa072cadd14be0fa45de40db805e088202bc0db01ca02bc02b801505f503961b58cfa81b702bc02b801505e20c2c08885db05f6026467d80e701b6039415c8de5089a17a41b384d6822300541858301015e015c0618303013204441a7852286070ba40ee82df037a0d3c6c442e985d207d41814301815e015c00a82f3040e179405f82fb1e020dea17dc2c503ba0b7c77f42e3887625e2161c443087e305a146c43f17e909e610b89f084ef00cc49e424d80521ee2112c029107508860158a6484070d9401c8e9d1b7221aa0e3c7a50aae1eba0cac195088a071a067c0af002a)))) (q (q (ReplayFast.packedGroup 6 0x53c18f82f305e207c4203813c80eb013c115852b0a62014c1728289002a139403480b5009a020c1798011086a0bbc00684d5079a03ac74681bd025e0fa408d4053809e08ac2988069016a0bac00a800d00a6089c03f84110931014e027822b0a6201a405a82eb002a01ec029843100b2015c246852b009a020c1c1800b05e60bb4177800d05e201d405280810562111c751823301190296041838305e60bb421a82ef05e2105c04dc411012f12fc046c9ef0dd21cb421b8359043101d60968075043d01fe7598e7880f7013c115853100d202d40c982eb0862016402b848d089213040058015026601fc03d824280ff013c115853100d202d40c982eb026610c402c8057091a1124260800b086a005426a852500f7034c17982ed0466096c4f782270cf61cec32d80c701ed01a6115843100b2015c246804f0a56002c00680151b36126c71b82f3002210d400682f1082e102c2088419097201ec0de82a302360ab202bc22b009e14c40268083001a00540ed81f3016a01fa026c04f00b208ac005800d02ce02bc67d809b00ae372403480570456016400680af013610c400a8489011a037c026408d886208ac02c8489015e013c21a80151b36134a034c2f103e20bcc17684310a5608a4145806880af08ac02c8cfb03b20034057809b009e0bcc21a82ef0476090c24881f503d5013e02c822b08e2002c17982ed05de018c01b804f010602bc67d8057073a0f4c123800f0e5e1c14324837701521554315808d0e9212040568744811b0b042948237035d015e1158059009e33ec0ec81d7015e002c17982ed086a10c417880151b9209a407e82eb028202342448d9b082e08cc02b89ef06861ce42808c0e811b013c115805919f607640eb826901fa0bac0a0800d015e026c6e4800b0862005476880ab09ce04cc75b8611094d01f616a826a809f0164115800d08620054027849b058a1232027c08d00fa0bcc00882ef009e03f41e5809705b60b54079409785e60bbc1e58011001a091417580f31d1a0374768404f811a0bcc00882ef012e03bc03e8ed1002202340278383048a097c12c8e67024e031204bc01100fa0234027838301d603b4122825f04b2133c0c980c4809f0b6c16a80ea809b013c225804c811b01f400582f302ce016417783d3001e053c39786930116021c369864905b202d40ed407d801601641158431091e122411681f91d92076c16582e105e6059c1c182ef05e2088c03e83d3001e1cbc38287150dda082410c835917a101f616b829880b33a54052807d014e025c02c800b001a10c400a80af013205141a1808d0a6a02ac2738ddd0c2239b414340ab85e60bb4119825b13de089c070408d814a01f4053808d04560d0c17782f30796016400680af013205141aa8083012e11c400582ed086200542458d9b0466096c4f7813f0da21cd4323873f0e02107c0f484c303a9029e052807d00b208ac0058435001a10c474a80af01320514055848b014e052c07482b90892134a055c2f103e20bcc176852b080e08a4034cc0f0e320a6c2008068814f02bc21a8431002a122c6cd84d0814b01f402c80a507b23a52052c2f100fa07c402c822b08e2002c17982ef00c600dc1e98247001e1b4c0528083015e0242052c2ef05e6003c1e9839d02ce04dc0a48692812f01f402c82e1012e0dec74a409785c201f4172828700b208ac00582f305e200dc06980fd011a130411f84e5014a101c607874b0daa1c64384866107c20adc127408d84d23a5203ec2ef05e20ba403e8059045611c400582f3086a0bbc0068063006e3a5404180991bea050c046824301221244295813a81230bcc17783d3001e192438281e9014e0af42cf8554811b10d4130808d0476025c7b8815c80fb004403e800d01220b3a04bc261011a08ec0a3409186863a5203ec2ef05e20ba402c8015045601f40978011001a025c08c407d82060bbc006843105e2018c04882cd022a044c31d807b00fa19b4151828906da020c18c848b0dae13f4055829f0db50c6621a84311d32105c280409785de003403e80990661016602c82ef05e2025c1b6405985de0bc402c82e9815e0db202cc2ef05e20db4174801100b10ba6115848705de00341788015058a0db471b834300160bcc21a843105e2005420c8411082e129c77984bf0a020ab6607813e845708ac152c2ef05e20daa115c00b07ee08ac0eec00d002a02bc67d809b05ae0b140ee41e186e2077c13186cf005e07845fb426384c62fc41ad8bf684c70d741ac8c02845711140ef82ef05e20dc40b382ed17c6074c2cc86ce843f0bcc1788407181e0df209ecc0f027908663638bd282bb0bcc17682ef07b9051e17982ed086a0bbc25e83ce827f0bcc17689ef075a1ce209ec167073a051c26240c585e60bb406284ad0759031600582f305da10d425e89ef018a1ba4352815d0d7503be1e580ee81c3086437440a5886a08fc2728ee680170654070821f00160bcc00882ef05e20d0c1e281f10452029418c840507810296005821f01c200441e282f103e2029422282f300220bb41788063193214140678cac814b0bb417980a481c30bcc1778165027a0384124413d843e002c00883c481c3059410f82ef001a0bc40f880e10456118c232839681c3059409f821f015e002c177800d002a098c1de813d01fa038404c81d9058a) (q (ReplayFast.packedGroup 6 0xc22884aa80c703840318a6b004e00d43fc8251154d018e21f84ca80ab018c07480eb148e038424a8a6511820154046406381d203ac52380e100c6125419d40eb884603a607080e902ae125431a82b481d300f40808a57085609d2070c0df01c20344181803d01cb111426d40e194c600f43348a4c81bf00d42d840dd84f6334a06ac035154d031e531803317c1031624a8be4816f2f3c1f7843f16860314026803908762fa402b80b704fe159c2b585a70c3208146db84f5042214245f640b787de09fc0878135177a031c7a880b6818f10ec02b803917d22ef40638bed093e03fc17c8593077e059a063cbbd00722fa47ac81c503a60d947dd40c5887e2d0c5e783ef07162ef405bc595020e390c00d88f2816b175c02640af80860b0a056c057015710ec5fa40a99692001c5a240a797aa03445e7408b808601ea044c4a9017e0dd2021c0890086128c1d4800708160e5405f80a7045d02261d48d6f00860cfc056808909460ea4003808b007a06d40608045015224b2045c215011502a61f880a88117001c04580ab056a02345df40ab8086128c055408b8086128c04580ab817e271a045c007011209f4045808d856a0232045c00709de001c04587dd06921e9a045c08b042e073401288c2808702ac1d482ff1bde0f8c714801d071e35dc05680890946001c05783d1081a07bc75784bf03e2010c108822305be09140758135016a06540268bd717760cd447840b5840a09fc78c40af875237bc2068fcc815b0d2c1f98dee81570ea42518e1b08160cda054c53f1eed029e003826e81370654026408b804a26e2044c08b01120d7c0038bfd013602fc26480a58052210a04dc0890116001c5fe803314e5022e04483a301160c440038e928117022c29b80070391025e4f5821717a102467248834811b00cc187408b800e0a5c001831b07c605541d4842d003e07c4026808b17ea23d44f58cf91689022e0038297003e044427d4089800e00f4044816505220082044c007006a0ea46b78158810f00f43f488a5081e20b2042c03317e502060ca8bd080ff015c03ec4410d7901ee21d805680ef01dc7a58b3e80ef3f5c7068bbc80eb382c5fa4067858604ac0ad848480af015c03385a280d3001c09c406780ce00a41ea883e80cf38345fc4057982e10fc5a7404f9e36069c05b404d84022d1c022c04504e62f8a022c01f1c62011402683230ae2300421f8b471d82064403b404d840201445a340459cba2fc2015c19119a5005601181668017002c2f2400d802a004c005c015006e0bb4179800b02b600f400682e1049606341338e8508a23a0c15c83ad13de099476586d10cb61a9439d81e707c2060c2c48565005603e2006c00b007a0bcc17782f1009a013c00683d3001e015c0b38045029e0b5c1b682ef08620bc4397848f04c50116005803d05e6015c0b382ef009a003400783d3009e015400a869300ce1cbc04580870da61924168870501aa19740228e6f02d9019e74a805785de013c02b80af009e0acc04182ef009a0bcc005803d001a003c1e98063006e33ec369809108e20a92006c04f009a003403380af00d202640a183d880d3019c02782ef00af0bc40ec805680cf002c01e804d0056015202cc43d17e9014e0178166809f0134005803d05e60044176843505de003400a818f036e0624027807502de08b4155815d075a27bc12186d10e221aec0338197022e2eec0728bc2809b002c02c804d0862002c01e82ed05de0bc4034816700a60b5c16982db1d2e3a542478263024a1b3c39986ff0e5e06ac26181d1183d014e02682f300220bbc03e807f00f6002c01e82f3009a01a400882ef04d60bc40b382df05de10c477d848f00a501fe02680691d2901ee005803d009a01a40b3801105de0bc403f80f305a20b541b682ef08620bc4247807a80ff013474b407b84c61b3c32180850d2101a6057814505660a62026c00d009a02bc034856d00eb002c00a81b703120b8c0b7406985e20bbc026805786d60772026c2ef05e201341b8800b03be00f40b382630d9e1304069815b006e06441e486a10482079c0c386ff02e21612026c00b009a015c02cc1910791015e177843105e214c434f404f801600540db8e7f03110136026800b007a0bcc0088435001a0bc4116805703120b5c0ce804f023a303c271813e809f0bcc008800d05e2101c0978116809b10d421880590a56013c02b804d0a0d013e0278059801600542ce819102d63da202bc00b045a07fa026c00b009a015c027822d05ae062202bc2f1007a059c17781e0809b0bc4005803d02ce0bbc026804f06e2014e131869101121b3a027c2ef08620bc4295869e809b10c421a81df0a561034281400b886a10c4005822b00b2013c026808300a6123c244822d03f2076c17082d70596088c02b8507081a0ffa02bc2f30022003417880571c42101a02bc2f105e60044006811d181e3dcc09f4053809e08ac2988069016a0054029807505d6015c295804d0106016400582f300220034178813300f601fc08d8e8d181e1cc436a808b0d2d01fe099808307060bcc176843505de003417882a305420a9c04d808080f7020c1c182f305da10d4177800d05e2102c204840d00fe025a03ac2f3086a0bbc07e84e504ba120a029c22b009e14ac298804d0106002c008800d00a60b941448075047e) (ReplayFast.packedGroup 6 0x3c05f80090022012c01e80551e7211cc4e18f3302ca32b412a85a70b2201ac64680470b163b7c796406b806a012a02ac04b007a002400780bf088a2dbc0bd82488097003c05f8009002221445f240118012003c05f84950022012c5f98055169218346fd805080ab003c05f80090462012e24a80b9009600d402a404b8096003c05f8009017a16d202ac04b0022003c05f849500123d5c0708c40809700f400780bf092a00241244011892a002400780bf0022032c0088009001e02fc5a4800f017e002424a8bf30c1a3d3c004800f017e2f5405e8ae704f6000c01540118012003c05f82310012003c05f84950caa002400780bd02b607c424a8011009600d47ab404b82ca1254004800f017e0e8410b8547067e15c41b140118012003c05f8495074d002600180091c6200240078011032a015401e803f01a216cc05e80d1007a07c405f81651aa2012a02ac0d1002200f4004803907ea015421f837280ab004401e8009007201ac02a843280d700f40824055801e0344008803d001200e41fa80fb017a0a6c21f8cef0b26340c1068217141d012e01f816501a20c241c585ab004e1f6c12a8870802303445de80d100962d0c00780bf014e27a405e8ae10012015400880390169004602a80b501a22fa40688011009e059c04784d917de39d402b404f9fda2f9c05b8bee809703442f740098096013c0048f4a8097013c025800901860344035804d177a08f4049406b809e002459f804f0012030c0358093805220ba035c0d1177a37ec06880511779013e01a80c28097030c01a8f830013030c00780bd006a002423e8009018600d4025804d0642030c01a804b009a0354007404b8012030c01a80d1009617bc27c8d1b08ba0e6402789e701ca2f7a027c04b01a2030c01a80090bde13e422e845b01ce10fc60a8c1b08723062025c009018600d4027843f17ae192c4f840098186033c05880c3006a034400780bd00122b84574804b1a3610ec1d58aec8097003c05e80c3006a034457080511259002606f803501a2012c035800901260344001806f84f637e4669406b80de01ac4798099033e361410d80a38472015a04ccec10db101ae0018e430ad6154413d800902423464017810b07c6084c09a8e55067e33dc035819f014605bc04c8211038a34fc106406f801227a4049802900a21f5a025c0df0006390c2b5827b19a6337401a80d1001e01bc4f489f707de3d846dd89f1021e0e641d781351d9a346c02588b701e206b4365406f8006037c13d8cd31c86154466e803501a203245f78c1b00de0e641c382bb075e0ec461380cd11f2038c27c82dd085e113474840cd8ad6156c13d81ad0242178c01480cd02160afc127406f8006355c68d833f00de23e2064c0550c36000c721856b04f60fbc7b08f9309ee13d4086810f005e0b1c09180c90af2361430f846b0a25039614083ef07120d842f088f10ace16441a683c281bf00d400780bf014e00a41ea8830819f030c05880c3006a033c026800f017a00d456f80d5817e029c014823d1061033e0618035009a003c05e80d1019e2b8400780bd07aa13c2067c003061a390a061c0d1001e02fc06a808101be0394074803d01860b9c5bd83671916095c016820f1226033c23c40c381d2039406a80df010200f40618b8b07da00f4010838304f600441828b9507ae2e5c5c78027066a208406788e08187030c12940e981ca035404080d101be09ec0018bf117c227ac1f68e450376085c5a240e581aa020406f827b00060024072803d1c8627ac2a8856b17ea03a447a81ad0656346467b8bfd07c60cfc72940e981a200f45f08081000600240498d1b0ac62ff2072c07501aa037c04080e50d5e2762072c0d1078e03ec070838300422e5c27583ef0251038610b843f076e361420180271242067c164887681bf003c05e80de81ab003c05e80d501bf2b8c01e81ec81ab034406a8be101a200f41e340d580c62d641468b590c7e035407083ef01bd038607d834081bf0354357827f042e095476985ab073215ac68d8d190ca10356031842100c62efc5ac80c382ca009c061811f18ed030e06a83ed0186085c0dd40d582ca287c270817e8187059413f823d0749018e01e8bbe80ab000c18a400f801e015406f400f801e00f4181400f80c6015400780c300c6034407240c3952a00fc3f880270605018e02a8063006a298a031c03506fd015602a80630086015c21d8a6b00c701540218381007a018c2b78f2680c7015400780c1007a07c40318043000e030c71c81a7089e361410b89be8187015400780c1007a07c40318043070229e4629839714920ecc541405581aa015407080c3020600f40078011087e28c452884cb07ae297401384e10fd503560708063007a003c5578ab314fa29544de8165042e2af41f5827d037501560708063007a003c02a8aaf14aa025406a405581c200f400780e901d6015421f8a4880ab038403182350186040c01e800f087e28c452e8a5100aa0ed42ff40eb887e296a074c03d072e059436181a314b50386181830707aa0232031c19514c101560078a4f007e07ea007c00f00c600e42ba400f88760384031803900aa03a401e8a610606015c021860514d2297c0078a7305f6137c6d685f881d3018c070843f07060d2c747406380c600f41818a6b060e10ec02b808d01c2))) (q (q (ReplayFast.packedGroup 6 0x11146674065816e0d1a02dc047002e354a029c91d001621ca025c38306d236e45ab40498036012c00a404385e239d2020c32d001d008618e8f8c800f01bc5de40038006001c01084430192109a010c02d000e04ac05780078042000c1c1803d00b6000c1c1803d00fa000c1c1803d02ce001c1498e928007014c0018049007a019421e8b5700860872001c065087e01240ca800300ca00f40108085011209f402081ad0bc602f421e80cd046a369c2cb8b86808301240428065007a01043044089810a0124032803d004210f45c480fb16fa068c0be408580920654032803d0082001c021808504fa02240d6859b1c69022601e81b0810b0124021803d0042131c2334065809200f40038053006a2e3a029c049006a030a024c04900a62d2c095804900a602bc5a5405381163824024c0410042037c02b843b000e2fd4024802101be01fa020c2f300d6019402a800b008204ac1ef404180a601940268041000e0e045df8bf517a22fec05481a3034e003c04b829480cb01540328035000e0f1a032c007006a11a46674053804213ac00280bc80830104179806a8083010400180a1032a0b0c067404980a20892010c02100a6065401080490162014c0594049807a00840298bd700920084029803d01162f5a010c00700ca032c01e802080cb019401e80070043030c0104065800e02b202dc0df00ad014e02d80dd00b601945e383850126005c760819f00a601341798017000600bc0b3806b0b8e23bc56e834503c617342a68cf713c9019602d8065016200a4042802f02ce02340234053808e014a042c2f300ca02c4001802f02ce00a402d804d010a0224046c0170de5022600182f302ce01ac06985c701121e7c1c883451c7a078a044cec10b3a067c108843d1b0a2ba2042c83d002e3b042ce85c7033e08446c28aea80cb111402dc05b0162019401a8029015e20ca032c065006a014a032c03500b602c4070805b016202bc005805b0162000c47989e9042e07341db827d15c20f6c007405b80060bcc01e805b002e3b042ce819f0422031403585c700a22b846c28bbc80b700f4049800300b6007c044803d00a600f4007801f00060bcc1f285c700820134014880110820ca441e405b807a145a001c0e7011a00cc0014013802e011a001c065011a001c009805b004a000c41a4013800e23d40038bbf00ca0c9c04682f307020214012805f01aa20d4009827d002e02a404b81cc80cb023400380e501c6039c02680e9168a03ac0328ae3010a00942fb820680cb00940038835002e23d403284a91c86003c2b5828f13d501960038835002e09ec47a80ab17c2029c5fd823700c902ae00380430156015c72189eb0732156c78e40a7800e20d413d88f505e60bd406b83f117fa029c03f40eb81ce039400380e9168a001c179806b010903a607380a10585039e018808c81c703940038bbf000e00f45ac844301c63112072c0330119037601e838481ab0134259800e818b00bc01e8166811b039401e8a5f018a023406a80170322037451940e581ca110422280a114b103960628035148e02bc53140c587020c0c01e84db000e0312071c445008630c2070c445015e2ef206fc2f30bba00f40218007001e037c5e78bbd17c209dc28b40df85e6177401e800f087a00f40038bc517ea2f5c13b822481b72f3c5de89e911e62f9c57083331bc6041a06ac007011a021400b820681a306545e740cf832a2d02066c5c30d89031e3458b8a8143031c01980a1007a010c2d840cb8086001c02c40c78142001c01e804300b10216042854302cd028606384450702028470e80a881430e0405040c78086001c0638043000e0c5a064c04308fd031622184451556010c54a40c3800e194c0218636818300640bf407b8c0a01ea05fc2ed003e004a02cc05917c102f625a8572801b008c41d40038006003205cc0030a7501860018060816f000c17b40058006001205ac0030bf902ae0018bb4814b000c2fd406b800617ca025c0030bd9011e001830a8017000c00540138006004a008c0030235003e05580090086015c21d8c1a801302ac0048b53001e38345fe400f80122d4c055806b014900260558009009a003c5fe802f02ce015447c89f700222f340d2804a80230044007c009001e02aa004c0ab016a000c00482f10052011c00940b58012017c029400997fa0024055cfd517dd003e161815b009a121400740a78bba070204cc41b12710236183808c811f009c0fe4085805a036a039c41b0b59011601e804480d701ac1288bfc80d7000c01781670016014202ac00302a1012e001832705ee15c45788c0f067e154c67b40478032210a008c0a517f9003e04a8bde8013094401c884300e604c2001c047001e002402b8003002238c40554009801200940258003002238c4007800909da00240078003002238c40698e4f095600cc41a404b80060044718800f00a900460048033001e00440688493001e00440688be10dde0022008c00f001200440258033000e2f440358007168a03040038ae304f600240018cd3004a064441a406b800e2efa025c4450095015600480330519004602a8047002201ac0bd8b8d007a2fca035c00f018a2fca02acbd5007a2dbc008c4450021012e008804b001e02ba025c00f0255011e01980088023003c5f28009092a0212007c0310013) (ReplayFast.packedGroup 6 0x400180350012110c01380310022005401c80210539005600587f506262212007c47f00010036002800d006a002405c800f00230014000800b006a00242218027088a0044236400f8002004c0038005006a002405c801d00aa01ec039400d800a00040068327006a00c40138009088a00fc3cd8ded0f4900360038001001a085c0074011862621b2007c001001600140138327006a0024222803f0fd20fe43ed400d8002004c00380050016003401381a5064e111414a8035001200fc04e88a3004221c2006c4430001002e00281650001001e0ca8005801e0002001c15b00030014001800900020e0c08082510aae0604001800900020e0c002855707ed000600280bf000a000c0008008800700140588003007a001c0b3800b00a1001e0418292800713ec001800d000a18340038012801b06542854007803e00f41768007006600a41c880471c8a0132003c30700520882002c013001a006401e8be7000e011400288f3035a000c009803d17ca2f3c0088e350422167441980250052008c5708009009e059a008c01304da09f413d805917dd001e00680d1003200f4006807f002200247888013007a00a4019883314c6005c015800704da3a7c5704011807a2f9c0088003002600f404f8833064e2fbc2a2827d1b4e01244794011802600f404f883305de2f9c6c98be9136201a40b38bed00d6036c0bb857a801b006401e843d0882015c020804d001a3b0441d80150006004c00c803d0882015c21e8041009a006c7ea8c0b17ae0034760883b0052002435b82ef13e20e7c0b4806b06a606e447b81bf15d2017400881a9034200bc01b83e31a6e3aa201bc03d17ae1e443c980371b960c0201bc03d00ae0a1414184ff03161df47e687630a1a091431481850ee500be17783fd03ee0c02008c003007a302c4f8839f0ece00dc20a826d07fa0042006c03d001a059c0178009005220ec021800b007500be01e82ef00d600ec4f8400d807a00bc0048071001900ee001803d181606e40df8ae90076005c7a4819100e2072c004837903e600bc07a81668077000c00988f718160e7c0cf883b0046059c01d85950332071405d8300807715442e2806d00760bf201bc013007a066c71a8595042215442e2859d00da0bf401d883a8037004c01e801b033e014c13e8bd68037000c01e8c0b1d8227c441d85bb006e23dc00d804b17ad014e0018013181600dc0cd404b802609f41f58da1005216ac1c58008808700f44f840418032010c0028003007a10f447b8c0b17ae27c41c98f9f014a005c41d80258052008c012800902ce01041814043803200f4220805700863f5200cc01901b100de2ca8cfd1a2613cc7e44019806e00645be807900720fd201bc0370162002401c8476806f3edc00cc019004e0c9c01a8009007e375a00cc027064e014c40f40138026002401b8feb007a3f5c00c4013802600f403b4013802600dc59f8383008e2d6c013809f1035004e009855f0031004e00b803d105e01dc0094019806e00645de803d16ad006602f804b0032059c00c800900aa00dc59f80510125012e01b8061007a016c0254061806e383459f405f806e020c2878293007a008c417405b806e0402025c04b16c100de01b832e80830d940a64037801e010401b8053807e006201bc041006e003c0b280270552212c1fc88528083003c00c831d03ca10fc0e1800e806f000c3324019806a0022007c00f1e95004e0148008801f10fc5eb8013001e01340338094801f10fc5eb801904fa003c22180a30255006621f801904f2073200cc013021210fc47b40138012004c0268019006e1114017816700a6003c020826d04f601660308ae080a700bc0b3827d008300a4419800b13d20d2447940378cce00660048013009a10fc017802902ce02d441d40138026000c1184013801211140ad8029005e059c21f8327107601945f34009801201d40018009002600641938b8d0706009c410806f00ca2dea009c0190082004c0ca803702ca014a01bc003008200dc00981a5032a059402c8cc904e2286202cc009008200dc0098027005a05941938059134a019443f4059832a069414a807b042e0302009c00318820d3c0098445186213841544041808206cc02f40418006010402f805b003a01640ca8063005a01ec4cd800b06c501ee13e832508f5018e020805f02ca016c01680551349017e02d800900aa0e0a02dc00900b60e0c005846080b7010422286270016083a02cc0190083002403a403791ea0064001800911ea23840b28923123e00dc27082ae806f002430e88e08013002401e8bf48013002421e803d17c1002601b803d0012013201bc003007a2fcc0408041003e018c01e8e4515c600dc00f82ed007a02dc2e380908083002401e804d0102000c031803d00822fca01bc167136201ec5fb4009864e002401e815b006e023c41a403780be2d1405f80588033002401e864d1c45004e15480098032004c0268be10102000c5df8445168a005c0c88cd304da09f413d800900c22b8a009c013007a0e0c00c86308027006401b809b0026156201bc019006e013402d8be0806f006401e838d007a002c00c803701f619fc029c61d088a054c1a48a0a806f00f40634019806e006403e804700a602dc04d8c3f008a07c45c583b7042e285a03ec293070618f4146406f807a)) (q (ReplayFast.packedGroup 3 0x640e3820300aa219200cc001000a005c21f855c802f00140008013000e0034008800f002a16942bf8179039e002c1cd8035001200b4013803f0172093410188b080170014005800d006a0024013809d113e094465a40158016000c0038001002600140068011006a002401680270c16082c043821702c600fc04c8d0d04050046009800700060014005800d001e00d4004802d004e163c2c9857f1a0605e430581cf010e02744d98203007d003e00280010026001c0ba817302be05846c5400d888a0002001c0050002001c006803500121484001400d801a000e0028035001200b4001803f04a23d940074003800a) (ReplayFast.packedGroup 2 0xa001c001800d006a00b4004800b046a00040078251132d003e002803500120ce4000c001000e0014001800b046a10fc01388988017000c002800700260004006800f006a002404a8027002200542d2857f02f2073c005839b002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25208 : (runProg 6 (evenMask 217) (s25208,get4 s25208 0) p25208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h74 h83 h85 h89 h110 h115 h116 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s25208 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6780 u83 83),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1244 96),(R (R Z7238 u74 74) u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2339,(R (R Z7607 u83 83) u118 118),Z2339,Z2339⟩,Z3830⟩,⟨⟨Z298,(R Z6858 u118 118),Z298,Z298⟩,⟨Z1486,(R Z7340 u85 85),Z1486,Z1486⟩,⟨Z2822,(R Z7714 u89 89),Z2822,Z2822⟩,Z4178⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z6974 u85 85),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R Z1761 u114 114),(R Z7435 u89 89),(R Z1761 u114 114),(R Z1761 u114 114)⟩,Z3152,Z4488⟩,⟨⟨Z992,(R Z7109 u85 85),Z992,Z992⟩,⟨Z2083,(R Z7526 u118 118),Z2083,Z2083⟩,Z3501,(R Z6119 u83 83)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z6797,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1351,(R Z7265 u74 74),Z1351,Z1351⟩,⟨(R u48 Z2403 48),(R Z7629 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3875⟩,⟨⟨(R Z352 u67 67),Z6881,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1546 96),Z7360,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2924 113),Z7746,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4284⟩,⟨⟨Z676,(R Z7004 u118 118),Z676,Z676⟩,⟨(R u116 Z1854 116),(R Z7456 u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3222,Z4594⟩,⟨⟨Z1098,Z7142,Z1098,Z1098⟩,⟨Z2146,Z7544,Z2146,Z2146⟩,Z3543,(R Z6719 u85 85)⟩⟩,⟨⟨⟨Z180,(R Z6816 u83 83),Z180,Z180⟩,⟨Z1405,Z7303,Z1405,Z1405⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7653 u85 85),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z4014⟩,⟨⟨(R u65 Z450 65),(R Z6919 u83 83),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1579 32),Z7394,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2999,Z7775,Z2999,Z2999⟩,Z4352⟩,⟨⟨Z762,Z7059,Z762,Z762⟩,⟨Z1928,(R (R Z7490 u83 83) u89 89),Z1928,Z1928⟩,(R u48 (R u32 Z3284 32) 48),Z4674⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z7188 u74 74),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2214,(R (R Z7570 u83 83) u85 85),Z2214,Z2214⟩,Z3635,Z6739⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6838 u89 89),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1450 96),(R (R Z7321 u83 83) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u50 Z2746 50),(R Z7690 u89 89),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z4104⟩,⟨⟨Z545,Z6950,Z545,Z545⟩,⟨(R u96 Z1644 96),(R Z7413 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z3078 u52 52),Z7817,(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4430⟩,⟨⟨(R u50 Z898 50),Z7088,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z2002,(R Z7508 u85 85),Z2002,Z2002⟩,Z3433,Z5266⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z7212 u74 74),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2261 48),(R Z7588 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3701,(R (R Z6759 u74 74) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6784,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1255,(R (R Z7245 u74 74) u89 89),Z1255,Z1255⟩,⟨(R u112 (R u110 Z2375 110) 112),(R Z7611 u83 83),(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,Z3859⟩,⟨⟨(R u3 Z317 3),Z6862,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7345 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R Z2834 u115 115),(R Z7731 u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z4202⟩,⟨⟨Z628,(R Z6982 u89 89),Z628,Z628⟩,⟨Z1770,(R Z7441 u89 89),Z1770,Z1770⟩,Z3158,Z4496⟩,⟨⟨Z1027,(R (R Z7123 u89 89) u118 118),Z1027,Z1027⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7530,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3514,Z6345⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z6802,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z7283 u74 74) u118 118),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2410 48),(R (R Z7633 u85 85) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3879⟩,⟨⟨Z375,Z6887,Z375,Z375⟩,⟨(R u96 Z1556 96),Z7366,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2936 113),Z7751,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4296⟩,⟨⟨(R Z695 u46 46),(R Z7028 u118 118),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1873,Z7460,Z1873,Z1873⟩,Z3236,Z4614⟩,⟨⟨Z1103,Z7151,Z1103,Z1103⟩,⟨Z2170,Z7549,Z2170,Z2170⟩,Z3559,Z6723⟩⟩,⟨⟨⟨Z186,(R Z6820 u85 85),Z186,Z186⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z7308 u85 85),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u116 Z2672 116),(R Z7660 u85 85),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z4028⟩,⟨⟨Z478,(R Z6933 u83 83),Z478,Z478⟩,⟨(R u96 Z1599 96),(R Z7400 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7781,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4370⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7068,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1943,(R Z7494 u83 83),Z1943,Z1943⟩,Z3337,Z4692⟩,⟨⟨Z1152,(R Z7192 u74 74),Z1152,Z1152⟩,⟨Z2235,(R (R Z7575 u83 83) u85 85),Z2235,Z2235⟩,Z3644,Z6744⟩⟩,⟨⟨⟨Z267,(R Z6843 u118 118),Z267,Z267⟩,⟨(R u96 Z1457 96),(R Z7325 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u50 Z2751 50),(R Z7695 u89 89),(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z4130⟩,⟨⟨Z557,Z6955,Z557,Z557⟩,⟨(R u96 Z1652 96),(R (R Z7418 u83 83) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z3105,(R Z7846 u118 118),Z3105,Z3105⟩,Z4444⟩,⟨⟨(R Z931 u114 114),Z7094,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z2022,(R Z7512 u89 89),Z2022,Z2022⟩,Z3446,Z5537⟩,⟨⟨(R u32 Z1209 32),(R (R Z7217 u74 74) u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2308,(R Z7593 u83 83),Z2308,Z2308⟩,Z3716,(R Z6763 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1307,(R Z7253 u74 74),Z1307,Z1307⟩,⟨(R u112 (R u110 Z2385 110) 112),(R Z7616 u83 83),(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,Z3866⟩,⟨⟨Z335,Z6867,Z335,Z335⟩,⟨(R u32 Z1520 32),(R Z7351 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2861 u52 52),Z7737,(R Z2861 u52 52),(R Z2861 u52 52)⟩,Z4224⟩,⟨⟨Z645,(R Z6991 u89 89),Z645,Z645⟩,⟨Z1796,Z7446,Z1796,Z1796⟩,(R Z3182 u46 46),Z4528⟩,⟨⟨(R u116 Z1031 116),(R Z7132 u118 118),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2130,Z7535,Z2130,Z2130⟩,Z3521,(R (R Z6429 u83 83) u118 118)⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R (R Z6807 u83 83) u89 89),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1371,Z7293,Z1371,Z1371⟩,⟨(R u113 Z2516 113),(R Z7643 u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3886⟩,⟨⟨Z382,Z6897,Z382,Z382⟩,⟨(R u96 Z1560 96),Z7373,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u50 Z2964 50),(R Z7760 u118 118),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4326⟩,⟨⟨(R u110 Z707 110),(R (R Z7040 u74 74) u83 83),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1899,(R Z7469 u118 118),Z1899,Z1899⟩,Z3255,Z4632⟩,⟨⟨Z1114,Z7167,Z1114,Z1114⟩,⟨Z2191,(R Z7559 u118 118),Z2191,Z2191⟩,Z3613,Z6730⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z6827 u85 85),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1424 32),Z7312,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7668 u85 85) u118 118),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z4070⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6938,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1603 96),Z7404,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z3046 u115 115),(R Z7790 u118 118),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4396⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7077 u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u110 Z1968 110),(R Z7499 u83 83),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3378,Z4708⟩,⟨⟨Z1164,(R (R Z7202 u74 74) u83 83),Z1164,Z1164⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7579 u83 83) u89 89),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3665,(R Z6748 u74 74)⟩⟩,⟨⟨⟨Z276,Z6847,Z276,Z276⟩,⟨Z1477,(R Z7330 u83 83),Z1477,Z1477⟩,⟨Z2787,(R (R Z7700 u89 89) u118 118),Z2787,Z2787⟩,Z4142⟩,⟨⟨(R Z563 u67 67),(R (R Z6960 u83 83) u89 89),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7422 u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3121,Z4452⟩,⟨⟨Z941,(R Z7099 u83 83),Z941,Z941⟩,⟨(R Z2029 u111 111),(R (R Z7517 u89 89) u118 118),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3452,Z5662⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7222 u74 74) u83 83) u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2315,(R Z7597 u83 83),Z2315,Z2315⟩,Z3764,Z6769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z6793 u83 83),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1316,(R Z7258 u74 74),Z1316,Z1316⟩,⟨(R u112 (R u110 Z2389 110) 112),(R (R Z7625 u83 83) u118 118),(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,Z3871⟩,⟨⟨(R Z347 u67 67),(R Z6876 u118 118),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1532 32),Z7355,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2866 u52 52),Z7741,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4246⟩,⟨⟨Z666,Z6998,Z666,Z666⟩,⟨Z1818,Z7451,Z1818,Z1818⟩,(R u110 Z3194 110),Z4536⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z7136,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2136,Z7539,Z2136,Z2136⟩,Z3527,(R Z6714 u74 74)⟩⟩,⟨⟨⟨(R u3 Z146 3),(R Z6811 u83 83),(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1378,Z7297,Z1378,Z1378⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7648 u85 85),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3990⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z6907 u74 74),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1575 32),(R Z7389 u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2993 u114 114),Z7768,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4342⟩,⟨⟨Z745,(R Z7052 u74 74),Z745,Z745⟩,⟨Z1920,Z7483,Z1920,Z1920⟩,(R (R Z3262 u111 111) u128 128),Z4656⟩,⟨⟨Z1138,(R Z7179 u74 74),Z1138,Z1138⟩,⟨Z2205,Z7565,Z2205,Z2205⟩,Z3617,(R Z6735 u83 83)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6831 u89 89),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1440 96),Z7317,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2718 113),(R (R Z7681 u85 85) u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4094⟩,⟨⟨Z531,(R Z6946 u83 83),Z531,Z531⟩,⟨(R u96 Z1607 96),Z7409,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z3051 u115 115),(R Z7811 u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4414⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7084 u89 89),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1990,(R Z7503 u85 85),Z1990,Z1990⟩,Z3397,Z4784⟩,⟨⟨Z1194,(R Z7206 u74 74),Z1194,Z1194⟩,⟨(R u48 Z2253 48),(R (R Z7584 u83 83) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3680,(R (R Z6752 u74 74) u85 85)⟩⟩,⟨⟨⟨Z291,Z6852,Z291,Z291⟩,⟨Z1481,(R Z7335 u85 85),Z1481,Z1481⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7707 u89 89) u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4162⟩,⟨⟨Z590,(R Z6970 u83 83),Z590,Z590⟩,⟨(R u50 Z1724 50),(R (R Z7429 u85 85) u118 118),(R u50 Z1724 50),(R u50 Z1724 50)⟩,Z3132,Z4466⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7104 u83 83),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u48 Z2041 48),(R Z7521 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3462,Z5745⟩,⟨⟨(R u96 Z1236 96),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u110 Z2329 110),(R Z7602 u83 83),(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3825,(R Z6774 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6781 u85 85),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1245 96),(R (R Z7239 u74 74) u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2340,(R Z7608 u83 83),Z2340,Z2340⟩,Z3831⟩,⟨⟨Z300,Z6859,Z300,Z300⟩,⟨Z1502,(R Z7342 u85 85),Z1502,Z1502⟩,⟨Z2823,(R Z7717 u89 89),Z2823,Z2823⟩,Z4182⟩,⟨⟨Z618,(R Z6975 u85 85),Z618,Z618⟩,⟨(R Z1762 u114 114),(R Z7436 u89 89),(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z3153,Z4490⟩,⟨⟨Z1010,(R (R Z7113 u85 85) u118 118),Z1010,Z1010⟩,⟨Z2084,Z7527,Z2084,Z2084⟩,Z3503,(R Z6241 u83 83)⟩⟩,⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z6798,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z7267 u74 74) u118 118),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2405 48),(R Z7630 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3876⟩,⟨⟨Z353,Z6882,Z353,Z353⟩,⟨(R u96 Z1547 96),Z7361,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2927 113),Z7747,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4286⟩,⟨⟨Z677,Z7008,Z677,Z677⟩,⟨(R u116 Z1860 116),Z7457,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3223,Z4602⟩,⟨⟨Z1099,Z7143,Z1099,Z1099⟩,⟨Z2156,Z7545,Z2156,Z2156⟩,Z3553,(R Z6720 u89 89)⟩⟩,⟨⟨⟨Z182,(R Z6817 u83 83),Z182,Z182⟩,⟨(R (R Z1407 u83 83) u89 89),Z7304,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7655 u85 85) u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z4020⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z6923,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1580 32),Z7396,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z3018,Z7778,Z3018,Z3018⟩,Z4354⟩,⟨⟨Z764,Z7061,Z764,Z764⟩,⟨Z1930,(R Z7491 u83 83),Z1930,Z1930⟩,Z3328,Z4676⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R (R Z7189 u74 74) u83 83),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2229,(R (R Z7571 u83 83) u85 85),Z2229,Z2229⟩,Z3637,Z6740⟩⟩,⟨⟨⟨Z247,Z6839,Z247,Z247⟩,⟨(R u96 Z1451 96),(R Z7322 u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u50 Z2747 50),(R (R Z7692 u89 89) u118 118),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z4114⟩,⟨⟨Z548,Z6951,Z548,Z548⟩,⟨(R u96 Z1645 96),(R Z7414 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 Z3080 116),(R Z7824 u118 118),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4434⟩,⟨⟨(R u50 Z901 50),(R Z7090 u118 118),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z2015,(R Z7509 u85 85),Z2015,Z2015⟩,Z3434,Z5383⟩,⟨⟨Z1201,(R Z7214 u74 74),Z1201,Z1201⟩,⟨Z2295,(R Z7589 u83 83),Z2295,Z2295⟩,Z3703,(R Z6760 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6785,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7248 u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 (R u110 Z2376 110) 112),(R (R Z7613 u83 83) u118 118),(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,Z3860⟩,⟨⟨Z320,(R Z6864 u118 118),Z320,Z320⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7348 u89 89) u118 118),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R Z2835 u115 115),Z7733,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z4210⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6983 u89 89),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u3 Z1774 3),(R Z7443 u89 89),(R u3 Z1774 3),(R u3 Z1774 3)⟩,Z3163,Z4518⟩,⟨⟨(R u116 Z1028 116),Z7128,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7531,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3515,Z6347⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z6803,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1360,(R (R Z7284 u74 74) u118 118),Z1360,Z1360⟩,⟨(R u48 Z2411 48),(R (R Z7634 u85 85) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3880⟩,⟨⟨Z377,(R Z6888 u83 83),Z377,Z377⟩,⟨(R u96 Z1557 96),Z7367,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2946,Z7752,Z2946,Z2946⟩,Z4306⟩,⟨⟨(R Z697 u46 46),(R Z7030 u118 118),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7461,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3248,Z4618⟩,⟨⟨Z1104,(R Z7153 u118 118),Z1104,Z1104⟩,⟨(R u110 Z2179 110),Z7551,(R u110 Z2179 110),(R u110 Z2179 110)⟩,Z3560,Z6724⟩⟩,⟨⟨⟨Z187,(R Z6821 u85 85),Z187,Z187⟩,⟨Z1413,(R Z7309 u89 89),Z1413,Z1413⟩,⟨(R u116 Z2673 116),(R (R Z7662 u85 85) u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z4050⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z6934 u85 85),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1600 96),Z7401,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z3031,(R Z7787 u118 118),Z3031,Z3031⟩,Z4378⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z7069 u83 83),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u110 Z1955 110),(R (R Z7496 u83 83) u118 118),(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z3339,Z4700⟩,⟨⟨Z1159,(R Z7193 u74 74),Z1159,Z1159⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7576 u83 83) u85 85),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3654,Z6745⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z6844,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1458 96),(R (R Z7327 u83 83) u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u50 Z2752 50),(R Z7696 u89 89),(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z4134⟩,⟨⟨(R Z559 u67 67),Z6956,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7419 u83 83),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z3108,(R Z7847 u118 118),Z3108,Z3108⟩,Z4446⟩,⟨⟨(R Z932 u114 114),(R (R Z7096 u83 83) u89 89),(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7513 u89 89),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z3447,Z5597⟩,⟨⟨(R u32 Z1210 32),(R (R Z7218 u74 74) u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2312,(R Z7594 u83 83),Z2312,Z2312⟩,Z3756,Z6765⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z6790,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1310,(R Z7255 u74 74),Z1310,Z1310⟩,⟨(R u112 (R u110 Z2386 110) 112),(R Z7617 u83 83),(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,Z3868⟩,⟨⟨Z336,Z6868,Z336,Z336⟩,⟨(R u32 Z1521 32),(R Z7352 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2862 u52 52),Z7738,(R Z2862 u52 52),(R Z2862 u52 52)⟩,Z4232⟩,⟨⟨Z647,Z6992,Z647,Z647⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7448 u118 118),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R Z3184 u46 46),Z4530⟩,⟨⟨(R u116 Z1035 116),Z7133,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2133,Z7536,Z2133,Z2133⟩,Z3522,(R (R Z6431 u83 83) u118 118)⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R Z6808 u83 83),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1373,(R Z7294 u83 83),Z1373,Z1373⟩,⟨(R u113 Z2517 113),(R Z7644 u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3974⟩,⟨⟨Z385,(R Z6902 u74 74),Z385,Z385⟩,⟨Z1572,(R Z7378 u118 118),Z1572,Z1572⟩,⟨Z2965,(R Z7762 u118 118),Z2965,Z2965⟩,Z4330⟩,⟨⟨(R u110 Z717 110),(R Z7043 u74 74),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1911,Z7473,Z1911,Z1911⟩,(R (R Z3258 u111 111) u128 128),Z4648⟩,⟨⟨Z1119,Z7169,Z1119,Z1119⟩,⟨Z2192,(R Z7560 u118 118),Z2192,Z2192⟩,Z3614,(R Z6731 u74 74)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z6828 u85 85),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1425 32),Z7313,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7670 u85 85),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z4078⟩,⟨⟨Z512,Z6939,Z512,Z512⟩,⟨(R u96 Z1604 96),(R Z7406 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z3047 u115 115),Z7791,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4400⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7079,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7500 u83 83),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3380,Z4714⟩,⟨⟨Z1167,(R (R Z7203 u74 74) u85 85),Z1167,Z1167⟩,⟨(R Z2241 u111 111),(R (R Z7580 u83 83) u89 89),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3666,(R Z6749 u74 74)⟩⟩,⟨⟨⟨Z284,Z6848,Z284,Z284⟩,⟨Z1478,(R Z7331 u83 83),Z1478,Z1478⟩,⟨Z2797,(R Z7701 u89 89),Z2797,Z2797⟩,Z4146⟩,⟨⟨(R Z564 u67 67),(R Z6961 u83 83),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7424 u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z3128 u57 57),Z4454⟩,⟨⟨(R u3 Z942 3),(R Z7100 u83 83),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u48 Z2032 48),(R Z7518 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3455,Z5673⟩,⟨⟨(R u96 Z1229 96),(R (R Z7224 u74 74) u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u110 Z2326 110),(R Z7598 u83 83),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3820,Z6770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z6794 u85 85),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1317,(R (R Z7260 u74 74) u118 118),Z1317,Z1317⟩,⟨(R u112 (R u110 Z2390 110) 112),(R (R Z7626 u83 83) u118 118),(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,Z3872⟩,⟨⟨(R Z348 u67 67),(R Z6877 u118 118),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1533 32),(R Z7357 u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u116 Z2873 116),(R Z7743 u118 118),(R u116 Z2873 116),(R u116 Z2873 116)⟩,Z4254⟩,⟨⟨Z669,Z7000,Z669,Z669⟩,⟨Z1840,Z7452,Z1840,Z1840⟩,(R u110 Z3203 110),Z4538⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z7138,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2140,(R Z7541 u118 118),Z2140,Z2140⟩,Z3531,Z6715⟩⟩,⟨⟨⟨(R u3 Z148 3),(R (R Z6813 u83 83) u118 118),(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1380,Z7298,Z1380,Z1380⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7649 u85 85),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3996⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z6909 u74 74),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1576 32),(R Z7390 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2994 u114 114),Z7769,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4344⟩,⟨⟨Z747,Z7054,Z747,Z747⟩,⟨Z1922,Z7486,Z1922,Z1922⟩,(R u48 (R u32 Z3274 32) 48),Z4664⟩,⟨⟨(R Z1142 u85 85),(R Z7181 u74 74),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2209,(R (R (R Z7567 u83 83) u85 85) u89 89),Z2209,Z2209⟩,Z3618,(R Z6736 u85 85)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6832 u89 89),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1444 96),Z7318,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u113 Z2719 113),(R Z7686 u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4096⟩,⟨⟨Z539,(R Z6947 u85 85),Z539,Z539⟩,⟨(R u96 Z1608 96),Z7410,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z3052,Z7812,Z3052,Z3052⟩,Z4416⟩,⟨⟨Z883,Z7085,Z883,Z883⟩,⟨Z1993,(R Z7504 u85 85),Z1993,Z1993⟩,Z3418,Z5143⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7207 u74 74),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2254 48),(R (R Z7585 u83 83) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3684,(R Z6754 u74 74)⟩⟩,⟨⟨⟨Z294,Z6853,Z294,Z294⟩,⟨Z1483,(R Z7336 u85 85),Z1483,Z1483⟩,⟨Z2815,(R Z7709 u89 89),Z2815,Z2815⟩,Z4164⟩,⟨⟨Z591,(R (R Z6971 u85 85) u89 89),Z591,Z591⟩,⟨(R u50 Z1729 50),(R Z7431 u85 85),(R u50 Z1729 50),(R u50 Z1729 50)⟩,Z3133,Z4470⟩,⟨⟨Z989,(R Z7105 u83 83),Z989,Z989⟩,⟨(R u48 Z2044 48),Z7522,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3465,Z5746⟩,⟨⟨(R u96 Z1238 96),(R (R Z7228 u74 74) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u110 Z2330 110),(R Z7603 u83 83),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3826,Z6776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z6782 u89 89),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1247 96),(R (R Z7241 u74 74) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2341,(R Z7609 u83 83),Z2341,Z2341⟩,Z3852⟩,⟨⟨Z308,Z6860,Z308,Z308⟩,⟨Z1508,(R Z7343 u89 89),Z1508,Z1508⟩,⟨Z2827,(R (R Z7724 u89 89) u118 118),Z2827,Z2827⟩,Z4186⟩,⟨⟨Z621,(R (R Z6977 u85 85) u118 118),Z621,Z621⟩,⟨(R Z1763 u114 114),(R Z7437 u89 89),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z3156,Z4492⟩,⟨⟨(R Z1011 u52 52),(R Z7118 u89 89),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R Z2104 u33 33) u57 57),Z7528,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3508,(R Z6243 u83 83)⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z6799,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z7270 u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2408 48),(R Z7631 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3877⟩,⟨⟨Z354,Z6883,Z354,Z354⟩,⟨(R u96 Z1548 96),Z7363,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2930 113),(R Z7749 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4288⟩,⟨⟨Z692,(R Z7011 u118 118),Z692,Z692⟩,⟨(R (R Z1866 u104 104) u108 108),Z7458,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z3234,Z4606⟩,⟨⟨Z1101,Z7144,Z1101,Z1101⟩,⟨(R u110 Z2167 110),(R Z7547 u118 118),(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3555,Z6721⟩⟩,⟨⟨⟨Z184,(R (R Z6818 u85 85) u89 89),Z184,Z184⟩,⟨(R (R Z1408 u83 83) u89 89),Z7306,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7657 u85 85),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z4022⟩,⟨⟨Z471,(R Z6927 u118 118),Z471,Z471⟩,⟨(R u32 Z1581 32),(R Z7398 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7779,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4362⟩,⟨⟨Z767,(R Z7063 u118 118),Z767,Z767⟩,⟨Z1931,(R Z7492 u83 83),Z1931,Z1931⟩,Z3333,Z4680⟩,⟨⟨Z1148,(R (R Z7190 u74 74) u85 85),Z1148,Z1148⟩,⟨Z2230,(R (R (R Z7573 u83 83) u85 85) u118 118),Z2230,Z2230⟩,Z3639,Z6741⟩⟩,⟨⟨⟨Z261,Z6840,Z261,Z261⟩,⟨(R u96 Z1452 96),(R Z7323 u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2748,(R Z7693 u89 89),Z2748,Z2748⟩,Z4122⟩,⟨⟨Z550,Z6952,Z550,Z550⟩,⟨(R u96 Z1648 96),(R Z7415 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 Z3087 116),(R Z7825 u118 118),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4438⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z7091,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z2016,(R Z7510 u85 85),Z2016,Z2016⟩,Z3437,Z5455⟩,⟨⟨(R u32 Z1203 32),(R (R (R Z7215 u74 74) u83 83) u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2306,(R Z7590 u83 83),Z2306,Z2306⟩,Z3704,(R Z6761 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6786,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7250 u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 (R u110 Z2377 110) 112),(R Z7614 u83 83),(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,Z3861⟩,⟨⟨Z330,Z6865,Z330,Z330⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7349 u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R Z2836 u115 115),Z7734,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z4212⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6984 u89 89),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u3 Z1783 3),Z7444,(R u3 Z1783 3),(R u3 Z1783 3)⟩,(R Z3179 u46 46),Z4522⟩,⟨⟨Z1029,Z7129,Z1029,Z1029⟩,⟨Z2110,Z7532,Z2110,Z2110⟩,Z3517,Z6365⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z6805,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1362,(R (R Z7286 u74 74) u118 118),Z1362,Z1362⟩,⟨(R u48 (R Z2471 u46 46) 48),(R (R Z7635 u85 85) u89 89),(R u48 (R Z2471 u46 46) 48),(R u48 (R Z2471 u46 46) 48)⟩,Z3881⟩,⟨⟨Z378,Z6891,Z378,Z378⟩,⟨(R u96 Z1558 96),Z7369,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2958,Z7753,Z2958,Z2958⟩,Z4314⟩,⟨⟨Z705,Z7031,Z705,Z705⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7463 u118 118),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3250,Z4624⟩,⟨⟨Z1105,(R Z7164 u118 118),Z1105,Z1105⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z7557 u118 118),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,Z3561,(R Z6726 u118 118)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6822 u85 85),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1418 32),Z7310,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u116 Z2674 116),(R Z7664 u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4058⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z6935 u89 89),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1601 96),Z7402,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z3032,(R Z7788 u118 118),Z3032,Z3032⟩,Z4386⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7072,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1957,(R Z7497 u83 83),Z1957,Z1957⟩,Z3372,Z4702⟩,⟨⟨Z1160,(R (R Z7197 u74 74) u118 118),Z1160,Z1160⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7577 u83 83) u85 85),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3661,Z6746⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6845,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1466,(R Z7328 u83 83),Z1466,Z1466⟩,⟨(R u50 Z2753 50),(R Z7697 u89 89),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z4136⟩,⟨⟨(R Z560 u67 67),Z6958,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7420 u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z3109,Z7850,Z3109,Z3109⟩,Z4448⟩,⟨⟨(R Z933 u114 114),(R Z7097 u83 83),(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7514 u89 89),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3449,Z5655⟩,⟨⟨(R u32 Z1212 32),(R (R Z7219 u74 74) u83 83),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2313,(R Z7595 u83 83),Z2313,Z2313⟩,Z3762,(R Z6766 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6791,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1313,(R Z7256 u74 74),Z1313,Z1313⟩,⟨(R u112 (R u110 Z2387 110) 112),(R (R Z7623 u83 83) u118 118),(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,Z3869⟩,⟨⟨Z341,(R Z6874 u118 118),Z341,Z341⟩,⟨(R u32 Z1522 32),Z7353,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2864,Z7739,Z2864,Z2864⟩,Z4234⟩,⟨⟨Z660,Z6994,Z660,Z660⟩,⟨(R (R Z1815 u67 67) u115 115),Z7449,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u110 Z3190 110),Z4532⟩,⟨⟨(R Z1036 u83 83),Z7134,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2134,Z7537,Z2134,Z2134⟩,Z3524,(R Z6529 u89 89)⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z6809 u83 83),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1375,(R Z7295 u85 85),Z1375,Z1375⟩,⟨(R u113 Z2518 113),(R Z7645 u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3978⟩,⟨⟨Z391,(R Z6903 u74 74),Z391,Z391⟩,⟨(R u32 Z1573 32),Z7380,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2985,Z7765,Z2985,Z2985⟩,Z4334⟩,⟨⟨Z724,(R Z7044 u74 74),Z724,Z724⟩,⟨Z1918,(R Z7480 u118 118),Z1918,Z1918⟩,(R (R Z3260 u111 111) u128 128),Z4652⟩,⟨⟨Z1121,(R (R Z7175 u74 74) u83 83),Z1121,Z1121⟩,⟨Z2203,Z7561,Z2203,Z2203⟩,Z3615,Z6732⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6829 u89 89),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1426 32),(R Z7315 u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7672 u85 85),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z4080⟩,⟨⟨Z518,(R Z6941 u118 118),Z518,Z518⟩,⟨(R u96 Z1605 96),Z7407,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z3049 u115 115),(R Z7809 u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4404⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7082 u83 83),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1977,(R (R Z7501 u85 85) u89 89),Z1977,Z1977⟩,Z3392,Z4722⟩,⟨⟨Z1173,(R (R Z7204 u74 74) u89 89),Z1173,Z1173⟩,⟨(R u48 Z2243 48),(R (R Z7581 u83 83) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3668,(R Z6750 u74 74)⟩⟩,⟨⟨⟨Z287,Z6849,Z287,Z287⟩,⟨Z1479,(R (R Z7332 u85 85) u89 89),Z1479,Z1479⟩,⟨Z2807,(R Z7702 u89 89),Z2807,Z2807⟩,Z4150⟩,⟨⟨Z565,(R Z6962 u83 83),Z565,Z565⟩,⟨Z1712,(R Z7425 u85 85),Z1712,Z1712⟩,(R (R Z3130 u53 53) u57 57),Z4458⟩,⟨⟨(R u3 Z944 3),(R (R Z7102 u83 83) u118 118),(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u48 Z2038 48),(R Z7519 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3456,Z5733⟩,⟨⟨(R u96 Z1232 96),(R (R Z7225 u74 74) u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u110 Z2327 110),(R (R Z7600 u83 83) u118 118),(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3823,Z6771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z6795 u89 89),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1327,(R Z7262 u74 74),Z1327,Z1327⟩,⟨(R u110 Z2399 110),(R Z7627 u83 83),(R u110 Z2399 110),(R u110 Z2399 110)⟩,Z3873⟩,⟨⟨(R Z349 u67 67),Z6878,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1534 32),Z7358,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R (R Z2890 u104 104) u118 118) u128 128),Z7744,(R (R (R Z2890 u104 104) u118 118) u128 128),(R (R (R Z2890 u104 104) u118 118) u128 128)⟩,Z4262⟩,⟨⟨Z670,Z7001,Z670,Z670⟩,⟨(R u116 Z1847 116),Z7453,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R (R Z3206 u118 118) u128 128),Z4546⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z7140 u118 118),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2144,Z7542,Z2144,Z2144⟩,Z3533,Z6716⟩⟩,⟨⟨⟨Z158,(R Z6814 u83 83),Z158,Z158⟩,⟨Z1385,Z7299,Z1385,Z1385⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7651 u85 85),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3998⟩,⟨⟨(R u65 Z443 65),(R (R Z6912 u74 74) u118 118),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1577 32),(R Z7391 u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2996 u114 114),(R Z7771 u118 118),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4346⟩,⟨⟨Z749,(R Z7055 u83 83),Z749,Z749⟩,⟨Z1923,Z7487,Z1923,Z1923⟩,(R u48 (R u32 Z3280 32) 48),Z4666⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R Z7183 u74 74) u118 118),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2211,(R (R Z7568 u83 83) u85 85),Z2211,Z2211⟩,Z3619,(R Z6737 u89 89)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6834 u89 89) u118 118),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1445 96),Z7319,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u113 Z2724 113),(R Z7688 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4100⟩,⟨⟨Z542,(R Z6948 u89 89),Z542,Z542⟩,⟨(R u32 Z1642 32),(R (R Z7411 u83 83) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z3075,Z7814,Z3075,Z3075⟩,Z4422⟩,⟨⟨Z894,Z7086,Z894,Z894⟩,⟨Z1996,(R Z7505 u85 85),Z1996,Z1996⟩,Z3420,Z5146⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z7208 u74 74),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2255 48),(R (R Z7586 u83 83) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3688,(R Z6755 u74 74)⟩⟩,⟨⟨⟨Z295,Z6854,Z295,Z295⟩,⟨Z1484,(R (R Z7338 u85 85) u118 118),Z1484,Z1484⟩,⟨Z2816,(R Z7711 u89 89),Z2816,Z2816⟩,Z4170⟩,⟨⟨Z599,(R Z6972 u85 85),Z599,Z599⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7433 u85 85),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,Z3135,Z4478⟩,⟨⟨Z990,(R Z7106 u83 83),Z990,Z990⟩,⟨(R u48 Z2048 48),Z7523,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3488,Z5800⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z7233 u74 74) u85 85) u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u110 Z2331 110),(R Z7604 u83 83),(R u110 Z2331 110),(R u110 Z2331 110)⟩,Z3827,Z6778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6783,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1250,(R (R (R Z7243 u74 74) u89 89) u118 118),Z1250,Z1250⟩,⟨(R Z2347 u111 111),(R Z7610 u83 83),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3854⟩,⟨⟨Z309,Z6861,Z309,Z309⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7344 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2833,(R (R Z7726 u89 89) u118 118),Z2833,Z2833⟩,Z4194⟩,⟨⟨Z622,(R Z6981 u85 85),Z622,Z622⟩,⟨Z1765,(R (R Z7439 u89 89) u118 118),Z1765,Z1765⟩,Z3157,Z4494⟩,⟨⟨(R Z1012 u52 52),(R Z7119 u89 89),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7529,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3510,(R Z6307 u89 89)⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R Z6801 u118 118),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z7273 u74 74) u118 118),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2409 48),(R Z7632 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3878⟩,⟨⟨Z374,Z6886,Z374,Z374⟩,⟨(R u96 Z1549 96),(R Z7365 u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u113 Z2933 113),Z7750,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4294⟩,⟨⟨(R Z694 u46 46),(R Z7017 u118 118),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1871,Z7459,Z1871,Z1871⟩,Z3235,Z4610⟩,⟨⟨Z1102,(R Z7147 u118 118),Z1102,Z1102⟩,⟨(R u110 Z2168 110),Z7548,(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3557,Z6722⟩⟩,⟨⟨⟨Z185,(R Z6819 u85 85),Z185,Z185⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z7307 u83 83),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u116 Z2671 116),(R Z7659 u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z4024⟩,⟨⟨Z472,Z6932,Z472,Z472⟩,⟨(R u32 Z1582 32),(R Z7399 u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7780,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4366⟩,⟨⟨(R Z771 u80 80),Z7065,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1934,(R Z7493 u83 83),Z1934,Z1934⟩,Z3335,Z4686⟩,⟨⟨Z1149,(R (R Z7191 u74 74) u89 89),Z1149,Z1149⟩,⟨Z2231,(R (R Z7574 u83 83) u85 85),Z2231,Z2231⟩,Z3641,(R Z6743 u118 118)⟩⟩,⟨⟨⟨Z262,Z6841,Z262,Z262⟩,⟨(R u96 Z1456 96),(R Z7324 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2749,(R Z7694 u89 89),Z2749,Z2749⟩,Z4126⟩,⟨⟨Z551,(R Z6954 u118 118),Z551,Z551⟩,⟨(R u96 Z1649 96),(R Z7416 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7845 u118 118),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4442⟩,⟨⟨Z920,Z7092,Z920,Z920⟩,⟨Z2019,(R Z7511 u85 85),Z2019,Z2019⟩,Z3445,Z5474⟩,⟨⟨(R u32 Z1206 32),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2307,(R (R Z7592 u83 83) u118 118),Z2307,Z2307⟩,Z3706,(R Z6762 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6788 u118 118),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7252 u74 74) u118 118),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 (R u110 Z2378 110) 112),(R Z7615 u83 83),(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,Z3863⟩,⟨⟨Z334,Z6866,Z334,Z334⟩,⟨Z1519,(R Z7350 u89 89),Z1519,Z1519⟩,⟨(R Z2839 u115 115),(R Z7736 u118 118),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z4218⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6987 u89 89) u118 118),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1786 u33 33) u51 51),Z7445,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R Z3181 u46 46),Z4526⟩,⟨⟨(R u116 Z1030 116),Z7130,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2116,(R Z7534 u118 118),Z2116,Z2116⟩,Z3519,Z6367⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R (R Z6806 u83 83) u85 85),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1364,(R Z7287 u74 74),Z1364,Z1364⟩,⟨(R u113 Z2515 113),(R (R (R Z7638 u85 85) u89 89) u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3884⟩,⟨⟨Z380,(R Z6896 u118 118),Z380,Z380⟩,⟨(R u96 Z1559 96),(R Z7372 u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2959,(R Z7759 u118 118),Z2959,Z2959⟩,Z4318⟩,⟨⟨(R u110 Z706 110),(R Z7039 u74 74),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7465,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3252,Z4628⟩,⟨⟨Z1108,(R Z7166 u118 118),Z1108,Z1108⟩,⟨Z2189,(R Z7558 u118 118),Z2189,Z2189⟩,Z3572,Z6727⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z6824 u85 85) u118 118),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1419 32),Z7311,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7666 u85 85),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z4062⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6936,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1602 96),Z7403,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z3044,(R Z7789 u118 118),Z3044,Z3044⟩,Z4392⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z7073,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u110 Z1959 110),(R Z7498 u83 83),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3375,Z4706⟩,⟨⟨Z1161,(R Z7201 u74 74),Z1161,Z1161⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7578 u83 83) u89 89),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3663,Z6747⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6846,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1471,(R Z7329 u83 83),Z1471,Z1471⟩,⟨Z2754,(R Z7698 u89 89),Z2754,Z2754⟩,Z4138⟩,⟨⟨(R Z562 u67 67),(R (R Z6959 u83 83) u85 85),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7421 u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3115,Z4450⟩,⟨⟨(R Z934 u114 114),(R Z7098 u83 83),(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7515 u89 89),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z3451,Z5659⟩,⟨⟨(R u32 Z1216 32),(R (R Z7220 u74 74) u83 83),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2314,(R Z7596 u83 83),Z2314,Z2314⟩,Z3763,(R Z6767 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6792,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1315,(R Z7257 u74 74),Z1315,Z1315⟩,⟨(R u112 (R u110 Z2388 110) 112),(R (R Z7624 u83 83) u118 118),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,Z3870⟩,⟨⟨Z346,(R Z6875 u118 118),Z346,Z346⟩,⟨(R u32 Z1531 32),Z7354,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2865 u52 52),Z7740,(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4236⟩,⟨⟨Z665,(R Z6996 u118 118),Z665,Z665⟩,⟨(R (R Z1817 u67 67) u115 115),Z7450,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3191,Z4534⟩,⟨⟨Z1044,Z7135,Z1044,Z1044⟩,⟨Z2135,Z7538,Z2135,Z2135⟩,Z3525,Z6713⟩⟩,⟨⟨⟨Z141,(R Z6810 u83 83),Z141,Z141⟩,⟨Z1376,(R Z7296 u89 89),Z1376,Z1376⟩,⟨(R u113 Z2519 113),(R (R Z7647 u85 85) u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3986⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z6904 u74 74) u83 83),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1574 32),(R Z7388 u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2988,Z7766,Z2988,Z2988⟩,Z4338⟩,⟨⟨Z735,(R (R Z7048 u74 74) u118 118),Z735,Z735⟩,⟨Z1919,(R Z7482 u118 118),Z1919,Z1919⟩,(R (R Z3261 u111 111) u128 128),Z4654⟩,⟨⟨Z1133,(R Z7178 u74 74),Z1133,Z1133⟩,⟨Z2204,Z7563,Z2204,Z2204⟩,Z3616,Z6734⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6830 u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1432 32),Z7316,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z7679 u85 85) u118 118),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z4086⟩,⟨⟨(R u3 Z529 3),Z6945,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1606 96),Z7408,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z3050 u115 115),(R Z7810 u118 118),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4408⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7083 u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1989,(R Z7502 u85 85),Z1989,Z1989⟩,Z3395,Z4730⟩,⟨⟨Z1184,(R Z7205 u74 74),Z1184,Z1184⟩,⟨(R u48 Z2249 48),(R (R (R Z7583 u83 83) u89 89) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3670,(R (R Z6751 u74 74) u83 83)⟩⟩,⟨⟨⟨Z289,(R Z6851 u118 118),Z289,Z289⟩,⟨Z1480,(R Z7333 u85 85),Z1480,Z1480⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7704 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4154⟩,⟨⟨Z588,(R (R Z6966 u83 83) u118 118),Z588,Z588⟩,⟨Z1723,(R Z7427 u85 85),Z1723,Z1723⟩,(R (R Z3131 u53 53) u57 57),Z4462⟩,⟨⟨(R u3 Z953 3),(R Z7103 u83 83),(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u48 Z2039 48),(R Z7520 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3460,Z5737⟩,⟨⟨(R u96 Z1235 96),(R (R Z7226 u74 74) u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u110 Z2328 110),(R Z7601 u83 83),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3824,Z6772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z6796,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1348,(R Z7264 u74 74),Z1348,Z1348⟩,⟨(R u48 Z2402 48),(R Z7628 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3874⟩,⟨⟨(R Z351 u67 67),Z6880,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1535 32),Z7359,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2921 113),Z7745,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4270⟩,⟨⟨Z671,Z7002,Z671,Z671⟩,⟨Z1848,Z7454,Z1848,Z1848⟩,Z3211,Z4550⟩,⟨⟨Z1095,Z7141,Z1095,Z1095⟩,⟨Z2145,Z7543,Z2145,Z2145⟩,Z3536,(R Z6718 u83 83)⟩⟩,⟨⟨⟨Z178,(R Z6815 u83 83),Z178,Z178⟩,⟨Z1396,(R Z7302 u118 118),Z1396,Z1396⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7652 u85 85),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z4006⟩,⟨⟨(R u65 Z447 65),(R Z6916 u74 74),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1578 32),Z7392,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2997 u114 114),Z7773,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4350⟩,⟨⟨Z761,Z7058,Z761,Z761⟩,⟨Z1924,(R (R Z7489 u83 83) u85 85),Z1924,Z1924⟩,(R u48 (R u32 Z3283 32) 48),Z4672⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R Z7185 u74 74),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2212,(R (R Z7569 u83 83) u85 85),Z2212,Z2212⟩,Z3620,Z6738⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6835 u89 89),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1446 96),(R (R Z7320 u83 83) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7689 u89 89),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z4102⟩,⟨⟨Z544,Z6949,Z544,Z544⟩,⟨(R u96 Z1643 96),(R (R Z7412 u83 83) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z3077 u52 52),Z7815,(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4426⟩,⟨⟨(R u50 Z896 50),Z7087,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z2001,(R (R Z7507 u85 85) u118 118),Z2001,Z2001⟩,Z3432,Z5202⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R (R Z7210 u74 74) u118 118),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2259 48),(R (R Z7587 u83 83) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3699,(R Z6756 u74 74)⟩⟩,⟨⟨⟨Z296,Z6855,Z296,Z296⟩,⟨Z1485,(R Z7339 u85 85),Z1485,Z1485⟩,⟨Z2821,(R (R Z7713 u89 89) u118 118),Z2821,Z2821⟩,Z4174⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z6973 u85 85),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R Z1759 u114 114),(R Z7434 u89 89),(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z3140,Z4484⟩,⟨⟨Z991,(R Z7108 u85 85),Z991,Z991⟩,⟨(R u48 Z2050 48),Z7524,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3500,(R Z6117 u83 83)⟩,⟨⟨(R u96 Z1242 96),(R (R Z7237 u74 74) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2338,(R Z7605 u83 83),Z2338,Z2338⟩,Z3829,Z6779⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25208 ok25208)
