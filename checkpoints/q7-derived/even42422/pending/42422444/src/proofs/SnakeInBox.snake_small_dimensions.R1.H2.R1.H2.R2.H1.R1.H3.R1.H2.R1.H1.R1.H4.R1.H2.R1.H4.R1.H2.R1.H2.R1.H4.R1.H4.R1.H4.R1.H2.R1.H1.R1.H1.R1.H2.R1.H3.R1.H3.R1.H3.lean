import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s17642 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2105370) (lf 90117) (lf 90117)) (node (lf 16711622837) (lf 9076843028238220197958) (lf 16711622837) (lf 16711622837)) (lf 1621357445551554600) (lf 3416479)) (node (node (lf 114908697059465) (lf 882780298319118344) (lf 114908697059465) (lf 114908697059465)) (lf 116561924391109) (lf 113643749955258445950943288) (lf 6862900447727854010392)) (node (node (lf 270367) (lf 884758) (lf 270367) (lf 270367)) (lf 14027448525) (lf 3211529) (lf 8043735266125826129950)) (node (node (lf 11142112670088899641358) (lf 9002902911963730853926) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 14899970267) (lf 3342663) (lf 9371909871923351961676))) (node (node (node (lf 9740205152083120300036) (lf 141303619682354) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12685058221) (lf 15570255976) (lf 12685058221) (lf 12685058221)) (lf 1639378441600868396) (lf 1080949679992627228)) (node (node (lf 30238650343447) (lf 1044909887320637448) (lf 30238650343447) (lf 30238650343447)) (lf 57729259987013) (lf 1702428837122097210) (lf 8855148809891132719132)) (node (node (lf 99517413531813) (lf 13153894426) (lf 99517413531813) (lf 99517413531813)) (lf 48933972369477) (lf 3375385) (lf 8043618180232095678508)) (node (node (lf 11879702701) (lf 1107993268392067122) (lf 11879702701) (lf 11879702701)) (lf 14832803997) (lf 3318163) (lf 9298140915524447191126))) (node (node (node (lf 81000834017446539126980612) (lf 1056850) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12819292319) (lf 2007157) (lf 954873077803057219)) (node (node (lf 50029859676187) (lf 135249326424076) (lf 50029859676187) (lf 50029859676187)) (lf 7969930299079227113608) (lf 115457138711704186634747966) (lf 8043681221830785957916)) (node (node (lf 57727112241161) (lf 127551536955418) (lf 57727112241161) (lf 57727112241161)) (lf 103367511432038939215052822) (lf 3309861) (lf 9371846809433940754486)) (node (node (lf 64324987412517) (lf 127550328815666) (lf 64324987412517) (lf 64324987412517)) (lf 17114587343) (lf 3228009) (lf 88519813251080))) (node (node (node (lf 43433863667727) (lf 1157559260223012968) (lf 43433863667727) (lf 43433863667727)) (lf 1450145) (lf 69827109511255) (lf 1144046255204073507)) (node (node (lf 17044242358287) (lf 213014) (lf 17044242358287) (lf 17044242358287)) (lf 114912858267791) (lf 2105585) (lf 6863008537417445982238)) (node (node (lf 8560118009301034107016) (lf 11006738468) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14564384981) (lf 3424565) (lf 8043744288718243676218)) (node (node (lf 135802505322663) (lf 1098986069003223108) (lf 135802505322663) (lf 135802505322663)) (lf 2105565) (lf 3211639) (lf 88520215904270)))) (node (node (node (node (lf 872488965) (lf 90170758414372) (lf 872488965) (lf 872488965)) (node (lf 1531963) (lf 9076897071433748742214) (lf 1531963) (lf 1531963)) (lf 132506789159081) (lf 3359103)) (node (node (lf 7674638256168252833928) (lf 882780299258789896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1630279) (lf 136905775554793) (lf 9371864807339775852568)) (node (node (lf 1319071) (lf 999446) (lf 1319071) (lf 1319071)) (lf 14027432137) (lf 3244301) (lf 9298140884738121613342)) (node (node (lf 12819226791) (lf 11140956198) (lf 12819226791) (lf 12819226791)) (lf 8389369947) (lf 3391821) (lf 9298239989218691383372))) (node (node (node (lf 110512261243017) (lf 141300398391364) (lf 110512261243017) (lf 110512261243017)) (node (lf 16980091037) (lf 16509747310) (lf 16980091037) (lf 16980091037)) (lf 69826572574767) (lf 1144001175226966046)) (node (node (lf 1252047977422454807) (lf 74774978641928) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 57729259970569) (lf 68727329366109) (lf 6862945485923151052828)) (node (node (lf 12081004709) (lf 108857154650138) (lf 12081004709) (lf 12081004709)) (lf 12544308438262711230532) (lf 3490073) (lf 9372026947921477763116)) (node (node (lf 11879686313) (lf 1044943972181000242) (lf 11879686313) (lf 11879686313)) (lf 6376087639) (lf 3473761) (lf 9298239996915272777818))) (node (node (node (lf 112711552966797) (lf 2105452) (lf 112711552966797) (lf 112711552966797)) (lf 516153) (lf 68727329169461) (lf 1135017065582231587)) (node (node (lf 32437673615371) (lf 78070828711950) (lf 32437673615371) (lf 32437673615371)) (lf 59928820162629) (lf 140754603131102) (lf 8855419025868775440412)) (node (node (lf 89464347826477860678565896) (lf 882795691481907236) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 122060287959238) (lf 3424553) (lf 8855401025763917086774)) (node (node (lf 134702591025317) (lf 108864805060676) (lf 134702591025317) (lf 134702591025317)) (lf 761937) (lf 3244397) (lf 17248092168))) (node (node (node (lf 96217938927759) (lf 10805526636) (lf 96217938927759) (lf 96217938927759)) (lf 565315) (lf 1684415537855774774) (lf 6862891436130552741904)) (node (node (lf 52228882915343) (lf 90167201529878) (lf 52228882915343) (lf 52228882915343)) (lf 114363102445710) (lf 3252619) (lf 7527109338470707314718)) (node (node (lf 1532079) (lf 11006853156) (lf 1532079) (lf 1532079)) (lf 14564368585) (lf 3408193) (lf 9150566947541339553850)) (node (node (lf 3825655833) (lf 13288226886) (lf 3825655833) (lf 3825655833)) (lf 1777825) (lf 3408249) (lf 1157552657113350158)))) (node (node (node (node (lf 4630618117) (lf 1157559255659610148) (lf 4630618117) (lf 4630618117)) (node (lf 4094124061) (lf 884818) (lf 4094124061) (lf 4094124061)) (lf 131957033337000) (lf 3539327)) (node (node (lf 1482909) (lf 882780301943144456) (lf 1482909) (lf 1482909)) (lf 118211393167559) (lf 9445854497302812360920) (lf 6641539521041959993372)) (node (node (lf 303139) (lf 11006148634) (lf 303139) (lf 303139)) (lf 14027399313) (lf 3408145) (lf 9371765736944066543656)) (node (node (lf 3288719405) (lf 11141070886) (lf 3288719405) (lf 3288719405)) (lf 8389369933) (lf 3293523) (lf 9372081008709192351820))) (node (node (node (lf 109962438312073) (lf 1157552660871446598) (lf 109962438312073) (lf 109962438312073)) (node (lf 4228309039) (lf 16509780086) (lf 4228309039) (lf 4228309039)) (lf 62129856946281) (lf 1116985074618228776)) (node (node (lf 1253401) (lf 9395453964) (lf 1253401) (lf 1253401)) (lf 119310502125765) (lf 114852675792886373586534460) (lf 8043600157037493141532)) (node (node (lf 1324087980348203042) (lf 671770) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 14832804037) (lf 3391773) (lf 9371765743541136310324)) (node (node (lf 16174686377) (lf 1107994367903711282) (lf 16174686377) (lf 16174686377)) (lf 8523604055) (lf 3162467) (lf 9372063014101892137072))) (node (node (node (lf 112161730035853) (lf 17248993398) (lf 112161730035853) (lf 112161730035853)) (lf 1564833) (lf 136905641074869) (lf 1144026463994478627)) (node (node (lf 1286173) (lf 108861181181966) (lf 1286173) (lf 1286173)) (lf 114912724033677) (lf 2105473) (lf 9372026939125384740892)) (node (node (lf 128104447402149) (lf 107763145932836) (lf 128104447402149) (lf 128104447402149)) (lf 8120901719) (lf 3391789) (lf 9372026953419035902006)) (node (node (lf 1098981675520925860) (lf 891820486546735172) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 106390194915959185433296928) (lf 3342703) (lf 1157559253780561928))) (node (node (node (lf 113261375783055) (lf 7231763262812585050120) (lf 113261375783055) (lf 113261375783055)) (lf 46734412161093) (lf 139654621749462) (lf 9371765723749927010320)) (node (node (lf 52231030431767) (lf 409622) (lf 52231030431767) (lf 52231030431767)) (lf 5436465229) (lf 3326211) (lf 8043618172535514284062)) (node (node (lf 11068316686594672459788) (lf 891803990382493734) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 16711884953) (lf 3522881) (lf 9372080998813587701818)) (node (node (lf 3825541145) (lf 134153707094086) (lf 3825541145) (lf 3825541145)) (lf 23757078562) (lf 3506553) (lf 1318934)))) (node (node (node (node (lf 22541666230281) (lf 1157559255793827878) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094009373) (lf 999506) (lf 4094009373) (lf 4094009373)) (lf 68727060930605) (lf 963849490866397200)) (node (node (lf 14295474329) (lf 9127690248) (lf 14295474329) (lf 14295474329)) (lf 14362935495) (lf 69827377979483) (lf 7526983236581629083676)) (node (node (lf 29140078370853) (lf 91267652698138) (lf 29140078370853) (lf 29140078370853)) (lf 1522263958689046594) (lf 3211543) (lf 9371864816135868874792)) (node (node (lf 7583703085) (lf 107757643006002) (lf 7583703085) (lf 7583703085)) (lf 14832853197) (lf 3539285) (lf 9298239993616737894484))) (node (node (node (lf 1155085) (lf 1157559257941311558) (lf 1155085) (lf 1155085)) (node (lf 8523341855) (lf 135247849947218) (lf 8523341855) (lf 8523341855)) (lf 140753663492304) (lf 1144014369366499382)) (node (node (lf 10330573028833030774792) (lf 9395912716) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 128106595147913) (lf 140754468700348) (lf 8855274910680699322396)) (node (node (lf 12215238823) (lf 16375513114) (lf 12215238823) (lf 12215238823)) (lf 65426781003847) (lf 3359007) (lf 9372080995515052818484)) (node (node (lf 1378133375436873762) (lf 901170) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 14967070927) (lf 3309923) (lf 17247862817))) (node (node (node (lf 43432789811215) (lf 17247862866) (lf 43432789811215) (lf 43432789811215)) (lf 2105533) (lf 136355885252788) (lf 1080983764853276707)) (node (node (lf 10478164998020239958028) (lf 127552879132686) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 120960239378572) (lf 1056881) (lf 6862963501421172195358)) (node (node (lf 8560118009301034123428) (lf 9076689887159191650340) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5973385241) (lf 3277107) (lf 8043699252721969889338)) (node (node (lf 65424633258023) (lf 13154238532) (lf 65424633258023) (lf 65424633258023)) (lf 2105567) (lf 3506545) (lf 1157552656979132428))) (node (node (node (lf 82209907429036952849072140) (lf 738665109035188232) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11953832472922519257092) (lf 139654554370230) (lf 9372080975723843518480)) (node (node (lf 122058542678175) (lf 108859033698326) (lf 122058542678175) (lf 122058542678175)) (lf 7583965261) (lf 3482023) (lf 9371783745845017919518)) (node (node (lf 12684992653) (lf 107763280150566) (lf 12684992653) (lf 12684992653)) (lf 12765570287955625000986) (lf 3342661) (lf 9298239987019668127816)) (node (node (lf 12416639145) (lf 108858899578950) (lf 12416639145) (lf 12416639145)) (lf 62129453998121) (lf 3244411) (lf 141303753916438))))) (node (node (node (node (node (lf 548869) (lf 141302814277658) (lf 548869) (lf 548869)) (node (lf 12416524441) (lf 1044943973389238342) (lf 12416524441) (lf 12416524441)) (lf 1621361843598065704) (lf 3473789)) (node (node (lf 7674566190327676371080) (lf 9127215112) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 13691846853) (lf 113643749955258445950812216) (lf 8043492068447412797464)) (node (node (lf 270365) (lf 901142) (lf 270365) (lf 270365)) (lf 14027448521) (lf 3227913) (lf 8043744273325080887326)) (node (node (lf 11879702695) (lf 891803993872318502) (lf 11879702695) (lf 11879702695)) (lf 1802459) (lf 3424585) (lf 8855419052257054507084))) (node (node (node (lf 92919001391241) (lf 1157533969039278148) (lf 92919001391241) (lf 92919001391241)) (node (lf 16980091061) (lf 16509747308) (lf 16980091061) (lf 16980091061)) (lf 1639371844329504812) (lf 837756396606275614)) (node (node (lf 47830836387863) (lf 74774039117832) (lf 47830836387863) (lf 47830836387863)) (lf 40136939708425) (lf 1702429936633724986) (lf 9150296715071022415900)) (node (node (lf 98967590600869) (lf 1044942872669356058) (lf 98967590600869) (lf 98967590600869)) (lf 51132995625029) (lf 3408153) (lf 9371864818334892130348)) (node (node (lf 11879702697) (lf 107760327360562) (lf 11879702697) (lf 11879702697)) (lf 16980353229) (lf 3375457) (lf 9371927891819419615318))) (node (node (node (lf 95118293082253) (lf 2105426) (lf 95118293082253) (lf 95118293082253)) (lf 17114325175) (lf 68727597867093) (lf 1080973869248479267)) (node (node (lf 32437539397643) (lf 9396240396) (lf 32437539397643) (lf 32437539397643)) (lf 8560262142083443769480) (lf 115457138711704186634616894) (lf 8043699236229295472668)) (node (node (lf 57727112224777) (lf 134148606820378) (lf 57727112224777) (lf 57727112224777)) (lf 135804250415303) (lf 3326245) (lf 9371864823832450269238)) (node (node (lf 11363716799950966136882) (lf 7248429106) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 14966972575) (lf 3309929) (lf 882780298318979080))) (node (node (node (lf 9961448981879765196810) (lf 127554154348648) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 2105521) (lf 66528440148023) (lf 1144046255204073539)) (node (node (lf 34636696870935) (lf 8187494422) (lf 34636696870935) (lf 34636696870935)) (lf 122609439662223) (lf 3162371) (lf 8043600158137004769310)) (node (node (lf 12550791341) (lf 11006754852) (lf 12550791341) (lf 12550791341)) (lf 14564384969) (lf 3506491) (lf 9298122885732774887482)) (node (node (lf 104465954168998) (lf 1107993268392181828) (lf 104465954168998) (lf 104465954168998)) (lf 1810593) (lf 3252619) (lf 1157532865903755278)))) (node (node (node (node (lf 2483101701) (lf 17248321572) (lf 2483101701) (lf 2483101701)) (node (lf 67623924949019) (lf 1098987168917782598) (lf 67623924949019) (lf 67623924949019)) (lf 136904835670185) (lf 3383707)) (node (node (lf 1286297) (lf 8560172030501967134728) (lf 1286297) (lf 1286297)) (lf 12027664488512367419458) (lf 136905775554777) (lf 9372026936926361485336)) (node (node (lf 1319069) (lf 127550328815638) (lf 1319069) (lf 1319069)) (lf 16174948557) (lf 3244303) (lf 9371927861033094037534)) (node (node (lf 11745419407) (lf 11140972582) (lf 11745419407) (lf 11745419407)) (lf 6241869853) (lf 3162451) (lf 9372026965513663807564))) (node (node (node (lf 92369178460297) (lf 1157559257807093828) (lf 92369178460297) (lf 92369178460297)) (node (lf 4228341815) (lf 999534) (lf 4228341815) (lf 4228341815)) (lf 62129856700463) (lf 783718698635870248)) (node (node (lf 10256777044239291973655) (lf 1044909887723470856) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 99135754527527676485877768) (lf 68727329366077) (lf 8043537106642709839900)) (node (node (lf 1368103) (lf 1044943972181000218) (lf 1368103) (lf 1368103)) (lf 134704738771141) (lf 3522841) (lf 9372080991117006307372)) (node (node (lf 11879686289) (lf 108858899480626) (lf 11879686289) (lf 11879686289)) (lf 6376087631) (lf 3490145) (lf 9372026973210245202010))) (node (node (node (lf 94568470151309) (lf 1319022) (lf 94568470151309) (lf 94568470151309)) (lf 96718788214909369626001440) (lf 1675407238955171892) (lf 1135017065582231619)) (node (node (lf 50031738740763) (lf 90169483231246) (lf 50031738740763) (lf 50031738740763)) (lf 59928551661581) (lf 140754603131070) (lf 9150566931048665137180)) (node (node (lf 97318121824421) (lf 891802890870865956) (lf 97318121824421) (lf 97318121824421)) (lf 135254830153943) (lf 3457321) (lf 9371909859828724056118)) (node (node (lf 12685058213) (lf 891820483862380612) (lf 12685058213) (lf 12685058213)) (lf 729169) (lf 3211631) (lf 141296371646472))) (node (node (node (lf 113811198713999) (lf 141303619682414) (lf 113811198713999) (lf 113811198713999)) (lf 581699) (lf 140204444672215) (lf 8043483056850111528976)) (node (node (lf 52231030431771) (lf 11140382742) (lf 52231030431771) (lf 52231030431771)) (lf 122059751022734) (lf 3260675) (lf 7600896314765679738910)) (node (node (lf 12483674284) (lf 1044925280752042020) (lf 12483674284) (lf 12483674284)) (lf 16711885013) (lf 3440961) (lf 9298140900131284402234)) (node (node (lf 8120639543) (lf 127556637229126) (lf 8120639543) (lf 8120639543)) (lf 2105553) (lf 3424633) (lf 141296774529038)))) (node (node (node (node (lf 4630814725) (lf 91270270042150) (lf 4630814725) (lf 4630814725)) (node (lf 8389107771) (lf 901202) (lf 8389107771) (lf 8389107771)) (lf 136355079848104) (lf 711647908310794256)) (node (node (lf 1745053) (lf 891787498513547272) (lf 1745053) (lf 1745053)) (lf 117661570236615) (lf 9445854497302812229816) (lf 6715326497336932417564)) (node (node (lf 319523) (lf 90168141053978) (lf 319523) (lf 319523)) (lf 16174948497) (lf 3440913) (lf 8043618178033072422952)) (node (node (lf 7583703087) (lf 91267653058598) (lf 7583703087) (lf 7583703087)) (lf 6241755165) (lf 3342675) (lf 8855419053356566134862))) (node (node (node (lf 1006739467) (lf 108862456561734) (lf 1006739467) (lf 1006739467)) (node (lf 4228309023) (lf 1108013059601662034) (lf 4228309023) (lf 4228309023)) (lf 111225898279995991998988336) (lf 1134999473396146216)) (node (node (lf 31337759301641) (lf 76971317084172) (lf 31337759301641) (lf 31337759301641)) (lf 128106595147973) (lf 140754468896988) (lf 9371765730346996776988)) (node (node (lf 100617059377319) (lf 15570108442) (lf 100617059377319) (lf 100617059377319)) (lf 16443416773) (lf 3440925) (lf 8043618184630142189620)) (node (node (lf 16174686353) (lf 671794) (lf 16174686353) (lf 16174686353)) (lf 6376054815) (lf 3195235) (lf 9372081028500401651824))) (node (node (node (lf 918828892453732493) (lf 1319034) (lf 918828892453732493) (lf 918828892453732493)) (lf 2105535) (lf 139104664330421) (lf 1144026463994478659)) (node (node (lf 10478020867438799962124) (lf 891790797048430606) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 121509793800333) (lf 1056895) (lf 9372080982320913285148)) (node (node (lf 101716168335497) (lf 108862657576996) (lf 101716168335497) (lf 101716168335497)) (lf 5973401625) (lf 3359023) (lf 9372062982216054931510)) (node (node (lf 1499191) (lf 13154009156) (lf 1499191) (lf 1499191)) (lf 1827037) (lf 3441009) (lf 88519813840904))) (node (node (node (lf 113261375897743) (lf 78074452492296) (lf 113261375897743) (lf 113261375897743)) (lf 46734143692805) (lf 139654621749430) (lf 8043618164838932889616)) (node (node (lf 86441664369572614550798350) (lf 13153894422) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 5436465225) (lf 3350935) (lf 8855274911780210950174)) (node (node (lf 11879686309) (lf 11140481062) (lf 11879686309) (lf 11879686309)) (lf 67626341195859) (lf 3547567) (lf 9371864833728054919240)) (node (node (lf 8120639529) (lf 135253218738246) (lf 8120639529) (lf 8120639529)) (lf 1908841) (lf 3539321) (lf 2105366)))) (node (node (node (node (lf 40133852274697) (lf 2105394) (lf 40133852274697) (lf 40133852274697)) (node (lf 8389107757) (lf 15570157672) (lf 8389107757) (lf 8389107757)) (lf 62129722466349) (lf 981863889644314640)) (node (node (lf 14295670937) (lf 9127706632) (lf 14295670937) (lf 14295670937)) (lf 14362984647) (lf 69827377979451) (lf 7822131141761518780444)) (node (node (lf 10773096719422698307588) (lf 409626) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1522266157712302146) (lf 3277079) (lf 9372026945722454507560)) (node (node (lf 3288670225) (lf 1044942872669356082) (lf 3288670225) (lf 3288670225)) (lf 16980353243) (lf 3359063) (lf 9372026969911710318676))) (node (node (node (lf 24740957921293) (lf 1107994370789785670) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819325111) (lf 134148204118098) (lf 12819325111) (lf 12819325111)) (lf 140753663492272) (lf 981886979388497978)) (node (node (lf 12416393353) (lf 127552744914956) (lf 12416393353) (lf 12416393353)) (lf 128107132035269) (lf 2089087) (lf 9150422815860589019164)) (node (node (lf 1384489) (lf 16509747226) (lf 1384489) (lf 1384489)) (lf 47834326425623) (lf 3490079) (lf 8043618185729653817398)) (node (node (lf 1482805) (lf 16375513138) (lf 1482805) (lf 1482805)) (lf 14967038159) (lf 3342691) (lf 141303619682337))) (node (node (node (lf 43433863553039) (lf 141303619682386) (lf 43433863553039) (lf 43433863553039)) (lf 1515697) (lf 138554908508340) (lf 1117024657037197379)) (node (node (lf 12684861581) (lf 9530343438) (lf 12684861581) (lf 12684861581)) (lf 990906280989720716) (lf 2105599) (lf 8043555122140730982430)) (node (node (lf 8560081976655523119240) (lf 891802894360690724) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8120901705) (lf 3309875) (lf 9371864826031473524794)) (node (node (lf 65424633258007) (lf 135253084520516) (lf 65424633258007) (lf 65424633258007)) (lf 1826977) (lf 3539313) (lf 141296640294924))) (node (node (node (lf 82209907429036952849072136) (lf 90169080578056) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11953868501719538221060) (lf 2039929) (lf 5829873772398985314328)) (node (node (lf 999903581619609742) (lf 1098987168514752534) (lf 999903581619609742) (lf 999903581619609742)) (lf 7583965257) (lf 3514795) (lf 8043681222930297585694)) (node (node (lf 846773498580074636) (lf 882796794617561126) (lf 846773498580074636) (lf 846773498580074636)) (lf 14899970267) (lf 3162439) (lf 9372026963314640552008)) (node (node (lf 16711622839) (lf 108859033796678) (lf 16711622839) (lf 16711622839)) (lf 66527500509225) (lf 3277179) (lf 10805526550))))) (node (node (node (node (node (lf 548875) (lf 17247862810) (lf 548875) (lf 548875)) (node (lf 16711622825) (lf 1107994367904022598) (lf 16711622825) (lf 16711622825)) (lf 136905372803273) (lf 3506557)) (node (node (lf 7674638256168252850316) (lf 74772294025224) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 14228717765) (lf 113643749955258445145505848) (lf 9371765728147973521432)) (node (node (lf 270361) (lf 16375513110) (lf 270361) (lf 270361)) (lf 16174948559) (lf 3293449) (lf 8855419026968287068190)) (node (node (lf 11879702671) (lf 11140743206) (lf 11879702671) (lf 11879702671)) (lf 1818843) (lf 3457353) (lf 9371927886321861476428))) (node (node (node (lf 110511187435657) (lf 17248583748) (lf 110511187435657) (lf 110511187435657)) (node (lf 12684992669) (lf 999532) (lf 12684992669) (lf 12684992669)) (lf 1639378441399271468) (lf 981871586225709086)) (node (node (lf 47832447000599) (lf 1098953083654389768) (lf 47832447000599) (lf 47832447000599)) (lf 57729259986953) (lf 2072701) (lf 9297870667660967264284)) (node (node (lf 11544101029) (lf 1098986069003108378) (lf 11544101029) (lf 11544101029)) (lf 64327135158341) (lf 3424537) (lf 8855419034664868462636)) (node (node (lf 11879702673) (lf 13288128562) (lf 11879702673) (lf 11879702673)) (lf 14832738461) (lf 3408225) (lf 9372081014206750490710))) (node (node (node (lf 112710479126669) (lf 15570575464) (lf 112710479126669) (lf 112710479126669)) (lf 12819226783) (lf 68727597867061) (lf 1080973869248479299)) (node (node (lf 50029725442059) (lf 1044912086343893004) (lf 50029725442059) (lf 50029725442059)) (lf 8560262142083443753096) (lf 115457138711704186097745982) (lf 9371864809538799108124)) (node (node (lf 89462576903014139050622984) (lf 135248118464538) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 135804653068487) (lf 3211559) (lf 9371873831031705026614)) (node (node (lf 11363716799950966136868) (lf 134148203888690) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 778329) (lf 3342697) (lf 882780302412906504))) (node (node (node (lf 9961593097067841052682) (lf 141302814425192) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 2105505) (lf 1684415537923154006) (lf 1135043453861691459)) (node (node (lf 52228882915351) (lf 891802890870751254) (lf 52228882915351) (lf 52228882915351)) (lf 122059751022790) (lf 3187075) (lf 9371765731446508404766)) (node (node (lf 1433773) (lf 134151425392676) (lf 1433773) (lf 1433773)) (lf 16711885015) (lf 3350935) (lf 9371909862027747311674)) (node (node (lf 135252682408119) (lf 9076843027138708570180) (lf 135252682408119) (lf 135252682408119)) (lf 1777873) (lf 3277175) (lf 17248141326)))) (node (node (node (node (lf 4630585349) (lf 1157552658589745188) (lf 4630585349) (lf 4630585349)) (node (lf 11585104751533025091610) (lf 1107994368172539974) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 136355549880520) (lf 3408255)) (node (node (lf 1482905) (lf 9002893888271801679880) (lf 1482905) (lf 1482905)) (lf 1468220762355195970) (lf 136905641238745) (lf 9372080980121890029592)) (node (node (lf 1319065) (lf 7248429078) (lf 1319065) (lf 1319065)) (lf 14027432081) (lf 3293455) (lf 9372026940224896368670)) (node (node (lf 105015105872015) (lf 134151559610406) (lf 105015105872015) (lf 105015105872015)) (lf 8389369941) (lf 3227987) (lf 9298276018015710412876))) (node (node (node (lf 109961364504713) (lf 107762945048644) (lf 109961364504713) (lf 109961364504713)) (node (lf 4228341791) (lf 135256305746036) (lf 4228341791) (lf 4228341791)) (lf 1648379043718479918) (lf 900812289283219496)) (node (node (lf 1252047979033067543) (lf 639588118403596300) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 99135754527527676485861384) (lf 114852675792889672658288700) (lf 8043555121041219354652)) (node (node (lf 1324083581899038754) (lf 108858899480602) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 14564368581) (lf 3244315) (lf 9372026949020989390894)) (node (node (lf 16174686381) (lf 108859033698354) (lf 16174686381) (lf 16174686381)) (lf 8523604059) (lf 3514795) (lf 9372081016405773746266))) (node (node (node (lf 112160656195725) (lf 2105454) (lf 112160656195725) (lf 112160656195725)) (lf 1564861) (lf 139104933028053) (lf 1080976068271767587)) (node (node (lf 50031738707979) (lf 9529868302) (lf 50031738707979) (lf 50031738707979)) (lf 12249124504285802504204) (lf 1153061708849987774) (lf 9298140883638609985564)) (node (node (lf 101716168335525) (lf 11006263332) (lf 101716168335525) (lf 101716168335525)) (lf 1108007568621101254) (lf 3506473) (lf 9298140897932261146678)) (node (node (lf 16443220149) (lf 891820485741428804) (lf 16443220149) (lf 16443220149)) (lf 1056857) (lf 3244399) (lf 1157552656710696968))) (node (node (node (lf 95668115996815) (lf 10805526638) (lf 95668115996815) (lf 95668115996815)) (lf 680003) (lf 140204444672183) (lf 6862900443329807499280)) (node (node (lf 34636696838159) (lf 91267652698134) (lf 34636696838159) (lf 34636696838159)) (lf 999913480378695822) (lf 3293443) (lf 7822257243650597011486)) (node (node (lf 1417261) (lf 90168141643812) (lf 1417261) (lf 1417261)) (lf 16711885001) (lf 3473729) (lf 9371927876426256826426)) (node (node (lf 3825639449) (lf 13288439878) (lf 3825639449) (lf 3825639449)) (lf 1712289) (lf 3449251) (lf 1157559254183215118)))) (node (node (node (node (lf 1122313) (lf 17248337958) (lf 1122313) (lf 1122313)) (node (lf 4094074909) (lf 16375513170) (lf 4094074909) (lf 4094074909)) (lf 1117024664621220008) (lf 756683906732064784)) (node (node (lf 1745077) (lf 9127477256) (lf 1745077) (lf 1745077)) (lf 117661570236615) (lf 9445854497302006923448) (lf 6862900449926877265948)) (node (node (lf 417827) (lf 882796790993436698) (lf 417827) (lf 417827)) (lf 50033618231379) (lf 3457297) (lf 8855355982071061905448)) (node (node (lf 3288703017) (lf 891820483057057842) (lf 3288703017) (lf 3288703017)) (lf 8389369885) (lf 3391829) (lf 9372026966613175435342))) (node (node (node (lf 1812045835) (lf 141300532609094) (lf 1812045835) (lf 1812045835)) (node (lf 8523341879) (lf 127551536955474) (lf 8523341879) (lf 8523341879)) (lf 111225898279995991730552880) (lf 1080959575597277230)) (node (node (lf 10330573028833030774806) (lf 91268860657676) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 110514274869385) (lf 140754468896956) (lf 7379535384781250838556)) (node (node (lf 11678318759) (lf 884762) (lf 11678318759) (lf 11678318759)) (lf 1098999269854716100) (lf 3473693) (lf 9371864822732938641460)) (node (node (lf 1378131176279400482) (lf 15570108466) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 6375989279) (lf 3228003) (lf 9372081032898448162936))) (node (node (node (lf 1171471) (lf 2105466) (lf 1171471) (lf 1171471)) (lf 1548473) (lf 138555110105300) (lf 1080980466318344259)) (node (node (lf 10478164998020239958042) (lf 9002902898769591320590) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 120960239378628) (lf 1056893) (lf 6862945487022662680606)) (node (node (lf 128104447402121) (lf 891802893421166628) (lf 128104447402121) (lf 128104447402121)) (lf 5973385289) (lf 3162419) (lf 9372080996614564446262)) (node (node (lf 65424767508503) (lf 127556503011396) (lf 65424767508503) (lf 65424767508503)) (lf 1827033) (lf 3457393) (lf 88520081686540))) (node (node (node (lf 1187857) (lf 9126985736) (lf 1187857) (lf 1187857)) (lf 11953868503918762827842) (lf 1144050661371592886) (lf 9371864802941729341456)) (node (node (lf 86441664369572614550765582) (lf 13288128534) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 7583965263) (lf 3416479) (lf 9150422816960100646942)) (node (node (lf 12684992677) (lf 91264968441894) (lf 12684992677) (lf 12684992677)) (lf 52232909905947) (lf 3178821) (lf 8855419050058031251528)) (node (node (lf 8120639513) (lf 13288554566) (lf 8120639513) (lf 8120639513)) (lf 66528037642313) (lf 3187075) (lf 141302814277654)))) (node (node (node (node (lf 40134926016521) (lf 10805198898) (lf 40134926016521) (lf 40134926016521)) (node (lf 8389107741) (lf 134155988795496) (lf 8389107741) (lf 8389107741)) (lf 68726792233005) (lf 1080943082922860560)) (node (node (lf 14295670941) (lf 134149546344456) (lf 14295670941) (lf 14295670941)) (lf 1646665) (lf 68727731871803) (lf 7895918118056491204636)) (node (node (lf 10773132748219717271556) (lf 8187691034) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 1522266157846519874) (lf 3293463) (lf 9372080988917983051816)) (node (node (lf 7583703081) (lf 107759387836466) (lf 7583703081) (lf 7583703081)) (lf 14832804045) (lf 3440987) (lf 9372081013107238862932))) (node (node (node (lf 42333143965709) (lf 671777) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819325103) (lf 135247849963602) (lf 12819325103) (lf 12819325103)) (lf 140753663295664) (lf 1080966172666970147)) (node (node (lf 972878685320454280) (lf 9396142092) (lf 972878685320454280) (lf 972878685320454280)) (lf 128106595131529) (lf 69827243729007) (lf 9297996768450533867548)) (node (node (lf 22542605918217) (lf 999450) (lf 22542605918217) (lf 22542605918217)) (lf 65426781003799) (lf 3178789) (lf 9297996782744185028662)) (node (node (lf 31339638579237) (lf 16509747250) (lf 31339638579237) (lf 31339638579237)) (lf 17114587351) (lf 3178857) (lf 10805583994))) (node (node (node (lf 25840603750411) (lf 141303753916498) (lf 25840603750411) (lf 25840603750411)) (lf 1515681) (lf 1135043461982617780) (lf 1135039055815114787)) (node (node (lf 990895282853224588) (lf 134149948997646) (lf 990895282853224588) (lf 990895282853224588)) (lf 1695823) (lf 2105597) (lf 6862999530218191224862)) (node (node (lf 8560118005452542083208) (lf 11006525476) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5973286937) (lf 3326259) (lf 8043708259921224646714)) (node (node (lf 65424633159703) (lf 13154336836) (lf 65424633159703) (lf 65424633159703)) (lf 1810649) (lf 3277173) (lf 1157559254048997388))) (node (node (node (lf 82209907429036952849055752) (lf 738665112927502344) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11953868503918561476612) (lf 66528440393833) (lf 6862891440528599253016)) (node (node (lf 999903581619609742) (lf 671766) (lf 999903581619609742) (lf 999903581619609742)) (lf 5436416017) (lf 3547567) (lf 8043699237328807100446)) (node (node (lf 1433647) (lf 108862791794726) (lf 1433647) (lf 1433647)) (lf 14899970267) (lf 3211591) (lf 9372081006510169096264)) (node (node (lf 12416622761) (lf 1107994367903809606) (lf 12416622761) (lf 12416622761)) (lf 1621361844068098120) (lf 3342715) (lf 10804936730))))) (node (node (node (node (node (lf 1161964990027087876) (lf 141303619682330) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 16711622809) (lf 1107994367904038982) (lf 16711622809) (lf 16711622809)) (lf 136905372803241) (lf 3539325)) (node (node (lf 7674638256168252850312) (lf 107761266884616) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 14228750533) (lf 113643749955257345633878072) (lf 8043618169236979400728)) (node (node (lf 270353) (lf 16509747222) (lf 270353) (lf 270353)) (lf 14027448465) (lf 3195149) (lf 9150566932148176764958)) (node (node (lf 97318524477583) (lf 127554489745446) (lf 97318524477583) (lf 97318524477583)) (lf 6241869909) (lf 3490121) (lf 9150666036628746534988))) (node (node (node (lf 110512261177481) (lf 1157552660737228868) (lf 110512261177481) (lf 110512261177481)) (node (lf 16980091053) (lf 16375513198) (lf 16980091053) (lf 16980091053)) (lf 69826572574799) (lf 1080950779504255006)) (node (node (lf 47832447049751) (lf 1107960283043348488) (lf 47832447049751) (lf 47832447049751)) (lf 57729796874309) (lf 68727732084845) (lf 9371657643955939688476)) (node (node (lf 12080971941) (lf 13288128538) (lf 12080971941) (lf 12080971941)) (lf 102762974726248130400632900) (lf 3473689) (lf 9298140892434703007788)) (node (node (lf 16174686383) (lf 108857154650162) (lf 16174686383) (lf 16174686383)) (lf 16980353181) (lf 3440993) (lf 9150666044325327929434))) (node (node (node (lf 112711552868493) (lf 17248878696) (lf 112711552868493) (lf 112711552868493)) (lf 516157) (lf 66528305913909) (lf 1117002666804314179)) (node (node (lf 50031738724379) (lf 9529638926) (lf 50031738724379) (lf 50031738724379)) (lf 1679437) (lf 115457138711701987074490430) (lf 8043735265026314502172)) (node (node (lf 89464347826477860678582280) (lf 91270471270436) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1108007568621101254) (lf 3326247) (lf 9371900852629469298742)) (node (node (lf 12416622757) (lf 135247849734194) (lf 12416622757) (lf 12416622757)) (lf 761945) (lf 3178861) (lf 1157532865501102088))) (node (node (node (lf 9961593105863934074890) (lf 141303619682412) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 9445588753034933305504) (lf 1684412239320891446) (lf 5829873768000938803216)) (node (node (lf 34636696870927) (lf 11006148630) (lf 34636696870927) (lf 34636696870927)) (lf 999913480378695822) (lf 3219847) (lf 7379535385880762466334)) (node (node (lf 1532077) (lf 135250937036836) (lf 1532077) (lf 1532077)) (lf 14564384921) (lf 3375425) (lf 8855419042361449857082)) (node (node (lf 1107989974287311014) (lf 1044942873877610564) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 2105561) (lf 3375481) (lf 141296774299662)))) (node (node (node (node (lf 2483134469) (lf 141298250907684) (lf 2483134469) (lf 2483134469)) (node (lf 12752224443) (lf 15570108498) (lf 12752224443) (lf 12752224443)) (lf 136355549880488) (lf 3506559)) (node (node (lf 1745049) (lf 9076680864566774104072) (lf 1745049) (lf 1745049)) (lf 1468220762757849154) (lf 136905641238713) (lf 6346391615862070296604)) (node (node (lf 1319057) (lf 7382646806) (lf 1319057) (lf 1319057)) (lf 16174948553) (lf 3375377) (lf 9372080983420424912926)) (node (node (lf 855780697969049742) (lf 135251071254566) (lf 855780697969049742) (lf 855780697969049742)) (lf 6241820701) (lf 3277139) (lf 9372062994310682837068))) (node (node (node (lf 109962438246537) (lf 17248600134) (lf 109962438246537) (lf 109962438246537)) (node (lf 8523341883) (lf 16375562356) (lf 8523341883) (lf 8523341883)) (lf 1974385) (lf 1080956277062393896)) (node (node (lf 1252047979033116695) (lf 9395421196) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 114912455614661) (lf 114852675792889672121417788) (lf 8043591149838238384156)) (node (node (lf 1324087979945549858) (lf 1107994367903711258) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 134705007206597) (lf 3277083) (lf 9372080992216517935150)) (node (node (lf 11879653521) (lf 1098987168514752562) (lf 11879653521) (lf 11879653521)) (lf 6376087583) (lf 3539297) (lf 9298276037806919712880))) (node (node (node (lf 112161729937549) (lf 17248977012) (lf 112161729937549) (lf 112161729937549)) (lf 1564849) (lf 139104933028021) (lf 1080976068271767619)) (node (node (lf 10404369013426501148682) (lf 107761669537806) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 100344827939109294114897932) (lf 140754602934462) (lf 9371927859933582409756)) (node (node (lf 92919941079177) (lf 90167201644580) (lf 92919941079177) (lf 92919941079177)) (lf 5973401685) (lf 3522857) (lf 9150666024534118629430)) (node (node (lf 16443154597) (lf 9076689904751377694788) (lf 16443154597) (lf 16443154597)) (lf 729121) (lf 3285391) (lf 141296371859464))) (node (node (node (lf 113260302041231) (lf 135250735743094) (lf 113260302041231) (lf 113260302041231)) (lf 1613893) (lf 136905775308983) (lf 8043492064049366286352)) (node (node (lf 52228882882575) (lf 108856349179926) (lf 52228882882575) (lf 52228882882575)) (lf 122059683840142) (lf 3318163) (lf 7896044219945569435678)) (node (node (lf 59926403915789) (lf 882796790993535014) (lf 59926403915789) (lf 59926403915789)) (lf 14564270233) (lf 3506497) (lf 9372026955618059157562)) (node (node (lf 8120639541) (lf 13288456262) (lf 8120639541) (lf 8120639541)) (lf 9445732885817342951584) (lf 3473785) (lf 10804936726)))) (node (node (node (node (lf 13745036271621) (lf 1157552658723962918) (lf 13745036271621) (lf 13745036271621)) (node (lf 8389107765) (lf 16509747282) (lf 8389107765) (lf 8389107765)) (lf 68727060930637) (lf 954842291477438480)) (node (node (lf 12147990681) (lf 127552476479496) (lf 12147990681) (lf 12147990681)) (lf 13826064583) (lf 9445854496202495295672) (lf 7379409283991684235292)) (node (node (lf 1351717) (lf 11140382746) (lf 1351717) (lf 1351717)) (lf 12470404365078758056002) (lf 3490065) (lf 9298077839840896450600)) (node (node (lf 3288702993) (lf 13153894450) (lf 3288702993) (lf 3288702993)) (lf 14832853205) (lf 3424597) (lf 9372081009808703979598))) (node (node (node (lf 1812062219) (lf 1098987171535028294) (lf 1812062219) (lf 1812062219)) (node (lf 4228243487) (lf 134148204101714) (lf 4228243487) (lf 4228243487)) (lf 111225898279994892218925104) (lf 1080962874132160564)) (node (node (lf 84628054252200188107210760) (lf 9395650572) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 128107132035271) (lf 1153060609204125884) (lf 8043618171436002656284)) (node (node (lf 12215189671) (lf 901146) (lf 12215189671) (lf 12215189671)) (lf 1761367) (lf 3490077) (lf 9372026952319524274228)) (node (node (lf 1378133375302656034) (lf 884786) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 8523603999) (lf 3260771) (lf 141302814277665))) (node (node (node (lf 25840603766799) (lf 141302814277714) (lf 25840603766799) (lf 25840603766799)) (lf 1548449) (lf 138555110105268) (lf 1135023662652096579)) (node (node (lf 85837127663781805736280076) (lf 9530130446) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 990906280989720716) (lf 1056889) (lf 8043537107742221467678)) (node (node (lf 128104447385737) (lf 9002902910864219226148) (lf 128104447385737) (lf 128104447385737)) (lf 8120901717) (lf 3195187) (lf 8043681238323460374586)) (node (node (lf 30239992635415) (lf 13154222148) (lf 30239992635415) (lf 30239992635415)) (lf 1827025) (lf 3482023) (lf 17248124940))) (node (node (node (lf 9346855575561) (lf 9127018504) (lf 9346855575561) (lf 9346855575561)) (lf 97926090784102505085681668) (lf 136356019486902) (lf 9372026932528314974224)) (node (node (lf 122056529404046) (lf 108857154650134) (lf 122056529404046) (lf 122056529404046)) (lf 5436465169) (lf 3449251) (lf 9297996769550045495326)) (node (node (lf 11611185293) (lf 1044926379994791974) (lf 11611185293) (lf 11611185293)) (lf 67626072694811) (lf 3293509) (lf 9150666034429723279432)) (node (node (lf 12416639157) (lf 1044943972181098566) (lf 12416639157) (lf 12416639157)) (lf 66528037642281) (lf 3219847) (lf 141303619682326)))) (node (node (node (node (lf 40134926082057) (lf 141302814277682) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685107381) (lf 135255500439656) (lf 12685107381) (lf 12685107381)) (lf 1639378441600868428) (lf 1143993478645571600)) (node (node (lf 116560313417880) (lf 9127804936) (lf 116560313417880) (lf 116560313417880)) (lf 44535120453701) (lf 69827243499579) (lf 8043492070646436053020)) (node (node (lf 10773132750418740527108) (lf 891820483057057818) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1744981) (lf 3326231) (lf 9371765739143089799212)) (node (node (lf 7583703057) (lf 107759522054194) (lf 7583703057) (lf 7583703057)) (lf 16980353237) (lf 3539291) (lf 8855419057754612645974))) (node (node (node (lf 81000833945388945089052676) (lf 1318994) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12819292335) (lf 1153054011328954544) (lf 918844280247222307)) (node (node (lf 32437673631771) (lf 134149814779916) (lf 32437673631771) (lf 32437673631771)) (lf 8560262142083443769540) (lf 69826975227999) (lf 9371783744745506291740)) (node (node (lf 57727112241189) (lf 127550328815642) (lf 57727112241189) (lf 57727112241189)) (lf 65426780905495) (lf 3195173) (lf 9371783759039157452854)) (node (node (lf 33538661834789) (lf 999474) (lf 33538661834789) (lf 33538661834789)) (lf 14967038111) (lf 3211625) (lf 1157502079175065608))) (node (node (node (lf 43432789794827) (lf 141302814310504) (lf 43432789794827) (lf 43432789794827)) (lf 2105529) (lf 2023543) (lf 1135039055815114819)) (node (node (lf 1302559) (lf 9530458126) (lf 1302559) (lf 1302559)) (lf 61028197523471) (lf 2105593) (lf 8043591150937750011934)) (node (node (lf 8560118009301034123400) (lf 127554355527716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8120901657) (lf 3391797) (lf 8043735281518988918842)) (node (node (lf 135802102669479) (lf 1044942872669470788) (lf 135802102669479) (lf 135802102669479)) (lf 1810641) (lf 3309941) (lf 141296773808142))) (node (node (node (lf 79724190736521) (lf 91268592222216) (lf 79724190736521) (lf 79724190736521)) (lf 117111747322053) (lf 66528306077753) (lf 8043483061248158040088)) (node (node (lf 1318945) (lf 15570108438) (lf 1318945) (lf 1318945)) (lf 7583965201) (lf 3178761) (lf 9371864810638310735902)) (node (node (lf 61026049777679) (lf 8560181054193896308774) (lf 61026049777679) (lf 61026049777679)) (lf 14899970267) (lf 3293511) (lf 9371900864724097204300)) (node (node (lf 12416622745) (lf 108859839103046) (lf 12416622745) (lf 12416622745)) (lf 1621361844068098088) (lf 3391869) (lf 1318938))))))
set_option maxRecDepth 524288 in
private def p17642 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x137426d875509be1d4c3a386e5888621ac433434d816e005426f84dd07d60f9c131825f069a1b94433883507e60b140b0827f039e117241ac34d0dca219c41a886b89be137422a4835869a1b943a2c4db09be1d4c26e875509a2165404a80930e621acc0f78ab68dcb136c26f875309ba1d5422184450dca1d1a1a6c0b7002a136c26f875309c21d4426e875507d60f9c1f084190e8a1c7c5588671069a0b6c162803900920fcc35980e90e8e165406b874b888a1b9604a87308b2b136c26f875306be023c34240d789ba136c3aa821d072a13843a882ff033e041c26f875309a2099406b40e989ba136c3aa821d072a13843a882ff033e041c26f875309a20994221835701af121c2f485eb09ea13dc29885130b4e035c03c83d101d2015455286e4869b136c26e87550e8a137c3a984d104de09fc3a3844306ae0e341a683f3090e17a427a859506510d3626e84db0eaa09fc3a384df0ea6110c2708751016e005420c871f04c6097c0b0812108ba2184166c43110d502de26d84df0ea613843a884dd0eaa0fac1f3826304be02dc1f983f70e220b343e782c502c2106420b871f0e86048413f873108ba11143e842cd89b613843a884df0ea602dc1fb871109ba1d543a58029004e1a14338810505fe0d343a18391082e14ac01c807d0a2213d42c482cc8a57136c270875109ba1d5420b87db007a2aca1a6c4db09c21d4426f8753016e0fdc38880270ce200a4342834d0e960fac1f0883505b609fc54a852b0e3e00ec559c0dd0d6514ae26d84e10ea2137c3a983f70e221374131825902f614ac090845c952b137426d875509be1d4c3a3844309c21d4413182590fb61f7420c845d15121c7a41ac4db09c21d4417f84df0ea60d7c08280390af701f417ac51309ee149405c40f189ba136c3aa84d107b209941298395043a0f4412580f1152902de26d84e10ea213743aa83eb07c202dc20c84170e3e1d0c3a2857b15760b6c01c8047009219c43598107033e0e5410e82f50a2213d429880d88e8b136c26f875307ce097c0fa834d0c7329e4342457b89b6137c3a9874709ba1d54221857b08aa1f422bdc4db09be1d4c3a3835709ba1d5422184d1090e17bc27c854b0bd613dc28984e10ea202dc20b874308321c7c1f583e104c609643a582f505b605ec15e811710c2052422e81210e210bd601c80470ce2041c55c40b789b6137c3a984e10ea213743aa84d10f9e217c15c82bd0e960bd42e984f70bd60d3405b874708860d5c24340b789b6137c3a987cf069a217c15c82bd09c21d443a582f50ba613dc2a48829106a0a7431c831f016e0d441af868500521c440a48013051a09ec524857a869b07cc0fa871100521a1205bc7cf10be0ae415e84db09c21d443a582f50ba613dc2f585250f72137c3a984dd0eaa13442438485088a0d3439880b715650bd626d84e10ea213441f583e107b210dc17c82f505fe1d0c3a2867105b601fc176474b833a067c38880270ce10d3622f84db07ce0f6442f82b9106a0d3419f874a9577136c270875109ba1d5413f8743082e1f3c15e885e95730bfc03e4ab7843a0e5424384b10bd22ad630085fe9567026c3424ab187d60994131804701112abe2a0873f8b4215da295c4dd09b61d5426f87530e8e110c39f44fd89fa14aa556c4df09ba073c22b4aab8e8a0ed43724aa9872a0362553c3f10aea17d42d840dd87c2099412c80dc8e7f136c1f0826504b21cfc06e86b28e7f136c1ec826504a6299c39f8807017e2a5607c86e494cf0964129820e89ff17d427f45478a8e299c146423189b60f041f741eb86a2135c0f5823108c6092c2428a950ad515462a880d8954b094c1ec80fa95230f44548832895470f4426186090b450ee62af81c4872f0ee41cb8a9a887f1384187843e8733138421f4397872e0e641434aa18ad2092a54fc43108592a6e1818a9b07dd159e2b3824a953b04840b04a9b85620b9a54cc4fd0b5d2a5e09981e2952b13dc2f5455187a214c430085a482e3092c0b885690c021542549c10b074a012406e4a918b4a2a3e30085948b5713ec2d583d08acf159c304c60b0c1114662fb8518951b0db424a423d847608f409c452d8bc614b2545c33303a12a26090817a950f102c24b4a85821a29e41f38266950703640e285330bda1582540c4dd074612e253fc1210442074253ec2210352099a0e3c1c714f70534093436f821a0dbc05e4a79821a02f253bc21d14e9142e2f1850a898f134c2634a7589aa0e5412580d90ad229ce30085308b1b1634538c5e30bf1177e0bb804a8b23164422584ef0bbd171e2fa85c694df073c0944a6d94ba04b2535c5b307e1146e2e7851a8aff16842bf4a69800e13b627784ec89e713cc2a34a6789e61602271c57509ca138c0034a6582ee04a22a1c4f30a850c6e136831a94c704ec0924131822604c2530c5a10b2116de2db83f094bf0fc418d85b78b6e163e2e7858e94bb0fc42a285f70b65296e136831d0372156e2c885a10ab504c60bf813094b3044c0ec8a4d87e229340dc4a579482155a52ac5b707e1294e2fa853c94a3294452683f094a307040db4a4f87e206dc526c5b70ab3173c2ac4a4b901604fc4234a498bea15d2523c5b3148b17dc2be44e989d2290e2da83f0948317dc2a24a3f822604c20dac11503690c5e136831682b3098c12f813302b1) (ReplayFast.packedGroup 6 0x136c3c784dd0f220a2c39a84450666219a145c25f04b22a2a0f5c27d155e04720abc1d70091034604c84e109b61e2c26e879104b2098c0bd872308320f64132825301ba1b1440280f90dfe02fc533875a80a7137c26d878f09c21e2c068871907ee1edc0ce81f304b2098c04c805302f600e426e879107b2099412988030fea03e437f80e314ee1b14021808b0cea00ac34480f180321f32068c4df09b61e3c270878b00a60264131825f02c203c43b983f50f6e0bec1ad825902f600e426e879109a20f64132825301a2023404a8091005a1dfc36287f501f201fc1c7821d0aa21bfc07787e881a3026412c826300a605ec01c825f02c2005406884df09b61e3c270878b01e21dcc1fa88610f6e0d6c26e879109a21cd422e821703de121c2f4809309ea1b142988aa881e30964131809902f6136c01c801509be1e3c270878b004e00a433a8689020e067c17f807d06be035e0fa82f480a7026426d84df0f1e13743c884e10f16098c12f87230832217c1fa83f70ee61c640b080270cea014c362804f01b9026604c80d7024903b614580e7948e0fc206bc17701ad026606b84db09be1e3c26e87910132111422187350efe048404e80508133035c01c811709be136c3c784dd0f22026433a80e70d8a01441ca821d02421cd40f781031505039e06b84db09ba1e44270878b008607aa04cc4db09ba1e44270878b013204843918419039e219a04cc4e109b61e2c17f819f020e035c01c811709be1e3c26e879109a21cd410b81ef01da1a240e2855f0ac213d427b85110ad214cc03c824b01322aa4362409980aa137c26e84db04ca0264552845d0dfe039c40340ed89be136c3c7835f03de13743c8821709c21e2c17f819f020e035c01c811709a20f641328253038a157c27a85110a4615a403c80b50496015407680fd0dfd035e08b84df09b61e3c270878b01e20fd41fb87730e32055c33a80d7020e0d34090873509be136c3c781ef09ba1e4410b84e10f160fdc38c83f50ee607142af84f50a460b3400a80290d12139e1af80b8859b0fcc1f583e7058a0a1c19982cd10cd0d3606b84db09c21e2c26e879103d71c8c20c8a6f10cd035e26d84df0f1e13843c580f107ea1dcc1fb871902ae19d426e8791088a110c39a877f02421c8c02980d682af0fac1328263004e0222078c4df09b61e3c26e879109c21e2c0f58735069a03c409081570e461b1420c8867013a110c3bf40f181e20ee626f84e1081d0d3626d81eb039e1cd20abc4db03d61cd407884dd0f2213843c583eb04ca098c09081570e4602240298674859f138426f8151081d0ab622b886683d7137c26e81bb08ae136c328865307e216cc273857d0a8a16c4272857509be136c3c784dd0f2211143dd87dd042e03c4328865309c21e2c1f5826504c6103c206813b02ae054414e80890fa2206433a8009025a04bc0cf827903d620ac14682b3107103c626d84dd0f22217c5568861094e2192074c5b107e1035e04e86c481a3137c26d878f09ba1e4422284430e6a1dfc04e809b0d8a1a240818395043a03641af81f5017202de29886010a4501ae27c85d480a703440b684190076014c3ed406989c2137c430881102ae1052024c4db09c21d44034874105f6137c3a983f509ba1d5406b871f083213440cc84370baa13e42d4856d0ba613dc292804910ce111439880b70d0a07d4082806b06b6027405a80f10d65035e26d806b09be1d4c26e87550e96136c26f8753016e1a140fa804909c21d44034874107ea0d6c17d84dd0eaa13441f583e110ce121c20b85ef0e8613e42c280e9055a035c13782da81d3136c05b868500d21d0400a801b156219c205bc06b09b613843a884df0ea601a43a083f506b613743aa84d104c6096416780e90136026439886b3042e07bc24380b70bd205ec27a8117077103a603584db09be1d4c26e80e90ea90b3e024806b09b613843a884df0ea613743aa871f0832219c074c44501d1012627084df00d2103402440d78072136c270875109be1d4c034874107ea0d6c17d84d103ea121c2f584f7016e041428986b3008619c40cf807c816f00e426d84e10ea2137c3a980690e820fd41ad84dd0eaa134455b80d7082e19c402387428093110403584db09c21d4426f875300d21d041fa835b09ba1d541f583e110be106420b871f0e8602dc16d8039008e012433886b301ae07d40f7868501d3026c39840b7866601ae034828509ba136c3aa84df0ea61d1c22184e10ea201a43a083f507d60f8412f806b0e860b6c01c886b10ce106438f8047009219c435980e903e607bc3888a7f0e6101ae20b8271105101a626d84df0ea613843a884dd0eaa0d343a1841700d21d1c221845510cd01a61f580b7002a0f9c0348639058501a63a2826f09b613843a884dd0eaa0d343a184170f720be41c880b7002a137c3a984d104c6097c159885f07ee1c440b0815f027214ac01c82cf0b2a162427a85a507a201a40bb804e80d3136c1f5826504c6021c0358069155514ae26d834d0e8602dc00a83eb04ca098c044852b0ce11d1605b801507ce0fac162863987e6136c270875109ba1d541a68743082e137c3a9874b0e890d3605b801509c2137c1f583e7069a18e413f840f058918e626d84e10ea20d3438880b7002a13743aa83e704be20d420c871f156219c400c8638906b)) (q (ReplayFast.packedGroup 6 0x137426d825f04a6034a258c2cb05b61e42231c1f303ea1c74014868c81a7079406943b590ae1fd419d87a4848f0ccc14240a58eaa11d405240d3814a1d5203cc10700b20ed403c850f0a2a182c2eb85390a6a03cc12380d286a3014c26e84db07d60f9c131825f02c20b0c38e83510ef9029e26e84db09be1ed41f383d904be094c1a581e50f4a012423180a70ff10df6060837d0f590e460c5807286ff014c26e84db083200ec36942f1856a0a0a052c4dd09b60c5405287a485af0c7c22a41c5820a07d41af80b50aea121a0e1c5ad0a6d05c615a8030814b02943fc409981321b3c35f80cb0d4d026604c86f901821db206ac3e107b20e02068c27f05b502de15a802e8133031c05f870a812304541058a5a80a7138426d809100a6037436840538122137426d84e10f66137c3d883eb04ca098c12f825904a602dc0448a850cee1a2c0688053007a1efc00c871b07721f74222873701aa02643ed40d584c6096454440d187d602441f082d8816f137426d84e10f6608741ca84df0f6200540e1879b038a0344345835f016d03460e284dd09b613843d9821d072a040c04884df0f6213441f583e104c609642c4809b0e6e0354299853709ee13ec2b0860501a212c408b817b02e1071627084db07c20f6413282530389070e26d84e107c20f6413282530386071607c837f0e19070e26d84df09c21ec41ab84dd0f66110c10e83950206024426883eb07c20354299853709ee13ec2cb8605065212c413782d700a60ee416587dc816f040c0fa80b9016e03520b8c2d90132014a068c44503de071204ec39502060362048c4dd09b613843d984df0f6200e42be868b020a0d7c0fa80d10baa034426e84db09c21ecc26f87b1013a1cdc22280910fed034626e84db09c21ecc26f87b1013a1cdc22285d30e1a15f434581f506be00e4268825f04a6028402481e508be120c2f484f50a62051406886d0828b04141ca856881a3136c26f84e10f6215f434581f506be134426e87b3013a1cdc22285d30e1a0284024825f04a6079422f84830bd213d42ff855f042e09640e180910126201c3cd838d095a082c2d9409d89c2137c04e840f013a097c12c80d104360742068c5b109c2136c04e83eb01a20f9c0a282c3026e05c42e9870d09be1ec42be868b03ea0d7c08284dd0f66134412f82530882079422f84710906115414885eb04fe1e5427b8053076a0bc42d383908517149c0c8c5d70a9505160b88015028a064404e821b82ee04920b8c09d01a216c41f583e7058a005409b8145088205c20cac10509dd05c626d84df09c21ec42be868b06be0414268825f04a615dc22f81e4828b136c270809d0e3616c409584df0f6215f434581f506be041412f825903a2045c05c852702ee13e4394854b032a0512068c57d0062034204ec4db09c2097c1dc8a7f0e5209640e881170ba61c342be868b09ba1ecc04a879b071a02740b885948323137c26e828b08a905c626e84db09c21ecc10d85d30e1a16c426f87b10afa1a2c0fa810500721344099872d046e06440b845e18bda14922eac6d1072a15a405b80b48ad715ac12545d387b2099412980f88b67083c3b745b189b613842be868b0fe6138426d83d904ca097c12980f903c61c342cac0a1009115ee12f825903a10e461c883d08a4704142bd409d89b6137c27087b10afa1a2c0fa835f020a00e426e87b30fee02d422184450a461e6c39b84f5013a14c42b486d08b13137426d84e10f66137c3d88443088a1e6c04d87368afb099426e84db09c21ecc26f87b107c20f64129808f011a022c07c879b08ba1b443868443100e0dfe060837f0f5515de0fa8483017215d62f8856d8b5a14a21a8c3f906a115a610e80d882af208440c825f04a6055c3fb455189f6041429480b882af078c0ab40f187ee03c22a2c5250bda169a2a0c4f90a2914f630585388a570f9c1ec83488a23137426d879d10ce20a4192885889df02e405b80d889d717dc2f044e584162932240c14f024d115e275800683d7137c26d84728133138426e84db013207ac3d943b989be137422b809508a90d4600e87cc869b137426d84df0f6a13843d983eb07ce0b143be83f500361f3218ac4df09ba136c3da84630f4907ae20d872a8133138426d809881a3138426f841509b61ec4345871b0ef60fec00f87cc8133105c20e872880a707ac04c844101a200e402983f309be136c3c784dd0f2213441f383d904ca094c07c86ff020202443628395043a036429884f50bd2121c240835108be0d2c3c0409189be1374049809108b90b3627084df08190ab6199828683d7136c26f878f03ea07bc344808d0e69026626f84db0f1e13743c8809904be09640e88735088a014c1f383e107b2216c0f58781055a0cd43bf831506fe1e12156c283056620e419d87f683d7014c1f383d9066e07ac14182b3069107ae26f84db0f1e13743c8809904be09640e88735088a216c156813b0f7620440f7821709c21e2c0f5841900a60fcc328865309a20f9c1f0882b066a004c3bf811b06ae0e3429e8541090e139427785e90bd6162c2bb84f509ee0c7413c85ff0b4e0bec256837307a107ae0f5813b055b0ee402941eb89b6137c3c784dd0f2207ac372877e83d7026440784db0ca2194c26f878f09ba1e4418f82cd1052004c0f581bb088a0ab2166c09909be) (ReplayFast.packedGroup 6 0xfac131813b024e0494046868d01e219e40448047012a0a1a012c4dd09b6137c3da805304c6097c0b0871d07ee016a00ec4dd09b6137c3da805304c6097c0228025003a016407d87e907ea0fdc3be871d056a058202cc01d0fc60ee43f684dd09b60f9c1f080850fcd0076022826507ce097c00e8059057202f4022801d00b20acc01283b907ce0f8412f8259066a074426d84dd0e721a3402c826507e60ee426f87b509a20f64129879d088e071407e870f01c2201a02cc01d004a011426e84db09be1ed4029826507b2098c12f825300f20fdc38e8161004e00a433c868d01fa1c3c02b80590e5e1e5c0ac82910149016e1dc8861101a137426d825f04b2074440f81c10e710076022828909ba136c26f87b500a61df417d83f506b6007415585850bae149c16687b700b61a340fa80b880b7136c26e805b0e72014c26f87b50efa0fd400e82cd0f6e0bec1ad804505120aac2c185ed0b4e134413283d904a6026c04b80fd0fea1e74369870f01de0e3c1e8405b803a014c26e84db09be1ed43be83f5059a1edc1dc886105f60d6c0228289055616142eb852703de111c05c879d011e1a3200ec4dd09b61df401284df09c209941f5826304be00540438679003a1c742068160804b01a426d84dd07d6098c1328025010e19e4083804505120f9c1ec825f04a602f407e868d0e1e006c00c877d0e3a051c148879700b601643ef80a1152e1d520a3c4dd09b6137c3da835f03ea0ee412f82530f4a028c1d987f7016a1484305859b0682117c23e83150fea1d5416781e680d3009426e84db09be1ed413283e704be02f4346835f03ea01a207dc2b30599037652e812e81a716ec1f840938f8e0ee43e884dd09b60f9c1f087cb010b0cd4192879c80d3014c26d84dd07d6098c1328025010e19e417f819f09be1ed4058852300d20fcc1fa83f7069a1df438e814708621f3a034c4db09ba0fac1318265004a021c33c80450f9a0b341598092804b045c26e84db09be1ed4029801500d206740428027004a1c7434683f703e6022c082835f051602e2042c4db09ba137c3da8053010a0fdc38e814f0cf20fac1ec826304a6063c175805a812700e426e84db07d60f8406e82db0da600f43c8408b83e60522042c04500d20ae4287407989ba136c13283d904a603f43fa84fb0e1d01a600a8117008a0a241dc84dd09b6137c3da805309a2098c129877d05f60fd41ad82ab00d2161c2d685d9059a1fa403c8679005e067c0a78435102e05fc2154079859a137426d877d04ca0fac131808500f20a141418047012a04a203cc05309ba136c26f87b507ea0ee41f383e1104e0cd43ce805309ba136c26f87b507ea0c9442b404589c2136c26e83eb04c6099402280870cf201e41a884df0116103c1f383d904be0bb402d81330a5602f423a80d30d19022e26d84dd07d6098c1328045010e13dc33c407989b613741f58265008a0f9c1ec825300f20b0c16780fb0a6101e603c84db09ba0fac1318265008a021c33c84df0f6a014c3be83f501161fa43e680770fb1022e26d84dd07d6098c1328045010e19e416784f680f3137426d826507b2094c03c80fb0e1d01e626e84db01161b4c01c805307d6098c1328045010e19e417f819f07c20f64173879706fa01e2045c4dd09b6022c34684db09ba0fac1318265008a021c33c803900a6067c17f84df0f6a0d7c0fa852300321c7412983d901f61c3c2958515014e11d409982e700b5011626e84db09be1ed40298015008a0fd41fb877d0e3a067401480270d1a19e40fa835f05fe148c26d84dd00a6137c3da804507ea1df41fb871d004e19e4049814f09ed051e01c805305fe137426d84df0f6a1a341af81f5020a134405c85290b5a176421980dd0da60dfc01e872b0f22048413f8146812700e402984db09ba137c3da804507ea1df41fb871d004e19e401483eb07ce0fcc15f83b9012615ec0a3c0dd013d024e26e84db04fe1e4401e80930da5011626e84db09be1ed420a8463082a067428782bd0792136c26e80450cf2041c00a81950b5a145c03d807d0796176c2b9854f0a52137c3da81470e3a00a4273868c879700e402984dd09b613441f583e1086a10dc27c84b11045051e0a3812b09ed065626d84dd008a19e420a850f033a005426f87b50a9a13dc09581550e3a07cc0a34045882a143c15e819d002a0ee426e84db09be1ed413283eb04c60214013802500721c7434681f3020a0d7c02283cb0f3a144439580430da6065405c82150a521ce42d6857b0a9a045c0a4451189b613743c883b900a6106c28843cb87720f9c1f08334808b137426d84df0f6a0d7c01c83b907ce0f8402380450e561b4c10c8195066a1e720cac38f03290f2600a84dd09b6137c3da805304ca0fac13183cb07920bfc17c86790f2202140138025008e011401c871d0d1a1cac36981f3043206520cec05309ba136c0ce819f0e3a009c33c44f989ba136c1f583d905be13e227bc3eb07b2098c12984f68a631454387441589ba136c1ec825304ca03f438784e109be143c20a81550a2b137c26d825f04a614ac0f18475014d143e26e84db07b2094c13280fd0e1e1fa43fa84fb81c2200a27cc2ed0f2d13de176818f00b510ae0c7872e80b7137426d879700a61cbc21584dd09b61e5c397805b0fd513d62d6851689df137c26d847081a7))) (q (q (ReplayFast.packedGroup 6 0x5b408d44a38302128a2b7ca610e7e0c942b785718a2e09ea2b7c325062d15a62218567954e09ea2b2cab506ad158e0c78a548ac3044c521455f83ae03622aec0130235154e2ad831a8aa314fc520812e8a9f0ee4201454b829e04d22a4c5510495151e0d383408a8b10c42878422834b0694044453b858a0f5c1a5453988762ad4550453783a604da262c4c5025114d60b68a628a67076c04b453181f201ca297c2210342099a295c30b073106b60d683408a5306ec09344f9867a13e2292c339023d14861ce82d88a3f0c1414b451d82a204d2231c56708c5145e14e83370531145615e828483f707ec1774513828204ba288c2b30505143e2e380e889c7138c13c450d837606d2284c305068114162bf811e8843129421045018862100227dc31f063513e60ee80ae89ef0ad414244f1855e0a5a276c2b3052d12d609e84b489d3002c53444e783ba28fa21cc4390ac51396159829881cf039c08f44d1850a0a0c1b0839d07dd133e14e84cd863e0a12265c2a5023d12060e78480892f125c1c941e583f207920e4c1c914f5072e0e5812889930b4c14344c5837606da261c31f098306ec22c44b98546047a25bc143096b002c08d44b383a604e2258c29d04f112be18c855b036912b614e82dd052d119e53584eb08cd12762d5860e892f298418c4495948a047a053c26d014d0076082801c8207040c53a408586b2021202cc4d500b1124e0818568892307f453e448789be2a1a13ac26904e909f6134827c890b135c243448389ae121223ac4d30985118e26984c4887b134c260427784d209da13dc26904f509e61348278851b135c241411b8222046a08fc26b05190476088811e820f044408e407d820e01f205cc105017102d608280b48877135425644398b5a14ea003c565000d10de2b2855c886b159428f44338b421472215c5a10a0910562f6859687e3173c2ee43d18b9e14ba1e5c5e30b910f262f18508877317dc2df43b58bee14021d9c5f50b790e4e2dc83f086ff16bc1e8437d8b520f421adc5a707a10d5e2d283d086a3168c1e8424b8ade092a003c4f1000d0c661368318863b09b418e40f3820203ca03dc10700f506de08a81b6825f044c097412d822604b2147c26b051d03d608080f4869b137c546407989ba01e21a3c1fd14fd022608780888107043c0414087821e021a07ec10901f903e608480f88683138421e431589c210ea17dc4e108710be626f849685eb137c24a42ef89be124a176c4df092103de08480f685d3136c26742e789b61332166c4db09950b0626d84c8857f137425c42ab89ba12da145c4dd0969099626e84b2844b089454942638bda152212cc24b07a22a642b84229849615cc2b841f385de0f5c17441c584d607ca04dc82f09be136c1f383d9038a026a0f9c1130089026e42a83e107b20dec1f383470136214419c884283a3045452d41c5869211c204dc25904a6083c04d41b9831604e2077c4bd01dd06762d0850c832b0cfc147419388fa119a0c7c5cf0bc906062e785fa812f04540dc404990860ddc4004015812e005426e8049012e126c3a6415989c2137402987a909361d9a0abc4a7028f0fc42508a710b69026e26e84db013600543b284990ec503c62f185cc8137137426d809b0ec103be25184e90bf1036608a8a4c81af045427240bd87e2001c27685b8814f128c2c6831c814b16dc18e40a38bee172a04dc7a109361e8a04bc4dd00921cec24c873c802b127c24e801481271c8424d8726811b044c5364085820607c405c4079845212e2034c4d90869016e26e8201089e124a02cc21d095d00961b183bb06060fba011c107007a0e4c06c401d83ea0d7c1e885450169005626d84dd002a1a3400e80250772137c3da826507b2094c0468739011e1e7407c844702ae062c09a802300d9005600e8025002a015426e84db09be1ed402984d104ca0f64129810503ea0d7c05c85290a4a16b42f685f10a2603e438780a708be12141fa83f70efa1c740ce80270cf20bfc03d4025803a009426e84db09be1ed4268826507d60f9c1ec825f04a602f407c80930d1a1c3c08281f506be029c22f805b0efa0b0416283f3090a17c42d68529016a028405187550f4a01640f1405b89ba136c26f87b506be07d4082801d00aa014c268825f04a60fd400f84850e3a179c2f8860b0b5a154c29480b501421d5454b81e30e5e04ac0c98237030101162a3812e804b009407d84dd09b609941ec82530a5603e438784ef014d009600e805509ba136c26f87b500a60fac1f38025008a1e741ab805b07ea0fdc3be871d0586009c0148015033a19e4346810705fe035c03d405b804a016a022c025008a016e41884dd09b614ac1da4045804a007402a84dd09b6137c3da805307d60f9c1fa83f70efa1c74161827f004e00540ce80290f2219e434682f9020e07d41af82f500f50096012805309ba136c26f87b50efa0fd412c8253041e200c40f84dd09b61dc41058864804b137426d84df0f6a014c15a8025008a0fdc38e825f04c6057c00e828909ba136c13283e707b2094c07c80bd0e1e1a34080814700b30a441c84045856a009426e84db008a1c7412f87b709ba136c13283e707b2094c07c87f500b202f4346405989ba136c387801d0512097c12980a1028e1d541488a9700e5011601284dd09b6137c3da805304ca) (ReplayFast.packedGroup 6 0x2a2073c26b0542039a1dfc3bf01f11616100845105f106ae0d58088865f00dc003432b86560cbc13a45818226001a2bec29906060a6a2b9c2b50531159e158828480a709a402940bb817600aa21cca4301e22a7a106c26d14bd03ce116820d087203ca2b2c2b30821157619e80a68a3f0cf40e8450f8676075c0e8450d894e143a283c0b50bc215aa26fc3b7047203ca243c21d0875120618f809e83ef07f40fb813688870ddc18e43cf85720a5a1cdc19f05fe01a218dc37706350da61b4836105310d961e983df05d5009617082e3004a09d41588298804b0a440128283073a0a121b1c43f0a3e0e62162c29705360d8c1624305834e0f3c21f829685db073c09342cd86ca0bb2110c33b063105d618282fa82d304dc11f81f70021048e0ba856502d206240c1844307b204dc110826703ee048a0b2c2c50531048e0b2812282eb15940b481890306110c1ec814d0a0d05a608a89b90a1a137c1ec8565088605d40b98573059a159c18a8169022a0e6c21889b4873704544df855d09020e6c15f42cd8486121c166457382721592286c16b02d315942218167024a052c22181670aca05a42b9850d043e0f64133823b027115ce0b38129088515a60c482668acf110c2b28151024a110c2b281650a39159608a811312e5157631e8661093619721b5c36d06d60a12012c02507760a141b082748a0f141c1334539843e099a29ac565087514be252845a8a1b04a40fe8124843705dc10d81fd0251141e0e5844289df01dc01044e1829e08860928221024d137e08a89b687830f0417444dd863e1162268c1f90269124618981b30681121e0ef826689031964330849f0c7903f612083c301f9110e08881151299103e0c5813487fb071c13341cb82ea072a1f7c14b02690fae087810d081d0f661ec810f021a045408983eb10261fbc3fe83fd0fc20fbc3e0840f829e00aa1fec10f02120f821f7c10f0212038403b861287d7043c08581150bbe1f521f3c03902f50f860c5806c87b304540888808808b09ac02243cf860a069c1cc430f861e0bea1dac3bf01ed0e5e21a85808083010401083b50a0d0dee1b282f4866b0f1c1e683cf093608bc29c4317840a121a0f7c1ef088a0a32113c227057d0b661b882f8809b014402681ab010d0046008852e85af0044268402580220092167c011072d09f6008849084f3004454d427580220fba133c01104cd09be2c1870884bf030435e4253880214d421141eb8276049a0f3c3b704722a8a029c05304f9078e53583b90a0103ee36186fd017e1d6206ec68f0db6031c36c409b8276100a029c111154d012608980dc808b044c19f81dd008900560eb81b48023026c1f583e107b200444128015056a0bc414b828505b20bac03f808f005900562b9884d00a6211c0248849002a1f2407d8115103503ee52a80e90ab20ecc280813b028604dc40581d3024e143440d4011909a212402988470862012427084df09ba0fac1f383e104d209bc16a81e7109e004407d82c50eee0c5c2b4877881f7079c42780fb10160fac1f0826f05aa21344248053108e10c400a814f04ea0b2c0f1401181f6202c00a800d00221f243eb814f0435079e07d880b002a079c00684810f91079e07d880b10360454134884d1092014c4238049072603a439f83b304f21404165813b03c7086c3eb40fb81f6213c009811104d2014c42380490ace137426f82d681f7004c088826f04d221344248053108e10c40248441072603a439f83b304f60ff4221833480a703ec4128269002a0b3c40580130222138426f840d053a103c09d884909ba079c1c985430e7e1574083856304f606ec20d841d063e11743d78447109d005604d801502fa205442484e109be014c2068297108e0b74024884d08622a7c32281e280a7210c13680151092213404d817d102a138426f85610796023409d840f108e292c218814104361f243eb82b5104a0494165857c802b026c40a8113002a03ec412805303cf09a40694053902a137c2708015081e04ec07d882500a62144279812f03ba1fca029c2690226034c279812f03a607aa00ac8470092212427084dd07c20f6400a884d0862014c3bc885506f612643ba40158fe6211c40a884909c2137c12f8253002a0a44426843100a613bc42881e703ba1d3c2308748802b00541ec82530a61078e0788560802b21543f2881b102a0f841ec825f04a61fcc0f181d706f6005410480970aae2904098884c8b071dac05f86cc8afb05b42114563802609e2232c56308c9136e52a855903690cd6427882509c213741f383e110860cd4192879884eb09a427084df09b61e1c38a864d08860fec553827489b7138426f84dd0f121c5c1fb878c814f12f40534467867a029218bc4e109ba192432184170c7d03b623080ec82b3074c0dc40d583b6119a024c855053a15f40298049093205642c1831709c20fac1f082d501aa1e0a18bc28501aa15cc270865914aa163c18f84db066e0c5c42144db80a6138426f84db0f3e1184238831b10b9160e27084df07c20f641bd87a682b30124424841d0afa014c24c84e107c20f641c0815902ce1c92024c57d09c213741f083d906f601243d44465897a1192287c50f084915f64248431109915ee009827c8aef053c09245538aa606da2bac12d09e61712294c13b0a5115ce13688428237)) (q (ReplayFast.packedGroup 6 0xb602d8007021a1a1c08586b7021e19cc08486f100f60fa412e80ff04ae0f8c035802d03e207a40f687130e761ccc05982f70ece026417f83b7010a0aac17783170b06117c3ab839506ba079a042c10d0d0e042c35b81090de203fc2208451089e1d7c2c1838f06b214d202dc07b0f7900b600380b500d600b4086868702161adc087867302121bc403d83e904ba03fc12b83e304c2092c550856b09ea15b40498ab504c61d5c0508713003202143af805b05560be42c183f3080a0e5402c81490ece045c17f841900fa0f9c39040a1800e02d4035802d021e19cc03d80b301420bfc3b340b582121bc408582390466026417b873a80d7042c00386b702121bc412b83e3042a0874399806b0b050286086868702161adc087867302121bc41f480ff04962a842b68ab501261d5c18b805b0ebe0e3c1ac80b504b1024e2b6835d0459016e220844d0b060e5421d402d821e19cc0cd819f0e2602cc3b3400780f6043c08480ff0216024c01680bf042219bc00383c5079a0f1c1ac835306ba0d7c38087030df61c1c02d808b0132028407682290336067c36b82770e0903b61f4810903e207b436b86df08a20c5a050c3e904ba0424308860708ea117c1778441089a070a045c3db04a211ac173405b8212042c115822f0dc60bdc04c4007821200b405f810f0cde084404980ff0216001c36b8019033607c402d8099032e1c1426c82ff014208ac37182f70e0e0fdc29181f103360064084810b04ae098401c803b01ba02e40bd8527022e064404540a183e2028202dc09303e2043c08480bf0cde084407f84d3045e0282003c109005a02fc087866f012601ec07f810b04ae0f8c0f78007049207a40fa81ed0dc61c1c36f80b30e0a0bfc17b809900b6117c2378703076211d430785ab01da01ae22782aa80b7042408580bf05ee0264087866f05fe08441f4825d01fe016c17a81fb01da1c241f9844110de10ec301860500d616ac25f839a85ef0f6c128846d05cd001e084810b000e08bc146c09901f70f6c12882e88187095c1f182be800f00b405f810f021219bc1f68261000e067c07d4007805a02fc0f7810f021219bc108809300f60fa407f82290ad6181c2f0822d0df6001c36f80c30e0e0c5c220844f01da070e21d8708818700b405f8109000e1b7c049810f0cde03fc0f782110ad61784125822d0df609dc38281c304521664303862501860f6412b83e3051a0aac22084530e020e3c011400781fe00b405f81ef042215ac2f08093000e02e2011c0b900460ca400b84e2851b00b410880bf00f6042408580ed0e12016421d84450832110436f834701b909de1f6826108120e62116c01b017107be08484d909ae1c140598706800f042401680bf07da098400384d901f70d043824007805a042405f862507b2024c087866f0186005c003857900361bec0dd821100f603fc085824b0386008c07d81ef0e0209dc13f882c83df042c0868480835b0cec18e40a18032066c2a4402d87c6095c085802d057e1b32016c10902161a7c1168093042600b436581f506be028205ac0e50169028626a810b021e19ac084869f00f60f6c07f83ed04c2094443480a105ce02641db81ad07e60e64364819f0862118a0d6c10902161a7c1db84d5021e19ac07f81970d92067c17f822904b217cc2548484832f0fb4130834081431354085810f0cd603fc1f6845f01420fcc24185f30452065c0cf86ad035a1b22050c45f00f621a426a810b021e19ac07f83ed04c20e6443186c9033e0fdc20c82290d561ab42f9828d03de11041a386ae805b084c26a810902161a7c116810f0cd6024c03d83e904ba03fc1f6826101420264434802d07320bd417c88630d92117c2208431033e10f43068611156a08a421d81ed071a1abc22886c6805b01ec085810f0cd600ac3e9801b00321b0420586aa8057043c086802d081600aa016c10f021a00b2050c3db04a20b9c084810b0d3e024c03d846d0d6202843fd407b87b60944174807a84df043c084866d033e1bca12fc10902161bd406086ba82cb0424085816481eb0424085810d0cfa030434040ed817e0e5438440938212042c0868683017e19fa03dc3e304ae0afc087810902160fb404c826f04be19cc03d80ed032e067c04981ad0ecd03b608586b707c6095c15f876b072a087408486f1076e08e40868687021e19cc26980ff07da098407a824b045218442f984c708be0df43b3839907e603b43b484050eae0bf41ae825881db042c35b83e304ae0afc3b5839502121bc41db810d0d0e043c339863b09a60f6407f846106be1d842d5848505fa0bdc253875701da1d74148883286fb03fc11485db021a1a1c087867307d2097417f839b04b20fcc1af82f50ed103d608486f1076e08e40868687021e19cc26983e904ba03fc0f881e903ea07b4389873b0ed21ccc059876705fe03d417a858508be11bc3af84c70ec20d3c24e40f587e6102c03487570bb20d742d540b387da0984203839880f70f8c12b82bf0212042c04c826f04be1adc3b58395043a1bc41db8239021a1a1c087867309a60f6c07f83ed04c20d043b3819f05fe109c3ae82e505d6015424c837d06a209642a0853d00f602cc07a449986a60d743b082910ead09be084810b093e126c137425f8212042c24c816584be1bda080c57d02c902a608281010676) (q (ReplayFast.packedGroup 6 0x90c48d426f849209bc0fb427782ee22f2137c11304d2090c2b083cb137e059418f83251376073c537845b02da05dc25288b705961092124c8e712222534134823912d108ae134822a83ef09bc12481f6805f0ae40aa8135082200bc189854684df2574131c8fd04d2044c12189b283ef2574507883f02d226120d0c4e10a96053c2bb8137024e068411f81f704cd09864c5884b02d314740a8812702d2049212fc151043900460fb801084bb263c0ed80d71321092e42280851442082c05a824b117600dc0bb821b11b204a40dc818b03c214e40b5424b84d202d422b88bb0ab205dc262420588ee11c4102829a849326cc4ae824b04d20454124814f0276284c13481e30552225212cc11504872974121424b936609a408a80d309e623f412189848493049c0928137026a08740fb823f103a0042121c1d7018a14a4097421d824e087409b42398416157a00bc4a5002d08d615382c90ac508ce17182e104e9054e1a282e3053502ee0a980ba845f09a41c9422d87a2033a115c0e9017e29242b8422788fa0cf4061421d83a606ec0624217867a02fa098c1d70261085609d81e284270c7c13480e90b8e0ecc52984310026078c1ff810704e211ec0dd841f094a1172108c477040b090c1e0420186860a620d9c315061e06cc0d8802e83f702bc065809683f315fc0a441f5806e22ca0f8c3c301f107be192822082af04541bb820b02ad02d61658035016907b600a8a57036907a621881410aea10020f3c1d7027a154408341e5806e02f20e8c47b080506d609f81b48387134409c41b583ae04ba0cfc1d90389014e19281c100a5058609a813903f205820cdc20b11210076192801c82f709a40cb40c9819202ba086c17b0219065e1058a4e832b156400a4191841602ca0bdc4370bf9052e25b814b0ac505961bb820c82bb0cec147415b848a03e20a5c41b0801052619d811e828b237419288d6821f080417c410d894e1282025c0db02f2012a085c8d5064a234a084c13903ca04d2081c47d018503fe1ef8365058903ee2a1843701d903d6524803881db03b4083401d8382004c18c801d0b16294c524811d083a15ea076c13b0a6e06d2075c1550061039610282f881c70ae414c401583820052029c013022209a452a80d300a60fc42a1844b083a0472049c09301a5037623d847681ab074c25d847881a3082c1bb81d0818f070410583770aa5031608a84da8083002402040c3822a035205fc26d092d02d613484e28167044452840a1822a0cba029c01300a502760888a5481330444274409384d61602045c189026902160c183ee80fb09ac0ca407b82ba096c0ad407984820efa035c36d062d01a610382d880b70e8c1134059874e01e201cc00d055209ea016c137027205340a5856880570e141e9838280470cfc08f401d8382164418c401b897a11a200cc4890819005e0dd845a800f1ffc00c810b000e005c065810f0212031c33381970d420bfc0cf84d9021a19ec03d825707da0f8c00d82ab0d4a0e2410980fb013208bc43484170d3200741ac835d0d361a5c13f82d4803b0424086810b0cf60fa407f835104b218240f481f508ea1a4c351845f03f5006e00c810b000e005c065810f0212031c33381970d420bfc0cf84d9021a19ec03d80ff0882030c3528389042610ec30285ab06b20d4c1af869b0d3a1a8c228808b0d2202640f683348033001c085810907b609441d682e90131005e087810907da098400d866d002e0bfc1a086f2802f001c07a801904be0d7c07f81090216006c34a838b00b603ec04c83ad06fe07d4062810f0cda188c1ec801d002e02f200ec4fd0171006602d81090036001c085802b003200741d483ad0dde022c04c40198212006c0858695000e03d41f4825d06b20d4c1ae86ed0dde1b9c0458099004609bc016801905ea0be42c2846f089a1b743708165042e07b411a81028033008c13781090de600ac087866d07b60fb41f9840b0daa006403e84f50bb201a421386eb05220b92016c109021e19b4085869507da0f8c01c803d01a21ba2011c3ed04c2008a015c109021e19b41f6826105fe0bf437986e7004710141cc401d800e0424085801b0d2a0e2c087866d01ea03fc1f682610b560d5c1bf86050a9a29cc54784fd003a1bcc1cc80b3080a1b5437381f10459007600381090216006c34a80c50716043c33680f500f60fa412e825707da0f8c217819f003a110415582f902ca0fcc02c841708321ba406e80230dda00ac36e81ed028a08b401c80d10dcd00ae084810b0d2a08740158039013900ae12b83ed07c609840bd82db024209fc20840238212043c336810b0d2a095c130844909261b7401c817b022e048436a801903e2052200ec109021e19b408586950c460f6412b83e3090e1bdc155844d089e1bb436e81ed042a08b4011401b87c6095c15f810f0216001c0608669032e1ae417f819f021203ec04c84d3003a0ebc07a807b01fe05941c4886910da10c4431801b04be07d41af82590b5612ac2f884848037043c085866900561f4c00d80190d6a102c354401d8216042411c828c800f001c1f68261003a0d043b3401d821a001c343802d0ed2016c08586b7021e19cc08486f101fe095c1f1801d057e160a00ec19f06be07d410e801d01d60394283401d843a0e5417f819f06be07d412c80e30039) (ReplayFast.packedGroup 6 0x29619d80a481eb045410640998912115203cc37702460064134809900f2252c4d589ad021626a407484310b8e013410689af063e29bc0e7816d01e9042e00c8269024623bc23389b1009a083414789ae80f302641058377024609a4085807902ca045618f8a55002f15640c08017036d01e6134801906ee082c08a8165064a01e2085c20b021501e64ab883700f2282204cc019134a082c0098377024609a404c810b02ca0c7c52a80d30302005c07d410b803209a447a855f12f9026604c801306ee042c1064017802e128208ac0ef022223e2085c20b06ee0064134810b11f6157c06c8159130104460ed851e821709a408589af042223ea082c273029103ce1bb89f48033016400c89b6810f06bc04340cf877a0b02066c42f0859031e0e583fc814300dc46b409d81c2033a03cc085039601e202cc09d001a01640508013003209a406389608143006444c409d813a016408a801904d22894105855f01a603644c480a103a606e446d40c7822a0684121898880f300b40e380788173070407d40ab83a2116204ec0191269026619280c680b30064480404d864a083201cc11b02d5006602689b304d200e4009804d00b2026404e89b9022225cc4df837702ce0e4c233856f14c226ec4de844302f60cdc00c89b4813b0134478409980b201344d9804d11e200e4009811104d226fc1bb8467137a02640f288cc813326fc01c811702a602645308443066e0a9c14c40998072044411740599236013604c8059009a00e4009811104d2286411c898501a6035c19781d30372235a04cc04d126101e60f0826680b3013447e4053867a00740ed811104d2085c04e80c30726031406c83230642146c2c784d70e7e06f418e8375019a032c04c80ab020a02e42b685e10be20d6c11a8484809b00e408c804d00a6076c19e80d1003a01e45174053823209a4089890302ce00e4134811101a6014c08c8013120a23ac07d81bb00b1017619e81d902222964069839314aa031405e843509e629840c781bf09f2139c18e8469075e017424f80f280f30cf41348167018a030c18f80788233013401c811104d223840ed833d126e006c49e404d84d2013408c893b120e08e45184119809a24ec01c898f146228a408e81bb038228b40b38059863e058c22d8459005e0164247848d14f2027a026c04d02ce09a401c8147063e0c9408c417b822204fc1094119822229ac520811303ae08e40da80c514420464517401980320a6a0a3c03902ce0516134831f064a0444470893903ae29ac0628a41037606d41378932823306ec137404d83ee01344c88167041600e418f8325131a046400c826f053606ec19b81b70ab6110a08cc31f131604441348987086203a410981970b8e0462026c16700720444134831f064a051c0b1804d145e082c0698013022209a421b832f028a025a026c02f0072004c1378019091206ec14b845501f6047414e82b700b215e44298563058e0b2c02688c282c70c9401c8013022209a40b18a2f01a6035c197814583a606e40a24163863e00e4009811104d2058c5108377041604740dd845b094a12842fe8437065e025c0ac88d8823b082c1bb8039002603ec0db85930af217f42aa84430942294c19b811d053210742584147864a0c7c01c811104d228ac5138377041605ec0dd845b094a051a0bdc11102f50846105803701c208b422b41f7922e059c49b803900260c7c192893902c624cc017801904de122414b81bb08aa0a7415b80fb04460afc02c857907c60e8c2b182cb116201360268051081e06e40f0827c82cf00e400981110455058e18f8013022209a421880e90426034c2e380fb023306ec08c80f58842116a076c1bb04de250a05ac54301d9006600c84890522084423840198912006420981b10a1101e623d84c0803729540c7801a807307dc1248079007202d409181a111e221d4481816711fe1fc40b440b591d600e607a816304c224dc0d08a1b016a0c9401c40b58246226c513800d055229bc05a8276807328ac18d858b149200e20b1c98b01eb097407a81a10246058c48d88770556059e13482a9042a08720b1c123064a00ac13d837702c605a41288257041e001a0b1c123034209a40b18883137626d415481cf03d6078a0b1c08506c6068413d831f04d2082c0778163143e287444b81cf14de003422d824b02ce016c138875882c7082c21880d7032e1d9c0e981bb0272058c094427b834209a444f8a2f001a29bc05e8177006a230a07ac12304f6059409181a110ee03d4155c9330ffe05a213dc1a110a6227c0b48a2101eb09a407a80e883430fac0d0425d84d2245c091897304a60c7c192898d039e29bc0b68177116a0b2c2a2898704de0972129c123122e05944c840399096286c0d0803911350246218825280f3258c473891103ee01e40918269129a25a4465820b06ee00dc07080cf0a5a290a03cc12304f6062c0dc8091053601e4039409183ee25a40dc81d301220ddc13482e305222534153820b01de259a153c1b9081e062c0f082e901f20f840d7802708e2102c0b0409186ee0a6419b8091129909ee124894684df122422c42498492238412481f704d2044e089856114e20e4c53088f112120ddc18d820b032e055c18f84a1037614bc4824249849209bc13d428f839e122426e428d82ee29ba13dc11304d2))))) (q (q (q (ReplayFast.packedGroup 6 0x7c427881be81cb039410bc269040209ac136822b13d103961368a0f01ca09ac4f48217047e033e1368a171422033c50c421784da039450b8a0f04d208045088a19042e285416684a708fa1994132839f04b5085e13482470401033e50980cf086212f433140e584d20804135826d13d20394139826d01ca283c1348201027622541238269040209b413589e9068a0a7415781ef034a0a1c087c3a308aa116c23d81bb080617142a18257042e2572072c26b04da27a41a180e504aa284450c8a15094e283c50980630862196c32f826505160f7c111810f0c6d096e1d18280821f09ac13689e9034a284450c84a70376111c087825b07ea197c1cf865484b7192c1cf8640821f09ac13689e9034a0d141348201056a0dbc087809f074e195a12ac26d1422286450a84a7141e09ac4f4825b04aa0a2c1b1865f04bb10c4509424f849e196c32383f90c61093e127862d07ea18ba127c3fb07ee19120d2c34504b9022651c8a3d086228ca037c06f01120694127853084ef268c25e899e80ef09b445c889500ee235a0bdc0bf099e05ea13ac225025109ce15a8246847f102402e4123843a145c09142218292133c110420184da274a0c1c23514c2110a057c33b015d05d614b823e81070c340414155849e0552008c29700220a6203ac137027204ec0be807482ab06bc03c40f78562080205dc3b501ee0f0c14d407582aa12b40a74063861e05d414b404b82fa060c0c4806300ea012c05d80ea81bb0cdc06e41df83be00b2112c225013d09c60e082578286002c083422784da089a08ac26b022908c615a823083fb07f412b40c7810a031a137c48908aa088c137426788ee0ef423940878622009c0434261860a04d212fca6104da046a0b7c16f096909761a181be84af06a454e4251919e007446b416584da0592125c5050469077e0f081df01d50926218829d061e18bc0a74181850e0a0c181810e808f011c07a83110505056e14e818080df01bc0ad8070848b222c00e88a0848704f409f88aa847f0f5c1f28348847309b4074419f84da067a11ac26b023508ce15781be820b0a640828296846315cc0088296845f0e740df422d810a062406341e5877607920fbc0e30a2a0bc41e78361073a0eec0fb81be811f0af404785148457139427682b30021087623e854f0231085e0e78a6f00b6116a0afc20302bd08560d88409087d081e103837114f1011e1868046842710c4280842307961702092c135026e049c0928007847e001a0bdc26b02f61492108c30701e9083e2518144841b241447381c111e107de18082bb050500461dd828306020792003c0070021043e003810e8227001c08940fb800e03ea063c007018d05a6003816883e3001c11941ef800e0caa016c00700590096003802483cb001c16b41e3800e0b3a0eac007046107460038278837f001c13a40eb800e099a047c08f01d506f626680be808f011c0d5419f82f605720cbc397015d001e1ed825707c609441078381000d064e2a180d2831f0a74142418d948204620c0c2c7050505ee522811882e712542ab416785660a1208ac0090229048e0c9818f0289006e091801a82cb048c23340e78246039a0b1c1230a1902f609180bc82af048c1064155824610e20a7c12303c502fe09180be828f048c2a240ef824603ba069c12301a505160918a5481d3048c074411d8246290a08dc123072504660918a6a822b048c5344113821e13242b38274821f0cb4198827480d70dac03582b3021e049a085c2b50566057a082c3bb069503ee07d8139048a099a07dc137034604e207ac1af011103ce49380f313d103b60bb816a81930ce40cf409d806e0272061c92113a60ddc4ee40b9922225a41bb895c81271244038407980da07c4038405f84da055a02ec1b106c5014e27083eb029e15dc0b98092809b20ec4ac81691401007600e807911c6007403c891d009a0cec03c801d024609a4029891301ce250412c825f1231014e026833b00f2007409182690026017448c805301a6039c05f894301f6250418f83210376017c137894480bf076c19d8a6b017a03140618a450a3213ac0de848502ba02bc23485e700be14f426f405d803a01e4026833b03ae02e44a08013024609a405f805d018a0c7c19280ed128902e615080a9827e0712052c1e1031a04e203cc01d11c2007448d804d003a048c052893700f224ea052c123009a0cec073801d04d2029448b8393017e15fc4998325029224e414e82a30912104c0aa8876814b0cec00e812304d2096405f81451221024e045826680f30cec134801b042e11941c980e708ce075419283230642135c242857f08660dcc2f8811f01520a7c2d5405383de02e42c9404d803a0064493401d803a0134484401d80f2048c05280790676024c026812301920074073896910a605a4510401d86760134091826901ce2894510801d00a628bc06980bf1462122426180fa8127013403c8093024609a405288ed02262402052c33b04d20e4c05f857f0209024e03c804d0192024c05240c9809a26fa049c33b01250296476804d04d2044c5124093809a048c13489910126075c52a80d90a36032203cc04d003227d2026c04d00f209a447881230149029e19c80a6814b0ddc052404d86ee082c026812304d203d2026c3770246042c0268904821701e41bb812304d2) (ReplayFast.packedGroup 6 0x76c04c40d98b1e010201cc0d9018a08245298038816b070402080870ab202d20a2c1d3013105061dc80aa825b07bc22a4123948a02aa01dc17f007504760eb80648237163c27d80168007000c0914075800601d208cc0030319040e0018102821f000c0c8410b8006087207ec003041d03be001855e8037000c00d40e98006096206bc00301ad0396001816281bb000c0a740d9800603ba062c00301d102f6001811c8167000c08d40ab8006046204cc00301b1024e00180bc80cf000c05940638132024c0338063000602ac49380990126019c0d0887701ba04ec0a88933054a031206ec13701310316074811b076615fc20180dd099502ae04c809300ce018c055407780ee04a2033c93b018a000c49d806701260264092813b02a224cc0728939043a03c614e801081cb0264049806701a70684092814d019b073c537824706de01da055c0030132024c09281511266033449a4093800624c448d8911012624cc03380d30236150c2bf80ab127209c443b8231124e238419d8149019f0a740de40ab800624c408d857f028a163c03380ab10ee08c4493822111c102ae00180671222024c49980e90766034c2a1814304ae06ec1238333053a02aa066c075126d03164938931067205ec03340a383f208d2014c1cf14de091c01480768133000c04c891b122e096447040999222245c0518933013224e448d81ed11c1026648b8911014624cc09f809900ce24c448d824704e60a7449388e101830cec0eb81c4814702644888067122e24c428a81f7063e249c48d80a31272070447080b78676075c25740a38132019c15e82468133244448b8877027a238448d804983ae0122027c1c1009d024e470800300ce24c404989270676046405f8a45063e063c0a440938456019a046c333050e02641378a80810f000c069408383ba012203dc141009101de1998225050d01a6001819302dd019e490801d12610126001804880cb000c09e804880c70784063405794ae144a02ac0030189013e00581e68083000c0a2403f860208ba01ec1d903ae241a01dc003011900861dd81be800b000c0a3815b029d000e01d803f000a08540438002800b09b4135802113d1000e136800304d627a41348201007e03942888a0f05e22254509803b000a00f403b804f02da05dc4ae8a11053612dc16e853f01462a7a01ec26d000609ac4f4826904021444509803d0c3900fe136803f112a09a4100826b13d2000c288826d142601040028a0f062a096c0d3862a808309a4100826d04d627a42b28a0f007a010201fc269040209b413589e900060bc201dc26d04d627a41348201000a284c01d803f09ca13b407282dd019a159201fc26d141e284c134820104d627a4002800314220bc444a803f031626140f4829d050500fe1368a0f0076284c0028a11153e0b74049803e807709b4509826b13d21744279803b007e085c031403f84da09ac4f482690402001431a803d056613940728410807709a4100826d04d627a40028003030a062c4c2812d027600ec2b28a0f04b60bc444a403b84da09ac4f482690402151c17084ed0629009610581b6800b09540ba803f004a15941368005141e0ad40b88273007500160ba803f004a1594002826d007a283c44a804184b618ba01ec26d141e10c4508402581ca0a6c0ba802505c6000c0c04025804a05f409c80e505320a6c2be8175056200f413688d6807b001402a80fd010e0d940ea803d0852187c02b8628807b00fc30e80570c4d00960ba800301ca0bc4272807b05060abc01281af01ea086c0854025800a05f4136802500e226140bf88d6804b05d400180e505e2139403d826d130a00140bf817504da00f401288d6807b000c0028175050e00fc13683a1141e28442ef8431117200f4327403f82ea000c141817504aa0acc187403b80d2093a010c0e5053100161368a12800709b413589e9000605d405b84e4800702dc136826b13d205d42b9817504da283c001800500420b4c508813b016e09b401d88d704d627a40ba829905360a740e8808705ba0f0c50985010862170430e862701e2015c54f402184da284444a825b04ba18ba002c0cf05f5000e1368895141e00ec0418077000a000c0d8852a800b09b40f240038076020c05b80770c3205d4087827f0c2e0d3c14e861d04da22e444a8a0f11ae210441e826b13d20b1c1348005000604ec01080410a0610ac0cc83c90a16170c01f8403071e086414d82dd03c60194033861b075e08dc06083790b3e1674114841508fe0c9a087c26d021d033e05b826d04d627a418081a4816f09b413589e902ea00ec07280cf05a20c2c1868565016e283c44a807703cb096c30a40cf82ea033c15981e4834b0c24149417584d2080201dc26d0076043e13589e904d20804087830103ca0a6201dc26d021e09ac4f48a1304d2080418082c705620ad415981f1112a283c16983a514220bec45c84310c4200ec09d825a807710c414e82490426084401d861c821f09b4134820104d627a4276810f0612033c14d410f84d20804136826b13d213b414a8175019d016e02d82bf044604a2067c25503ca09fc27b829d01ca09b406781a5074622545078a191422096c319810f094e285212dc143028225740928984819f09b450782fb019d07960f2829704ab09b413589e8807b187401e8620847f)) (q (ReplayFast.packedGroup 6 0x45c00689b701d2240200ac03300b9002e00583330056005450989b3002e225428a88fd02a2283a00bc247053a0ccc09e8017141e02340b38a1713d2011447e4017827a03745084015848e0a741998015002e00dc28a803d0076012409f80dd01822402024c0a311fd00f647880a3134900de00b8015048e0ab4184829d066600dc04682c307ba0db4025809308b100ee47a815113d500de01b803b013a092a01dc9a511ea006c4f94037807a27d200bc015048e0a74199827302ce005c09f80dd136e021c27981b51201005e4da8897023a23fa00ac247053a0ccc4dc801713de00dc28a8903002a286a01bc9ef1372091c1568309053a0ccc44d813d019228a404682c306da012c22c81cd1501005e4dc833304e6059c12180491205005619d81d70151002e015800b142a23f40208559002a26ca005c00b005e005c031803706ee00ec4dd89f10416143a01dc0a3008206544d24037805e28bc4df89f503da01bc0408a20802f2424478890500ce082c470400b809e002c0208559007604f403280170106075c4de80a3136e26940348057006e22da01dc883002a227200bc13d00ca00ec0eb88cc8017083443a813d0016005a027ca271206226c02789b8807b26fc518803d113d01be4df8909016e28ba02dc1410801015e0a980f7047d00f609e80c8806f0cc4264402b805600340bf8954805700ac006822b00c600bc4b5894f11d221f410581d700ae025a015c96d001b04ac01580370052016c0064037806e26cc07488fc806f00dc03b8063015602f41bb83b90796055c18f8287050a0b1c14e803d00f203a404888fe807b26d404889b8806f01dc115803700c60ddc01e820b00be143c482403d81b223c201bc9a501d223d2015c02b0456018c05c802f12ba023c1998247055a00dc4af887b129a00f403d4037861200bc031803702a6060c037829112d203544a6408f92ca25a402f894c801b29bc176800d0352057a03cc0e91205016e199824705da0ab40e7840b00b6117203bc9bf01d22422025c3d5025900360e78076800300340004037919600dc0008946806f25340988962805705fc4a940278972228200bc0e3020d000600b800102fd004e19f81730a650006000803702c201e4000c001006e004c4cb8001002e04444d94001806e005c000801313a6004c4ec82df033e23ca007c33b0885000601b8027002e003c000802b1172286403188fd0166082c070819d0132012c259402b811e0a240f981b30146242448188ff1202238416f843106ee00ac3c9409d86760ce44834079802e01e446b4093839a0afa013c017006e002c0138894806f018c00b8093006e028412880798146231a02ec8c9006a22b200bc01712a6005c4a680171196005c01580b900c6016405d805d0456254202ec96300ba239c4b0895f01c210c43824017802e269400b88d1002e27d4020806301e623d41e8809c8037076c00d4017802e26cc00e8079002e08ac4cb4079802e26cc00e8017137200bc44189b5028608e44cb83b3136e03c42804051805e220a00bc051005e016400b822b119d005e46b88df10e6236400580b50082237400b88cf014a236a00bc33300c6082c1bb801680a300bc028805900f2221a052c143055202cc04380c50e7e150c1d9814a80a308ac028802f00f22262028c05100f3002c03c809280a300bc028889a80f300dc0314051805e227c44b807503a6035c031403f910a00744404033806607d2001c9e30006277a01cc46909d602aa013c01d110e028c43a400d801a26cc031817514320036013818b0386103c053801d005e018c061895113ba00340a980a5030e055407c807901d60e440bc80db02d6014410f803f013d0036017840f0276062c00e814f133e003401c89a0829f007410589d913b61574479410d84ee2682053c0270456053a013c027003a272400e80b311e6298419d80c30639009e05389a5014e27d447a80f300c6059410589f313da06e401381d3011a025c08689f0814f029c088c0a311e1029e03181850222029c19d815901a1029e1058903014e019c4838181120906160518908822305fc4a5895b00c62394079820b0222256401381b9011a25540e98957021a025a0bac175037101e60c58079042203d40c2839080370cf400d418794f2081c1b3820481fb0a9412540d580821564105809701aa03f20c2c3d701f1017602e8260807f0da401f4183850a159c2648153046504c609888e683030234013417f82fe00744ae417f92a2257405188e6825b122c09640a786ee082c053409d841602720bdc33b030505d60e980d681c7294c11c402f80c608c40ba802f003a265a017c059005e05d44ee80e312a2051607488f281c723cc10581d701a2025c19b855701c629040da89d4805f01644bc89dd041627644eb802f13aa051403a4175846205d20bbc20b143105d64e98059136505560c38155026905c60eb80d682df04ec14e80dc82c70024049410f9322043c4c64161919e004c465415b8a520152006c15b0026003443c415b9292002c4404131823204c20aac1a302a9016e1d1805a805300a417640cf83b6035a051c33b019e028a0a8c13f009102de0e080b681b303640d64081863e145203fc2a901b9009e052840f0316055403c8161004e01fc04082830a420a120a7c40f031608c40aa8160828f) (ReplayFast.packedGroup 5 0xec4cf803f13420114059833d0afe132c4ca807503a6043401c4023806e028c0014019814600da00bc003003a005a00ac0ef006d000e03189b3000600dc0bb80ee800700d4000803b000600dc00a89a713fa24a406789fe802b000401d8169006e00640e3802701560ee4059857f018e022c09d81890342014c03e802305ba0a741418285058e02540948a6502da011c01e8071054a005408a88c4804f00a40664019800200ec0018001006e006401389a7139627f40ed81a100aa27e44fd8893037607ac03f40278002068450b8019006e0cfc07380fd11110066001800102d200dc4ef8a3313ee0684091833f01ce009a001c0010076000400189c700b201244f14003800205a401b805b00ce00644cc89e103b6056c00140678002068402d816900de0da40e48069039e1162032c36f06ce0a6202dc0010093034c00081250276004414e8169009227044e3810b13890126000804903a600b2024c00102d204ac02d893f01ae012202dc001024a04ec008829d00b628dc06e8a3a80b70004092813b00220a740858a3901ba28f2003c121026e001c09a40539466229c04480668093264c0b48a348077072c04281de806f00dc479801d11f900de01b800b120223ac0008169038e031c48188ff00a6022c21880490276016a01bc8f500d600344758169005e004409282b1006e031c0c4823d02d607f403b831f00ca055c01d890880cb2434032890e80ef09d4143406b8002002c4754065800223dc485801102de049202ec023067e065a02bc975003a25ba004c0c509fe002402b88be8013002427740579176230445b88af044e22e2027c24d048203ea025c33f0205012647f82a510e900de0328a78806b2614024801d12f200d4027898c806b25cc01b8987088225cc06283b3003a25e4129831f050e0a14184804b00aa074c47582270146263c4be807700d6099c43f8113116a00d40b1404b863e0a1414e81bb088e0172024c04b130a015c024897c80af23ac0518984809308ac024404f80ae00d4027887f00ae058c45a405780ae01e2027c04f0052251a03bc23100ed00de01b894680f30a344a34033858e00ca03bc0a312f900d645a803500c500b60e5802c80df040429d810480d30dec1a68298804303fc16282eb07aa00840804067854a1002032c1ff0406049a02ec09b024d015e08b8001009f25cc01bc0631322043c4c280370081012e4c28049803a25e2022c99d003a270a01bc20b006d001609d8004807b229445180e5115100ee1bb8062806f0ddc08d4033853a024200bc00b132d0036005800d002d00ae24f831c802f265c0058144801b0074131400b8016))) (q (q (ReplayFast.packedGroup 4 0x4e0018009006e0cec12f831d03b6007402582a5002601740658924805300dc001833b001a00744f280fd111d007e0d08000802f00040d08003006e067c19d80b314c20c741d580bf070e15fc0a4835505e6110400e8027002e132c00f40178006002401b833b0166298418e80410ab210cc006801d13ca005c0ed81fa804f00ec000401f8f861f145484017801a000c00e8922802b000c00e8023002a00dc0bd897a802b000c00e80231229003600580170069002e08c800b001a000c00e8951001200dc0eb812f0016000c00e813d003e0054017819b00c5005600a8008803f002c00c80030012007401b89d102e2247a00cc009006e075c08c8a3f025e02cc09d817d006e000c19d800903ae00742bf8433023e057405780ad053a0b7406f80610162007c039803110e1005e0b480008013000c00e8997000600dc05180090456005c00589708013005c0048003003a25dc005899a802f002400081691369002600180370052002400b8001007600644d689b11356031419e83b30b8e02fc18f828500660a1a00cc003003200a200bc0090052005c0018037014625c2004c017006a00a41f98001034200ec09280110276053414e82af005a031c0138133047a013c0b580ed03560f84466800900a100a600b8003003a00dc02b80010342) (ReplayFast.packedGroup 3 0x25fa002c00f000a00dc00980030016260c0008009002a089c0698a0a802b0014005800f1306009c5064013801e000c00e89d1000b003c001801d000a273400a8001001200dc00d803b139d001600180150002003c0048037007602cc5308005140e0cf40ed80390056004a002c015002e000c0048001007601042ac800f006e001400d81bb004a24ba00bc0030002003c00480370076281419e81db01a224b200ac00b00690016094812702da0012009c009028e00da007c00f002a008c00c400f8046000400b801f007600340048003003a00dc014800f048a012c446400f806e000c006801d04be004c491800f13cd)) (q (ReplayFast.packedGroup 2 0x42409c80010342003403783e5024a090400a806d01ea05340328369002604a4021809e8027003c09c81d30025005600080050342009c006806f07ca0082009c1bb00aa0022007c22d000100160048037000a003c001800d001625fc0008117002601340ed8a03067a03444954013801e0014006800b004e) (q (ReplayFast.packedGroup 1 0x4940a6801106de009c0078109027208ec0b58007002601da004c00d0006000406980270012018c5168a2300be28c2009c31f017d00360028027001e) (ReplayFast.packedGroup 0 0xb006a00240018037067a003400080050342))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17642 : (runProg 6 (evenMask 217) (s17642,get4 s17642 0) p17642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h57 h69 h73 h74 h85 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have good : Claims4 f s17642 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z6320 u37 37) u77 77) u101 101),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1452 96),Z7785,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R (R Z2651 u50 50) u51 51),Z3875⟩,⟨⟨Z386,(R Z6829 u89 89),Z386,Z386⟩,(R (R Z1760 u66 66) u97 97),Z3074,Z4926⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R (R Z7372 u37 37) u75 75) u101 101) u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u112 Z2058 112),Z3352,Z5293⟩,⟨⟨(R Z1169 u21 21),Z7602,(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R (R (R Z2345 u77 77) u101 101) u125 125),Z3651,Z5806⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z6524 u89 89),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1556 96),(R (R (R Z7807 u37 37) u101 101) u125 125),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z2756 u50 50) u53 53),Z4175⟩,⟨⟨Z518,(R Z6863 u105 105),Z518,Z518⟩,Z1821,(R (R Z3130 u53 53) u57 57),Z5069⟩,⟨⟨Z920,(R (R (R Z7445 u37 37) u77 77) u101 101),Z920,Z920⟩,Z2138,Z3432,Z5459⟩,⟨⟨(R u96 Z1229 96),(R Z7695 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2387 112),Z3756,Z5855⟩⟩,⟨⟨⟨Z270,(R (R (R Z6603 u37 37) u101 101) u105 105),Z270,Z270⟩,(R u96 Z1604 96),Z2946,Z4563⟩,⟨⟨Z622,(R (R Z7014 u37 37) u101 101),Z622,Z622⟩,Z1866,Z3233,Z5152⟩,⟨⟨Z999,(R (R Z7478 u77 77) u125 125),Z999,Z999⟩,Z2214,Z3495,Z5671⟩,⟨⟨Z1316,(R (R Z7712 u89 89) u105 105),Z1316,Z1316⟩,(R u112 Z2435 112),Z3795,(R Z5986 u89 89)⟩⟩,⟨⟨⟨Z320,Z6664,Z320,Z320⟩,(R u96 Z1655 96),Z3005,Z4717⟩,⟨⟨Z735,(R (R (R (R Z7299 u37 37) u75 75) u77 77) u101 101),Z735,Z735⟩,Z2010,(R u112 (R u96 Z3310 96) 112),Z5247⟩,⟨⟨Z1041,(R (R (R Z7541 u37 37) u101 101) u118 118),Z1041,Z1041⟩,(R u112 Z2269 112),Z3566,Z5738⟩,⟨⟨Z1404,(R Z7751 u105 105),Z1404,Z1404⟩,(R u112 Z2479 112),Z3852,(R Z6126 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6358 u89 89),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1466,Z7794,Z1466,Z1466⟩,Z2673,Z3880⟩,⟨⟨Z405,(R Z6841 u105 105),Z405,Z405⟩,Z1765,Z3080,Z5028⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R (R Z7376 u37 37) u75 75) u101 101) u125 125),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2067 112),Z3375,Z5305⟩,⟨⟨(R u85 Z1185 85),(R (R (R Z7607 u37 37) u101 101) u118 118),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R u48 Z2351 48),Z3672,Z5812⟩⟩,⟨⟨⟨Z187,(R Z6552 u118 118),Z187,Z187⟩,⟨(R u96 Z1561 96),(R (R (R Z7813 u37 37) u101 101) u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2796,Z4251⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z6868 u105 105) u125 125),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z1834,Z3175,Z5077⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z7454 u77 77) u105 105),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R Z2162 u10 10),Z3437,Z5505⟩,⟨⟨(R u96 Z1238 96),(R Z7699 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2402 48),Z3761,Z5864⟩⟩,⟨⟨⟨Z293,(R (R (R Z6612 u37 37) u101 101) u118 118),Z293,Z293⟩,(R u32 Z1628 32),Z2965,Z4581⟩,⟨⟨Z632,(R (R Z7075 u77 77) u105 105),Z632,Z632⟩,Z1936,(R (R Z3258 u119 119) u125 125),Z5183⟩,⟨⟨Z1015,(R Z7512 u89 89),Z1015,Z1015⟩,(R (R Z2237 u75 75) u105 105),Z3510,Z5694⟩,⟨⟨Z1348,(R (R Z7733 u37 37) u101 101),Z1348,Z1348⟩,(R u48 Z2462 48),Z3813,(R (R Z6000 u37 37) u101 101)⟩⟩,⟨⟨⟨Z334,(R (R Z6686 u118 118) u125 125),Z334,Z334⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z3025 u51 51) u57 57),Z4757⟩,⟨⟨Z739,(R (R Z7315 u75 75) u118 118),Z739,Z739⟩,(R (R Z2026 u101 101) u119 119),Z3322,Z5259⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),(R (R (R Z7545 u37 37) u101 101) u125 125),(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,(R u112 Z2279 112),Z3615,Z5744⟩,⟨⟨(R u32 Z1419 32),(R (R (R Z7769 u37 37) u101 101) u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2483 112),Z3859,Z6148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6392,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1522 32),(R (R (R (R Z7798 u37 37) u101 101) u105 105) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R Z2677 u114 114) u115 115),Z3886⟩,⟨⟨(R u74 (R u73 Z491 73) 74),(R Z6847 u125 125),(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,Z1796,Z3099,Z5060⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z7403 u37 37) u77 77) u101 101),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u112 Z2074 112),Z3393,Z5362⟩,⟨⟨(R u32 Z1203 32),(R (R (R Z7611 u37 37) u101 101) u125 125),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2362 48),Z3704,Z5816⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z6580,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1577 32),(R (R (R Z7817 u37 37) u101 101) u125 125),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2841,Z4303⟩,⟨⟨Z565,(R (R (R Z6938 u37 37) u77 77) u101 101),Z565,Z565⟩,Z1846,Z3184,Z5133⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R (R (R Z7461 u37 37) u77 77) u101 101) u105 105),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R u74 Z2180 74),Z3452,Z5597⟩,⟨⟨(R u96 Z1245 96),(R Z7703 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2407 48),Z3765,Z5870⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z6624 u37 37) u101 101),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u96 Z1646 96),Z2988,Z4617⟩,⟨⟨Z671,(R (R Z7137 u37 37) u101 101),Z671,Z671⟩,Z1963,Z3264,Z5189⟩,⟨⟨Z1019,(R (R Z7523 u37 37) u101 101),Z1019,Z1019⟩,(R u48 Z2248 48),Z3528,Z5704⟩,⟨⟨(R Z1355 u89 89),(R Z7740 u125 125),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u48 Z2471 48),Z3825,Z6020⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z6738,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1723,(R (R Z3046 u115 115) u121 121),Z4848⟩,⟨⟨Z743,(R (R (R (R Z7345 u37 37) u75 75) u89 89) u101 101),Z743,Z743⟩,(R u48 Z2032 48),Z3327,Z5263⟩,⟨⟨(R Z1116 u21 21),(R Z7579 u89 89),(R Z1116 u21 21),(R Z1116 u21 21)⟩,(R u112 Z2287 112),Z3619,Z5752⟩,⟨⟨(R u32 Z1430 32),(R (R Z7773 u37 37) u101 101),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z3863,(R (R (R Z6262 u37 37) u75 75) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z158,Z6440,Z158,Z158⟩,⟨(R u32 Z1533 32),(R (R (R (R Z7802 u37 37) u101 101) u105 105) u125 125),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2749,Z4027⟩,⟨⟨(R u74 Z498 74),(R (R (R Z6858 u37 37) u101 101) u118 118),(R u74 Z498 74),(R u74 Z498 74)⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3108,Z5064⟩,⟨⟨Z894,(R (R Z7422 u77 77) u125 125),Z894,Z894⟩,(R (R Z2107 u9 9) u57 57),Z3424,Z5389⟩,⟨⟨(R u32 Z1216 32),(R (R Z7690 u89 89) u105 105),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2376 112),Z3715,Z5848⟩⟩,⟨⟨⟨Z247,Z6592,Z247,Z247⟩,⟨(R u32 Z1582 32),(R (R Z7825 u105 105) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2887 u118 118) u119 119),Z4511⟩,⟨⟨(R Z591 u10 10),(R (R (R Z7009 u37 37) u101 101) u105 105),(R Z591 u10 10),(R Z591 u10 10)⟩,Z1854,(R (R Z3208 u118 118) u125 125),Z5144⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z7465 u37 37) u77 77) u101 101),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z2203,Z3460,Z5652⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R (R (R (R Z7708 u37 37) u89 89) u101 101) u119 119),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,(R u112 Z2429 112),Z3773,(R Z5934 u118 118)⟩⟩,⟨⟨⟨Z309,(R (R Z6636 u105 105) u118 118),Z309,Z309⟩,(R u96 Z1651 96),(R (R Z2996 u114 114) u121 121),Z4693⟩,⟨⟨(R Z697 u10 10),(R (R Z7146 u37 37) u101 101),(R Z697 u10 10),(R Z697 u10 10)⟩,(R (R Z1974 u101 101) u118 118),(R u48 (R u32 Z3284 32) 48),Z5211⟩,⟨⟨Z1037,Z7537,Z1037,Z1037⟩,(R u48 Z2255 48),Z3559,Z5720⟩,⟨⟨Z1375,(R (R (R Z7744 u37 37) u101 101) u119 119),Z1375,Z1375⟩,(R u112 Z2475 112),Z3831,Z6080⟩⟩,⟨⟨⟨Z377,(R Z6795 u89 89),Z377,Z377⟩,(R Z1735 u50 50),(R (R Z3051 u115 115) u121 121),Z4903⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R (R Z7366 u75 75) u119 119),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,(R u48 Z2044 48),Z3335,Z5267⟩,⟨⟨(R u85 Z1129 85),(R (R Z7589 u37 37) u101 101),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R Z2317 u37 37),Z3641,Z5784⟩,⟨⟨(R u96 Z1444 96),(R (R Z7777 u105 105) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2647,Z3869,(R Z6288 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6328 u77 77),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z1456 96),(R Z7786 u125 125),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R (R Z2652 u50 50) u51 51),Z3877⟩,⟨⟨Z401,(R (R (R Z6831 u37 37) u89 89) u101 101),Z401,Z401⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3075,Z4932⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R (R Z7373 u37 37) u75 75) u101 101) u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u112 Z2061 112),Z3353,Z5298⟩,⟨⟨(R u85 Z1175 85),(R Z7604 u125 125),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R (R (R (R Z2346 u77 77) u101 101) u105 105) u125 125),Z3654,Z5807⟩⟩,⟨⟨⟨Z184,Z6536,Z184,Z184⟩,⟨(R u96 Z1558 96),(R (R (R Z7810 u37 37) u101 101) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2757 u50 50) u53 53),Z4211⟩,⟨⟨Z519,(R (R Z6864 u105 105) u118 118),Z519,Z519⟩,Z1822,(R (R Z3131 u53 53) u57 57),Z5070⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z7447 u77 77),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z2141,Z3433,Z5480⟩,⟨⟨(R u96 Z1232 96),(R (R Z7696 u89 89) u125 125),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2388 112),Z3758,Z5856⟩⟩,⟨⟨⟨Z287,(R (R (R Z6604 u37 37) u101 101) u105 105),Z287,Z287⟩,(R u96 Z1605 96),Z2958,Z4573⟩,⟨⟨Z626,(R (R (R Z7015 u37 37) u101 101) u125 125),Z626,Z626⟩,Z1869,Z3234,Z5160⟩,⟨⟨Z1005,(R (R Z7487 u77 77) u125 125),Z1005,Z1005⟩,Z2223,Z3496,Z5679⟩,⟨⟨(R Z1330 u10 10),(R (R (R Z7713 u89 89) u105 105) u118 118),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u112 Z2436 112),Z3799,Z5989⟩⟩,⟨⟨⟨(R Z321 u3 3),(R Z6670 u125 125),(R Z321 u3 3),(R Z321 u3 3)⟩,(R u96 Z1656 96),Z3009,Z4719⟩,⟨⟨Z736,(R (R (R Z7306 u75 75) u77 77) u125 125),Z736,Z736⟩,Z2021,Z3317,Z5253⟩,⟨⟨(R u85 Z1070 85),(R (R (R Z7542 u37 37) u101 101) u119 119),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u112 Z2273 112),Z3595,Z5741⟩,⟨⟨(R (R Z1407 u75 75) u89 89),(R Z7752 u105 105),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R u112 Z2480 112),Z3854,Z6132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6372 u37 37) u101 101),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1485,(R Z7795 u125 125),Z1485,Z1485⟩,Z2674,Z3881⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z6842,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,(R Z1786 u51 51),Z3081,Z5053⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7377 u75 75) u105 105),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2070 112),Z3385,Z5306⟩,⟨⟨(R u85 Z1186 85),(R (R (R Z7608 u37 37) u101 101) u119 119),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u48 Z2352 48),Z3697,Z5813⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6560,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1573 32),(R (R (R (R Z7814 u37 37) u101 101) u119 119) u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2797,Z4259⟩,⟨⟨(R Z535 u9 9),(R Z6870 u119 119),(R Z535 u9 9),(R Z535 u9 9)⟩,Z1843,Z3176,Z5083⟩,⟨⟨Z936,(R Z7455 u77 77),Z936,Z936⟩,Z2176,Z3439,Z5508⟩,⟨⟨(R u96 Z1241 96),(R (R Z7700 u89 89) u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2403 48),Z3762,Z5865⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R Z6614 u37 37) u101 101) u119 119),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u32 Z1642 32),(R (R Z2971 u50 50) u57 57),Z4583⟩,⟨⟨Z634,(R (R Z7087 u37 37) u101 101),Z634,Z634⟩,Z1943,(R (R Z3259 u119 119) u125 125),Z5184⟩,⟨⟨Z1016,(R Z7513 u89 89),Z1016,Z1016⟩,(R (R Z2238 u75 75) u105 105),Z3512,Z5697⟩,⟨⟨(R u74 Z1350 74),(R Z7734 u105 105),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u48 Z2465 48),Z3820,(R Z6004 u105 105)⟩⟩,⟨⟨⟨Z336,(R Z6692 u119 119),Z336,Z336⟩,(R u49 (R u1 Z1675 1) 49),Z3031,Z4763⟩,⟨⟨Z740,(R (R (R Z7324 u37 37) u75 75) u101 101),Z740,Z740⟩,(R (R Z2027 u101 101) u119 119),Z3323,Z5260⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z7552 u118 118),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u112 Z2280 112),Z3616,Z5745⟩,⟨⟨(R u32 Z1420 32),(R (R Z7770 u37 37) u101 101),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2484 112),Z3860,(R Z6156 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6406 u89 89),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1523 32),(R (R (R (R Z7799 u37 37) u101 101) u105 105) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R Z2678 u114 114) u115 115),Z3981⟩,⟨⟨(R u74 (R u73 Z492 73) 74),(R Z6849 u105 105),(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,(R (R Z1812 u97 97) u115 115),Z3101,Z5061⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7410 u77 77) u125 125),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u112 Z2076 112),Z3394,Z5368⟩,⟨⟨(R u32 Z1210 32),(R (R Z7617 u105 105) u125 125),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2363 48),Z3706,Z5828⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6582 u118 118),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1578 32),(R Z7821 u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2864,Z4307⟩,⟨⟨Z573,(R (R Z6939 u77 77) u105 105),Z573,Z573⟩,Z1847,(R (R Z3205 u118 118) u125 125),Z5137⟩,⟨⟨Z967,(R (R (R Z7462 u37 37) u77 77) u101 101),Z967,Z967⟩,(R u74 Z2182 74),Z3454,Z5603⟩,⟨⟨(R u96 Z1247 96),(R (R (R (R Z7705 u37 37) u89 89) u101 101) u105 105),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2408 48),Z3767,Z5871⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R (R Z6626 u37 37) u101 101) u125 125),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1647 96),Z2991,Z4619⟩,⟨⟨(R Z692 u10 10),(R Z7138 u105 105),(R Z692 u10 10),(R Z692 u10 10)⟩,Z1968,(R u48 (R u32 Z3274 32) 48),Z5192⟩,⟨⟨Z1023,(R (R Z7531 u37 37) u101 101),Z1023,Z1023⟩,(R u48 Z2249 48),Z3536,Z5706⟩,⟨⟨Z1360,(R (R (R Z7741 u37 37) u101 101) u105 105),Z1360,Z1360⟩,(R u112 Z2472 112),Z3828,(R Z6026 u125 125)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z6740 u37 37) u101 101),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1727,(R (R Z3047 u115 115) u121 121),Z4854⟩,⟨⟨Z748,(R (R (R Z7354 u37 37) u75 75) u101 101),Z748,Z748⟩,(R u48 Z2035 48),Z3328,Z5264⟩,⟨⟨(R u85 Z1122 85),(R (R (R Z7580 u37 37) u89 89) u101 101),(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2307,Z3620,Z5760⟩,⟨⟨(R u32 Z1431 32),(R (R Z7774 u37 37) u101 101),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2628,Z3864,(R (R (R Z6264 u37 37) u75 75) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R (R Z6504 u37 37) u89 89) u101 101),Z159,Z159⟩,⟨(R u32 Z1534 32),(R (R (R Z7804 u37 37) u101 101) u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2750,Z4031⟩,⟨⟨(R u74 Z501 74),(R (R (R Z6859 u37 37) u101 101) u119 119),(R u74 Z501 74),(R u74 Z501 74)⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3109,Z5066⟩,⟨⟨(R Z906 u50 50),(R (R (R (R Z7436 u37 37) u77 77) u89 89) u101 101),(R Z906 u50 50),(R Z906 u50 50)⟩,(R (R Z2108 u9 9) u57 57),Z3427,Z5414⟩,⟨⟨(R u32 Z1218 32),(R Z7691 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2377 112),Z3716,Z5849⟩⟩,⟨⟨⟨Z261,Z6594,Z261,Z261⟩,⟨(R u96 Z1599 96),(R (R Z7827 u105 105) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2888 u118 118) u119 119),Z4535⟩,⟨⟨(R u74 Z605 74),(R (R Z7010 u37 37) u101 101),(R u74 Z605 74),(R u74 Z605 74)⟩,Z1856,Z3211,Z5145⟩,⟨⟨Z989,(R (R (R Z7466 u37 37) u77 77) u101 101),Z989,Z989⟩,Z2204,Z3465,Z5658⟩,⟨⟨Z1307,(R (R (R Z7709 u37 37) u89 89) u101 101),Z1307,Z1307⟩,(R u112 Z2432 112),Z3774,Z5942⟩⟩,⟨⟨⟨Z310,(R Z6644 u105 105),Z310,Z310⟩,(R u96 Z1652 96),(R (R Z2997 u114 114) u121 121),Z4711⟩,⟨⟨(R u74 Z714 74),(R (R (R Z7147 u37 37) u101 101) u118 118),(R u74 Z714 74),(R u74 Z714 74)⟩,(R Z1976 u118 118),(R u112 (R u96 Z3300 96) 112),Z5217⟩,⟨⟨Z1038,(R Z7538 u125 125),Z1038,Z1038⟩,(R u48 Z2259 48),Z3560,Z5724⟩,⟨⟨Z1376,(R (R Z7746 u37 37) u101 101),Z1376,Z1376⟩,(R u112 Z2476 112),Z3832,(R Z6084 u118 118)⟩⟩,⟨⟨⟨Z378,(R (R Z6798 u37 37) u101 101),Z378,Z378⟩,(R Z1736 u50 50),Z3052,Z4904⟩,⟨⟨(R Z774 u77 77),(R Z7367 u75 75),(R Z774 u77 77),(R Z774 u77 77)⟩,(R u48 Z2047 48),Z3337,Z5272⟩,⟨⟨(R Z1147 u118 118),(R Z7596 u125 125),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R (R (R Z2342 u101 101) u105 105) u125 125),Z3642,Z5785⟩,⟨⟨(R u96 Z1446 96),(R (R Z7778 u105 105) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2648,Z3870,(R (R Z6290 u75 75) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z6332 u77 77) u118 118),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1457 96),(R Z7789 u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2671,Z3878⟩,⟨⟨Z403,(R (R Z6832 u89 89) u105 105),Z403,Z403⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),Z3077,Z5001⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7374 u37 37) u75 75) u101 101),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2064 112),Z3357,Z5303⟩,⟨⟨(R u85 Z1177 85),(R (R (R Z7605 u37 37) u101 101) u105 105),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R (R (R (R Z2347 u77 77) u101 101) u105 105) u125 125),Z3656,Z5810⟩⟩,⟨⟨⟨Z185,(R (R Z6540 u37 37) u101 101),Z185,Z185⟩,⟨(R u96 Z1559 96),(R (R (R (R Z7811 u37 37) u101 101) u118 118) u125 125),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R Z2759 u50 50) u53 53),Z4235⟩,⟨⟨Z522,(R Z6866 u105 105),Z522,Z522⟩,Z1828,Z3158,Z5071⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z7450 u77 77),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z2144,Z3434,Z5499⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z7697 u37 37) u89 89) u101 101),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2389 112),Z3759,Z5862⟩⟩,⟨⟨⟨Z288,(R (R Z6606 u37 37) u101 101),Z288,Z288⟩,(R u96 Z1606 96),Z2959,Z4575⟩,⟨⟨Z627,(R Z7016 u105 105),Z627,Z627⟩,Z1870,Z3235,Z5164⟩,⟨⟨Z1010,(R (R Z7488 u77 77) u125 125),Z1010,Z1010⟩,Z2232,Z3500,Z5686⟩,⟨⟨(R Z1333 u10 10),(R (R Z7715 u89 89) u105 105),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2457 48),Z3800,Z5991⟩⟩,⟨⟨⟨(R Z322 u3 3),(R Z6672 u125 125),(R Z322 u3 3),(R Z322 u3 3)⟩,(R u96 Z1657 96),(R (R Z3020 u51 51) u57 57),Z4723⟩,⟨⟨Z737,(R Z7311 u75 75),Z737,Z737⟩,(R (R Z2024 u101 101) u119 119),Z3318,Z5257⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),(R (R Z7543 u37 37) u101 101),(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,(R u112 Z2274 112),Z3613,Z5742⟩,⟨⟨(R (R Z1409 u75 75) u89 89),Z7757,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u112 Z2481 112),Z3855,(R (R Z6140 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6380,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1490 u21 21),(R Z7796 u125 125),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R (R Z2675 u114 114) u115 115),Z3882⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z6845,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,(R (R Z1789 u3 3) u51 51),Z3092,Z5056⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7378 u75 75) u105 105) u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2071 112),Z3388,Z5309⟩,⟨⟨Z1191,(R (R Z7609 u37 37) u101 101),Z1191,Z1191⟩,(R u48 Z2360 48),Z3701,Z5814⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6566 u125 125),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1575 32),(R (R Z7815 u37 37) u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R (R Z2810 u51 51) u53 53),Z4275⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6894 u105 105),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1844,Z3181,Z5097⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z7456 u77 77) u118 118),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R u74 Z2177 74),Z3445,Z5583⟩,⟨⟨(R u96 Z1242 96),(R (R Z7701 u89 89) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2404 48),Z3763,Z5868⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z6616 u37 37) u101 101) u119 119),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u96 Z1643 96),Z2984,Z4605⟩,⟨⟨Z638,(R (R (R Z7120 u37 37) u89 89) u101 101),Z638,Z638⟩,(R Z1948 u37 37),(R Z3260 u125 125),Z5185⟩,⟨⟨Z1017,(R (R (R Z7514 u37 37) u89 89) u101 101),Z1017,Z1017⟩,(R Z2240 u75 75),Z3514,Z5700⟩,⟨⟨(R u74 Z1352 74),(R Z7737 u119 119),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u48 Z2466 48),Z3821,Z6008⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z6698 u119 119) u125 125),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u49 (R u1 Z1679 1) 49),Z3032,Z4773⟩,⟨⟨Z741,(R (R Z7331 u75 75) u125 125),Z741,Z741⟩,(R Z2028 u119 119),Z3325,Z5261⟩,⟨⟨Z1095,(R (R Z7560 u118 118) u125 125),Z1095,Z1095⟩,(R u112 Z2285 112),Z3617,Z5746⟩,⟨⟨(R u32 Z1425 32),(R (R (R Z7771 u37 37) u101 101) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2485 112),Z3861,Z6160⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z6420 u37 37) u101 101),Z141,Z141⟩,⟨(R u32 Z1531 32),(R (R (R Z7800 u37 37) u101 101) u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R Z2680 u114 114),Z3987⟩,⟨⟨(R u74 (R u73 Z495 73) 74),(R (R (R Z6856 u37 37) u101 101) u105 105),(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,(R (R Z1813 u67 67) u97 97),Z3103,Z5062⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7413 u77 77),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2084,Z3395,Z5386⟩,⟨⟨(R u32 Z1212 32),(R Z7688 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2364 48),Z3708,Z5834⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6584 u118 118),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1579 32),(R (R Z7822 u105 105) u125 125),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2865,Z4407⟩,⟨⟨(R Z588 u10 10),(R (R Z6963 u37 37) u101 101),(R Z588 u10 10),(R Z588 u10 10)⟩,Z1848,(R (R Z3206 u118 118) u125 125),Z5138⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R (R Z7463 u37 37) u77 77) u101 101) u118 118),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R Z2183 u105 105),Z3455,Z5624⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R (R (R Z7706 u37 37) u89 89) u101 101),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,(R u48 Z2410 48),Z3769,Z5872⟩⟩,⟨⟨⟨Z300,(R (R (R Z6628 u37 37) u101 101) u125 125),Z300,Z300⟩,(R u96 Z1648 96),(R (R Z2993 u114 114) u121 121),Z4659⟩,⟨⟨(R Z694 u10 10),Z7142,(R Z694 u10 10),(R Z694 u10 10)⟩,(R (R Z1971 u101 101) u118 118),(R u48 (R u32 Z3280 32) 48),Z5197⟩,⟨⟨Z1025,(R Z7534 u118 118),Z1025,Z1025⟩,(R u48 Z2253 48),Z3553,Z5707⟩,⟨⟨Z1370,(R (R Z7742 u37 37) u101 101),Z1370,Z1370⟩,(R u112 Z2473 112),Z3829,(R Z6058 u89 89)⟩⟩,⟨⟨⟨Z353,(R (R (R Z6771 u37 37) u75 75) u101 101),Z353,Z353⟩,(R Z1733 u50 50),(R Z3048 u121 121),Z4875⟩,⟨⟨Z749,(R (R (R Z7362 u37 37) u75 75) u101 101),Z749,Z749⟩,(R u48 Z2038 48),Z3331,Z5265⟩,⟨⟨(R u85 Z1126 85),(R (R Z7581 u89 89) u105 105),(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2308,Z3632,Z5779⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z7775 u37 37) u101 101) u125 125),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2645,Z3866,(R Z6272 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R Z6506 u89 89) u105 105),Z160,Z160⟩,⟨(R u32 Z1535 32),(R (R Z7805 u37 37) u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2754,Z4035⟩,⟨⟨(R u74 Z504 74),(R (R Z6860 u37 37) u101 101),(R u74 Z504 74),(R u74 Z504 74)⟩,Z1818,Z3115,Z5067⟩,⟨⟨(R Z907 u50 50),(R (R (R Z7443 u77 77) u89 89) u125 125),(R Z907 u50 50),(R Z907 u50 50)⟩,(R (R Z2109 u9 9) u57 57),Z3428,Z5417⟩,⟨⟨(R u32 Z1219 32),(R (R Z7692 u89 89) u118 118),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2385 112),Z3737,Z5852⟩⟩,⟨⟨⟨Z262,(R (R (R Z6601 u37 37) u101 101) u105 105),Z262,Z262⟩,⟨(R u96 Z1600 96),(R (R Z7828 u105 105) u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R Z2890 u118 118) u119 119),Z4537⟩,⟨⟨(R Z616 u75 75),(R (R (R Z7012 u37 37) u101 101) u119 119),(R Z616 u75 75),(R Z616 u75 75)⟩,Z1860,Z3222,Z5146⟩,⟨⟨Z992,(R (R (R (R Z7467 u37 37) u77 77) u101 101) u125 125),Z992,Z992⟩,Z2205,Z3488,Z5661⟩,⟨⟨Z1309,(R (R (R Z7710 u37 37) u89 89) u101 101),Z1309,Z1309⟩,(R u112 Z2433 112),Z3793,(R Z5951 u125 125)⟩⟩,⟨⟨⟨Z314,(R Z6648 u105 105),Z314,Z314⟩,(R u96 Z1653 96),(R Z2998 u114 114),Z4713⟩,⟨⟨(R Z721 u77 77),(R (R Z7149 u37 37) u101 101),(R Z721 u77 77),(R Z721 u77 77)⟩,Z1977,(R u112 (R u96 Z3306 96) 112),Z5236⟩,⟨⟨Z1039,(R (R (R Z7539 u37 37) u101 101) u105 105),Z1039,Z1039⟩,(R u48 Z2260 48),Z3561,Z5727⟩,⟨⟨Z1380,(R (R (R Z7747 u37 37) u101 101) u125 125),Z1380,Z1380⟩,(R u112 Z2477 112),Z3847,Z6092⟩⟩,⟨⟨⟨Z379,(R Z6801 u118 118),Z379,Z379⟩,(R Z1737 u50 50),Z3054,Z4910⟩,⟨⟨(R Z775 u75 75),(R (R (R (R Z7370 u37 37) u75 75) u101 101) u105 105),(R Z775 u75 75),(R Z775 u75 75)⟩,(R u48 Z2048 48),Z3339,Z5280⟩,⟨⟨Z1148,(R (R Z7597 u37 37) u101 101),Z1148,Z1148⟩,(R (R (R Z2343 u77 77) u101 101) u105 105),Z3644,Z5788⟩,⟨⟨(R u96 Z1450 96),(R Z7780 u105 105),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R Z2649 u50 50) u51 51),Z3872,(R (R Z6306 u77 77) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),(R Z6340 u77 77),(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u96 Z1458 96),(R Z7792 u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2672,Z3879⟩,⟨⟨Z404,(R (R Z6840 u37 37) u101 101),Z404,Z404⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3078,Z5007⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z7375 u37 37) u75 75) u101 101),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2065 112),Z3373,Z5304⟩,⟨⟨Z1180,(R (R Z7606 u37 37) u101 101),Z1180,Z1180⟩,(R u48 Z2349 48),Z3658,Z5811⟩⟩,⟨⟨⟨Z186,Z6548,Z186,Z186⟩,⟨(R u96 Z1560 96),(R (R (R Z7812 u37 37) u101 101) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2795,Z4239⟩,⟨⟨Z531,(R Z6867 u105 105),Z531,Z531⟩,Z1830,Z3163,Z5072⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z7453 u37 37) u77 77) u101 101),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z2157,Z3436,Z5501⟩,⟨⟨(R u96 Z1236 96),(R (R Z7698 u89 89) u105 105),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2390 112),Z3760,Z5863⟩⟩,⟨⟨⟨Z289,(R (R Z6608 u37 37) u101 101),Z289,Z289⟩,(R u32 Z1627 32),Z2962,Z4579⟩,⟨⟨Z628,(R (R (R Z7060 u37 37) u75 75) u101 101),Z628,Z628⟩,Z1924,Z3236,Z5173⟩,⟨⟨Z1014,(R (R Z7493 u37 37) u101 101),Z1014,Z1014⟩,(R Z2236 u105 105),Z3506,Z5692⟩,⟨⟨(R u74 Z1347 74),(R (R Z7716 u89 89) u105 105),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u48 Z2461 48),Z3810,Z5992⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z6680 u118 118),(R Z323 u3 3),(R Z323 u3 3)⟩,(R u96 Z1658 96),(R (R Z3023 u51 51) u57 57),Z4751⟩,⟨⟨Z738,(R (R (R Z7312 u37 37) u75 75) u101 101),Z738,Z738⟩,(R Z2025 u101 101),Z3320,Z5258⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),(R (R Z7544 u37 37) u101 101),(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,(R u112 Z2275 112),Z3614,Z5743⟩,⟨⟨(R Z1411 u75 75),(R Z7758 u125 125),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u112 Z2482 112),Z3858,(R Z6144 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6384 u118 118),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1515 u77 77) u89 89) u125 125),(R (R (R Z7797 u37 37) u101 101) u105 105),(R (R (R Z1515 u77 77) u89 89) u125 125),(R (R (R Z1515 u77 77) u89 89) u125 125)⟩,(R (R Z2676 u114 114) u115 115),Z3885⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z6846,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,(R (R Z1791 u3 3) u51 51),Z3093,Z5058⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z7379 u75 75) u105 105) u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2073 112),Z3392,Z5312⟩,⟨⟨(R Z1199 u119 119),(R (R Z7610 u37 37) u101 101),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u48 Z2361 48),Z3703,Z5815⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z6572 u37 37) u101 101),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1576 32),(R (R (R Z7816 u37 37) u101 101) u125 125),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2840,Z4299⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R (R Z6924 u37 37) u75 75) u101 101),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1845,Z3182,Z5122⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R Z7459 u77 77),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,Z2179,Z3446,Z5586⟩,⟨⟨(R u96 Z1244 96),(R Z7702 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2405 48),Z3764,Z5869⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z6620 u37 37) u101 101),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u96 Z1645 96),Z2985,Z4607⟩,⟨⟨(R Z644 u9 9),(R (R Z7129 u37 37) u101 101),(R Z644 u9 9),(R Z644 u9 9)⟩,Z1950,(R (R Z3261 u119 119) u125 125),Z5186⟩,⟨⟨Z1018,(R (R Z7517 u89 89) u118 118),Z1018,Z1018⟩,(R u48 Z2243 48),Z3515,Z5702⟩,⟨⟨(R u74 Z1353 74),Z7739,(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u48 Z2467 48),Z3823,(R Z6012 u118 118)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6710 u125 125),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1712,Z3035,Z4779⟩,⟨⟨Z742,(R (R Z7344 u75 75) u89 89),Z742,Z742⟩,(R (R Z2029 u101 101) u119 119),Z3326,Z5262⟩,⟨⟨Z1114,(R Z7578 u89 89),Z1114,Z1114⟩,(R u112 Z2286 112),Z3618,Z5749⟩,⟨⟨(R u32 Z1426 32),(R (R (R Z7772 u37 37) u101 101) u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2487 112),Z3862,(R (R Z6250 u75 75) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z152,Z6428,Z152,Z152⟩,⟨(R u32 Z1532 32),(R (R (R Z7801 u37 37) u101 101) u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2748,Z4023⟩,⟨⟨(R u74 Z497 74),(R (R Z6857 u37 37) u101 101),(R u74 Z497 74),(R u74 Z497 74)⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3104,Z5063⟩,⟨⟨Z883,(R (R (R Z7415 u37 37) u77 77) u101 101),Z883,Z883⟩,(R Z2105 u9 9),Z3397,Z5388⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7689 u37 37) u89 89) u101 101),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2375 112),Z3710,Z5837⟩⟩,⟨⟨⟨(R u1 Z205 1),Z6590,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1580 32),(R (R Z7824 u105 105) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2866,Z4455⟩,⟨⟨Z590,(R (R (R Z6984 u37 37) u89 89) u101 101),Z590,Z590⟩,Z1850,(R Z3207 u125 125),Z5143⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R (R Z7464 u37 37) u77 77) u101 101) u119 119),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2189,Z3456,Z5649⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R (R (R (R Z7707 u37 37) u89 89) u101 101) u118 118),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,(R u48 Z2411 48),Z3771,Z5930⟩⟩,⟨⟨⟨Z308,(R Z6632 u105 105),Z308,Z308⟩,(R u96 Z1650 96),(R (R Z2994 u114 114) u121 121),Z4667⟩,⟨⟨Z695,(R (R (R Z7145 u37 37) u101 101) u105 105),Z695,Z695⟩,(R Z1972 u101 101),(R u48 (R u32 Z3283 32) 48),Z5203⟩,⟨⟨Z1031,Z7536,Z1031,Z1031⟩,(R u48 Z2254 48),Z3555,Z5712⟩,⟨⟨Z1374,(R (R (R Z7743 u37 37) u101 101) u118 118),Z1374,Z1374⟩,(R u112 Z2474 112),Z3830,(R (R Z6072 u37 37) u101 101)⟩⟩,⟨⟨⟨Z354,(R (R (R Z6785 u37 37) u77 77) u101 101),Z354,Z354⟩,Z1734,(R (R Z3049 u115 115) u121 121),Z4900⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R (R Z7363 u75 75) u105 105),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,(R u48 Z2039 48),Z3333,Z5266⟩,⟨⟨(R u85 Z1127 85),(R Z7582 u89 89),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2314,Z3639,Z5783⟩,⟨⟨(R u96 Z1440 96),(R Z7776 u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2646,Z3868,(R Z6284 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6512 u89 89),Z161,Z161⟩,⟨(R u96 Z1546 96),(R (R Z7806 u37 37) u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z2755 u50 50) u53 53),Z4047⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R (R (R Z6862 u37 37) u101 101) u125 125),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,Z1819,Z3121,Z5068⟩,⟨⟨(R Z908 u50 50),(R Z7444 u77 77),(R Z908 u50 50),(R Z908 u50 50)⟩,Z2136,Z3430,Z5453⟩,⟨⟨(R u32 Z1221 32),(R (R Z7693 u89 89) u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2386 112),Z3741,Z5853⟩⟩,⟨⟨⟨Z269,(R (R (R Z6602 u37 37) u101 101) u105 105),Z269,Z269⟩,(R u96 Z1603 96),(R Z2892 u118 118),Z4553⟩,⟨⟨Z621,(R (R Z7013 u37 37) u101 101),Z621,Z621⟩,Z1865,Z3228,Z5147⟩,⟨⟨Z993,(R (R Z7468 u77 77) u105 105),Z993,Z993⟩,Z2209,Z3489,Z5662⟩,⟨⟨Z1312,(R (R (R (R Z7711 u37 37) u89 89) u101 101) u125 125),Z1312,Z1312⟩,(R u112 Z2434 112),Z3794,Z5956⟩⟩,⟨⟨⟨Z315,(R Z6656 u118 118),Z315,Z315⟩,(R u96 Z1654 96),Z2999,Z4715⟩,⟨⟨Z724,(R (R (R Z7151 u37 37) u101 101) u125 125),Z724,Z724⟩,Z1996,(R u112 (R u96 Z3309 96) 112),Z5242⟩,⟨⟨Z1040,(R (R Z7540 u37 37) u101 101),Z1040,Z1040⟩,(R u48 Z2261 48),Z3564,Z5733⟩,⟨⟨Z1395,(R Z7748 u105 105),Z1395,Z1395⟩,(R u112 Z2478 112),Z3848,(R Z6108 u75 75)⟩⟩,⟨⟨⟨Z380,(R (R Z6810 u37 37) u101 101),Z380,Z380⟩,Z1749,Z3067,Z4916⟩,⟨⟨Z777,(R (R (R Z7371 u37 37) u75 75) u101 101),Z777,Z777⟩,(R u48 Z2050 48),Z3351,Z5284⟩,⟨⟨Z1167,Z7599,Z1167,Z1167⟩,(R (R (R Z2344 u77 77) u105 105) u125 125),Z3649,Z5801⟩,⟨⟨(R u96 Z1451 96),(R (R Z7781 u105 105) u125 125),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R Z2650 u50 50) u51 51),Z3874,(R (R (R Z6318 u37 37) u77 77) u101 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17642 ok17642)
